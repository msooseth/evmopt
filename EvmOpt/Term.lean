import EvmOpt.Instr

namespace EvmOpt
open EvmSemantics EvmSemantics.EVM

/-- What a term is evaluated against: the frame, the block's input stack, and the results
    of the block's effects (loads, KECCAK) in order. -/
structure Ctx where
  σ : State
  stk : List UInt256
  effs : List UInt256 := []
  tags : Nat → UInt256 := fun _ => 0

/-- Symbolic word: `var i` is the `i`-th input stack item (0 = top); `eff i` is the result
    of the block's `i`-th effect. -/
inductive Term
  | var (i : Nat)
  | const (v : UInt256)
  | app1 (o : ArithOp) (a : Term)
  | app2 (o : ArithOp) (a b : Term)
  | app3 (o : ArithOp) (a b c : Term)
  | env0 (e : EnvOp)
  | env1 (e : EnvOp) (a : Term)
  | eff (i : Nat)
  | tag (k : Nat)
  deriving DecidableEq, Repr, Inhabited, Ord, Hashable

namespace Term

def eval (ρ : Ctx) : Term → UInt256
  | var i => ρ.stk.getD i 0
  | const v => v
  | app1 o a => o.eval [a.eval ρ]
  | app2 o a b => o.eval [a.eval ρ, b.eval ρ]
  | app3 o a b c => o.eval [a.eval ρ, b.eval ρ, c.eval ρ]
  | env0 e => e.eval ρ.σ []
  | env1 e a => e.eval ρ.σ [a.eval ρ]
  | eff i => ρ.effs.getD i 0
  | tag k => ρ.tags k

end Term

/-- Build the application of `o` to the top `o.arity` terms. -/
def mkApp (o : ArithOp) : List Term → Term
  | ts => match o.arity, ts with
    | 1, a :: _ => .app1 o a
    | 2, a :: b :: _ => .app2 o a b
    | 3, a :: b :: c :: _ => .app3 o a b c
    | _, _ => .const 0

theorem ArithOp.arity_cases (o : ArithOp) : o.arity = 1 ∨ o.arity = 2 ∨ o.arity = 3 := by
  cases o <;> simp [ArithOp.arity]

theorem ArithOp.eval_take (o : ArithOp) (l : List UInt256) :
    o.eval l = o.eval (l.take o.arity) := by
  cases o <;> rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> rfl

def mkEnv (e : EnvOp) : List Term → Term
  | ts => match e.arity, ts with
    | 0, _ => .env0 e
    | 1, a :: _ => .env1 e a
    | _, _ => .const 0

theorem EnvOp.eval_take (σ : State) (e : EnvOp) (l : List UInt256) :
    e.eval σ l = e.eval σ (l.take e.arity) := by
  cases e <;> rcases l with _ | ⟨a, l⟩ <;> rfl

theorem mkEnv_eval (e : EnvOp) (ts : List Term) (ρ : Ctx)
    (h : e.arity ≤ ts.length) : (mkEnv e ts).eval ρ = e.eval ρ.σ (ts.map (·.eval ρ)) := by
  rw [EnvOp.eval_take ρ.σ e (ts.map _)]
  have : e.arity = 0 ∨ e.arity = 1 := by cases e <;> simp [EnvOp.arity]
  rcases this with h1 | h1
  · simp [mkEnv, h1, Term.eval]
  · rcases ts with _ | ⟨a, ts⟩
    · simp [h1] at h
    · simp [mkEnv, h1, Term.eval]

theorem mkApp_eval (o : ArithOp) (ts : List Term) (ρ : Ctx)
    (h : o.arity ≤ ts.length) : (mkApp o ts).eval ρ = o.eval (ts.map (·.eval ρ)) := by
  rw [ArithOp.eval_take o (ts.map _)]
  rcases ArithOp.arity_cases o with h1 | h1 | h1 <;>
  · rcases ts with _ | ⟨a, _ | ⟨b, _ | ⟨c, ts⟩⟩⟩ <;> simp_all [mkApp, Term.eval] <;>
      rw [ArithOp.eval_take] <;> simp [h1]

/-- Symbolic stack: the concrete stack is `ts` evaluated over the input, followed by the
    input from depth `d` on. `slack` bounds the input height: every step so far stayed
    within 1024 items iff `input.length - d ≤ slack`. -/
structure SState where
  ts : List Term
  d : Nat
  slack : Int
  deriving Repr

def SState.init : SState := ⟨[], 0, 1024⟩

def conc (ρ : Ctx) (S : SState) : List UInt256 :=
  S.ts.map (·.eval ρ) ++ ρ.stk.drop S.d

def vars (a n : Nat) : List Term := (List.range n).map fun j => .var (a + j)

/-- Materialise input items until at least `k` symbolic items are on top. -/
def ensure (k : Nat) (S : SState) : SState :=
  let e := k - S.ts.length
  ⟨S.ts ++ vars S.d e, S.d + e, S.slack - e⟩

def Instr.need : Instr → Nat
  | .push _ => 0
  | .dup n => n.val + 1
  | .swap n => n.val + 2
  | .pop => 1
  | .op o => o.arity
  | .env e => e.arity

/-- Static validity: well-formed immediate and opcode active in the fork. -/
def Instr.static (f : Fork) (i : Instr) : Bool :=
  i.toOp.availableInFork f && match i with
    | .push bs => decide (bs.length ≤ 32)
    | _ => true

/-- Symbolic effect on the (already `ensure`d) term stack. -/
def Instr.sym : Instr → List Term → List Term
  | .push bs, ts => .const (pushVal bs) :: ts
  | .dup n, ts => ts.getD n.val (.const 0) :: ts
  | .swap n, ts => (ts.exchange 0 (n.val + 1)).getD ts
  | .pop, ts => ts.tail
  | .op o, ts => mkApp o ts :: ts.drop o.arity
  | .env e, ts => mkEnv e ts :: ts.drop e.arity

def Instr.sstep (i : Instr) (S : SState) : SState :=
  let S1 := ensure i.need S
  let ts := i.sym S1.ts
  ⟨ts, S1.d, min S1.slack (1024 - ts.length)⟩

def StackBlock.srun (f : Fork) : StackBlock → SState → Option SState
  | [], S => some S
  | i :: b, S => if i.static f then StackBlock.srun f b (Instr.sstep i S) else none

def StackBlock.lift (f : Fork) (b : StackBlock) : Option SState := StackBlock.srun f b SState.init

theorem conc_length (ρ : Ctx) (S : SState) :
    (conc ρ S).length = S.ts.length + (ρ.stk.length - S.d) := by
  simp [conc]

theorem vars_eval (ρ : Ctx) (a n : Nat) (h : a + n ≤ ρ.stk.length) :
    (vars a n).map (·.eval ρ) = (ρ.stk.drop a).take n := by
  apply List.ext_getElem
  · simp [vars]; omega
  · intro j h1 h2
    simp [vars, Term.eval] at h1 ⊢
    simp [List.getElem?_eq_getElem (by omega : a + j < ρ.stk.length)]

theorem conc_ensure (ρ : Ctx) (S : SState) (k : Nat)
    (h : S.d + (k - S.ts.length) ≤ ρ.stk.length) : conc ρ (ensure k S) = conc ρ S := by
  simp only [conc, ensure, List.map_append, List.append_assoc]
  rw [vars_eval ρ _ _ h, ← List.drop_drop, List.take_append_drop]

theorem ensure_length (k : Nat) (S : SState) : k ≤ (ensure k S).ts.length := by
  simp [ensure, vars]; omega

theorem exchange_append {α : Type} (l r : List α) (i j : Nat) (hi : i < l.length)
    (hj : j < l.length) : (l ++ r).exchange i j = (l.exchange i j).map (· ++ r) := by
  simp [List.exchange, List.getElem?_append_left hi, List.getElem?_append_left hj,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, List.set_append_left _ _ hi,
    bind, pure]
  rw [List.set_append_left _ _ (by simpa using hj)]

theorem exchange_map {α β : Type} (g : α → β) (l : List α) (i j : Nat) :
    (l.map g).exchange i j = (l.exchange i j).map (List.map g) := by
  unfold List.exchange
  cases hi : l[i]? <;> cases hj : l[j]? <;> simp_all [bind, pure, List.map_set]

theorem stackOp_none_of_short {σ : State} {i : Instr} {l : List UInt256} (h : l.length < i.need) :
    i.stackOp σ l = none := by
  cases i with
  | push bs => simp [Instr.need] at h
  | dup n => simp [Instr.stackOp, Instr.need] at h ⊢; omega
  | swap n =>
    simp only [Instr.stackOp, Instr.need] at h ⊢
    unfold List.exchange
    simp [List.getElem?_eq_none (by omega : l.length ≤ n.val + 1), bind]
  | pop => rcases l with _ | ⟨a, l⟩ <;> simp_all [Instr.stackOp, Instr.need]
  | op o => simp [Instr.stackOp, Instr.need] at h ⊢; omega
  | env e => simp [Instr.stackOp, Instr.need] at h ⊢; omega

/-- With at least `i.need` symbolic items on top, `stackOp` acts on the symbolic part. -/
theorem stackOp_conc (ρ : Ctx) (S : SState) (i : Instr)
    (hs : i.need ≤ S.ts.length) (hw : ∀ bs, i = .push bs → bs.length ≤ 32) :
    i.stackOp ρ.σ (conc ρ S) = some (conc ρ { S with ts := i.sym S.ts }) := by
  simp only [conc]
  cases i with
  | push bs => simp [Instr.stackOp, Instr.sym, hw bs rfl, Term.eval]
  | dup n =>
    simp only [Instr.need] at hs
    have h1 : n.val < (S.ts.map (·.eval ρ)).length := by simp; omega
    simp [Instr.stackOp, Instr.sym, List.getElem?_append_left h1,
      List.getElem?_eq_getElem (by omega : n.val < S.ts.length)]
  | swap n =>
    simp only [Instr.need] at hs
    simp only [Instr.stackOp, Instr.sym]
    rw [exchange_append _ _ _ _ (by simp; omega) (by simp; omega), exchange_map]
    cases h : S.ts.exchange 0 (n.val + 1) with
    | none =>
      unfold List.exchange at h
      simp [List.getElem?_eq_getElem (by omega : 0 < S.ts.length),
        List.getElem?_eq_getElem (by omega : n.val + 1 < S.ts.length), bind] at h
    | some l => simp
  | pop =>
    simp only [Instr.need] at hs
    rcases h : S.ts with _ | ⟨t, ts⟩
    · simp [h] at hs
    · simp [Instr.stackOp, Instr.sym]
  | op o =>
    simp only [Instr.need] at hs
    have hl : o.arity ≤ (S.ts.map (·.eval ρ) ++ ρ.stk.drop S.d).length := by simp; omega
    simp only [Instr.stackOp, Instr.sym, if_pos hl, List.map_cons, Option.some.injEq,
      List.cons_append, List.cons.injEq]
    refine ⟨?_, ?_⟩
    · rw [mkApp_eval _ _ _ hs, ArithOp.eval_take, List.take_append_of_le_length (by simpa using hs),
        ← ArithOp.eval_take]
    · rw [List.drop_append_of_le_length (by simpa using hs), List.map_drop]
  | env e =>
    simp only [Instr.need] at hs
    have hl : e.arity ≤ (S.ts.map (·.eval ρ) ++ ρ.stk.drop S.d).length := by simp; omega
    simp only [Instr.stackOp, Instr.sym, if_pos hl, List.map_cons, Option.some.injEq,
      List.cons_append, List.cons.injEq]
    refine ⟨?_, ?_⟩
    · rw [mkEnv_eval _ _ _ hs, EnvOp.eval_take, List.take_append_of_le_length (by simpa using hs),
        ← EnvOp.eval_take]
    · rw [List.drop_append_of_le_length (by simpa using hs), List.map_drop]

/-- One stack instruction on a symbolic stack, with its exact failure conditions. -/
theorem exec_conc (f : Fork) (ρ : Ctx) (i : Instr) (S : SState) (hst : i.static f = true)
    (h1 : S.d ≤ ρ.stk.length) :
    i.exec f ρ.σ (conc ρ S) =
      if (Instr.sstep i S).d ≤ ρ.stk.length ∧ (conc ρ (Instr.sstep i S)).length ≤ 1024
      then some (conc ρ (Instr.sstep i S)) else none := by
  have hw : ∀ bs, i = .push bs → bs.length ≤ 32 := by
    rintro bs rfl; simp [Instr.static] at hst; exact hst.2
  have hav : i.toOp.availableInFork f = true := by
    simp only [Instr.static, Bool.and_eq_true] at hst; exact hst.1
  by_cases hd : (ensure i.need S).d ≤ ρ.stk.length
  · have hce := conc_ensure ρ S i.need (by simpa [ensure] using hd)
    have hso := stackOp_conc ρ (ensure i.need S) i (ensure_length _ _) hw
    rw [hce] at hso
    have hconc : conc ρ { ensure i.need S with ts := i.sym (ensure i.need S).ts } =
        conc ρ (Instr.sstep i S) := rfl
    rw [hconc] at hso
    unfold Instr.exec
    simp only [hav, if_true, hso, Option.bind_some]
    have hd' : (Instr.sstep i S).d ≤ ρ.stk.length := by simpa [Instr.sstep] using hd
    by_cases hlen : (conc ρ (Instr.sstep i S)).length ≤ 1024
    · rw [if_pos hlen, if_pos ⟨hd', hlen⟩]
    · rw [if_neg hlen, if_neg (fun h => hlen h.2)]
  · have hshort : (conc ρ S).length < i.need := by
      rw [conc_length]; simp [ensure] at hd; omega
    unfold Instr.exec
    simp only [hav, if_true, stackOp_none_of_short hshort, Option.bind_none]
    rw [if_neg]
    intro h; apply hd; simpa [Instr.sstep] using h.1

end EvmOpt
