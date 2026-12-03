import EvmOpt.Mem
import EvmOpt.Check

/-! Symbolic execution of blocks with effects. Effects (memory, storage, transient storage,
    KECCAK) are kept in order with their symbolic arguments; load and KECCAK results become
    `Term.eff i`. -/

namespace EvmOpt
open EvmSemantics EvmSemantics.EVM

namespace MemOp

def arity : MemOp → Nat
  | MLOAD | SLOAD | TLOAD => 1
  | MSTORE | MSTORE8 | SSTORE | TSTORE | KECCAK256 => 2

def pushes : MemOp → Bool
  | MLOAD | SLOAD | TLOAD | KECCAK256 => true
  | _ => false

/-- Gas of the operation on arguments `args` (top first) in state `s`. -/
def costAt (m : MemOp) (args : List UInt256) (s : State) : Nat :=
  match m, args with
  | MLOAD, off :: _ => Gas.mloadTotal s off
  | MSTORE, off :: _ => Gas.mstoreTotal s off
  | MSTORE8, off :: _ => Gas.mstore8Total s off
  | SLOAD, key :: _ => Gas.sloadTotal s key
  | SSTORE, key :: v :: _ => Gas.sstoreTotal s key v
  | TLOAD, _ => Gas.baseCost s.fork .TLOAD
  | TSTORE, _ => Gas.baseCost s.fork .TSTORE
  | KECCAK256, off :: size :: _ => Gas.keccakTotal s off size
  | _, _ => 0

/-- Result (if any) and the frame after the operation, ignoring stack and gas. -/
def apply (m : MemOp) (args : List UInt256) (s : State) : List UInt256 × State :=
  match m, args with
  | MLOAD, off :: _ =>
    ([MachineState.readWord s.memory off.toNat],
     { s with activeWords := s.activeWordsAfterUInt256 off.toNat 32 })
  | MSTORE, off :: v :: _ =>
    ([], { s with
      memory := MachineState.writeBytes s.memory (Data.Bytes.natToBytesPadded v.toNat 32)
        off.toNat
      activeWords := s.activeWordsAfterUInt256 off.toNat 32 })
  | MSTORE8, off :: v :: _ =>
    ([], { s with
      memory := MachineState.writeBytes s.memory (ByteArray.mk #[UInt8.ofNat (v.toNat % 256)])
        off.toNat
      activeWords := s.activeWordsAfterUInt256 off.toNat 1 })
  | SLOAD, key :: _ =>
    ([(s.accountMap s.executionEnv.address).storage key],
     { s with substate := s.substate.addAccessedStorageKey (s.executionEnv.address, key) })
  | SSTORE, key :: v :: _ =>
    ([], { s with
      accountMap := s.accountMap.set s.executionEnv.address
        { s.accountMap s.executionEnv.address with
            storage := (s.accountMap s.executionEnv.address).storage.set key v }
      substate :=
        { s.substate.addAccessedStorageKey (s.executionEnv.address, key) with
            refundBalance :=
              let δ := Gas.sstoreRefund s.fork
                         (s.substate.originalStorage s.executionEnv.address key)
                         ((s.accountMap s.executionEnv.address).storage key) v
              let rb : Int := (s.substate.refundBalance.toNat : Int) + δ
              UInt256.ofNat (if rb < 0 then 0 else rb.toNat) } })
  | TLOAD, key :: _ => ([(s.accountMap s.executionEnv.address).tstorage key], s)
  | TSTORE, key :: v :: _ =>
    ([], { s with
      accountMap := s.accountMap.set s.executionEnv.address
        { s.accountMap s.executionEnv.address with
            tstorage := (s.accountMap s.executionEnv.address).tstorage.set key v } })
  | KECCAK256, off :: size :: _ =>
    ([EvmSemantics.keccak256 (MachineState.readPadded s.memory off.toNat size.toNat)],
     { s with activeWords := s.activeWordsAfterUInt256 off.toNat size.toNat })
  | _, _ => ([], s)

/-- Conditions besides stack shape and gas, given `g` gas left before the op: SSTORE's
    EIP-2200 sentry (gas-dependent) and the static-context check of the stores. -/
def guard (m : MemOp) (s : State) (g : Nat) : Bool :=
  match m with
  | SSTORE => s.executionEnv.permitStateMutation &&
      !Gas.sstoreSentry s.fork (g - Gas.baseCost s.fork .SSTORE)
  | TSTORE => s.executionEnv.permitStateMutation
  | _ => true

/-- The guard depends on the gas left. -/
def gasDep : MemOp → Bool
  | SSTORE => true
  | _ => false

end MemOp

/-- `exec` = shape check, gas check, guard, then `apply`. -/
theorem MemOp.exec_eq (m : MemOp) (s : State) :
    m.exec s =
      if m.arity ≤ s.stack.length ∧
          (s.stack.drop m.arity).length + (if m.pushes then 1 else 0) ≤ 1024 ∧
          m.costAt (s.stack.take m.arity) s ≤ s.gasAvailable ∧
          m.guard s s.gasAvailable = true then
        let r := m.apply (s.stack.take m.arity) s
        some { r.2 with stack := r.1 ++ s.stack.drop m.arity,
                        gasAvailable := s.gasAvailable - m.costAt (s.stack.take m.arity) s }
      else none := by
  rcases hs : s.stack with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> cases m <;>
    simp_all [MemOp.exec, MemOp.arity, MemOp.pushes, MemOp.costAt, MemOp.apply, MemOp.guard] <;>
    (try split) <;> (try split) <;> simp_all <;> omega

/-- One more than the largest effect index mentioned (0 if none). -/
def Term.effBound : Term → Nat
  | .app1 _ a | .env1 _ a => a.effBound
  | .app2 _ a b => max a.effBound b.effBound
  | .app3 _ a b c => max a.effBound (max b.effBound c.effBound)
  | .eff i => i + 1
  | _ => 0

theorem Term.eval_effs_append (σ : State) (stk R X : List UInt256) :
    ∀ t : Term, t.effBound ≤ R.length → t.eval ⟨σ, stk, R ++ X, fun _ => 0⟩ = t.eval ⟨σ, stk, R, fun _ => 0⟩
  | .var _, _ => rfl
  | .const _, _ => rfl
  | .env0 _, _ => rfl
  | .app1 _ a, h => by simp only [Term.eval, Term.effBound] at h ⊢; rw [eval_effs_append σ stk R X a h]
  | .env1 _ a, h => by simp only [Term.eval, Term.effBound] at h ⊢; rw [eval_effs_append σ stk R X a h]
  | .app2 _ a b, h => by
    simp only [Term.eval, Term.effBound] at h ⊢
    rw [eval_effs_append σ stk R X a (by omega), eval_effs_append σ stk R X b (by omega)]
  | .app3 _ a b c, h => by
    simp only [Term.eval, Term.effBound] at h ⊢
    rw [eval_effs_append σ stk R X a (by omega), eval_effs_append σ stk R X b (by omega),
      eval_effs_append σ stk R X c (by omega)]
  | .eff i, h => by
    simp only [Term.eval, Term.effBound] at h ⊢
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < R.length)]
  | .tag _, _ => rfl

def WfTs (n : Nat) (ts : List Term) : Prop := ∀ t ∈ ts, t.effBound ≤ n

theorem exchange_mem {α : Type} {l l' : List α} {i j : Nat} (h : l.exchange i j = some l')
    {x : α} (hx : x ∈ l') : x ∈ l := by
  unfold List.exchange at h
  cases hi : l[i]? <;> cases hj : l[j]? <;> simp_all [bind, pure]
  subst h
  rcases List.mem_or_eq_of_mem_set hx with h1 | h1
  · rcases List.mem_or_eq_of_mem_set h1 with h2 | h2
    · exact h2
    · subst h2; exact List.mem_of_getElem? hj
  · subst h1; exact List.mem_of_getElem? hi

theorem wf_mkApp {n : Nat} {o : ArithOp} {ts : List Term} (h : WfTs n ts) :
    (mkApp o ts).effBound ≤ n := by
  unfold mkApp
  dsimp only
  split <;> simp only [Term.effBound] <;> (try omega)
  all_goals (simp only [WfTs, List.mem_cons, forall_eq_or_imp] at h; omega)

theorem wf_mkEnv {n : Nat} {e : EnvOp} {ts : List Term} (h : WfTs n ts) :
    (mkEnv e ts).effBound ≤ n := by
  unfold mkEnv
  dsimp only
  split <;> simp only [Term.effBound] <;> (try omega)
  simp only [WfTs, List.mem_cons, forall_eq_or_imp] at h; omega

theorem wf_vars (n a k : Nat) : WfTs n (vars a k) := by
  intro t ht; simp [vars] at ht; obtain ⟨_, _, rfl⟩ := ht; simp [Term.effBound]

theorem wf_ensure {n k : Nat} {S : SState} (h : WfTs n S.ts) : WfTs n (ensure k S).ts := by
  intro t ht
  simp only [ensure, List.mem_append] at ht
  rcases ht with ht | ht
  · exact h t ht
  · exact wf_vars n _ _ t ht

theorem wf_sym {n : Nat} {i : Instr} {ts : List Term} (h : WfTs n ts) : WfTs n (i.sym ts) := by
  intro t ht
  cases i with
  | push bs =>
    simp only [Instr.sym, List.mem_cons] at ht
    rcases ht with rfl | ht
    · simp [Term.effBound]
    · exact h t ht
  | dup k =>
    simp only [Instr.sym, List.mem_cons] at ht
    rcases ht with rfl | ht
    · rw [List.getD_eq_getElem?_getD]
      cases hk : ts[k.val]? with
      | none => simp [Term.effBound]
      | some u => simpa using h u (List.mem_of_getElem? hk)
    · exact h t ht
  | swap k =>
    simp only [Instr.sym] at ht
    cases he : ts.exchange 0 (k.val + 1) with
    | none => simp [he] at ht; exact h t ht
    | some l => simp [he] at ht; exact h t (exchange_mem he ht)
  | pop => simp only [Instr.sym] at ht; exact h t (List.mem_of_mem_tail ht)
  | op o =>
    simp only [Instr.sym, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact wf_mkApp h
    · exact h t (List.mem_of_mem_drop ht)
  | env e =>
    simp only [Instr.sym, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact wf_mkEnv h
    · exact h t (List.mem_of_mem_drop ht)

theorem conc_effs_append {σ : State} {stk R X : List UInt256} {S : SState}
    (h : WfTs R.length S.ts) : conc ⟨σ, stk, R ++ X, fun _ => 0⟩ S = conc ⟨σ, stk, R, fun _ => 0⟩ S := by
  simp only [conc]
  congr 1
  apply List.map_congr_left
  intro t ht
  exact Term.eval_effs_append σ stk R X t (h t ht)


theorem MemOp.costAt_congr (m : MemOp) (vals : List UInt256) (t : State) (stk : List UInt256)
    (g : Nat) (p : UInt256) :
    m.costAt vals { t with stack := stk, gasAvailable := g, pc := p } = m.costAt vals t := by
  cases m <;> rcases vals with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rfl

theorem MemOp.apply_congr (m : MemOp) (vals : List UInt256) (t : State) (stk : List UInt256)
    (g : Nat) (p : UInt256) :
    m.apply vals { t with stack := stk, gasAvailable := g, pc := p } =
      ((m.apply vals t).1, { (m.apply vals t).2 with stack := stk, gasAvailable := g, pc := p }) := by
  cases m <;> rcases vals with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rfl

theorem MemOp.apply_env (m : MemOp) (vals : List UInt256) (t : State) :
    EnvEq (m.apply vals t).2 t := by
  cases m <;> rcases vals with _ | ⟨a, _ | ⟨b, l⟩⟩ <;>
    simp_all [MemOp.apply, EnvEq, AccountMap.get_set_same]

theorem MemOp.guard_congr (m : MemOp) (t : State) (stk : List UInt256) (g' : Nat) (p : UInt256)
    (g : Nat) : m.guard { t with stack := stk, gasAvailable := g', pc := p } g = m.guard t g := by
  cases m <;> rfl

theorem MemOp.guard_env (m : MemOp) {t t' : State} (h : t.executionEnv = t'.executionEnv)
    (g : Nat) : m.guard t g = m.guard t' g := by
  cases m <;> simp [MemOp.guard, State.fork, h]

theorem MemOp.guard_mono (m : MemOp) (t : State) {g g' : Nat} (hg : g ≤ g')
    (h : m.guard t g = true) : m.guard t g' = true := by
  cases m
  case SSTORE =>
    simp only [MemOp.guard, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    unfold Gas.sstoreSentry at h2 ⊢
    split <;> simp_all <;> omega
  all_goals exact h

theorem MemOp.guard_indep (m : MemOp) (hm : m.gasDep = false) (t : State) (g g' : Nat) :
    m.guard t g = m.guard t g' := by
  cases m <;> simp_all [MemOp.guard, MemOp.gasDep]

theorem MemOp.apply_length (m : MemOp) (vals : List UInt256) (t : State) (h : m.arity ≤ vals.length) :
    (m.apply vals t).1.length = if m.pushes then 1 else 0 := by
  cases m <;> rcases vals with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp_all [MemOp.apply, MemOp.arity, MemOp.pushes]

/-- Symbolic state of an effect block: stack terms, effects so far (op and argument terms,
    top first), static gas of the stack instructions, and for each effect the static gas
    spent before it (SSTORE's sentry depends on the gas left). -/
structure EffSState where
  S : SState
  E : List (MemOp × List Term)
  sc : Nat
  G : List Nat

def EffSState.init : EffSState := ⟨SState.init, [], 0, []⟩

def memStatic (f : Fork) (m : MemOp) : Bool := m.toOp.availableInFork f

/-- Symbolic stack after pushing `t`. -/
def SState.push (t : Term) (S : SState) : SState :=
  ⟨t :: S.ts, S.d, min S.slack (1024 - (S.ts.length + 1 : Nat))⟩

/-- A tag assembles to some PUSH1..PUSH32: 3 gas. -/
def tagCost : Nat := 3

def EffInstr.sstep (f : Fork) : EffInstr → EffSState → Option EffSState
  | .base i, X => if i.static f then some { X with S := Instr.sstep i X.S, sc := X.sc + i.cost f }
                  else none
  | .tag k, X => some { X with S := X.S.push (.tag k), sc := X.sc + tagCost }
  | .mem m, X =>
    if memStatic f m then
      let S1 := ensure m.arity X.S
      let ts := (if m.pushes then [Term.eff X.E.length] else []) ++ S1.ts.drop m.arity
      some { S := ⟨ts, S1.d, min S1.slack (1024 - ts.length)⟩
             E := X.E ++ [(m, S1.ts.take m.arity)], sc := X.sc, G := X.G ++ [X.sc] }
    else none

def EffBlock.srun (f : Fork) : EffBlock → EffSState → Option EffSState
  | [], X => some X
  | x :: b, X => (EffInstr.sstep f x X).bind (EffBlock.srun f b)

def EffBlock.lift (f : Fork) (b : EffBlock) : Option EffSState := EffBlock.srun f b EffSState.init

/-- Run the effect list on frame `t`: results (one per effect, 0 for stores) and gas. -/
def effRun (σ0 : State) (stk0 : List UInt256) :
    List (MemOp × List Term) → State → List UInt256 → Nat → State × List UInt256 × Nat
  | [], t, R, g => (t, R, g)
  | (m, args) :: E, t, R, g =>
    let vals := args.map (·.eval ⟨σ0, stk0, R, fun _ => 0⟩)
    effRun σ0 stk0 E (m.apply vals t).2 (R ++ [(m.apply vals t).1.headD 0])
      (g + m.costAt vals t)

theorem effRun_append (σ0 : State) (stk0 : List UInt256) (m : MemOp) (args : List Term) :
    ∀ (E : List (MemOp × List Term)) (t : State) (R : List UInt256) (g : Nat),
    effRun σ0 stk0 (E ++ [(m, args)]) t R g =
      let r := effRun σ0 stk0 E t R g
      let vals := args.map (·.eval ⟨σ0, stk0, r.2.1, fun _ => 0⟩)
      ((m.apply vals r.1).2, r.2.1 ++ [(m.apply vals r.1).1.headD 0], r.2.2 + m.costAt vals r.1)
  | [], t, R, g => rfl
  | (m', a') :: E, t, R, g => by simp only [List.cons_append, effRun]; rw [effRun_append σ0 stk0 m args E]

theorem effRun_length (σ0 : State) (stk0 : List UInt256) :
    ∀ (E : List (MemOp × List Term)) (t : State) (R : List UInt256) (g : Nat),
    (effRun σ0 stk0 E t R g).2.1.length = R.length + E.length
  | [], t, R, g => by simp [effRun]
  | (m, a) :: E, t, R, g => by
    simp only [effRun]; rw [effRun_length σ0 stk0 E]; simp; omega

theorem effRun_gas_mono (σ0 : State) (stk0 : List UInt256) :
    ∀ (E : List (MemOp × List Term)) (t : State) (R : List UInt256) (g : Nat),
    g ≤ (effRun σ0 stk0 E t R g).2.2
  | [], t, R, g => by simp [effRun]
  | (m, a) :: E, t, R, g => by
    simp only [effRun]
    exact Nat.le_trans (Nat.le_add_right g _) (effRun_gas_mono σ0 stk0 E _ _ _)


theorem effRun_append_gen (σ0 : State) (stk0 : List UInt256) :
    ∀ (E E2 : List (MemOp × List Term)) (t : State) (R : List UInt256) (g : Nat),
    effRun σ0 stk0 (E ++ E2) t R g =
      effRun σ0 stk0 E2 (effRun σ0 stk0 E t R g).1 (effRun σ0 stk0 E t R g).2.1
        (effRun σ0 stk0 E t R g).2.2
  | [], E2, t, R, g => rfl
  | (m, a) :: E, E2, t, R, g => by simp only [List.cons_append, effRun]; exact effRun_append_gen σ0 stk0 E E2 _ _ _

theorem effRun_gas_prefix (σ0 : State) (stk0 : List UInt256) (E E2 : List (MemOp × List Term))
    (t : State) (R : List UInt256) (g : Nat) :
    (effRun σ0 stk0 E t R g).2.2 ≤ (effRun σ0 stk0 (E ++ E2) t R g).2.2 := by
  rw [effRun_append_gen]; exact effRun_gas_mono _ _ _ _ _ _

/-- Every effect's guard, replayed along `effRun`: effect `i` sees `g0 - G[i] - (effect gas
    so far)` gas, `G[i]` being the static gas spent before it. -/
def effGuard (σ0 : State) (stk0 : List UInt256) (g0 : Nat) :
    List (MemOp × List Term) → List Nat → State → List UInt256 → Nat → Bool
  | (m, args) :: E, sc :: G, t, R, g =>
    let vals := args.map (·.eval ⟨σ0, stk0, R, fun _ => 0⟩)
    m.guard t (g0 - sc - g) &&
      effGuard σ0 stk0 g0 E G (m.apply vals t).2 (R ++ [(m.apply vals t).1.headD 0])
        (g + m.costAt vals t)
  | _, _, _, _, _ => true

theorem effGuard_append (σ0 : State) (stk0 : List UInt256) (g0 : Nat) (m : MemOp)
    (args : List Term) (sc : Nat) :
    ∀ (E : List (MemOp × List Term)) (G : List Nat) (t : State) (R : List UInt256) (g : Nat),
    G.length = E.length →
    effGuard σ0 stk0 g0 (E ++ [(m, args)]) (G ++ [sc]) t R g =
      (effGuard σ0 stk0 g0 E G t R g &&
        m.guard (effRun σ0 stk0 E t R g).1 (g0 - sc - (effRun σ0 stk0 E t R g).2.2))
  | [], [], t, R, g, _ => by simp [effGuard, effRun]
  | [], _ :: _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | (m', a') :: E, sc' :: G, t, R, g, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.cons_append, effGuard, effRun]
    rw [effGuard_append σ0 stk0 g0 m args sc E G _ _ _ h, Bool.and_assoc]

theorem effGuard_prefix (σ0 : State) (stk0 : List UInt256) (g0 : Nat) :
    ∀ (E E2 : List (MemOp × List Term)) (G G2 : List Nat) (t : State) (R : List UInt256) (g : Nat),
    G.length = E.length →
    effGuard σ0 stk0 g0 (E ++ E2) (G ++ G2) t R g = true → effGuard σ0 stk0 g0 E G t R g = true
  | [], _, [], _, _, _, _, _, _ => by simp [effGuard]
  | [], _, _ :: _, _, _, _, _, h, _ => by simp at h
  | _ :: _, _, [], _, _, _, _, h, _ => by simp at h
  | (m, a) :: E, E2, sc :: G, G2, t, R, g, h, h2 => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.cons_append, effGuard, Bool.and_eq_true] at h2 ⊢
    exact ⟨h2.1, effGuard_prefix σ0 stk0 g0 E E2 G G2 _ _ _ h h2.2⟩

theorem EffBlock.srun_mono {f : Fork} : ∀ (b : EffBlock) (X X' : EffSState), EffBlock.srun f b X = some X' →
    X.S.d ≤ X'.S.d ∧ X'.S.slack + ((X'.S.d : Int) - X.S.d) ≤ X.S.slack ∧ X.sc ≤ X'.sc ∧
    ∃ E2 G2, X'.E = X.E ++ E2 ∧ X'.G = X.G ++ G2 := by
  intro b
  induction b with
  | nil =>
    intro X X' h; simp [EffBlock.srun] at h; subst h
    exact ⟨Nat.le_refl _, by omega, Nat.le_refl _, [], [], by simp, by simp⟩
  | cons x b ih =>
    intro X X' h
    simp only [EffBlock.srun, Option.bind_eq_some_iff] at h
    obtain ⟨X1, h1, h2⟩ := h
    obtain ⟨m1, m2, m3, E2, G2, hE, hG⟩ := ih X1 X' h2
    cases x with
    | base i =>
      simp only [EffInstr.sstep] at h1
      split at h1 <;> try contradiction
      simp only [Option.some.injEq] at h1; subst h1
      simp only [Instr.sstep, ensure] at m1 m2 m3 hE hG
      exact ⟨by omega, by omega, by omega, E2, G2, hE, hG⟩
    | tag k =>
      simp only [EffInstr.sstep, Option.some.injEq] at h1; subst h1
      simp only [SState.push] at m1 m2 m3 hE hG
      exact ⟨by omega, by omega, by omega, E2, G2, hE, hG⟩
    | mem m =>
      simp only [EffInstr.sstep] at h1
      split at h1 <;> try contradiction
      simp only [Option.some.injEq] at h1; subst h1
      simp only [ensure] at m1 m2 m3 hE hG
      exact ⟨by omega, by omega, by omega, (m, (ensure m.arity X.S).ts.take m.arity) :: E2,
        X.sc :: G2, by simp [hE, ensure], by simp [hG]⟩

theorem EffBlock.srun_lengths {f : Fork} : ∀ (b : EffBlock) (X X' : EffSState),
    X.G.length = X.E.length → EffBlock.srun f b X = some X' → X'.G.length = X'.E.length := by
  intro b
  induction b with
  | nil => intro X X' h1 h; simp [EffBlock.srun] at h; subst h; exact h1
  | cons x b ih =>
    intro X X' h0 h
    simp only [EffBlock.srun, Option.bind_eq_some_iff] at h
    obtain ⟨X1, h1, h2⟩ := h
    apply ih X1 X' _ h2
    cases x with
    | base i =>
      simp only [EffInstr.sstep] at h1
      split at h1 <;> try contradiction
      simp only [Option.some.injEq] at h1; subst h1; exact h0
    | tag k => simp only [EffInstr.sstep, Option.some.injEq] at h1; subst h1; exact h0
    | mem m =>
      simp only [EffInstr.sstep] at h1
      split at h1 <;> try contradiction
      simp only [Option.some.injEq] at h1; subst h1; simp [h0]

/-- The frame the effect block ends in, if the stack fits, the gas suffices and every
    effect's guard holds. -/
def EffFinal (s0 : State) (X : EffSState) (pc : UInt256) : Option State :=
  let r := effRun s0 s0.stack X.E s0 [] 0
  if X.S.d ≤ s0.stack.length ∧ (s0.stack.length : Int) - X.S.d ≤ X.S.slack ∧
      X.sc + r.2.2 ≤ s0.gasAvailable ∧
      effGuard s0 s0.stack s0.gasAvailable X.E X.G s0 [] 0 = true then
    some { r.1 with stack := conc ⟨s0, s0.stack, r.2.1, fun _ => 0⟩ X.S,
                    gasAvailable := s0.gasAvailable - X.sc - r.2.2, pc := pc }
  else none

/-- Concrete frame `s` corresponds to symbolic state `X` (relative to the block start `s0`). -/
def EffInv (s0 : State) (X : EffSState) (s : State) : Prop :=
  let r := effRun s0 s0.stack X.E s0 [] 0
  EnvEq r.1 s0 ∧ r.2.1.length = X.E.length ∧ WfTs r.2.1.length X.S.ts ∧
  X.S.d ≤ s0.stack.length ∧ (s0.stack.length : Int) - X.S.d ≤ X.S.slack ∧
  X.sc + r.2.2 ≤ s0.gasAvailable ∧ X.G.length = X.E.length ∧
  effGuard s0 s0.stack s0.gasAvailable X.E X.G s0 [] 0 = true ∧
  ∃ p, s = { r.1 with stack := conc ⟨s0, s0.stack, r.2.1, fun _ => 0⟩ X.S,
                      gasAvailable := s0.gasAvailable - X.sc - r.2.2, pc := p }

/-- If the block's symbolic run reaches `X'` from an intermediate `X1` whose conditions
    already fail, the final conditions fail too. -/
theorem EffFinal_none_of_fail {f : Fork} {s0 : State} {b : EffBlock} {X1 X' : EffSState} {pc : UInt256}
    (h : EffBlock.srun f b X1 = some X') (hGl : X1.G.length = X1.E.length)
    (hfail : ¬ (X1.S.d ≤ s0.stack.length ∧ (s0.stack.length : Int) - X1.S.d ≤ X1.S.slack ∧
      X1.sc + (effRun s0 s0.stack X1.E s0 [] 0).2.2 ≤ s0.gasAvailable ∧
      effGuard s0 s0.stack s0.gasAvailable X1.E X1.G s0 [] 0 = true)) :
    EffFinal s0 X' pc = none := by
  obtain ⟨m1, m2, m3, E2, G2, hE, hG⟩ := EffBlock.srun_mono b X1 X' h
  have hg := effRun_gas_prefix s0 s0.stack X1.E E2 s0 [] 0
  rw [← hE] at hg
  unfold EffFinal
  rw [if_neg]
  intro ⟨c1, c2, c3, c4⟩
  apply hfail
  rw [hE, hG] at c4
  exact ⟨by omega, by omega, by omega, effGuard_prefix _ _ _ _ _ _ _ _ _ _ hGl c4⟩


theorem MemOp.apply_res (m : MemOp) (vals : List UInt256) (t : State)
    (h : m.arity ≤ vals.length) :
    (m.apply vals t).1 = if m.pushes then [(m.apply vals t).1.headD 0] else [] := by
  cases m <;> rcases vals with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp_all [MemOp.apply, MemOp.arity, MemOp.pushes]

theorem conc_push {σ : State} {stk R : List UInt256} {v : UInt256} {ts : List Term} {d : Nat}
    {sl : Int} (hw : WfTs R.length ts) :
    conc ⟨σ, stk, R ++ [v], fun _ => 0⟩ ⟨Term.eff R.length :: ts, d, sl⟩ = v :: conc ⟨σ, stk, R, fun _ => 0⟩ ⟨ts, d, sl⟩ := by
  have := conc_effs_append (σ := σ) (stk := stk) (X := [v]) (S := ⟨ts, d, sl⟩) hw
  simp only [conc, List.map_cons, List.cons_append] at this ⊢
  rw [this]
  simp [Term.eval]

theorem Instr.exec_congr {f : Fork} {σ σ' : State} (h : EnvEq σ σ') (i : Instr)
    (stk : List UInt256) : i.exec f σ stk = i.exec f σ' stk := by
  unfold Instr.exec; rw [Instr.stackOp_congr h]

theorem EnvEq.trans {a b c : State} (h1 : EnvEq a b) (h2 : EnvEq b c) : EnvEq a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

theorem WfTs.mono {n m : Nat} {ts : List Term} (h : WfTs n ts) (hnm : n ≤ m) : WfTs m ts :=
  fun t ht => Nat.le_trans (h t ht) hnm

theorem EffBlock.encode_length_cons (x : EffInstr) (b : EffBlock) :
    (EffBlock.encode (x :: b)).length = x.size + (EffBlock.encode b).length := by
  simp [EffBlock.encode, EffInstr.size]

def EffInstr.isTag : EffInstr → Bool
  | .tag _ => true
  | _ => false

theorem EffBlock.srun_eq_run (f : Fork) (s0 : State) : ∀ (b : EffBlock) (X X' : EffSState) (s : State),
    (∀ x ∈ b, x.isTag = false) → EffInv s0 X s → EffBlock.srun f b X = some X' →
    EffBlock.run f b s = EffFinal s0 X' (s.pc + UInt256.ofNat (EffBlock.encode b).length) := by
  intro b
  induction b with
  | nil =>
    intro X X' s _ hinv h
    simp only [EffBlock.srun, Option.some.injEq] at h; subst h
    obtain ⟨-, -, -, h4, h5, h6, -, h8, p, rfl⟩ := hinv
    unfold EffFinal
    rw [if_pos ⟨h4, h5, h6, h8⟩]
    simp [EffBlock.run, EffBlock.encode, pc_add_zero]
  | cons x b ih =>
    intro X X' s hnt hinv h
    have hnt' : ∀ y ∈ b, y.isTag = false := fun y hy => hnt y (List.mem_cons_of_mem _ hy)
    simp only [EffBlock.srun, Option.bind_eq_some_iff] at h
    obtain ⟨X1, h1, h2⟩ := h
    obtain ⟨hE, hR, hW, hd0, hsl0, hg0, hGl, hgd, p, hs⟩ := hinv
    have hEs : EnvEq s s0 := by rw [hs]; exact hE
    have hss : s.stack = conc ⟨s0, s0.stack, (effRun s0 s0.stack X.E s0 [] 0).2.1, fun _ => 0⟩ X.S := by
      rw [hs]
    have hsg : s.gasAvailable = s0.gasAvailable - X.sc - (effRun s0 s0.stack X.E s0 [] 0).2.2 := by
      rw [hs]
    have hpc : ∀ q, q + UInt256.ofNat x.size + UInt256.ofNat (EffBlock.encode b).length =
        q + UInt256.ofNat (EffBlock.encode (x :: b)).length := by
      intro q; rw [pc_add_add, EffBlock.encode_length_cons]
    simp only [EffBlock.run]
    cases x with
    | base i =>
      simp only [EffInstr.sstep] at h1
      split at h1 <;> try contradiction
      next hst =>
      simp only [Option.some.injEq] at h1; subst h1
      have hav : i.toOp.availableInFork f = true := by
        simp only [Instr.static, Bool.and_eq_true] at hst; exact hst.1
      have hex := exec_conc f ⟨s0, s0.stack, (effRun s0 s0.stack X.E s0 [] 0).2.1, fun _ => 0⟩ i X.S hst hd0
      simp only [EffInstr.exec, EffInstr.toOp, hav, if_true, EffInstr.effect]
      rw [Instr.exec_congr hEs, hss, hex]
      by_cases hA : (Instr.sstep i X.S).d ≤ s0.stack.length ∧
          (conc ⟨s0, s0.stack, (effRun s0 s0.stack X.E s0 [] 0).2.1, fun _ => 0⟩ (Instr.sstep i X.S)).length ≤ 1024
      · rw [if_pos hA]
        simp only
        by_cases hG : i.cost f ≤ s.gasAvailable
        · rw [if_pos hG]
          simp only [Option.map_some, Option.bind_some]
          rw [ih _ X' _ hnt' ?_ h2, hpc]
          refine ⟨hE, hR, wf_sym (wf_ensure hW), hA.1, ?_, ?_, hGl, hgd, ?_⟩
          · have hl := hA.2
            rw [conc_length] at hl
            simp only [Instr.sstep, ensure] at hl hA ⊢
            omega
          · simp only; omega
          · exact ⟨_, by rw [hs]; simp only [Nat.sub_sub]; rw [Nat.add_right_comm]⟩
        · rw [if_neg hG]
          simp only [Option.map_none, Option.bind_none]
          exact (EffFinal_none_of_fail h2 hGl (fun ⟨_, _, c3, _⟩ => by simp only at c3; omega)).symm
      · rw [if_neg hA]
        simp only [Option.map_none, Option.bind_none]
        refine (EffFinal_none_of_fail h2 hGl ?_).symm
        intro ⟨c1, c2, _⟩
        apply hA
        refine ⟨c1, ?_⟩
        rw [conc_length]
        simp only [Instr.sstep, ensure] at c1 c2 ⊢
        omega
    | tag k => simp [EffInstr.isTag] at hnt
    | mem m =>
      simp only [EffInstr.sstep] at h1
      split at h1 <;> try contradiction
      next hms =>
      simp only [Option.some.injEq] at h1; subst h1
      have hav : m.toOp.availableInFork f = true := hms
      simp only [EffInstr.exec, EffInstr.toOp, hav, if_true, EffInstr.effect]
      rw [MemOp.exec_eq m s]
      have hguard : m.guard s s.gasAvailable = m.guard (effRun s0 s0.stack X.E s0 [] 0).1
          (s0.gasAvailable - X.sc - (effRun s0 s0.stack X.E s0 [] 0).2.2) := by
        rw [hs]; exact MemOp.guard_congr _ _ _ _ _ _
      have hgd1 := effGuard_append s0 s0.stack s0.gasAvailable m (ensure m.arity X.S |>.ts.take m.arity)
        X.sc X.E X.G s0 [] 0 hGl
      have hGl1 : (X.G ++ [X.sc]).length = (X.E ++ [(m, (ensure m.arity X.S).ts.take m.arity)]).length := by
        simp [hGl]
      have hRl := hR
      generalize hRd : (effRun s0 s0.stack X.E s0 [] 0).2.1 = R at hss hW hRl
      have hS1d : (ensure m.arity X.S).d = X.S.d + (m.arity - X.S.ts.length) := rfl
      have hS1s : (ensure m.arity X.S).slack = X.S.slack - (m.arity - X.S.ts.length : Nat) := rfl
      generalize hS1 : ensure m.arity X.S = S1 at h2 hS1d hS1s hgd1 hGl1 ⊢
      have hlen1 : m.arity ≤ S1.ts.length := by rw [← hS1]; exact ensure_length _ _
      have hW1 : WfTs R.length S1.ts := by rw [← hS1]; exact wf_ensure hW
      by_cases hd : S1.d ≤ s0.stack.length
      · have hce := conc_ensure ⟨s0, s0.stack, R, fun _ => 0⟩ X.S m.arity
          (by have h' := hd; rw [← hS1] at h'; simpa [ensure] using h')
        rw [hS1] at hce
        have hstk : s.stack = S1.ts.map (·.eval ⟨s0, s0.stack, R, fun _ => 0⟩) ++ s0.stack.drop S1.d := by
          rw [hss, ← hce]; rfl
        have hlm : m.arity ≤ (S1.ts.map (·.eval ⟨s0, s0.stack, R, fun _ => 0⟩)).length := by simpa using hlen1
        have htake : s.stack.take m.arity = (S1.ts.take m.arity).map (·.eval ⟨s0, s0.stack, R, fun _ => 0⟩) := by
          rw [hstk, List.take_append_of_le_length hlm, List.map_take]
        have hdrop : s.stack.drop m.arity =
            (S1.ts.drop m.arity).map (·.eval ⟨s0, s0.stack, R, fun _ => 0⟩) ++ s0.stack.drop S1.d := by
          rw [hstk, List.drop_append_of_le_length hlm, List.map_drop]
        have harity : m.arity ≤ s.stack.length := by rw [hstk]; simp; omega
        rw [htake, hdrop]
        generalize hvals : (S1.ts.take m.arity).map (·.eval ⟨s0, s0.stack, R, fun _ => 0⟩) = vals
        have hcost : m.costAt vals s = m.costAt vals (effRun s0 s0.stack X.E s0 [] 0).1 := by
          rw [hs]; exact MemOp.costAt_congr _ _ _ _ _ _
        have happ : m.apply vals s = ((m.apply vals (effRun s0 s0.stack X.E s0 [] 0).1).1,
            { Prod.snd (m.apply vals (effRun s0 s0.stack X.E s0 [] 0).1) with
              stack := s.stack, gasAvailable := s.gasAvailable, pc := s.pc }) := by
          rw [hs]; exact MemOp.apply_congr _ _ _ _ _ _
        have hvlen : m.arity ≤ vals.length := by rw [← hvals]; simp; omega
        have hres := MemOp.apply_res m vals (effRun s0 s0.stack X.E s0 [] 0).1 hvlen
        have hg1 := effRun_append s0 s0.stack m (S1.ts.take m.arity) X.E s0 [] 0
        simp only [hRd, hvals] at hg1
        by_cases hB : ((S1.ts.drop m.arity).map (·.eval ⟨s0, s0.stack, R, fun _ => 0⟩) ++
              s0.stack.drop S1.d).length + (if m.pushes then 1 else 0) ≤ 1024 ∧
            m.costAt vals s ≤ s.gasAvailable
        · by_cases hGd : m.guard s s.gasAvailable = true
          rotate_left
          · rw [if_neg (fun h => hGd h.2.2.2)]
            simp only [Option.map_none, Option.bind_none]
            refine (EffFinal_none_of_fail h2 hGl1 ?_).symm
            intro ⟨_, _, _, c4⟩
            rw [hgd1] at c4
            simp only [Bool.and_eq_true] at c4
            exact hGd (hguard ▸ c4.2)
          rw [if_pos ⟨harity, hB.1, hB.2, hGd⟩]
          simp only [Option.map_some, Option.bind_some]
          rw [ih _ X' _ hnt' ?_ h2, hpc]
          have hWd : WfTs R.length (S1.ts.drop m.arity) := fun t ht => hW1 t (List.mem_of_mem_drop ht)
          have hstack : (m.apply vals (effRun s0 s0.stack X.E s0 [] 0).1).1 ++
              ((S1.ts.drop m.arity).map (·.eval ⟨s0, s0.stack, R, fun _ => 0⟩) ++ s0.stack.drop S1.d) =
              conc ⟨s0, s0.stack, R ++ [(m.apply vals (effRun s0 s0.stack X.E s0 [] 0).1).1.headD 0], fun _ => 0⟩
                ⟨(if m.pushes then [Term.eff X.E.length] else []) ++ S1.ts.drop m.arity, S1.d,
                 min S1.slack (1024 - ((if m.pushes then [Term.eff X.E.length] else []) ++
                   S1.ts.drop m.arity).length)⟩ := by
            rw [← hRl]
            cases hp : m.pushes
            · rw [hres]; simp only [hp, Bool.false_eq_true, ↓reduceIte, List.nil_append]
              rw [conc_effs_append hWd]; rfl
            · rw [hres]
              simp only [hp, ↓reduceIte, List.cons_append, List.nil_append,
                List.headD_cons]
              rw [conc_push hWd]; rfl
          refine ⟨?_, ?_, ?_, hd, ?_, ?_, hGl1, ?_, ?_⟩
          · rw [hg1]; exact (MemOp.apply_env m vals _).trans hE
          · rw [hg1]; simp [hRl]
          · rw [hg1]
            intro t ht
            simp only [List.mem_append] at ht
            simp only [List.length_append, List.length_singleton]
            rcases ht with ht | ht
            · cases hp : m.pushes <;> simp [hp] at ht; subst ht; simp [Term.effBound, hRl]
            · exact Nat.le_succ_of_le (hWd t ht)
          · have hl := hB.1
            simp only [List.length_append, List.length_map, List.length_drop] at hl
            simp only
            cases hp : m.pushes <;> simp only [hp, Bool.false_eq_true, ↓reduceIte, List.length_cons,
              List.cons_append, List.nil_append, List.length_drop] at hl ⊢ <;> omega
          · rw [hg1]; have := hB.2; rw [hcost, hsg] at this; simp only; omega
          · rw [hgd1, hgd, ← hguard, hGd]; rfl
          · exact ⟨_, by
              rw [hg1, happ]
              simp only
              rw [hstack, hsg, hcost, Nat.sub_sub, Nat.sub_sub]⟩
        · rw [if_neg (fun h => hB ⟨h.2.1, h.2.2.1⟩)]
          simp only [Option.map_none, Option.bind_none]
          refine (EffFinal_none_of_fail h2 hGl1 ?_).symm
          intro ⟨_, c2, c3, _⟩
          apply hB
          simp only [hg1] at c3
          refine ⟨?_, by rw [hcost, hsg]; omega⟩
          simp only [List.length_append, List.length_map, List.length_drop] at c2 ⊢
          cases hp : m.pushes <;> simp only [hp, Bool.false_eq_true, ↓reduceIte, List.length_cons,
            List.length_nil] at c2 ⊢ <;> omega
      · have hshort : ¬ m.arity ≤ s.stack.length := by
          rw [hss, conc_length]; dsimp only; omega
        rw [if_neg (fun h => hshort h.1)]
        simp only [Option.map_none, Option.bind_none]
        refine (EffFinal_none_of_fail h2 hGl1 ?_).symm
        intro ⟨c1, _, _⟩
        exact hd c1


def normE (E : List (MemOp × List Term)) : List (MemOp × List Term) :=
  E.map fun e => (e.1, e.2.map norm)

/-- At every gas-dependent effect (SSTORE) the candidate has spent no more static gas. -/
def gasOk : List (MemOp × List Term) → List Nat → List Nat → Bool
  | e :: E, g :: G, g' :: G' => (!e.1.gasDep || decide (g' ≤ g)) && gasOk E G G'
  | [], [], [] => true
  | _, _, _ => false

/-- Translation validation for effect blocks: same effects (normalised arguments) in the
    same order, same normalised stack result, no deeper reads, no less stack room, no more
    stack-instruction gas, and none more before any SSTORE. -/
def EffBlock.check (f : Fork) (b b' : EffBlock) : Bool :=
  match EffBlock.lift f b, EffBlock.lift f b' with
  | some X, some X' =>
    normE X.E == normE X'.E && decide (X'.S.d ≤ X.S.d) &&
    decide (X.S.slack + ((X.S.d : Int) - X'.S.d) ≤ X'.S.slack) && decide (X'.sc ≤ X.sc) &&
    gasOk X.E X.G X'.G &&
    (X.S.ts.map norm == (X'.S.ts ++ vars X'.S.d (X.S.d - X'.S.d)).map norm)
  | _, _ => false

theorem effRun_normE (σ0 : State) (stk0 : List UInt256) :
    ∀ (E1 E2 : List (MemOp × List Term)) (t : State) (R : List UInt256) (g : Nat),
    normE E1 = normE E2 → effRun σ0 stk0 E1 t R g = effRun σ0 stk0 E2 t R g
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, _, h => by simp [normE] at h
  | _ :: _, [], _, _, _, h => by simp [normE] at h
  | (m1, a1) :: E1, (m2, a2) :: E2, t, R, g, h => by
    simp only [normE, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, ha⟩, hE⟩ := h
    have hv : a1.map (·.eval ⟨σ0, stk0, R, fun _ => 0⟩) = a2.map (·.eval ⟨σ0, stk0, R, fun _ => 0⟩) := eval_eq_of_norm_eq ha
    simp only [effRun, hv]
    exact effRun_normE σ0 stk0 E1 E2 _ _ _ hE

theorem conc_eq_of_norm {ρ : Ctx} {S S' : SState} (hd : S'.d ≤ S.d) (hl : S.d ≤ ρ.stk.length)
    (hts : S.ts.map norm = (S'.ts ++ vars S'.d (S.d - S'.d)).map norm) :
    conc ρ S' = conc ρ S := by
  have hv := vars_eval ρ S'.d (S.d - S'.d) (by omega)
  simp only [conc]
  have hdrop : ρ.stk.drop S'.d = (ρ.stk.drop S'.d).take (S.d - S'.d) ++ ρ.stk.drop S.d := by
    conv => lhs; rw [← List.take_append_drop (S.d - S'.d) (ρ.stk.drop S'.d)]
    rw [List.drop_drop]; congr 2; omega
  rw [hdrop, ← hv, ← List.append_assoc, ← List.map_append, eval_eq_of_norm_eq hts]

theorem EffInv_init (s0 : State) (hl : s0.stack.length ≤ 1024) : EffInv s0 EffSState.init s0 := by
  refine ⟨⟨rfl, rfl, rfl⟩, rfl, fun t ht => by simp [EffSState.init, SState.init] at ht,
    by simp [EffSState.init, SState.init], by simp [EffSState.init, SState.init]; omega,
    by simp [EffSState.init, effRun], rfl, rfl, s0.pc, ?_⟩
  simp [EffSState.init, effRun, conc, SState.init]

theorem EffBlock.lift_G {f : Fork} {b : EffBlock} {X : EffSState} (h : EffBlock.lift f b = some X) :
    X.G.length = X.E.length := by
  have := EffBlock.srun_mono b EffSState.init X h
  obtain ⟨-, -, -, E2, G2, hE, hG⟩ := this
  have h2 : E2.length = G2.length := by
    have := EffBlock.srun_lengths b EffSState.init X rfl h
    rw [hE, hG] at this; simpa [EffSState.init] using this.symm
  rw [hE, hG]; simp [EffSState.init, h2]

end EvmOpt
