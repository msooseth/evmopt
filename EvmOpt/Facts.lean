import EvmOpt.Prog
import EvmOpt.EffLift

/-! Facts across blocks: for each program point, the values each stack slot can hold. A table of
    them is checked to be inductive, and then holds on every run. -/

namespace EvmOpt
open EvmSemantics EvmSemantics.EVM

/-- Values a slot can hold; `none` is any value. -/
abbrev AVal := Option (List UInt256)
abbrev AStk := List AVal

def AVal.Has (a : AVal) (v : UInt256) : Prop := ∀ l, a = some l → v ∈ l

/-- `A` describes the stack `stk` (paired up, so that stack operations act on both at once). -/
def Fits (A : AStk) (stk : List UInt256) : Prop :=
  ∃ ps : List (AVal × UInt256), A = ps.map (·.1) ∧ stk = ps.map (·.2) ∧ ∀ p ∈ ps, p.1.Has p.2

/-- For each pc, the abstract stacks (at most one per height) it can be reached with. -/
abbrev Table := Array (List AStk)

def Table.at (T : Table) (p : Nat) : List AStk := T[p]?.getD []

def leVal : AVal → AVal → Bool
  | _, none => true
  | none, some _ => false
  | some a, some b => a.all b.contains

def leStk : AStk → AStk → Bool
  | [], [] => true
  | a :: A, b :: B => leVal a b && leStk A B
  | _, _ => false

/-- The table lists a stack at `p` that includes `A`. -/
def Table.covers (T : Table) (p : Nat) (A : AStk) : Bool := (T.at p).any (leStk A)

def prodSets : List AVal → Option (List (List UInt256))
  | [] => some [[]]
  | some l :: r => (prodSets r).map fun t => l.flatMap fun x => t.map (x :: ·)
  | none :: _ => none

def setsSize (as : List AVal) : Nat := as.foldl (fun n a => n * (a.map List.length).getD 1) 1

def aop (o : ArithOp) (as : List AVal) : AVal :=
  if setsSize as > 4096 then none else
  match o, as with
  | .BYTE, [none, some xs] => some ((xs.flatMap fun x =>
      (List.range 33).map fun i => ArithOp.BYTE.eval [UInt256.ofNat i, x]).eraseDups)
  | _, as => (prodSets as).map fun L => (L.map o.eval).eraseDups

def astep : Instr → AStk → Option AStk
  | .push bs, A => some (some [pushVal bs] :: A)
  | .dup n, A => A[n.val]?.map (· :: A)
  | .swap n, A => A.exchange 0 (n.val + 1)
  | .pop, A => A.tail?
  | .op o, A => if o.arity ≤ A.length then some (aop o (A.take o.arity) :: A.drop o.arity) else none
  | .env e, A => if e.arity ≤ A.length then some (none :: A.drop e.arity) else none

def jumpOk (T : Table) (code : ByteArray) (dests : AVal) (A : AStk) : Bool :=
  match dests with
  | none => false
  | some ds => ds.all fun d => code[d.toNat]? != some 0x5b || T.covers d.toNat A

/-- Every successor of `A` at `p` is covered. -/
def factOk (T : Table) (code : ByteArray) (p : Nat) (A : AStk) : Bool :=
  match decodeP code p with
  | none => false
  | some i => match i with
    | .eff (.base b) => match astep b A with
      | some A' => T.covers (p + i.size) A'
      | none => false
    | .eff (.mem m) => decide (m.arity ≤ A.length) &&
        T.covers (p + i.size) ((if m.pushes then [none] else []) ++ A.drop m.arity)
    | .eff (.tag _) => false
    | .pc => T.covers (p + 1) (some [UInt256.ofNat p] :: A)
    | .jumpdest => T.covers (p + 1) A
    | .jump => match A with
      | ds :: r => jumpOk T code ds r
      | _ => false
    | .jumpi => match A with
      | ds :: _ :: r => jumpOk T code ds r && T.covers (p + 1) r
      | _ => false
    | .stop | .ret | .revert | .invalid => true

def factsOk (T : Table) (code : ByteArray) : Bool :=
  decide (code.size + 33 < 2 ^ 32) &&
  (List.range code.size).all fun p => (T.at p).all (factOk T code p)

/-- The facts of the table hold in `s`. -/
def Known (T : Table) (s : State) : Prop := ∃ A ∈ T.at s.pc.toNat, Fits A s.stack

theorem leStk_fits : ∀ {A B : AStk} {stk : List UInt256}, leStk A B = true → Fits A stk → Fits B stk
  | [], [], _, _, h => h
  | [], _ :: _, _, h, _ => by simp [leStk] at h
  | _ :: _, [], _, h, _ => by simp [leStk] at h
  | a :: A, b :: B, stk, h, ⟨ps, h1, h2, h3⟩ => by
    simp only [leStk, Bool.and_eq_true] at h
    rcases ps with _ | ⟨p, ps⟩
    · simp at h1
    simp only [List.map_cons, List.cons.injEq] at h1 h2
    obtain ⟨qs, g1, g2, g3⟩ := leStk_fits h.2 ⟨ps, h1.2, rfl, fun q hq => h3 q (by simp [hq])⟩
    refine ⟨(b, p.2) :: qs, by simp [g1], by simp [h2, g2], ?_⟩
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · intro l hl
      have hp := h3 p (by simp)
      simp only at hl
      subst hl
      cases ha : a with
      | none => simp [ha, leVal] at h
      | some la =>
        have := hp la (by rw [← h1.1, ha])
        have h5 := h.1
        simp only [ha, leVal, List.all_eq_true, List.contains_iff_mem] at h5
        exact h5 _ this
    · exact g3 q hq

theorem covers_known {T : Table} {p : Nat} {A : AStk} {s : State} (h : T.covers p A = true)
    (hp : s.pc.toNat = p) (hf : Fits A s.stack) : Known T s := by
  simp only [Table.covers, List.any_eq_true] at h
  obtain ⟨B, hB, hl⟩ := h
  exact ⟨B, by rw [hp]; exact hB, leStk_fits hl hf⟩

theorem fits_cons {a : AVal} {v : UInt256} {A : AStk} {stk : List UInt256} (h : a.Has v)
    (hf : Fits A stk) : Fits (a :: A) (v :: stk) := by
  obtain ⟨ps, rfl, rfl, h3⟩ := hf
  exact ⟨(a, v) :: ps, rfl, rfl, by
    intro p hp; rcases List.mem_cons.1 hp with rfl | hp
    · exact h
    · exact h3 p hp⟩

theorem has_none (v : UInt256) : AVal.Has none v := by intro l h; cases h
theorem has_single (v : UInt256) : AVal.Has (some [v]) v := by intro l h; cases h; simp

theorem fits_drop {A : AStk} {stk : List UInt256} (n : Nat) (hf : Fits A stk) :
    Fits (A.drop n) (stk.drop n) := by
  obtain ⟨ps, rfl, rfl, h3⟩ := hf
  exact ⟨ps.drop n, by simp [List.map_drop], by simp [List.map_drop],
    fun p hp => h3 p (List.mem_of_mem_drop hp)⟩

theorem fits_length {A : AStk} {stk : List UInt256} (hf : Fits A stk) : A.length = stk.length := by
  obtain ⟨ps, rfl, rfl, -⟩ := hf; simp

theorem prodSets_mem : ∀ {ps : List (AVal × UInt256)} {L : List (List UInt256)},
    (∀ p ∈ ps, p.1.Has p.2) → prodSets (ps.map (·.1)) = some L → ps.map (·.2) ∈ L
  | [], L, _, h => by simp [prodSets] at h; subst h; simp
  | (none, v) :: ps, L, _, h => by simp [prodSets] at h
  | (some l, v) :: ps, L, hp, h => by
    simp only [List.map_cons, prodSets, Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    have := prodSets_mem (fun p hq => hp p (by simp [hq])) ht
    simp only [List.map_cons, List.mem_flatMap, List.mem_map]
    exact ⟨v, hp _ List.mem_cons_self l rfl, _, this, rfl⟩

theorem ArithOp.eval_take' (o : ArithOp) (l : List UInt256) : o.eval (l.take o.arity) = o.eval l := by
  cases o <;> rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> rfl

theorem byte_range (i x : UInt256) : ∃ k < 33, ArithOp.BYTE.eval [i, x] =
    ArithOp.BYTE.eval [UInt256.ofNat k, x] := by
  by_cases h : i.toNat < 32
  · refine ⟨i.toNat, by omega, ?_⟩
    congr 2
    apply UInt256.ext_toNat
    rw [UInt256.toNat_ofNat']
    exact (Nat.mod_eq_of_lt (UInt256.toNat_lt i)).symm
  · refine ⟨32, by omega, ?_⟩
    have h32 : (UInt256.ofNat 32).toNat = 32 := by decide
    simp only [ArithOp.eval, UInt256.byteAt, h32]
    simp [show i.toNat ≥ 32 by omega]

theorem aop_has {o : ArithOp} {ps : List (AVal × UInt256)} (h : ∀ p ∈ ps, p.1.Has p.2) :
    (aop o (ps.map (·.1))).Has (o.eval (ps.map (·.2))) := by
  unfold aop
  split
  · exact has_none _
  split
  · next xs heq =>
    rcases ps with _ | ⟨⟨a, i⟩, _ | ⟨⟨b, x⟩, _ | ⟨c, ps⟩⟩⟩ <;> simp at heq
    obtain ⟨rfl, rfl⟩ := heq
    intro l hl
    simp only [Option.some.injEq] at hl; subst hl
    obtain ⟨k, hk, he⟩ := byte_range i x
    simp only [List.map_cons, List.map_nil, he, List.mem_eraseDups, List.mem_flatMap, List.mem_map,
      List.mem_range]
    exact ⟨x, h (some xs, x) (by simp) xs rfl, k, hk, rfl⟩
  · intro l hl
    simp only [Option.map_eq_some_iff] at hl
    obtain ⟨L, hL, rfl⟩ := hl
    simp only [List.mem_eraseDups, List.mem_map]
    exact ⟨_, prodSets_mem h hL, rfl⟩

theorem astep_fits {σ : State} {i : Instr} {A A' : AStk} {stk stk' : List UInt256}
    (hf : Fits A stk) (ha : astep i A = some A') (hx : i.stackOp σ stk = some stk') :
    Fits A' stk' := by
  have hlen := fits_length hf
  cases i with
  | push bs =>
    simp only [astep, Option.some.injEq] at ha; subst ha
    simp only [Instr.stackOp] at hx
    split at hx <;> try contradiction
    simp only [Option.some.injEq] at hx; subst hx
    exact fits_cons (has_single _) hf
  | dup n =>
    have hf0 := hf
    obtain ⟨ps, rfl, rfl, h3⟩ := hf
    simp only [astep, Instr.stackOp, List.getElem?_map, Option.map_map, Option.map_eq_some_iff]
      at ha hx
    obtain ⟨p, hp, rfl⟩ := ha
    obtain ⟨q, hq, rfl⟩ := hx
    rw [hp] at hq; cases hq
    exact fits_cons (h3 p (List.mem_of_getElem? hp)) hf0
  | swap n =>
    obtain ⟨ps, rfl, rfl, h3⟩ := hf
    simp only [astep, Instr.stackOp, exchange_map, Option.map_eq_some_iff] at ha hx
    obtain ⟨p, hp, rfl⟩ := ha
    obtain ⟨q, hq, rfl⟩ := hx
    rw [hp] at hq; cases hq
    exact ⟨p, rfl, rfl, fun r hr => h3 r (exchange_mem hp hr)⟩
  | pop =>
    obtain ⟨ps, rfl, rfl, h3⟩ := hf
    rcases ps with _ | ⟨p, ps⟩
    · simp [astep] at ha
    simp only [astep, Instr.stackOp, List.map_cons, List.tail?_cons, Option.some.injEq] at ha hx
    subst ha; subst hx
    exact ⟨ps, rfl, rfl, fun q hq => h3 q (by simp [hq])⟩
  | op o =>
    simp only [astep, Instr.stackOp] at ha hx
    split at ha <;> try contradiction
    split at hx <;> try contradiction
    simp only [Option.some.injEq] at ha hx; subst ha; subst hx
    refine fits_cons ?_ (fits_drop _ hf)
    obtain ⟨ps, rfl, rfl, h3⟩ := hf
    rw [← ArithOp.eval_take', ← List.map_take, ← List.map_take]
    exact aop_has fun p hp => h3 p (List.mem_of_mem_take hp)
  | env e =>
    simp only [astep, Instr.stackOp] at ha hx
    split at ha <;> try contradiction
    split at hx <;> try contradiction
    simp only [Option.some.injEq] at ha hx; subst ha; subst hx
    exact fits_cons (has_none _) (fits_drop _ hf)

theorem validJumpDest_byte {code : ByteArray} {t : Nat} (h : Decode.isValidJumpDest code t = true) :
    code[t]? = some 0x5b := by
  unfold Decode.isValidJumpDest at h
  generalize 0 = p at h
  generalize code.size + 1 = n at h
  induction n generalizing p with
  | zero => simp [Decode.validJumpDestFrom] at h
  | succ n ih =>
    simp only [Decode.validJumpDestFrom] at h
    split at h
    · next hp =>
      subst hp
      split at h
      · next hlt => rw [getElem?_pos code p hlt]; simpa using h
      · simp at h
    · split at h
      · simp at h
      · exact ih _ h

theorem toNat_add_small {p : UInt256} {n : Nat} (h : p.toNat + n < 2 ^ 256) :
    (p + UInt256.ofNat n).toNat = p.toNat + n := by
  have hs : UInt256.size = 2 ^ 256 := by decide
  rw [UInt256.toNat_add', UInt256.toNat_ofNat', hs, Nat.mod_eq_of_lt (a := n) (by omega),
    Nat.mod_eq_of_lt h]

theorem jumpOk_known {T : Table} {ds : AVal} {A : AStk} {d : UInt256} {s : State}
    (h : jumpOk T s.executionEnv.code ds A = true) (hd : ds.Has d) (hp : s.pc = d)
    (hv : Decode.isValidJumpDest s.executionEnv.code d.toNat = true) (hf : Fits A s.stack) :
    Known T s := by
  unfold jumpOk at h
  split at h <;> try contradiction
  next l =>
  have := List.all_eq_true.1 h d (hd l rfl)
  rw [validJumpDest_byte hv] at this
  simp only [bne_self_eq_false, Bool.false_or] at this
  exact covers_known this (by rw [hp]) hf

/-- **The facts hold after every step.** -/
theorem known_step {T : Table} {i : PInstr} {s s1 : State}
    (hT : factsOk T s.executionEnv.code = true) (hk : Known T s) (h : PStep i s s1) :
    Known T s1 := by
  obtain ⟨hd, hx⟩ := h
  obtain ⟨hc, hlt⟩ := decodeP_codeAt hd
  obtain ⟨A, hA, hf⟩ := hk
  simp only [factsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hT
  obtain ⟨hsz, hT⟩ := hT
  have hok := hT _ hlt A hA
  simp only [factOk, hd] at hok
  have hlast : s.pc.toNat + i.size ≤ s.executionEnv.code.size := by
    have hpos : 0 < i.bytes.length := by
      cases i with
      | eff x => cases x with
        | base b => cases b <;> simp [PInstr.bytes, EffInstr.bytes, Instr.bytes]
        | mem _ => simp [PInstr.bytes, EffInstr.bytes]
        | tag _ => simp [PInstr.bytes, EffInstr.bytes]
      | _ => simp [PInstr.bytes]
    obtain ⟨h1, -⟩ := hc (i.bytes.length - 1) (by omega)
    simp only [PInstr.size]; omega
  have hpc : ∀ n, n ≤ i.size → (s.pc + UInt256.ofNat n).toNat = s.pc.toNat + n :=
    fun n hn => toNat_add_small (by
      have : (2 : Nat) ^ 32 < 2 ^ 256 := by decide
      omega)
  cases i with
  | eff x =>
    simp only [PInstr.exec, EffInstr.exec] at hx
    split at hx <;> try contradiction
    obtain ⟨s2, he, rfl⟩ := Option.map_eq_some_iff.1 hx
    cases x with
    | base b =>
      simp only at hok
      split at hok <;> try contradiction
      next A' ha =>
      simp only [EffInstr.effect] at he
      split at he <;> try contradiction
      next stk hi =>
      split at he <;> try contradiction
      simp only [Option.some.injEq] at he; subst he
      exact covers_known hok (hpc _ (Nat.le_refl _)) (astep_fits hf ha (Instr.exec_eq_some.1 hi).2.1)
    | mem m =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      simp only [EffInstr.effect, MemOp.exec_eq] at he
      have hr := MemOp.apply_res m (s.stack.take m.arity) s
      cases hp : m.pushes <;>
        simp only [hp, Bool.false_eq_true, if_false, if_true] at hr he hok <;>
        (split at he <;> try contradiction) <;>
        (simp only [Option.some.injEq] at he; subst he) <;>
        (rename_i hcond
         have hr := hr (by simp; omega)
         refine covers_known hok.2 (hpc _ (Nat.le_refl _)) ?_
         simp only [])
      · rw [hr]; exact fits_drop _ hf
      · rw [hr]; exact fits_cons (has_none _) (fits_drop _ hf)
    | tag k => simp at hok
  | pc =>
    simp only [PInstr.exec] at hx
    split at hx <;> try contradiction
    simp only [Option.some.injEq] at hx; subst hx
    refine covers_known hok (hpc 1 (by simp [PInstr.size, PInstr.bytes])) (fits_cons ?_ hf)
    have : UInt256.ofNat s.pc.toNat = s.pc := by
      apply UInt256.ext_toNat; rw [UInt256.toNat_ofNat']
      exact Nat.mod_eq_of_lt (UInt256.toNat_lt _)
    rw [this]; exact has_single _
  | jumpdest =>
    simp only [PInstr.exec] at hx
    split at hx <;> try contradiction
    simp only [Option.some.injEq] at hx; subst hx
    exact covers_known hok (hpc 1 (by simp [PInstr.size, PInstr.bytes])) hf
  | jump =>
    simp only [PInstr.exec] at hx
    split at hx <;> try contradiction
    next dest rest hs =>
    split at hx <;> try contradiction
    next h =>
    simp only [Option.some.injEq] at hx; subst hx
    obtain ⟨ps, rfl, h2, h3⟩ := hf
    rw [hs] at h2
    rcases ps with _ | ⟨p, ps⟩ <;> simp at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact jumpOk_known hok (h3 p (by simp)) rfl h.2.2
      ⟨ps, rfl, rfl, fun q hq => h3 q (by simp [hq])⟩
  | jumpi =>
    simp only [PInstr.exec] at hx
    split at hx <;> try contradiction
    next dest cond rest hs =>
    split at hx <;> try contradiction
    obtain ⟨ps, rfl, h2, h3⟩ := hf
    rw [hs] at h2
    rcases ps with _ | ⟨p, _ | ⟨q, ps⟩⟩ <;> simp at h2
    obtain ⟨rfl, rfl, rfl⟩ := h2
    simp only [List.map_cons, Bool.and_eq_true] at hok
    have hfr : Fits (ps.map (·.1)) (ps.map (·.2)) :=
      ⟨ps, rfl, rfl, fun r hr => h3 r (by simp [hr])⟩
    split at hx
    · split at hx <;> try contradiction
      next hv =>
      simp only [Option.some.injEq] at hx; subst hx
      exact jumpOk_known hok.1 (h3 p (by simp)) rfl hv hfr
    · simp only [Option.some.injEq] at hx; subst hx
      exact covers_known hok.2 (hpc 1 (by simp [PInstr.size, PInstr.bytes])) hfr
  | stop => cases hx
  | ret => cases hx
  | revert => cases hx
  | invalid => cases hx

end EvmOpt
