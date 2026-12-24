import EvmOpt.Prime

/-! A program and a rewrite of it that may use `RETURNDATASIZE` for a constant `K`, step by step.
    Instructions may move (`pm`), but `JUMPDEST`s stay where they are. -/

namespace EvmOpt
open EvmSemantics EvmSemantics.EVM

/-- Where each instruction of the original is in the rewrite, and the gas still set aside for the
    jump back from moved code. -/
structure Layout where
  pm : Array Nat
  sl : Array Nat

def Layout.to (L : Layout) (p : Nat) : Nat := L.pm[p]?.getD 0
def Layout.slack (L : Layout) (p : Nat) : Nat := L.sl[p]?.getD 0

/-- `y` pushes what `x` pushes, for no more gas, where `RETURNDATASIZE` is `K`. -/
def replOk (K : UInt256) (As : List AStk) : EffInstr → EffInstr → Bool
  | .base (.push bs), .base (.push cs) => pushVal bs == pushVal cs && bs.isEmpty == cs.isEmpty &&
      decide (cs.length ≤ 32)
  | .base (.push bs), .base (.env .RETURNDATASIZE) => pushVal bs == K && !bs.isEmpty
  | .base (.dup n), .base (.env .RETURNDATASIZE) => As.all fun A => match A[n.val]? with
      | some (some l) => l.all (· == K)
      | _ => false
  | .base (.dup n), .base (.push cs) => decide (cs ≠ [] ∧ cs.length ≤ 32) &&
      As.all fun A => match A[n.val]? with
      | some (some l) => l.all (· == pushVal cs)
      | _ => false
  | _, _ => false

def instOk (K : UInt256) (As : List AStk) : PInstr → PInstr → Bool
  | .eff x, .eff y => (x == y && !readsExt x) || replOk K As x y
  | i, j => i == j

/-- From `x` in the rewrite, `q`'s place is here or one `PUSH q JUMP` away. -/
def edgeOk (L : Layout) (T : Table) (code' : ByteArray) (sl q x : Nat) : Bool :=
  (L.to q == x && decide (L.slack q ≤ sl)) ||
  match decodeP code' x with
  | some (.eff (.base (.push bs))) =>
    decide (0 < bs.length ∧ bs.length ≤ 32) && decodeP code' (x + (bs.length + 1)) == some .jump &&
    (pushVal bs).toNat == L.to q && Decode.isValidJumpDest code' (L.to q) &&
    decide (L.slack q + 11 ≤ sl) && (T.at q).all fun A => decide (A.length < 1024)
  | _ => false

/-- Jumps that abort in the original abort in the rewrite. -/
def badOk (As : List AStk) (code code' : ByteArray) : Bool :=
  As.all fun
    | some l :: _ => l.all fun d => code'[d.toNat]? != some 0x5b ||
        Decode.isValidJumpDest code d.toNat || !Decode.isValidJumpDest code' d.toNat
    | _ => false

def instrOk (L : Layout) (T : Table) (K : UInt256) (code code' : ByteArray) (p : Nat) : Bool :=
  match decodeP code p with
  | none => false
  | some i => match decodeP code' (L.to p) with
    | none => false
    | some j => instOk K (T.at p) i j && (i != .pc || L.to p == p) && match i with
      | .stop | .ret | .revert | .invalid => true
      | .jump => badOk (T.at p) code code'
      | .jumpi => badOk (T.at p) code code' && edgeOk L T code' (L.slack p) (p + 1) (L.to p + 1)
      | _ => edgeOk L T code' (L.slack p) (p + i.size) (L.to p + j.size)

/-- `y'` puts the same offset on a stack whose top item was changed. -/
def midOk (K : UInt256) : EffInstr → EffInstr → Bool
  | .base (.push bs), y => .base (.push bs) == y || replOk K [] (.base (.push bs)) y
  | .base (.dup n), y => decide (0 < n.val) && .base (.dup n) == y
  | _, _ => false

/-- `PUSH v; y; MSTORE8` became `CODESIZE; y'; MSTORE8`, and the code's size ends in the byte `v`. -/
def lowOk (L : Layout) (T : Table) (K : UInt256) (code code' : ByteArray) (p : Nat) : Bool :=
  match decodeP code p with
  | some (.eff (.base (.push bs))) =>
    match decodeP code (p + (bs.length + 1)), decodeP code' (L.to p + 1) with
    | some (.eff y), some (.eff y') =>
      decide (CodeAt code' (L.to p) [0x38]) && !bs.isEmpty &&
      (pushVal bs).toNat % 256 == code'.size % 256 && midOk K y y' &&
      decodeP code (p + (bs.length + 1) + y.size) == some (.eff (.mem .MSTORE8)) &&
      decodeP code' (L.to p + 1 + y'.size) == some (.eff (.mem .MSTORE8)) &&
      edgeOk L T code' (L.slack p) (p + (bs.length + 1) + y.size + 1) (L.to p + 1 + y'.size + 1)
    | _, _ => false
  | _ => false

def stepOk (L : Layout) (T : Table) (K : UInt256) (code code' : ByteArray) (p : Nat) : Bool :=
  (T.at p).isEmpty || lowOk L T K code code' p || instrOk L T K code code' p

def destOk (L : Layout) (T : Table) (code code' : ByteArray) (d : Nat) : Bool :=
  code[d]? != some 0x5b || (T.at d).isEmpty ||
    (Decode.isValidJumpDest code' d && L.to d == d && L.slack d == 0)

def progOk (L : Layout) (T : Table) (K : UInt256) (code code' : ByteArray) : Bool :=
  factsOk T code && decide (T.size ≤ code.size) && decide (code'.size + 100 < 2 ^ 32) &&
  (List.range code.size).all fun p => stepOk L T K code code' p && destOk L T code code' p

/-- The two runs side by side: `s` in the original, `e.put s` in the rewrite. -/
structure Sim (L : Layout) (T : Table) (K : UInt256) (code code' : ByteArray) (s : State) (e : Ext) :
    Prop where
  code_eq : s.executionEnv.code = code
  code'_eq : e.code = code'
  ready : Ready s
  fork : s.fork ≥ .Shanghai
  known : Known T s
  rd : UInt256.ofNat e.rd.size = K
  aw : s.activeWords.toNat ≤ e.aw.toNat
  pc : e.pc.toNat = L.to s.pc.toNat
  gas : s.gasAvailable + L.slack s.pc.toNat ≤ e.gas

theorem cost_push {f : Fork} {bs : List UInt8} (h : bs ≠ []) (h32 : bs.length ≤ 32) :
    (Instr.push bs).cost f = 3 := by
  have hm : min bs.length 32 = bs.length := Nat.min_eq_left h32
  have hne : bs.length ≠ 0 := by simpa using h
  simp [Instr.cost, Instr.toOp, Gas.baseCost, hm, hne]

theorem cost_jump (f : Fork) : Gas.baseCost f .JUMP = 8 := by cases f <;> rfl
theorem cost_rds (f : Fork) : (Instr.env .RETURNDATASIZE).cost f = 2 := by cases f <;> rfl
theorem cost_dup (f : Fork) (n : Fin 16) : (Instr.dup n).cost f = 3 := by cases f <;> rfl

theorem ready_put {s : State} {e : Ext} (h : Ready s) : Ready (e.put s) := ⟨h.running, h.notPrecompile⟩


theorem repl_effect {K : UInt256} {T : Table} {x y : EffInstr} {s s1 : State} {e : Ext} {d : Nat}
    (hr : replOk K (T.at s.pc.toNat) x y = true) (hk : Known T s) (hf : s.fork ≥ .Shanghai)
    (hrd : UInt256.ofNat e.rd.size = K) (hg : s.gasAvailable + d ≤ e.gas)
    (ha : x.toOp.availableInFork s.fork = true) (h : x.effect s.fork s = some s1) :
    y.toOp.availableInFork s.fork = true ∧
    ∃ g, y.effect s.fork (e.put s) = some ({ e with gas := g }.put s1) ∧
      s1.activeWords = s.activeWords ∧ s1.gasAvailable + d ≤ g := by
  have hav : Operation.availableInFork .RETURNDATASIZE s.fork = true := by
    revert hf; generalize s.fork = f; cases f <;> decide
  have key : ∀ (i : Instr), i.toOp.availableInFork s.fork = true → i.cost s.fork ≤ e.gas →
      (∀ v, i.stackOp (e.put s) s.stack = some (v :: s.stack) → s.stack.length + 1 ≤ 1024 →
      EffInstr.effect s.fork (.base i) (e.put s) = some ({ e with gas := e.gas - i.cost s.fork }.put
        { s with stack := v :: s.stack, gasAvailable := 0 })) := by
    intro i h1 h2 v h3 h4
    have : i.exec s.fork (e.put s) (e.put s).stack = some (v :: s.stack) :=
      Instr.exec_eq_some.2 ⟨h1, h3, h4⟩
    simp only [EffInstr.effect, this]
    rw [if_pos (show i.cost s.fork ≤ (e.put s).gasAvailable from h2)]
    rfl
  unfold replOk at hr
  split at hr <;> try contradiction
  · next bs cs =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
    obtain ⟨⟨hv, he⟩, h32⟩ := hr
    simp only [EffInstr.effect] at h
    split at h <;> try contradiction
    next stk hi =>
    split at h <;> try contradiction
    next hc =>
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨-, hop, hlen⟩ := Instr.exec_eq_some.1 hi
    simp only [Instr.stackOp] at hop
    split at hop <;> try contradiction
    next hb32 =>
    simp only [Option.some.injEq] at hop; subst hop
    have hcost : (Instr.push cs).cost s.fork = (Instr.push bs).cost s.fork := by
      by_cases hb : bs = []
      · subst hb; simp at he; subst he; rfl
      · have hc' : cs ≠ [] := by rintro rfl; simp at he; exact hb he
        rw [cost_push hb hb32, cost_push hc' h32]
    have hav' : (Instr.push cs).toOp.availableInFork s.fork = true := by
      by_cases hb : bs = []
      · subst hb; simp at he; subst he; exact ha
      · have hc' : cs ≠ [] := by rintro rfl; simp at he; exact hb he
        have hm : min cs.length 32 = cs.length := Nat.min_eq_left h32
        have hne : cs.length ≠ 0 := by simpa using hc'
        simp [Instr.toOp, Operation.availableInFork, hm, hc']
    refine ⟨hav', _, key _ hav' (by omega) (pushVal bs) (by simp [Instr.stackOp, h32, hv])
      (by simpa using hlen), rfl, by simp only; omega⟩
  · next bs =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hr
    obtain ⟨hv, hb⟩ := hr
    have hb : bs ≠ [] := by simpa using hb
    simp only [EffInstr.effect] at h
    split at h <;> try contradiction
    next stk hi =>
    split at h <;> try contradiction
    next hc =>
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨-, hop, hlen⟩ := Instr.exec_eq_some.1 hi
    simp only [Instr.stackOp] at hop
    split at hop <;> try contradiction
    next hb32 =>
    simp only [Option.some.injEq] at hop; subst hop
    rw [cost_push hb hb32] at hc ⊢
    refine ⟨hav, _, key (.env .RETURNDATASIZE) hav (by rw [cost_rds]; omega) (pushVal bs) ?_
      (by simpa using hlen), rfl, by simp only [cost_rds]; omega⟩
    simp only [Instr.stackOp, EnvOp.arity, Nat.zero_le, if_true, List.drop_zero, EnvOp.eval, hv, ← hrd]
    rfl
  · next n =>
    obtain ⟨A, hA, ps, rfl, h2, h3⟩ := hk
    have hA := List.all_eq_true.1 hr _ hA
    simp only [EffInstr.effect] at h
    split at h <;> try contradiction
    next stk hi =>
    split at h <;> try contradiction
    next hc =>
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨-, hop, hlen⟩ := Instr.exec_eq_some.1 hi
    simp only [Instr.stackOp, Option.map_eq_some_iff] at hop
    obtain ⟨v, hv, rfl⟩ := hop
    have hvK : v = K := by
      rw [h2, List.getElem?_map, Option.map_eq_some_iff] at hv
      obtain ⟨p, hp, rfl⟩ := hv
      simp only [List.getElem?_map, hp, Option.map_some] at hA
      split at hA <;> try contradiction
      next l hl =>
      simp only [Option.some.injEq] at hl
      simpa using List.all_eq_true.1 hA _ (h3 p (List.mem_of_getElem? hp) l hl)
    rw [cost_dup] at hc ⊢
    refine ⟨hav, _, key (.env .RETURNDATASIZE) hav (by rw [cost_rds]; omega) v ?_
      (by simpa using hlen), rfl, by simp only [cost_rds]; omega⟩
    simp only [Instr.stackOp, EnvOp.arity, Nat.zero_le, if_true, List.drop_zero, EnvOp.eval, hvK, ← hrd]
    rfl
  · next n cs =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨hne, h32⟩, hr⟩ := hr
    obtain ⟨A, hA, ps, rfl, h2, h3⟩ := hk
    have hA := List.all_eq_true.1 hr _ hA
    simp only [EffInstr.effect] at h
    split at h <;> try contradiction
    next stk hi =>
    split at h <;> try contradiction
    next hc =>
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨-, hop, hlen⟩ := Instr.exec_eq_some.1 hi
    simp only [Instr.stackOp, Option.map_eq_some_iff] at hop
    obtain ⟨v, hv, rfl⟩ := hop
    have hvK : v = pushVal cs := by
      rw [h2, List.getElem?_map, Option.map_eq_some_iff] at hv
      obtain ⟨p, hp, rfl⟩ := hv
      simp only [List.getElem?_map, hp, Option.map_some] at hA
      split at hA <;> try contradiction
      next l hl =>
      simp only [Option.some.injEq] at hl
      simpa using List.all_eq_true.1 hA _ (h3 p (List.mem_of_getElem? hp) l hl)
    rw [cost_dup] at hc ⊢
    have hav' : (Instr.push cs).toOp.availableInFork s.fork = true := by
      have hm : min cs.length 32 = cs.length := Nat.min_eq_left h32
      simp [Instr.toOp, Operation.availableInFork, hm, hne]
    exact ⟨hav', _, key _ hav' (by rw [cost_push hne h32]; omega) v
      (by simp [Instr.stackOp, h32, hvK]) (by simpa using hlen), rfl,
      by simp only [cost_push hne h32]; omega⟩

theorem ext_put_put {e e' : Ext} {s : State} : e.put (e'.put s) = e.put s := rfl

theorem known_ne {T : Table} {s : State} (h : Known T s) : (T.at s.pc.toNat).isEmpty = false := by
  obtain ⟨A, hA, -⟩ := h
  cases ht : T.at s.pc.toNat with
  | nil => rw [ht] at hA; cases hA
  | cons => rfl

theorem size_pos (i : PInstr) : 0 < i.size := by
  cases i with
  | eff x => cases x with
    | base b => cases b <;> simp [PInstr.size, PInstr.bytes, EffInstr.bytes, Instr.bytes]
    | mem _ => simp [PInstr.size, PInstr.bytes, EffInstr.bytes]
    | tag _ => simp [PInstr.size, PInstr.bytes, EffInstr.bytes]
  | _ => simp [PInstr.size, PInstr.bytes]

theorem decodeP_end {code : ByteArray} {p : Nat} {i : PInstr} (h : decodeP code p = some i) :
    p + i.size ≤ code.size := by
  have hp := size_pos i
  obtain ⟨h1, -⟩ := (decodeP_codeAt h).1 (i.bytes.length - 1) (by simp only [PInstr.size] at hp; omega)
  simp only [PInstr.size] at hp ⊢; omega

/-- Everything `Sim` needs except the position in the rewrite. -/
structure Pre (T : Table) (K : UInt256) (code code' : ByteArray) (s : State) (e : Ext) : Prop where
  code_eq : s.executionEnv.code = code
  code'_eq : e.code = code'
  ready : Ready s
  fork : s.fork ≥ .Shanghai
  known : Known T s
  rd : UInt256.ofNat e.rd.size = K
  aw : s.activeWords.toNat ≤ e.aw.toNat

theorem edge_sim {L : Layout} {T : Table} {K : UInt256} {code code' : ByteArray} {s : State} {e : Ext}
    {sl : Nat} (h : Pre T K code code' s e) (hsz : code'.size + 100 < 2 ^ 32)
    (hg : s.gasAvailable + sl ≤ e.gas) (he : edgeOk L T code' sl s.pc.toNat e.pc.toNat = true) :
    ∃ e1 : Ext, Steps (e.put s) (e1.put s) ∧ Sim L T K code code' s e1 ∧ e1.acc = e.acc := by
  simp only [edgeOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  rcases he with ⟨h1, h2⟩ | he
  · exact ⟨e, .refl _, ⟨h.code_eq, h.code'_eq, h.ready, h.fork, h.known, h.rd, h.aw, h1.symm,
      by omega⟩, rfl⟩
  split at he <;> try contradiction
  next bs hd =>
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨hb0, hb⟩, hj⟩, hv⟩, hvj⟩, hsl⟩, hst⟩ := he
  have hne : bs ≠ [] := by rintro rfl; simp at hb0
  have hlen : s.stack.length < 1024 := by
    obtain ⟨A, hA, hf⟩ := h.known
    have := List.all_eq_true.1 hst A hA
    rw [← fits_length hf]; simpa using this
  have hend := decodeP_end hd
  have hsize : (PInstr.eff (.base (.push bs))).size = bs.length + 1 := by
    simp [PInstr.size, PInstr.bytes, EffInstr.bytes, Instr.bytes]
  have hpc : (e.pc + UInt256.ofNat (bs.length + 1)).toNat = e.pc.toNat + (bs.length + 1) :=
    toNat_add_small (by have : (2:Nat)^32 < 2^256 := by decide
                        omega)
  let e1 : Ext := { e with pc := e.pc + UInt256.ofNat (bs.length + 1), gas := e.gas - 3 }
  have hav : (Instr.push bs).toOp.availableInFork s.fork = true := by
    have hm : min bs.length 32 = bs.length := Nat.min_eq_left hb
    simp [Instr.toOp, Operation.availableInFork, hm, hne]
  have p1 : PStep (.eff (.base (.push bs))) (e.put s) (e1.put { s with stack := pushVal bs :: s.stack }) := by
    refine ⟨by rw [← h.code'_eq] at hd; exact hd, ?_⟩
    have hx : (Instr.push bs).exec s.fork (e.put s) (e.put s).stack = some (pushVal bs :: s.stack) :=
      Instr.exec_eq_some.2 ⟨hav, by simp only [Instr.stackOp, hb, if_true]; rfl, by
        simp only [List.length_cons]; omega⟩
    show EffInstr.exec s.fork _ _ = _
    simp only [EffInstr.exec, EffInstr.effect, hx, cost_push hne hb]
    rw [if_pos (show (EffInstr.base (.push bs)).toOp.availableInFork s.fork = true from hav),
      if_pos (show 3 ≤ (e.put s).gasAvailable from by show 3 ≤ e.gas; omega)]
    have hs' : (EffInstr.base (.push bs)).size = bs.length + 1 := hsize
    simp only [Option.map_some, hs']; rfl
  let e2 : Ext := { e with pc := pushVal bs, gas := e.gas - 3 - 8 }
  have p2 : PStep .jump (e1.put { s with stack := pushVal bs :: s.stack }) (e2.put s) := by
    refine ⟨?_, ?_⟩
    · show decodeP e.code (e.pc + UInt256.ofNat (bs.length + 1)).toNat = _
      rw [hpc, h.code'_eq]; exact hj
    · have hvj' : Decode.isValidJumpDest e.code (pushVal bs).toNat = true := by
        rw [h.code'_eq, hv]; exact hvj
      simp only [PInstr.exec]
      show (if Gas.baseCost s.fork .JUMP ≤ e.gas - 3 ∧ s.stack.length ≤ 1024 ∧
        Decode.isValidJumpDest e.code (pushVal bs).toNat = true then _ else _) = _
      rw [if_pos ⟨by rw [cost_jump]; omega, by omega, hvj'⟩]
      have hc : Gas.baseCost (e1.put { s with stack := pushVal bs :: s.stack }).fork .JUMP = 8 :=
        cost_jump _
      rw [hc]; rfl
  exact ⟨e2, .trans (p1.step (ready_put h.ready)) (.trans (p2.step ⟨h.ready.1, h.ready.2⟩) (.refl _)),
    ⟨h.code_eq, h.code'_eq, h.ready, h.fork, h.known, h.rd, h.aw, hv,
      by show _ ≤ e.gas - 3 - 8; omega⟩, rfl⟩

theorem instOk_ctl {K : UInt256} {As : List AStk} {i j : PInstr} (h : instOk K As i j = true)
    (hi : ∀ x, i ≠ .eff x) : j = i := by
  unfold instOk at h
  split at h
  · exact absurd rfl (hi _)
  · simpa using (beq_iff_eq.1 h).symm

theorem pstep_frame {i : PInstr} {s s1 : State} (h : i.exec s = some s1) :
    s1.halt = s.halt ∧ s1.executionEnv = s.executionEnv := by
  cases i with
  | eff x =>
    simp only [PInstr.exec, EffInstr.exec] at h
    split at h <;> try contradiction
    obtain ⟨s2, he, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨(effect_preserves he).1, (effect_preserves he).2⟩
  | stop => cases h
  | ret => cases h
  | revert => cases h
  | invalid => cases h
  | _ =>
    simp only [PInstr.exec] at h
    repeat' split at h
    all_goals first | contradiction | (simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩)

/-- **One step of the original is matched by the rewrite.** -/
theorem sim_step {L : Layout} {T : Table} {K : UInt256} {code code' : ByteArray} {i : PInstr}
    {s s1 : State} {e : Ext} (hP : progOk L T K code code' = true) (h : Sim L T K code code' s e)
    (hst : instrOk L T K code code' s.pc.toNat = true) (hp : PStep i s s1) :
    ∃ e1 : Ext, Steps (e.put s) (e1.put s1) ∧ Sim L T K code code' s1 e1 ∧ e1.acc = e.acc := by
  simp only [progOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hP
  obtain ⟨⟨⟨hT, -⟩, hsz⟩, hP⟩ := hP
  have hk1 : Known T s1 := known_step (by rw [h.code_eq]; exact hT) h.known hp
  obtain ⟨hd, hx⟩ := hp
  obtain ⟨hh, henv⟩ := pstep_frame hx
  have hcs : code.size + 33 < 2 ^ 32 := by
    simp only [factsOk, Bool.and_eq_true, decide_eq_true_eq] at hT; exact hT.1
  have hend := decodeP_end hd
  rw [h.code_eq] at hd hend
  have hlt := (decodeP_codeAt hd).2
  simp only [instrOk, hd] at hst
  split at hst <;> try contradiction
  next j hj =>
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hst
  obtain ⟨⟨hij, hpcq⟩, hedge⟩ := hst
  have hend' := decodeP_end hj
  have hbig : (2:Nat)^32 < 2^256 := by decide
  have hadd : ∀ n, n ≤ i.size → (s.pc + UInt256.ofNat n).toNat = s.pc.toNat + n :=
    fun n hn => toNat_add_small (by omega)
  have hadd' : ∀ n, n ≤ j.size → (e.pc + UInt256.ofNat n).toNat = L.to s.pc.toNat + n := by
    intro n hn; rw [← h.pc] at hend' ⊢; exact toNat_add_small (by omega)
  have hdj : decodeP (e.put s).executionEnv.code (e.put s).pc.toNat = some j := by
    show decodeP e.code e.pc.toNat = _; rw [h.code'_eq, h.pc]; exact hj
  have hr1 : Ready s1 := ⟨hh.trans h.ready.1, by rw [henv]; exact h.ready.2⟩
  have hf1 : s1.fork ≥ .Shanghai := by
    show s1.executionEnv.fork ≥ _; rw [henv]; exact h.fork
  have hc1 : s1.executionEnv.code = code := by rw [henv]; exact h.code_eq
  -- a step to the next instruction
  have fall : ∀ e1 : Ext, PStep j (e.put s) (e1.put s1) → e1.code = e.code → e1.rd = e.rd →
      e1.acc = e.acc → s1.activeWords.toNat ≤ e1.aw.toNat →
      s1.gasAvailable + L.slack s.pc.toNat ≤ e1.gas →
      s1.pc.toNat = s.pc.toNat + i.size → e1.pc.toNat = L.to s.pc.toNat + j.size →
      edgeOk L T code' (L.slack s.pc.toNat) (s.pc.toNat + i.size) (L.to s.pc.toNat + j.size) = true →
      ∃ e1 : Ext, Steps (e.put s) (e1.put s1) ∧ Sim L T K code code' s1 e1 ∧ e1.acc = e.acc := by
    intro e1 hs a1 a2 a3 a4 a5 a6 a7 a8
    obtain ⟨e2, st, hsim, hacc⟩ := edge_sim (L := L) (e := e1) (sl := L.slack s.pc.toNat)
      ⟨hc1, a1.trans h.code'_eq, hr1, hf1, hk1, (congrArg (fun b => UInt256.ofNat b.size) a2).trans h.rd, a4⟩ hsz a5
      (by rw [a6, a7]; exact a8)
    exact ⟨e2, .trans (hs.step (ready_put h.ready)) st, hsim, hacc.trans a3⟩
  -- a jump to a `JUMPDEST`
  have land : ∀ e1 : Ext, PStep j (e.put s) (e1.put s1) → e1.code = e.code → e1.rd = e.rd →
      e1.acc = e.acc → s1.activeWords.toNat ≤ e1.aw.toNat → s1.gasAvailable ≤ e1.gas →
      e1.pc = s1.pc → Decode.isValidJumpDest code s1.pc.toNat = true → L.to s1.pc.toNat = s1.pc.toNat →
      L.slack s1.pc.toNat = 0 →
      ∃ e1 : Ext, Steps (e.put s) (e1.put s1) ∧ Sim L T K code code' s1 e1 ∧ e1.acc = e.acc := by
    intro e1 hs a1 a2 a3 a4 a5 a6 _ a8 a9
    exact ⟨e1, steps_one (hs.step (ready_put h.ready)), ⟨hc1, a1.trans h.code'_eq, hr1, hf1, hk1,
      (congrArg (fun b => UInt256.ofNat b.size) a2).trans h.rd, a4, by rw [a6, a8], by omega⟩, a3⟩
  have dest : Decode.isValidJumpDest code s1.pc.toNat = true →
      Decode.isValidJumpDest code' s1.pc.toNat = true ∧ L.to s1.pc.toNat = s1.pc.toNat ∧
        L.slack s1.pc.toNat = 0 := by
    intro hv
    have hb := validJumpDest_byte hv
    have hl : s1.pc.toNat < code.size := by
      by_cases hl : s1.pc.toNat < code.size
      · exact hl
      · rw [getElem?_neg code _ hl] at hb; cases hb
    have := (hP _ hl).2
    simpa [destOk, hb, known_ne hk1, and_assoc] using this
  cases i with
  | eff x =>
    simp only [PInstr.exec, EffInstr.exec] at hx
    split at hx <;> try contradiction
    next hav =>
    obtain ⟨s2, he, rfl⟩ := Option.map_eq_some_iff.1 hx
    cases j with
    | eff y =>
      simp only [instOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hij
      rcases hij with ⟨rfl, hre⟩ | hrep
      · obtain ⟨aw, g, h1, h2, h3⟩ := effect_put hre h.aw h.gas he
        refine fall { e with aw := aw, gas := g, pc := e.pc + UInt256.ofNat x.size } ⟨hdj, ?_⟩
          rfl rfl rfl h2 h3 (hadd _ (Nat.le_refl _)) (hadd' _ (Nat.le_refl _)) hedge
        show EffInstr.exec s.fork x (e.put s) = _
        simp only [EffInstr.exec, hav, if_true, h1, Option.map_some]; rfl
      · obtain ⟨hav', g, h1, h2, h3⟩ := repl_effect hrep h.known h.fork h.rd h.gas hav he
        refine fall { e with gas := g, pc := e.pc + UInt256.ofNat y.size } ⟨hdj, ?_⟩
          rfl rfl rfl (by show s2.activeWords.toNat ≤ _; rw [h2]; exact h.aw) h3
          (hadd _ (Nat.le_refl _)) (hadd' _ (Nat.le_refl _)) hedge
        show EffInstr.exec s.fork y (e.put s) = _
        simp only [EffInstr.exec, hav', if_true, h1, Option.map_some]; rfl
    | _ => simp [instOk] at hij
  | pc =>
    obtain rfl := instOk_ctl hij (by simp)
    simp only [PInstr.exec] at hx
    split at hx <;> try contradiction
    next hc =>
    simp only [Option.some.injEq] at hx; subst hx
    have hpp : e.pc = s.pc := UInt256.ext_toNat (by rw [h.pc]; simpa using hpcq)
    have hg := h.gas
    refine fall { e with gas := e.gas - Gas.baseCost s.fork .PC, pc := e.pc + UInt256.ofNat 1 }
      ⟨hdj, ?_⟩ rfl rfl rfl h.aw (by simp only; omega) (hadd 1 (Nat.le_refl _))
      (hadd' 1 (Nat.le_refl _)) hedge
    simp only [PInstr.exec]
    show (if Gas.baseCost s.fork .PC ≤ e.gas ∧ s.stack.length < 1024 then _ else _) = _
    rw [if_pos ⟨by omega, hc.2⟩]
    simp only [Ext.put, hpp]
  | jumpdest =>
    obtain rfl := instOk_ctl hij (by simp)
    simp only [PInstr.exec] at hx
    split at hx <;> try contradiction
    next hc =>
    simp only [Option.some.injEq] at hx; subst hx
    have hg := h.gas
    refine fall { e with gas := e.gas - Gas.baseCost s.fork .JUMPDEST, pc := e.pc + UInt256.ofNat 1 }
      ⟨hdj, ?_⟩ rfl rfl rfl h.aw (by simp only; omega) (hadd 1 (Nat.le_refl _))
      (hadd' 1 (Nat.le_refl _)) hedge
    simp only [PInstr.exec]
    show (if Gas.baseCost s.fork .JUMPDEST ≤ e.gas ∧ s.stack.length ≤ 1024 then _ else _) = _
    rw [if_pos ⟨by omega, hc.2⟩]; rfl
  | jump =>
    obtain rfl := instOk_ctl hij (by simp)
    simp only [PInstr.exec] at hx
    split at hx <;> try contradiction
    next dst rest hs =>
    split at hx <;> try contradiction
    next hc =>
    simp only [Option.some.injEq] at hx; subst hx
    have hg := h.gas
    rw [h.code_eq] at hc
    obtain ⟨d1, d2, d3⟩ := dest hc.2.2
    refine land { e with gas := e.gas - Gas.baseCost s.fork .JUMP, pc := dst }
      ⟨hdj, ?_⟩ rfl rfl rfl h.aw (by simp only; omega) rfl hc.2.2 d2 d3
    have hs' : (e.put s).stack = dst :: rest := hs
    simp only [PInstr.exec, hs']
    show (if Gas.baseCost s.fork .JUMP ≤ e.gas ∧ rest.length ≤ 1024 ∧
      Decode.isValidJumpDest e.code dst.toNat = true then _ else _) = _
    rw [if_pos ⟨by omega, hc.2.1, by rw [h.code'_eq]; exact d1⟩]; rfl
  | jumpi =>
    obtain rfl := instOk_ctl hij (by simp)
    simp only [PInstr.exec] at hx
    split at hx <;> try contradiction
    next dst cond rest hs =>
    split at hx <;> try contradiction
    next hc =>
    have hg := h.gas
    have hs' : (e.put s).stack = dst :: cond :: rest := hs
    split at hx
    · next ht =>
      split at hx <;> try contradiction
      next hv =>
      simp only [Option.some.injEq] at hx; subst hx
      rw [h.code_eq] at hv
      obtain ⟨d1, d2, d3⟩ := dest hv
      refine land { e with gas := e.gas - Gas.baseCost s.fork .JUMPI, pc := dst }
        ⟨hdj, ?_⟩ rfl rfl rfl h.aw (by simp only; omega) rfl hv d2 d3
      simp only [PInstr.exec, hs', ht, if_true]
      show (if Gas.baseCost s.fork .JUMPI ≤ e.gas ∧ rest.length ≤ 1024 then
        (if Decode.isValidJumpDest e.code dst.toNat = true then _ else _) else _) = _
      rw [if_pos ⟨by omega, hc.2⟩, if_pos (by rw [h.code'_eq]; exact d1)]; rfl
    · next ht =>
      simp only [Option.some.injEq] at hx; subst hx
      refine fall { e with gas := e.gas - Gas.baseCost s.fork .JUMPI, pc := e.pc + UInt256.ofNat 1 }
        ⟨hdj, ?_⟩ rfl rfl rfl h.aw (by simp only; omega) (hadd 1 (Nat.le_refl _))
        (hadd' 1 (Nat.le_refl _)) (Bool.and_eq_true_iff.1 hedge).2
      simp only [PInstr.exec, hs', ht, if_false]
      show (if Gas.baseCost s.fork .JUMPI ≤ e.gas ∧ rest.length ≤ 1024 then _ else _) = _
      rw [if_pos ⟨by omega, hc.2⟩]; rfl
  | stop => cases hx
  | ret => cases hx
  | revert => cases hx
  | invalid => cases hx

theorem badOk_inv {T : Table} {code code' : ByteArray} {s : State} {d : UInt256} {r : List UInt256}
    (h : badOk (T.at s.pc.toNat) code code' = true) (hk : Known T s) (hs : s.stack = d :: r)
    (hv : Decode.isValidJumpDest code d.toNat = false) :
    Decode.isValidJumpDest code' d.toNat = false := by
  obtain ⟨A, hA, ps, rfl, h2, h3⟩ := hk
  have := List.all_eq_true.1 h _ hA
  rw [hs] at h2
  rcases ps with _ | ⟨p, ps⟩ <;> simp only [List.map_cons, List.map_nil, List.cons.injEq] at h2 this
  · cases h2
  obtain ⟨rfl, -⟩ := h2
  split at this <;> try contradiction
  next l _ hl =>
  simp only [List.cons.injEq] at hl
  have h4 := List.all_eq_true.1 this _ (h3 p (by simp) l hl.1)
  cases hv' : Decode.isValidJumpDest code' p.2.toNat with
  | false => rfl
  | true => rw [validJumpDest_byte hv', hv, hv'] at h4; simp at h4

/-- **A halting instruction halts the rewrite the same way.** -/
theorem sim_halt {L : Layout} {T : Table} {K : UInt256} {code code' : ByteArray} {i : PInstr}
    {s s1 : State} {e : Ext} (hP : progOk L T K code code' = true) (h : Sim L T K code code' s e)
    (hd : decodeP code s.pc.toNat = some i) (hx : i.halt s = some s1) :
    ∃ e1 : Ext, Steps (e.put s) (e1.put s1) ∧ ((∀ x, s1.halt ≠ .Exception x) → e1.hr = s1.hReturn) ∧ s1.gasAvailable ≤ e1.gas ∧
      e1.acc = e.acc := by
  simp only [progOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hP
  have hst := (hP.2 _ (decodeP_codeAt hd).2).1
  simp only [stepOk, known_ne h.known, Bool.false_or, Bool.or_eq_true] at hst
  replace hst := hst.resolve_left fun hl => by
    unfold lowOk at hl
    rw [hd] at hl
    split at hl
    · next heq => cases heq; simp [PInstr.halt] at hx
    · cases hl
  simp only [instrOk, hd] at hst
  split at hst <;> try contradiction
  next j hj =>
  simp only [Bool.and_eq_true] at hst
  have hij := hst.1.1
  have hg := h.gas
  have hc : ∀ k, decodeP code' (L.to s.pc.toNat) = some k →
      CodeAt (e.put s).executionEnv.code (e.put s).pc.toNat k.bytes := by
    intro k hk
    show CodeAt e.code e.pc.toNat _
    rw [h.code'_eq, h.pc]; exact (decodeP_codeAt hk).1
  cases i with
  | stop =>
    obtain rfl := instOk_ctl hij (by simp)
    simp only [PInstr.halt] at hx
    split at hx <;> try contradiction
    next hl =>
    simp only [Option.some.injEq] at hx; subst hx
    refine ⟨{ e with hr := .empty }, steps_one (PInstr.halt_step (ready_put h.ready) (hc _ hj) ?_),
      fun _ => rfl, by simp only; omega, rfl⟩
    simp only [PInstr.halt]
    rw [if_pos (show (e.put s).stack.length ≤ 1024 from hl)]; rfl
  | ret =>
    obtain rfl := instOk_ctl hij (by simp)
    simp only [PInstr.halt] at hx
    split at hx <;> try contradiction
    next off size rest _ hs =>
    split at hx <;> try contradiction
    next hl =>
    simp only [Option.some.injEq] at hx; subst hx
    have hs' : (e.put s).stack = off :: size :: rest := hs
    have hcost : Gas.returnTotal (e.put s) off size ≤ Gas.returnTotal s off size :=
      Nat.add_le_add_left (delta_mono h.aw _ _) _
    refine ⟨{ e with hr := MachineState.readPadded s.memory off.toNat size.toNat
                     gas := e.gas - Gas.returnTotal (e.put s) off size
                     aw := (e.put s).activeWordsAfterUInt256 off.toNat size.toNat },
      steps_one (PInstr.halt_step (ready_put h.ready) (hc _ hj) ?_), fun _ => rfl,
      by simp only; omega, rfl⟩
    simp only [PInstr.halt, hs']
    rw [if_pos ⟨by show _ ≤ e.gas; omega, hl.2⟩]; rfl
  | revert =>
    obtain rfl := instOk_ctl hij (by simp)
    simp only [PInstr.halt] at hx
    split at hx <;> try contradiction
    next off size rest _ hs =>
    split at hx <;> try contradiction
    next hl =>
    simp only [Option.some.injEq] at hx; subst hx
    have hs' : (e.put s).stack = off :: size :: rest := hs
    have hcost : Gas.revertTotal (e.put s) off size ≤ Gas.revertTotal s off size :=
      Nat.add_le_add_left (delta_mono h.aw _ _) _
    refine ⟨{ e with hr := MachineState.readPadded s.memory off.toNat size.toNat
                     gas := e.gas - Gas.revertTotal (e.put s) off size
                     aw := (e.put s).activeWordsAfterUInt256 off.toNat size.toNat },
      steps_one (PInstr.halt_step (ready_put h.ready) (hc _ hj) ?_), fun _ => rfl,
      by simp only; omega, rfl⟩
    simp only [PInstr.halt, hs']
    rw [if_pos ⟨hl.1, by show _ ≤ e.gas; omega, hl.2.2⟩]; rfl
  | eff _ => simp [PInstr.halt] at hx
  | pc => simp [PInstr.halt] at hx
  | jumpdest => simp [PInstr.halt] at hx
  | invalid =>
    obtain rfl := instOk_ctl hij (by simp)
    simp only [PInstr.halt] at hx
    split at hx <;> try contradiction
    next hl =>
    simp only [Option.some.injEq] at hx; subst hx
    refine ⟨e, steps_one (PInstr.halt_step (ready_put h.ready) (hc _ hj) ?_),
      fun hne => absurd rfl (hne _), by simp only; omega, rfl⟩
    simp only [PInstr.halt]
    rw [if_pos (show (e.put s).stack.length ≤ 1024 from hl)]; rfl
  | jump =>
    obtain rfl := instOk_ctl hij (by simp)
    simp only [PInstr.halt] at hx
    split at hx <;> try contradiction
    next dst rest _ hs =>
    split at hx <;> try contradiction
    next hl =>
    simp only [Option.some.injEq] at hx; subst hx
    have hs' : (e.put s).stack = dst :: rest := hs
    have hb := badOk_inv (by simpa using hst.2) h.known hs (by rw [← h.code_eq]; exact hl.2.2)
    refine ⟨e, steps_one (PInstr.halt_step (ready_put h.ready) (hc _ hj) ?_),
      fun hne => absurd rfl (hne _), by simp only; omega, rfl⟩
    simp only [PInstr.halt, hs']
    rw [if_pos ⟨show _ ≤ e.gas from Nat.le_trans hl.1 (by omega), hl.2.1,
      show Decode.isValidJumpDest e.code _ = _ by rw [h.code'_eq]; exact hb⟩]
    simp only [Ext.put, hs]
  | jumpi =>
    obtain rfl := instOk_ctl hij (by simp)
    simp only [PInstr.halt] at hx
    split at hx <;> try contradiction
    next dst cond rest _ hs =>
    split at hx <;> try contradiction
    next hl =>
    simp only [Option.some.injEq] at hx; subst hx
    have hs' : (e.put s).stack = dst :: cond :: rest := hs
    have hb := badOk_inv (by simp only [Bool.and_eq_true] at hst; exact hst.2.1) h.known hs
      (by rw [← h.code_eq]; exact hl.2.2.2)
    refine ⟨e, steps_one (PInstr.halt_step (ready_put h.ready) (hc _ hj) ?_),
      fun hne => absurd rfl (hne _), by simp only; omega, rfl⟩
    simp only [PInstr.halt, hs']
    rw [if_pos ⟨show _ ≤ e.gas from Nat.le_trans hl.1 (by omega), hl.2.1, hl.2.2.1,
      show Decode.isValidJumpDest e.code _ = _ by rw [h.code'_eq]; exact hb⟩]
    simp only [Ext.put, hs]

/-- `s` runs to the halting state `s'`. -/
def PHalts (s s' : State) : Prop :=
  ∃ s1 i, PRun s s1 ∧ decodeP s1.executionEnv.code s1.pc.toNat = some i ∧ i.halt s1 = some s'

theorem exec_eff {y : EffInstr} {s s1 : State} (h : PInstr.exec (.eff y) s = some s1) :
    y.toOp.availableInFork s.fork = true ∧ ∃ s2, y.effect s.fork s = some s2 ∧
      s1 = { s2 with pc := s.pc + UInt256.ofNat y.size } := by
  simp only [PInstr.exec, EffInstr.exec] at h
  split at h <;> try contradiction
  next hav =>
  obtain ⟨s2, he, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨hav, s2, he, rfl⟩

/-- `x` run where `y` ran, as a step of the specification. -/
theorem eff_step {x : EffInstr} {s s1 : State} {e e1 : Ext} (hr : Ready s)
    (hd : decodeP e.code e.pc.toNat = some (.eff x)) (ha : x.toOp.availableInFork s.fork = true)
    (hx : x.effect s.fork (e.put s) = some (e1.put s1)) :
    Step (e.put s) ({ e1 with pc := e.pc + UInt256.ofNat x.size }.put s1) :=
  PStep.step (i := .eff x) (ready_put hr) ⟨hd, by
    show EffInstr.exec s.fork x (e.put s) = _
    simp only [EffInstr.exec, ha, if_true, hx, Option.map_some]; rfl⟩

theorem push_effect {f : Fork} {bs : List UInt8} {s s1 : State} (hb : bs ≠ [])
    (h : (EffInstr.base (.push bs)).effect f s = some s1) :
    s1 = { s with stack := pushVal bs :: s.stack, gasAvailable := s.gasAvailable - 3 } ∧
      3 ≤ s.gasAvailable ∧ s.stack.length + 1 ≤ 1024 := by
  simp only [EffInstr.effect] at h
  split at h <;> try contradiction
  next stk hi =>
  split at h <;> try contradiction
  next hc =>
  simp only [Option.some.injEq] at h; subst h
  obtain ⟨-, hop, hlen⟩ := Instr.exec_eq_some.1 hi
  simp only [Instr.stackOp] at hop
  split at hop <;> try contradiction
  next h32 =>
  simp only [Option.some.injEq] at hop; subst hop
  rw [cost_push hb h32] at hc ⊢
  exact ⟨rfl, hc, by simpa using hlen⟩

/-- The offset is pushed the same way whatever is on top. -/
theorem mid_effect {K : UInt256} {f : Fork} {y y' : EffInstr} {s s2 : State} {v v' : UInt256}
    {st : List UInt256} (hm : midOk K y y' = true) (hs : s.stack = v :: st)
    (h : y.effect f s = some s2) :
    ∃ off g, s2 = { s with stack := off :: v :: st, gasAvailable := g } ∧
      y.effect f { s with stack := v' :: st } =
        some { s with stack := off :: v' :: st, gasAvailable := g } := by
  unfold midOk at hm
  split at hm <;> try contradiction
  · next _ bs =>
    simp only [EffInstr.effect] at h ⊢
    split at h <;> try contradiction
    next stk hi =>
    split at h <;> try contradiction
    next hc =>
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ha, hop, hlen⟩ := Instr.exec_eq_some.1 hi
    simp only [Instr.stackOp] at hop
    split at hop <;> try contradiction
    next h32 =>
    simp only [Option.some.injEq] at hop; subst hop
    have hi' : (Instr.push bs).exec f { s with stack := v' :: st } (v' :: st) =
        some (pushVal bs :: v' :: st) :=
      Instr.exec_eq_some.2 ⟨ha, by simp [Instr.stackOp, h32], by rw [hs] at hlen; simpa using hlen⟩
    exact ⟨pushVal bs, s.gasAvailable - (Instr.push bs).cost f, by simp only [hs], by simp only [hi', hc, if_true]⟩
  · next _ n =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    simp only [EffInstr.effect] at h ⊢
    split at h <;> try contradiction
    next stk hi =>
    split at h <;> try contradiction
    next hc =>
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ha, hop, hlen⟩ := Instr.exec_eq_some.1 hi
    simp only [Instr.stackOp, Option.map_eq_some_iff] at hop
    obtain ⟨off, ho, rfl⟩ := hop
    obtain ⟨m, hn⟩ : ∃ m, n.val = m + 1 := ⟨n.val - 1, by omega⟩
    rw [hs, hn, List.getElem?_cons_succ] at ho
    have hi' : (Instr.dup n).exec f { s with stack := v' :: st } (v' :: st) =
        some (off :: v' :: st) :=
      Instr.exec_eq_some.2 ⟨ha, by simp [Instr.stackOp, hn, ho], by rw [hs] at hlen; simpa using hlen⟩
    exact ⟨off, s.gasAvailable - (Instr.dup n).cost f, by simp only [hs], by simp only [hi', hc, if_true]⟩

/-- `MSTORE8` stores the low byte only. -/
theorem mstore8_effect {f : Fork} {s s3 : State} {off v v' : UInt256} {st : List UInt256}
    (hv : v.toNat % 256 = v'.toNat % 256) (hs : s.stack = off :: v :: st)
    (h : (EffInstr.mem .MSTORE8).effect f s = some s3) :
    (EffInstr.mem .MSTORE8).effect f { s with stack := off :: v' :: st } = some s3 := by
  simp only [EffInstr.effect, MemOp.exec, hs] at h ⊢
  rw [← hv]; exact h

theorem codesize_step {s : State} {e : Ext} (hr : Ready s) (hc : CodeAt e.code e.pc.toNat [0x38])
    (hg : 2 ≤ e.gas) (hl : s.stack.length < 1024) :
    Step (e.put s) ({ e with pc := e.pc + UInt256.ofNat 1, gas := e.gas - 2 }.put
      { s with stack := UInt256.ofNat e.code.size :: s.stack }) := by
  have hj : ∀ f : Fork, Gas.baseCost f .CODESIZE = 2 := by intro f; cases f <;> rfl
  have hop : (e.put s).decodedOp = some .CODESIZE :=
    decodedOp_byte hc (by intro code p h h0; unfold Decode.decodeAt; rw [dif_pos h, h0]; rfl) rfl
  have := Step.running (s := e.put s) hr.1 hr.2
    (StepRunning.codesize _ hop (by rw [hj]; exact hg) hl)
  rw [hj] at this
  exact this

theorem mid_repl {K : UInt256} {y y' : EffInstr} {s s1 : State} {e : Ext} {d : Nat}
    (hm : midOk K y y' = true) (hf : s.fork ≥ .Shanghai) (hrd : UInt256.ofNat e.rd.size = K)
    (haw : s.activeWords.toNat ≤ e.aw.toNat) (hg : s.gasAvailable + d ≤ e.gas)
    (ha : y.toOp.availableInFork s.fork = true) (h : y.effect s.fork s = some s1) :
    y'.toOp.availableInFork s.fork = true ∧
    ∃ aw g, y'.effect s.fork (e.put s) = some ({ e with aw := aw, gas := g }.put s1) ∧
      s1.activeWords.toNat ≤ aw.toNat ∧ s1.gasAvailable + d ≤ g := by
  unfold midOk at hm
  split at hm <;> try contradiction
  · next _ bs =>
    simp only [Bool.or_eq_true, beq_iff_eq] at hm
    rcases hm with rfl | hm
    · exact ⟨ha, effect_put rfl haw hg h⟩
    · let T' : Table := (Array.replicate (s.pc.toNat + 1) []).set! s.pc.toNat [s.stack.map fun _ => none]
      have hk : Known T' s := by
        refine ⟨s.stack.map fun _ => none, by simp [T', Table.at], s.stack.map fun v => (none, v),
          by simp, by simp [Function.comp_def], ?_⟩
        intro p hp; simp only [List.mem_map] at hp; obtain ⟨v, -, rfl⟩ := hp; exact has_none _
      have hm' : replOk K (T'.at s.pc.toNat) (.base (.push bs)) y' = true := by
        rw [← hm]; rcases y' with (_ | _ | _ | _ | _ | o) | _ | _ <;> try rfl
        cases o <;> rfl
      obtain ⟨h1, g, h2, h3, h4⟩ := repl_effect hm' hk hf hrd hg ha h
      exact ⟨h1, e.aw, g, h2, by rw [h3]; exact haw, h4⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨-, rfl⟩ := hm
    exact ⟨ha, effect_put rfl haw hg h⟩

theorem low_code {L : Layout} {T : Table} {K : UInt256} {code code' : ByteArray} {p : Nat}
    (h : lowOk L T K code code' p = true) : ∃ bs y y', decodeP code p = some (.eff (.base (.push bs))) ∧
      decodeP code (p + (bs.length + 1)) = some (.eff y) ∧ decodeP code' (L.to p + 1) = some (.eff y') ∧
      CodeAt code' (L.to p) [0x38] ∧ bs ≠ [] ∧ (pushVal bs).toNat % 256 = code'.size % 256 ∧
      midOk K y y' = true ∧ decodeP code (p + (bs.length + 1) + y.size) = some (.eff (.mem .MSTORE8)) ∧
      decodeP code' (L.to p + 1 + y'.size) = some (.eff (.mem .MSTORE8)) ∧
      edgeOk L T code' (L.slack p) (p + (bs.length + 1) + y.size + 1) (L.to p + 1 + y'.size + 1) = true := by
  unfold lowOk at h
  split at h <;> try contradiction
  next bs hb =>
  split at h <;> try contradiction
  next y y' hy hy' =>
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨bs, y, y', hb, hy, hy', h1, by rintro rfl; simp at h2, h3, h4, h5, h6, h7⟩

theorem push_size (bs : List UInt8) : (EffInstr.base (.push bs)).size = bs.length + 1 := by
  simp [EffInstr.size, EffInstr.bytes, Instr.bytes]

theorem eff_next {i : PInstr} {y : EffInstr} {s s1 : State} (h : PStep i s s1)
    (hd : decodeP s.executionEnv.code s.pc.toNat = some (.eff y))
    (hcs : s.executionEnv.code.size + 33 < 2 ^ 32) :
    i = .eff y ∧ s1.executionEnv = s.executionEnv ∧ s1.pc.toNat = s.pc.toNat + y.size := by
  have := h.1; rw [hd] at this; cases this
  have hend := decodeP_end hd
  have hbig : (2:Nat)^32 < 2^256 := by decide
  obtain ⟨-, s2, -, rfl⟩ := exec_eff h.2
  exact ⟨rfl, (pstep_frame h.2).2, toNat_add_small (by
    have : (PInstr.eff y).size = y.size := rfl
    omega)⟩

/-- **Three steps of the original matched where `CODESIZE` supplies the byte.** -/
theorem sim_low {L : Layout} {T : Table} {K : UInt256} {code code' : ByteArray} {i1 i2 i3 : PInstr}
    {s s1 s2 s3 : State} {e : Ext} (hP : progOk L T K code code' = true)
    (h : Sim L T K code code' s e) (hl : lowOk L T K code code' s.pc.toNat = true)
    (p1 : PStep i1 s s1) (p2 : PStep i2 s1 s2) (p3 : PStep i3 s2 s3) :
    ∃ e1 : Ext, Steps (e.put s) (e1.put s3) ∧ Sim L T K code code' s3 e1 ∧ e1.acc = e.acc := by
  simp only [progOk, Bool.and_eq_true, decide_eq_true_eq] at hP
  obtain ⟨⟨⟨hT, -⟩, hsz⟩, -⟩ := hP
  have hbig : (2:Nat)^32 < 2^256 := by decide
  have hcs : code.size + 33 < 2 ^ 32 := by
    simp only [factsOk, Bool.and_eq_true, decide_eq_true_eq] at hT; exact hT.1
  obtain ⟨bs, y, y', d1, d2, d2', hc, hb, hv, hm, d3, d3', hedge⟩ := low_code hl
  have hce := h.code_eq
  obtain ⟨rfl, g1, pc1⟩ := eff_next p1 (by rw [hce]; exact d1) (by rw [hce]; exact hcs)
  rw [push_size] at pc1
  obtain ⟨rfl, g2, pc2⟩ := eff_next p2 (by rw [g1, hce, pc1]; exact d2) (by rw [g1, hce]; exact hcs)
  rw [pc1] at pc2
  obtain ⟨rfl, g3, pc3⟩ := eff_next p3 (by rw [g2, g1, hce, pc2]; exact d3)
    (by rw [g2, g1, hce]; exact hcs)
  rw [pc2] at pc3
  have k1 : Known T s1 := known_step (by rw [hce]; exact hT) h.known p1
  have k2 : Known T s2 := known_step (by rw [g1, hce]; exact hT) k1 p2
  have k3 : Known T s3 := known_step (by rw [g2, g1, hce]; exact hT) k2 p3
  have henv : s3.executionEnv = s.executionEnv := by rw [g3, g2, g1]
  have hh : s3.halt = s.halt := by
    rw [(pstep_frame p3.2).1, (pstep_frame p2.2).1, (pstep_frame p1.2).1]
  obtain ⟨a1, t1, q1, rfl⟩ := exec_eff p1.2
  obtain ⟨rfl, hg3, hlen⟩ := push_effect hb q1
  obtain ⟨a2, t2, q2, rfl⟩ := exec_eff p2.2
  obtain ⟨a3, t3, q3, rfl⟩ := exec_eff p3.2
  obtain ⟨off, g, rfl, q2'⟩ := mid_effect (v' := UInt256.ofNat code'.size) hm rfl q2
  have hv' : (pushVal bs).toNat % 256 = (UInt256.ofNat code'.size).toNat % 256 := by
    rw [toNat_ofNat_lt (by omega)]; exact hv
  have q3' := mstore8_effect hv' rfl q3
  have hg := h.gas
  have hend' := decodeP_end d2'
  have hend8 := decodeP_end d3'
  have hy' : (PInstr.eff y').size = y'.size := rfl
  have h8 : (PInstr.eff (.mem .MSTORE8)).size = 1 := rfl
  have e1pc : (e.pc + UInt256.ofNat 1).toNat = L.to s.pc.toNat + 1 := by
    rw [toNat_add_small (by rw [h.pc]; omega), h.pc]
  have e2pc : (e.pc + UInt256.ofNat 1 + UInt256.ofNat y'.size).toNat = L.to s.pc.toNat + 1 + y'.size := by
    rw [toNat_add_small (by rw [e1pc]; omega), e1pc]
  have e3pc : (e.pc + UInt256.ofNat 1 + UInt256.ofNat y'.size + UInt256.ofNat 1).toNat =
      L.to s.pc.toNat + 1 + y'.size + 1 := by
    rw [toNat_add_small (by rw [e2pc]; omega), e2pc]
  have w1 := codesize_step h.ready (e := e) (by rw [h.code'_eq, h.pc]; exact hc) (by omega) (by omega)
  have hz : e.code.size = code'.size := by rw [h.code'_eq]
  rw [hz] at w1
  let e1 : Ext := { e with pc := e.pc + UInt256.ofNat 1, gas := e.gas - 2 }
  let u1 : State := { s with
    stack := UInt256.ofNat code'.size :: s.stack, gasAvailable := s.gasAvailable - 3
    pc := s.pc + UInt256.ofNat (EffInstr.base (.push bs)).size }
  obtain ⟨b2, aw2, gg2, r2, haw2, hg2⟩ := mid_repl (s := u1) (e := e1) (d := L.slack s.pc.toNat) hm h.fork h.rd
    h.aw (by show s.gasAvailable - 3 + _ ≤ e.gas - 2; omega) a2 q2'
  have w1 : Step (e.put s) (e1.put u1) := w1
  have w2 := eff_step (s := u1) (e := e1) ⟨h.ready.1, h.ready.2⟩
    (by show decodeP e.code _ = _; rw [h.code'_eq, e1pc]; exact d2') b2 r2
  let e2 : Ext := { e1 with aw := aw2, gas := gg2, pc := e1.pc + UInt256.ofNat y'.size }
  let u2 : State := { u1 with
    stack := off :: UInt256.ofNat code'.size :: s.stack, gasAvailable := g
    pc := u1.pc + UInt256.ofNat y.size }
  have w2 : Step (e1.put u1) (e2.put u2) := w2
  obtain ⟨aw3, gg3, r3, haw3, hg3'⟩ := effect_put (s := u2) (e := e2) (d := L.slack s.pc.toNat) rfl haw2 hg2 q3'
  have w3 := eff_step (s := u2) (e := e2) ⟨h.ready.1, h.ready.2⟩
    (by show decodeP e.code _ = _; rw [h.code'_eq, e2pc]; exact d3') a3 r3
  obtain ⟨e4, st, hs, ha⟩ := edge_sim (L := L) (code := code) (sl := L.slack s.pc.toNat)
    (e := { e2 with aw := aw3, gas := gg3, pc := e2.pc + UInt256.ofNat 1 })
    ⟨henv ▸ hce, h.code'_eq, ⟨hh.trans h.ready.1, by rw [henv]; exact h.ready.2⟩,
      by unfold State.fork; rw [henv]; exact h.fork, k3, h.rd, haw3⟩ hsz hg3'
    (by rw [pc3]; show edgeOk L T code' _ _ (e.pc + UInt256.ofNat 1 + UInt256.ofNat y'.size +
          UInt256.ofNat 1).toNat = _; rw [e3pc]; exact hedge)
  have w3 : Step (e2.put u2) _ := w3
  exact ⟨e4, .trans w1 (.trans w2 (.trans w3 st)), hs, ha⟩

inductive PRunN : Nat → State → State → Prop
  | refl (s) : PRunN 0 s s
  | step {n i s s1 s2} : PStep i s s1 → PRunN n s1 s2 → PRunN (n + 1) s s2

theorem PRun.count {s s1 : State} (h : PRun s s1) : ∃ n, PRunN n s s1 := by
  induction h with
  | refl s => exact ⟨0, .refl s⟩
  | step hp _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .step hp hn⟩

/-- A run that ends in a halting instruction goes past an instruction that does not halt. -/
theorem PRunN.past {n : Nat} {s s1 s' : State} {x : EffInstr} {i : PInstr} (h : PRunN n s s1)
    (hd : decodeP s1.executionEnv.code s1.pc.toNat = some i) (hx : i.halt s1 = some s')
    (hy : decodeP s.executionEnv.code s.pc.toNat = some (.eff x)) :
    ∃ m j s2, n = m + 1 ∧ PStep j s s2 ∧ PRunN m s2 s1 := by
  cases h with
  | refl => rw [hy] at hd; cases hd; simp [PInstr.halt] at hx
  | step hp hr => exact ⟨_, _, _, rfl, hp, hr⟩

theorem sim_halts_n {L : Layout} {T : Table} {K : UInt256} {code code' : ByteArray} {s1 s' : State}
    {i : PInstr} (hP : progOk L T K code code' = true)
    (hd : decodeP s1.executionEnv.code s1.pc.toNat = some i) (hx : i.halt s1 = some s') (n : Nat) :
    ∀ (s : State) (e : Ext), Sim L T K code code' s e → PRunN n s s1 →
    ∃ e1 : Ext, Steps (e.put s) (e1.put s') ∧ ((∀ x, s'.halt ≠ .Exception x) → e1.hr = s'.hReturn) ∧
      s'.gasAvailable ≤ e1.gas ∧ e1.acc = e.acc := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro s e h hrun
  cases hrun with
  | refl => exact sim_halt hP h (by rw [← h.code_eq]; exact hd) hx
  | @step n j _ sa _ hp hrun =>
    have next : ∀ m, m < n + 1 → ∀ (s3 : State), PRunN m s3 s1 →
        (∃ e1 : Ext, Steps (e.put s) (e1.put s3) ∧ Sim L T K code code' s3 e1 ∧ e1.acc = e.acc) →
        ∃ e1 : Ext, Steps (e.put s) (e1.put s') ∧ ((∀ x, s'.halt ≠ .Exception x) → e1.hr = s'.hReturn) ∧
          s'.gasAvailable ≤ e1.gas ∧ e1.acc = e.acc := by
      intro m hm s3 hr ⟨e1, st, hs, ha⟩
      obtain ⟨e2, st2, h1, h2, h3⟩ := ih m hm s3 e1 hs hr
      exact ⟨e2, steps_append st st2, h1, h2, h3.trans ha⟩
    have hok : stepOk L T K code code' s.pc.toNat = true := by
      have hp1 := hP
      simp only [progOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hp1
      have := (decodeP_codeAt hp.1).2
      rw [h.code_eq] at this
      exact (hp1.2 _ this).1
    simp only [stepOk, known_ne h.known, Bool.false_or, Bool.or_eq_true] at hok
    rcases hok with hl | hok
    · have hcs : code.size + 33 < 2 ^ 32 := by
        have hp1 := hP
        simp only [progOk, factsOk, Bool.and_eq_true, decide_eq_true_eq] at hp1; exact hp1.1.1.1.1
      obtain ⟨bs, y, y', d1, d2, -, -, -, -, -, d3, -⟩ := low_code hl
      obtain ⟨-, g1, pc1⟩ := eff_next hp (by rw [h.code_eq]; exact d1) (by rw [h.code_eq]; exact hcs)
      rw [push_size] at pc1
      have d2 := d2
      rw [← pc1, ← h.code_eq, ← g1] at d2
      obtain ⟨m, j2, sb, rfl, hp2, hrun⟩ := hrun.past hd hx d2
      obtain ⟨-, g2, pc2⟩ := eff_next hp2 d2 (by rw [g1, h.code_eq]; exact hcs)
      rw [← pc1, ← pc2, ← h.code_eq, ← g1, ← g2] at d3
      obtain ⟨m, j3, sc, rfl, hp3, hrun⟩ := hrun.past hd hx d3
      exact next m (by omega) sc hrun (sim_low hP h hl hp hp2 hp3)
    · exact next n (by omega) sa hrun (sim_step hP h hok hp)

/-- **The rewrite halts where the original does, with the same result.** -/
theorem sim_halts {L : Layout} {T : Table} {K : UInt256} {code code' : ByteArray} {s s' : State}
    {e : Ext} (hP : progOk L T K code code' = true) (h : Sim L T K code code' s e)
    (hr : PHalts s s') : ∃ e1 : Ext, Steps (e.put s) (e1.put s') ∧ ((∀ x, s'.halt ≠ .Exception x) → e1.hr = s'.hReturn) ∧
      s'.gasAvailable ≤ e1.gas ∧ e1.acc = e.acc := by
  obtain ⟨s1, i, hrun, hd, hx⟩ := hr
  obtain ⟨n, hn⟩ := hrun.count
  exact sim_halts_n hP hd hx n s e h hn

end EvmOpt
