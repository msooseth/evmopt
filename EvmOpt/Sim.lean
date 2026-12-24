import EvmOpt.Facts

/-! The same instruction run in two frames that differ in code, return data, gas, warm accounts and
    memory already paid for. -/

namespace EvmOpt
open EvmSemantics EvmSemantics.EVM

/-- What may differ between the two frames. -/
structure Ext where
  code : ByteArray
  rd : ByteArray
  hr : ByteArray
  acc : List AccountAddress
  aw : UInt256
  gas : Nat
  pc : UInt256
  el : Nat

def Ext.put (e : Ext) (s : State) : State :=
  { s with
    returnData := e.rd, hReturn := e.hr, activeWords := e.aw, gasAvailable := e.gas, pc := e.pc
    execLength := e.el, executionEnv := { s.executionEnv with code := e.code }
    substate := { s.substate with accessedAccounts := e.acc } }

theorem awAfter_mono {a a' : Nat} (h : a ≤ a') (off sz : Nat) :
    MachineState.activeWordsAfter a off sz ≤ MachineState.activeWordsAfter a' off sz := by
  unfold MachineState.activeWordsAfter
  split
  · exact h
  · exact Nat.max_le.2 ⟨Nat.le_trans h (Nat.le_max_left _ _), Nat.le_max_right _ _⟩

theorem awAfter_ge (a off sz : Nat) : a ≤ MachineState.activeWordsAfter a off sz := by
  unfold MachineState.activeWordsAfter
  split
  · exact Nat.le_refl _
  · exact Nat.le_max_left _ _

theorem memCost_mono {a b : Nat} (h : a ≤ b) : MachineState.memCost a ≤ MachineState.memCost b := by
  unfold MachineState.memCost
  have := Nat.div_le_div_right (c := 512) (Nat.pow_le_pow_left h 2)
  omega

theorem awAfter_cases {a a' : Nat} (h : a ≤ a') (off sz : Nat) :
    MachineState.activeWordsAfter a' off sz = a' ∨
      MachineState.activeWordsAfter a' off sz = MachineState.activeWordsAfter a off sz := by
  unfold MachineState.activeWordsAfter
  split
  · exact .inl rfl
  · simp only []
    generalize (off + sz - 1) / 32 + 1 = w
    show max a' w = a' ∨ max a' w = max a w
    omega

theorem delta_mono {a a' : Nat} (h : a ≤ a') (off sz : Nat) :
    MachineState.memExpansionDelta a' off sz ≤ MachineState.memExpansionDelta a off sz := by
  unfold MachineState.memExpansionDelta
  have h1 := memCost_mono h
  rcases awAfter_cases h off sz with e | e <;> rw [e] <;> omega

theorem delta2_mono {a a' : Nat} (h : a ≤ a') (o1 s1 o2 s2 : Nat) :
    MachineState.memExpansionDelta2 a' o1 s1 o2 s2 ≤ MachineState.memExpansionDelta2 a o1 s1 o2 s2 := by
  have e : ∀ x, MachineState.memExpansionDelta2 x o1 s1 o2 s2 =
      MachineState.memExpansionDelta x o1 s1 +
        MachineState.memExpansionDelta (MachineState.activeWordsAfter x o1 s1) o2 s2 := by
    intro x
    unfold MachineState.memExpansionDelta2 MachineState.memExpansionDelta
    have h1 := memCost_mono (awAfter_ge x o1 s1)
    have h2 := memCost_mono (awAfter_ge (MachineState.activeWordsAfter x o1 s1) o2 s2)
    omega
  rw [e, e]
  exact Nat.add_le_add (delta_mono h _ _) (delta_mono (awAfter_mono h _ _) _ _)

theorem awAfter_lt {a off sz : Nat} (ha : a < 2 ^ 256) (ho : off < 2 ^ 256) (hs : sz < 2 ^ 256) :
    MachineState.activeWordsAfter a off sz < 2 ^ 256 := by
  unfold MachineState.activeWordsAfter
  split
  · exact ha
  · exact Nat.max_lt.2 ⟨ha, by omega⟩

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 256) : (UInt256.ofNat n).toNat = n := by
  rw [UInt256.toNat_ofNat']; exact Nat.mod_eq_of_lt h

theorem lt256 (x : UInt256) : x.toNat < 2 ^ 256 := UInt256.toNat_lt x

theorem aw_mono {s : State} {e : Ext} (h : s.activeWords.toNat ≤ e.aw.toNat) (off : UInt256) {sz : Nat}
    (hs : sz < 2 ^ 256) : (s.activeWordsAfterUInt256 off.toNat sz).toNat ≤
      ((e.put s).activeWordsAfterUInt256 off.toNat sz).toNat := by
  simp only [State.activeWordsAfterUInt256, Ext.put]
  rw [toNat_ofNat_lt (awAfter_lt (lt256 _) (lt256 _) hs),
    toNat_ofNat_lt (awAfter_lt (lt256 _) (lt256 _) hs)]
  exact awAfter_mono h _ _

theorem aw2_mono {s : State} {e : Ext} (h : s.activeWords.toNat ≤ e.aw.toNat) (a b c d : UInt256) :
    (s.activeWordsAfterUInt256_2 a.toNat b.toNat c.toNat d.toNat).toNat ≤
      ((e.put s).activeWordsAfterUInt256_2 a.toNat b.toNat c.toNat d.toNat).toNat := by
  simp only [State.activeWordsAfterUInt256_2, Ext.put]
  rw [toNat_ofNat_lt (awAfter_lt (awAfter_lt (lt256 _) (lt256 _) (lt256 _)) (lt256 _) (lt256 _)),
    toNat_ofNat_lt (awAfter_lt (awAfter_lt (lt256 _) (lt256 _) (lt256 _)) (lt256 _) (lt256 _))]
  exact awAfter_mono (awAfter_mono h _ _) _ _

/-- Operations that read what may differ. -/
def readsExt : EffInstr → Bool
  | .base (.env .RETURNDATASIZE) => true
  | .mem .CODECOPY => true
  | .tag _ => true
  | _ => false

theorem MemOp.costAt_put {m : MemOp} {s : State} {e : Ext} (vals : List UInt256)
    (h : s.activeWords.toNat ≤ e.aw.toNat) : m.costAt vals (e.put s) ≤ m.costAt vals s := by
  cases m <;> rcases vals with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;>
    first
    | exact Nat.le_refl _
    | exact Nat.add_le_add_left (delta_mono h _ _) _
    | exact Nat.add_le_add_right (Nat.add_le_add_left (delta_mono h _ _) _) _
    | exact Nat.add_le_add_right (Nat.add_le_add_left (delta2_mono h _ _ _ _) _) _

set_option maxHeartbeats 1000000 in
theorem MemOp.apply_put {m : MemOp} {s : State} {e : Ext} (vals : List UInt256)
    (hm : readsExt (.mem m) = false) (h : s.activeWords.toNat ≤ e.aw.toNat) :
    ∃ aw, m.apply vals (e.put s) = ((m.apply vals s).1, { e with aw := aw }.put (m.apply vals s).2) ∧
      (m.apply vals s).2.activeWords.toNat ≤ aw.toNat := by
  cases m with
  | MLOAD =>
    rcases vals with _ | ⟨a, l⟩
    · exact ⟨e.aw, rfl, h⟩
    · exact ⟨(e.put s).activeWordsAfterUInt256 a.toNat 32, rfl, aw_mono h _ (by decide)⟩
  | MSTORE =>
    rcases vals with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact ⟨e.aw, rfl, h⟩
    · exact ⟨e.aw, rfl, h⟩
    · exact ⟨(e.put s).activeWordsAfterUInt256 a.toNat 32, rfl, aw_mono h _ (by decide)⟩
  | MSTORE8 =>
    rcases vals with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact ⟨e.aw, rfl, h⟩
    · exact ⟨e.aw, rfl, h⟩
    · exact ⟨(e.put s).activeWordsAfterUInt256 a.toNat 1, rfl, aw_mono h _ (by decide)⟩
  | SLOAD =>
    rcases vals with _ | ⟨a, l⟩
    · exact ⟨e.aw, rfl, h⟩
    · exact ⟨_, rfl, h⟩
  | SSTORE =>
    rcases vals with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact ⟨e.aw, rfl, h⟩
    · exact ⟨e.aw, rfl, h⟩
    · exact ⟨_, rfl, h⟩
  | TLOAD =>
    rcases vals with _ | ⟨a, l⟩
    · exact ⟨e.aw, rfl, h⟩
    · exact ⟨_, rfl, h⟩
  | TSTORE =>
    rcases vals with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact ⟨e.aw, rfl, h⟩
    · exact ⟨e.aw, rfl, h⟩
    · exact ⟨_, rfl, h⟩
  | KECCAK256 =>
    rcases vals with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact ⟨e.aw, rfl, h⟩
    · exact ⟨e.aw, rfl, h⟩
    · exact ⟨(e.put s).activeWordsAfterUInt256 a.toNat b.toNat, rfl, aw_mono h _ (lt256 _)⟩
  | CALLDATACOPY =>
    rcases vals with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · exact ⟨e.aw, rfl, h⟩
    · exact ⟨e.aw, rfl, h⟩
    · exact ⟨e.aw, rfl, h⟩
    · exact ⟨(e.put s).activeWordsAfterUInt256 a.toNat c.toNat, rfl, aw_mono h _ (lt256 _)⟩
  | CODECOPY => simp [readsExt] at hm
  | MCOPY =>
    rcases vals with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · exact ⟨e.aw, rfl, h⟩
    · exact ⟨e.aw, rfl, h⟩
    · exact ⟨e.aw, rfl, h⟩
    · exact ⟨(e.put s).activeWordsAfterUInt256_2 a.toNat c.toNat b.toNat c.toNat, rfl, aw2_mono h _ _ _ _⟩
  | LOG n =>
    rcases vals with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact ⟨e.aw, rfl, h⟩
    · exact ⟨e.aw, rfl, h⟩
    · exact ⟨(e.put s).activeWordsAfterUInt256 a.toNat b.toNat, rfl, aw_mono h _ (lt256 _)⟩

theorem MemOp.guard_put {m : MemOp} {s : State} {e : Ext} (g : Nat) :
    m.guard (e.put s) g = m.guard s g := by cases m <;> rfl

theorem EnvOp.eval_put {o : EnvOp} {s : State} {e : Ext} (l : List UInt256) (h : o ≠ .RETURNDATASIZE) :
    o.eval (e.put s) l = o.eval s l := by
  cases o <;> first | contradiction | (rcases l with _ | ⟨a, l⟩ <;> rfl)

/-- The effect of an instruction that does not read what differs: the same, with at least as much
    gas to spare. -/
theorem effect_put {x : EffInstr} {s s1 : State} {e : Ext} {d : Nat} (hx : readsExt x = false)
    (haw : s.activeWords.toNat ≤ e.aw.toNat) (hg : s.gasAvailable + d ≤ e.gas)
    (h : x.effect s.fork s = some s1) :
    ∃ aw g, x.effect s.fork (e.put s) = some ({ e with aw := aw, gas := g }.put s1) ∧
      s1.activeWords.toNat ≤ aw.toNat ∧ s1.gasAvailable + d ≤ g := by
  cases x with
  | base i =>
    simp only [EffInstr.effect] at h ⊢
    split at h <;> try contradiction
    next stk hi =>
    split at h <;> try contradiction
    next hc =>
    simp only [Option.some.injEq] at h; subst h
    have hi' : i.exec s.fork (e.put s) (e.put s).stack = some stk := by
      rw [← hi]
      unfold Instr.exec
      cases i with
      | env o =>
        have ho : o ≠ .RETURNDATASIZE := by rintro rfl; simp [readsExt] at hx
        show (if _ then (if _ then some ((o.eval (e.put s) s.stack) :: _) else none).bind _ else none) = _
        rw [EnvOp.eval_put _ ho]; rfl
      | _ => rfl
    have hgas : (e.put s).gasAvailable = e.gas := rfl
    simp only [hi', hgas]
    rw [if_pos (by omega)]
    exact ⟨e.aw, e.gas - i.cost s.fork, rfl, haw, by omega⟩
  | mem m =>
    simp only [EffInstr.effect, MemOp.exec_eq] at h ⊢
    generalize (if m.pushes = true then 1 else 0) = np at h ⊢
    generalize hv : s.stack.take m.arity = vals at h
    split at h <;> try contradiction
    next hc =>
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨c1, c2, c3, c4⟩ := hc
    obtain ⟨aw, ha, hle⟩ := MemOp.apply_put (m := m) (e := e) vals hx haw
    have hcost := MemOp.costAt_put (m := m) (e := e) vals haw
    have hst : (e.put s).stack = s.stack := rfl
    have hgas : (e.put s).gasAvailable = e.gas := rfl
    rw [hst, hv, hgas, ha, MemOp.guard_put, if_pos ⟨c1, c2, by omega, MemOp.guard_mono m s (by omega) c4⟩]
    exact ⟨aw, e.gas - m.costAt vals (e.put s), rfl, hle, by first | omega | (simp only; omega)⟩
  | tag _ => simp [readsExt] at hx

end EvmOpt
