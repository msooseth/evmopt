import EvmOpt.Check

namespace EvmOpt
open EvmSemantics EvmSemantics.EVM

theorem StackBlock.run_append (f : Fork) (σ : State) (p q : StackBlock) (stk : List UInt256) :
    StackBlock.run f σ (p ++ q) stk = (StackBlock.run f σ p stk).bind (StackBlock.run f σ q) := by
  induction p generalizing stk with
  | nil => simp [StackBlock.run]
  | cons i p ih =>
    simp only [List.cons_append, StackBlock.run]
    cases i.exec f σ stk <;> simp [ih]

theorem StackBlock.cost_append (f : Fork) (p q : StackBlock) : StackBlock.cost f (p ++ q) = StackBlock.cost f p + StackBlock.cost f q := by
  induction p with
  | nil => simp [StackBlock.cost]
  | cons i p ih => simp [StackBlock.cost, ih, Nat.add_assoc]

theorem StackBlock.run_length_le {f : Fork} {σ : State} {b : StackBlock} {stk r : List UInt256}
    (h : StackBlock.run f σ b stk = some r) (hl : stk.length ≤ 1024) : r.length ≤ 1024 := by
  induction b generalizing stk with
  | nil => simp [StackBlock.run] at h; subst h; exact hl
  | cons i b ih =>
    simp only [StackBlock.run, Option.bind_eq_some_iff] at h
    obtain ⟨m, hm, hr⟩ := h
    exact ih hr (Instr.exec_eq_some.1 hm).2.2

/-- A local rewrite proposal at the head of a block: replace the first `k` instructions. -/
abbrev Rule := Fork → StackBlock → Option (Nat × StackBlock)

/-- One left-to-right pass; each proposal is kept only if `StackBlock.check` accepts the window. -/
def pass (f : Fork) (rule : Rule) (b : StackBlock) : StackBlock :=
  match b with
  | [] => []
  | i :: rest =>
    match rule f (i :: rest) with
    | some (k, w') =>
      if 0 < k ∧ StackBlock.check f ((i :: rest).take k) w' then w' ++ pass f rule ((i :: rest).drop k)
      else i :: pass f rule rest
    | none => i :: pass f rule rest
termination_by b.length
decreasing_by all_goals simp_wf; all_goals omega

theorem pass_sound (f : Fork) (σ : State) (rule : Rule) (b : StackBlock) : ∀ {stk r : List UInt256},
    stk.length ≤ 1024 → StackBlock.run f σ b stk = some r →
    StackBlock.run f σ (pass f rule b) stk = some r ∧ StackBlock.cost f (pass f rule b) ≤ StackBlock.cost f b := by
  induction b using pass.induct (f := f) (rule := rule) with
  | case1 => intro stk r _ h; simpa [pass] using h
  | case2 i rest k w' hrule hk ih =>
    intro stk r hl h
    rw [pass, hrule]
    simp only [if_pos hk]
    have hsplit : i :: rest = (i :: rest).take k ++ (i :: rest).drop k := (List.take_append_drop _ _).symm
    rw [hsplit, StackBlock.run_append] at h
    obtain ⟨mid, hmid, hrest⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hw, hcw⟩ := StackBlock.check_sound hk.2 hl hmid
    have hml : mid.length ≤ 1024 := StackBlock.run_length_le hmid hl
    obtain ⟨h1, h2⟩ := ih hml hrest
    refine ⟨by rw [StackBlock.run_append, hw, Option.bind_some, h1], ?_⟩
    rw [StackBlock.cost_append]
    conv => rhs; rw [hsplit, StackBlock.cost_append]
    omega
  | case3 i rest k w' hrule hk ih =>
    intro stk r hl h
    rw [pass, hrule]
    simp only [if_neg hk]
    simp only [StackBlock.run, Option.bind_eq_some_iff] at h
    obtain ⟨m, hm, hr⟩ := h
    obtain ⟨h1, h2⟩ := ih (Instr.exec_eq_some.1 hm).2.2 hr
    exact ⟨by simp [StackBlock.run, hm, h1], by simp only [StackBlock.cost]; omega⟩
  | case4 i rest hrule ih =>
    intro stk r hl h
    rw [pass, hrule]
    simp only [StackBlock.run, Option.bind_eq_some_iff] at h
    obtain ⟨m, hm, hr⟩ := h
    obtain ⟨h1, h2⟩ := ih (Instr.exec_eq_some.1 hm).2.2 hr
    exact ⟨by simp [StackBlock.run, hm, h1], by simp only [StackBlock.cost]; omega⟩

def passes (f : Fork) (rule : Rule) : Nat → StackBlock → StackBlock
  | 0, b => b
  | n + 1, b => passes f rule n (pass f rule b)

theorem passes_sound (f : Fork) (σ : State) (rule : Rule) (n : Nat) (b : StackBlock)
    {stk r : List UInt256} (hl : stk.length ≤ 1024) (h : StackBlock.run f σ b stk = some r) :
    StackBlock.run f σ (passes f rule n b) stk = some r ∧ StackBlock.cost f (passes f rule n b) ≤ StackBlock.cost f b := by
  induction n generalizing b with
  | zero => exact ⟨h, Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := pass_sound f σ rule b hl h
    obtain ⟨h3, h4⟩ := ih _ h1
    exact ⟨h3, by simp only [passes]; omega⟩

end EvmOpt
