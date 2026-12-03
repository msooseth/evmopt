import EvmOpt.Lift
import EvmOpt.Norm

namespace EvmOpt
open EvmSemantics EvmSemantics.EVM

/-- Translation validation: `b'` computes the same stack as `b` from every input on which
    `b` succeeds, at no higher gas. -/
def StackBlock.check (f : Fork) (b b' : StackBlock) : Bool :=
  match StackBlock.lift f b, StackBlock.lift f b' with
  | some S, some S' =>
    decide (S'.d ≤ S.d) && decide (S.slack + ((S.d : Int) - S'.d) ≤ S'.slack) &&
    decide (StackBlock.cost f b' ≤ StackBlock.cost f b) &&
    (S.ts.map norm == (S'.ts ++ vars S'.d (S.d - S'.d)).map norm)
  | _, _ => false

theorem conc_init (ρ : Ctx) : conc ρ SState.init = ρ.stk := by
  simp [conc, SState.init]

theorem StackBlock.run_eq_lift {f : Fork} {σ : State} {b : StackBlock} {stk : List UInt256} (hl : stk.length ≤ 1024) :
    StackBlock.run f σ b stk = match StackBlock.lift f b with
      | none => none
      | some S => if S.d ≤ stk.length ∧ (stk.length : Int) - S.d ≤ S.slack
                  then some (conc ⟨σ, stk, [], fun _ => 0⟩ S) else none := by
  have := StackBlock.srun_eq_run f ⟨σ, stk, [], fun _ => 0⟩ b SState.init (by simp [SState.init])
    (by simp [SState.init]; omega)
  rwa [conc_init] at this

theorem eval_eq_of_norm_eq {ρ : Ctx} {l1 l2 : List Term}
    (h : l1.map norm = l2.map norm) : l1.map (·.eval ρ) = l2.map (·.eval ρ) := by
  have e : ∀ l : List Term, l.map (·.eval ρ) = (l.map norm).map (·.eval ρ) := by
    intro l; simp [norm_eval]
  rw [e l1, e l2, h]

theorem StackBlock.check_sound {f : Fork} {σ : State} {b b' : StackBlock} {stk r : List UInt256}
    (hc : StackBlock.check f b b' = true) (hl : stk.length ≤ 1024) (hr : StackBlock.run f σ b stk = some r) :
    StackBlock.run f σ b' stk = some r ∧ StackBlock.cost f b' ≤ StackBlock.cost f b := by
  unfold StackBlock.check at hc
  split at hc <;> try contradiction
  next S S' hS hS' =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨hd, hsl⟩, hcost⟩, hts⟩ := hc
  rw [StackBlock.run_eq_lift hl, hS] at hr
  simp only at hr
  split at hr <;> try contradiction
  next hcond =>
  simp only [Option.some.injEq] at hr
  subst hr
  refine ⟨?_, hcost⟩
  rw [StackBlock.run_eq_lift hl, hS']
  simp only
  rw [if_pos ⟨by omega, by omega⟩]
  congr 1
  have hv := vars_eval ⟨σ, stk, [], fun _ => 0⟩ S'.d (S.d - S'.d) (by simp; omega)
  simp only [conc]
  have hdrop : stk.drop S'.d = (stk.drop S'.d).take (S.d - S'.d) ++ stk.drop S.d := by
    conv => lhs; rw [← List.take_append_drop (S.d - S'.d) (stk.drop S'.d)]
    rw [List.drop_drop]; congr 2; omega
  rw [hdrop, ← hv, ← List.append_assoc, ← List.map_append, eval_eq_of_norm_eq (ρ := ⟨σ, stk, [], fun _ => 0⟩) hts]

end EvmOpt
