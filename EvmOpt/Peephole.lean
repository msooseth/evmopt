import EvmOpt.MemLift

namespace EvmOpt
open EvmSemantics EvmSemantics.EVM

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

def passes (f : Fork) (rule : Rule) : Nat → StackBlock → StackBlock
  | 0, b => b
  | n + 1, b => passes f rule n (pass f rule b)

end EvmOpt
