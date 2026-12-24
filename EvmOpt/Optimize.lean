import EvmOpt.EffSearch

/-! The effect-block optimiser: untrusted stages, each result kept only if `EffBlock.check`
    accepts it, and its end-to-end soundness proof. -/

namespace EvmOpt
open EvmSemantics EvmSemantics.EVM

/-- Keep `c` only if `EffBlock.check` accepts it and it scores better (gas + 3·bytes). -/
def EffBlock.tryCand (f : Fork) (b c : EffBlock) : EffBlock :=
  if EffBlock.check f b c && decide (EffBlock.score f c < EffBlock.score f b) then c else b

/-- With tags assembled by `ρ`, `b` reaches from `s0` the frame the original reached (`s1`)
    except pc, with no less gas. -/
def Good (f : Fork) (ρ : Nat → List UInt8) (s0 s1 : State) (b : EffBlock) : Prop :=
  ∃ s2, EffBlock.run f (assemble ρ b) s0 = some s2 ∧
    s2 = { s1 with gasAvailable := s2.gasAvailable, pc := s2.pc } ∧
    s1.gasAvailable ≤ s2.gasAvailable

def TagsFit (ρ : Nat → List UInt8) : Prop := ∀ k, 1 ≤ (ρ k).length ∧ (ρ k).length ≤ 32

theorem good_refl {f : Fork} {ρ : Nat → List UInt8} {b : EffBlock} {s0 s1 : State}
    (h : EffBlock.run f (assemble ρ b) s0 = some s1) : Good f ρ s0 s1 b := ⟨s1, h, rfl, Nat.le_refl
        _⟩

theorem EffBlock.tryCand_good {f : Fork} {ρ : Nat → List UInt8} {s0 s1 : State} {b : EffBlock}
    (hρ : TagsFit ρ) (hl : s0.stack.length ≤ 1024) (hg : Good f ρ s0 s1 b)
    (c : EffBlock) : Good f ρ s0 s1 (EffBlock.tryCand f b c) := by
  obtain ⟨s2, h2, e2, g2⟩ := hg
  unfold EffBlock.tryCand
  split
  · next hc =>
    simp only [Bool.and_eq_true] at hc
    obtain ⟨s3, h3, e3, g3⟩ := EffBlock.check_sound_tags ρ hρ hc.1 hl h2
    exact ⟨s3, h3, by rw [e3, e2], by omega⟩
  · exact ⟨s2, h2, e2, g2⟩

def tryOpt (f : Fork) (o : Option EffBlock) (b : EffBlock) : EffBlock :=
  match o with
  | some c => EffBlock.tryCand f b c
  | none => b

theorem tryOpt_good {f : Fork} {ρ : Nat → List UInt8} {s0 s1 : State} {b : EffBlock}
    (hρ : TagsFit ρ) (hl : s0.stack.length ≤ 1024) (hg : Good f ρ s0 s1 b) (o : Option EffBlock) :
    Good f ρ s0 s1 (tryOpt f o b) := by
  unfold tryOpt; split
  · exact EffBlock.tryCand_good hρ hl hg _
  · exact hg

/-- Exact search on sliding windows of a long block; each improvement is validated on the
    whole block by `EffBlock.check`. -/
def windowOpt (f : Fork) (b : EffBlock) (w : Nat := 8) (step : Nat := 4) : EffBlock := Id.run do
  let mut cur := b
  let mut i := 0
  while i + 2 < cur.length do
    let win := (cur.drop i).take w
    match EffBlock.search f win 1500 with
    | some c =>
      let cand := cur.take i ++ c ++ cur.drop (i + win.length)
      let next := EffBlock.tryCand f cur cand
      if next != cur then cur := next
    | none => pure ()
    i := i + step
  return cur

/-- Each stack segment between effects optimised on its own, its interface fixed: the
    cheaper of greedy and (on short segments) search. -/
def segOpt (f : Fork) (b : EffBlock) : EffBlock :=
  (segments (toSentinel b)).flatMap fun
    | .inr m => [.mem m]
    | .inl seg =>
      let s := fromSentinel (seg.map .base)
      let sr := if s.length ≤ 12 then EffBlock.search f s else none
      let best := match EffBlock.greedy f s, sr with
        | some x, some y => some (if EffBlock.score f y < EffBlock.score f x then y else x)
        | x, none => x
        | none, y => y
      tryOpt f best s

def searchStage (f : Fork) (b b2 : EffBlock) : EffBlock :=
  if b.any (fun x => x matches .mem _ || x matches .tag _) && b2.length ≤ 24 then
    tryOpt f (EffBlock.search f b2) b2
  else b2

def smallWindows (f : Fork) (b : EffBlock) : EffBlock :=
  if b.length ≥ 5 then EffBlock.tryCand f b (windowOpt f b 5 1) else b

/-- Long blocks: 8-wide windows; then 5-wide windows at every position, which find in-place
    updates (`PUSH c DUPk op SWAPk POP` → `SWAPk' PUSH c op SWAPk'`) that whole-block search
    misses on deep stacks. -/
def windowStage (f : Fork) (b3 : EffBlock) : EffBlock :=
  smallWindows f (if b3.length > 12 then EffBlock.tryCand f b3 (windowOpt f b3) else b3)

/-- Largest term tree the block's lift builds. Terms are trees, so `DUP1 ADD` repeated `n`
    times builds `2^n` nodes; normalising and comparing them is exponential. -/
def maxTermSize (b : EffBlock) : Nat := Id.run do
  let mut stk : List Nat := []
  let mut mx := 1
  for x in b do
    let need := match x with
      | .base i => i.need
      | .mem m => m.arity
      | .tag _ => 0
    stk := stk ++ List.replicate (need - stk.length) 1
    stk := match x with
      | .base (.push _) | .tag _ => 1 :: stk
      | .base (.dup n) => stk.getD n.val 1 :: stk
      | .base (.swap n) => (stk.exchange 0 (n.val + 1)).getD stk
      | .base .pop => stk.tail
      | .base (.op o) => (1 + (stk.take o.arity).sum) :: stk.drop o.arity
      | .base (.env e) => (1 + (stk.take e.arity).sum) :: stk.drop e.arity
      | .mem m => (if m.pushes then [1] else []) ++ stk.drop m.arity
    mx := max mx (stk.head?.getD 1)
  return mx

def termSizeLimit : Nat := 4096

def optimizeCore (f : Fork) (b : EffBlock) : EffBlock :=
  let b1 := EffBlock.tryCand f b (segOpt f b)
  let b2 := tryOpt f (EffBlock.greedy f b1) b1
  windowStage f (searchStage f b b2)

/-- Pieces ending at each gas-dependent effect (SSTORE). -/
def splitGasDep (b : EffBlock) : List EffBlock :=
  let r := b.foldl (fun (acc : List EffBlock × EffBlock) x => match x with
    | .mem m => if m.gasDep then (acc.1 ++ [acc.2 ++ [x]], []) else (acc.1, acc.2 ++ [x])
    | _ => (acc.1, acc.2 ++ [x])) ([], [])
  if r.2.isEmpty then r.1 else r.1 ++ [r.2]

def MemOp.isCopyOrLog : MemOp → Bool
  | .CALLDATACOPY | .CODECOPY | .MCOPY | .LOG _ => true
  | _ => false

/-- Copies and logs as pieces of their own, and the code between them. -/
def splitCopyLog (b : EffBlock) : List EffBlock :=
  let r := b.foldl (fun (acc : List EffBlock × EffBlock) x => match x with
    | .mem m => if m.isCopyOrLog then (acc.1 ++ [acc.2, [x]], []) else (acc.1, acc.2 ++ [x])
    | _ => (acc.1, acc.2 ++ [x])) ([], [])
  (r.1 ++ [r.2]).filter (!·.isEmpty)

/-- `b` with each piece optimised by `g`, if that is accepted. -/
def onPieces (f : Fork) (g : EffBlock → EffBlock) (ps : List EffBlock) (b : EffBlock) : EffBlock :=
  if ps.length > 1 then EffBlock.tryCand f b (ps.flatMap g) else b

/-- The schedulers emit an effect only when something needs it, so a store comes after all
    the stack work and the candidate fails `gasOk`; the pieces between stores are first
    optimised on their own. -/
def optimizeRun (f : Fork) (b : EffBlock) : EffBlock :=
  optimizeCore f (onPieces f (optimizeCore f) (splitGasDep b) b)

/-- The searches are bounded and do worse on longer blocks, so the code between copies and
    logs is optimised first, then the whole block. -/
def EffBlock.optimize (f : Fork) (b : EffBlock) : EffBlock :=
  if maxTermSize b > termSizeLimit then b else
  let ps := splitCopyLog b
  if ps.length > 1 then optimizeCore f (onPieces f (optimizeRun f) ps b) else optimizeRun f b

theorem searchStage_good {f : Fork} {ρ : Nat → List UInt8} {s0 s1 : State} {b b2 : EffBlock}
    (hρ : TagsFit ρ) (hl : s0.stack.length ≤ 1024) (hg : Good f ρ s0 s1 b2) :
    Good f ρ s0 s1 (searchStage f b b2) := by
  unfold searchStage; split
  · exact tryOpt_good hρ hl hg _
  · exact hg

theorem windowStage_good {f : Fork} {ρ : Nat → List UInt8} {s0 s1 : State} {b3 : EffBlock}
    (hρ : TagsFit ρ) (hl : s0.stack.length ≤ 1024) (hg : Good f ρ s0 s1 b3) :
    Good f ρ s0 s1 (windowStage f b3) := by
  have h4 : Good f ρ s0 s1 (if b3.length > 12 then EffBlock.tryCand f b3 (windowOpt f b3) else
      b3) := by
    split
    · exact EffBlock.tryCand_good hρ hl hg _
    · exact hg
  unfold windowStage
  generalize (if b3.length > 12 then EffBlock.tryCand f b3 (windowOpt f b3) else b3) = b4 at h4 ⊢
  unfold smallWindows; split
  · exact EffBlock.tryCand_good hρ hl h4 _
  · exact h4

theorem optimizeCore_good {f : Fork} {ρ : Nat → List UInt8} {b : EffBlock} {s0 s1 : State}
    (hρ : TagsFit ρ) (hl : s0.stack.length ≤ 1024) (hg : Good f ρ s0 s1 b) :
    Good f ρ s0 s1 (optimizeCore f b) := by
  unfold optimizeCore
  have h1 := EffBlock.tryCand_good hρ hl hg (segOpt f b)
  have h2 := tryOpt_good hρ hl h1 (EffBlock.greedy f (EffBlock.tryCand f b (segOpt f b)))
  exact windowStage_good hρ hl (searchStage_good hρ hl h2)

theorem onPieces_good {f : Fork} {ρ : Nat → List UInt8} {b : EffBlock} {s0 s1 : State}
    (hρ : TagsFit ρ) (hl : s0.stack.length ≤ 1024) (hg : Good f ρ s0 s1 b)
    (g : EffBlock → EffBlock) (ps : List EffBlock) : Good f ρ s0 s1 (onPieces f g ps b) := by
  unfold onPieces; split
  · exact EffBlock.tryCand_good hρ hl hg _
  · exact hg

/-- **Optimiser soundness.** For every tag assignment, if the assembled original runs from
    `s0` to `s1`, the assembled optimised block reaches `s1` except pc, with no less gas. -/
theorem EffBlock.optimize_sound {f : Fork} {ρ : Nat → List UInt8} {b : EffBlock} {s0 s1 : State}
    (hρ : TagsFit ρ) (hl : s0.stack.length ≤ 1024)
    (h : EffBlock.run f (assemble ρ b) s0 = some s1) : Good f ρ s0 s1 (EffBlock.optimize f b) := by
  unfold EffBlock.optimize optimizeRun
  dsimp only
  split
  · exact good_refl h
  split <;> exact optimizeCore_good hρ hl (onPieces_good hρ hl (good_refl h) _ _)

/-- **End-to-end guarantee.** With the assembled optimised block in the code at `pc`, the
    specification steps to the frame the assembled original reaches, except `pc`, with at
    least as much gas left. -/
theorem EffBlock.optimize_spec {ρ : Nat → List UInt8} {b : EffBlock} {s s1 : State} (hρ : TagsFit ρ)
    (hready : Ready s)
    (hcode : CodeAt s.executionEnv.code s.pc.toNat (EffBlock.encode (assemble ρ (EffBlock.optimize
        s.fork b))))
    (hpc : s.pc.toNat + (EffBlock.encode (assemble ρ (EffBlock.optimize s.fork b))).length <
        UInt256.size)
    (hl : s.stack.length ≤ 1024) (h : EffBlock.run s.fork (assemble ρ b) s = some s1) :
    ∃ s2, Steps s s2 ∧ s2 = { s1 with gasAvailable := s2.gasAvailable, pc := s2.pc } ∧
      s1.gasAvailable ≤ s2.gasAvailable := by
  obtain ⟨s2, h2, heq, hg⟩ := EffBlock.optimize_sound hρ hl h
  exact ⟨s2, EffBlock.run_spec _ s s2 hready hcode hpc h2, heq, hg⟩

end EvmOpt
