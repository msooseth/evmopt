import EvmOpt.MemTags
import EvmOpt.Search

/-! Untrusted optimisation of effect blocks; every candidate goes through `EffBlock.check`. -/

namespace EvmOpt
open EvmSemantics EvmSemantics.EVM

def EffInstr.base? : EffInstr → Option Instr
  | .base i => some i
  | _ => none

def EffBlock.cost (f : Fork) (b : EffBlock) : Nat :=
  (b.map fun | .base i => i.cost f | .tag _ => tagCost | .mem _ => 0).sum

/-- Schedulers work on blocks where each tag is a sentinel PUSH3; any misuse of a sentinel
    (e.g. computing it instead of pushing it) is caught by `EffBlock.check` on the real blocks. -/
def sentinel (k : Nat) : List UInt8 := [0xfe, (k / 256 % 256).toUInt8, (k % 256).toUInt8]

def toSentinel (b : EffBlock) : EffBlock :=
  b.map fun | .tag k => .base (.push (sentinel k)) | x => x

def fromSentinel (b : EffBlock) : EffBlock :=
  b.map fun
    | .base (.push [0xfe, h, l]) => .tag (h.toNat * 256 + l.toNat)
    | x => x
def EffBlock.size (b : EffBlock) : Nat := (EffBlock.encode b).length
def EffBlock.score (f : Fork) (b : EffBlock) : Nat := EffBlock.cost f b + 3 * EffBlock.size b

/-- Split at effects: stack-only segments and the effects between them. -/
def segments : EffBlock → List (Sum StackBlock MemOp)
  | [] => []
  | .mem m :: b => .inr m :: segments b
  | .tag _ :: b => segments b
  | .base i :: b =>
    match segments b with
    | .inl seg :: rest => .inl (i :: seg) :: rest
    | rest => .inl [i] :: rest

/-- Optimise each stack-only segment on its own (its interface stays fixed). -/
def segOpt (f : Fork) (b : EffBlock) : EffBlock :=
  fromSentinel <| (segments (toSentinel b)).flatMap fun
    | .inl seg => (StackBlock.optimize f seg).map .base
    | .inr m => [.mem m]

/-- Greedy lowering that emits the effects in their original order. -/
def EffBlock.greedyWith (pre bottom reserve : Bool) (f : Fork) (b0 : EffBlock) : Option EffBlock := do
  let b := toSentinel b0
  let X ← EffBlock.lift f b
  let goal := X.S.ts.map norm
  let effs := (X.E.map fun e => (e.1, e.2.map norm)).toArray
  let all := goal ++ effs.toList.flatMap (·.2)
  let distinct := (all.flatMap Term.subterms).eraseDups
  let d0 : Demand := all.foldl (fun d t => d.insert t (d.get t + 1)) {}
  let demand := (distinct.filter fun t => t.instr.isSome).foldl
    (fun d t => t.args.foldl (fun d a => d.insert a (d.get a + 1)) d) d0
  let init := (List.range X.S.d).map Term.var
  let (init, pre0) := if pre then preclean init demand else (init, [])
  -- emit effects `k .. upto-1` in order
  let flush := fun (upto : Nat) (st : List Term × List EffInstr × Demand × Nat) => do
    let mut (c, pr, dd, k) := st
    while k < upto do
      let (m, args) := effs[k]!
      let (c', p', dd', _) ← args.reverse.foldlM (fun (c, pr, dd, first) a => do
        let (c', p', dd') ← emit f a c dd (if first then .first else .later)
        return (c', pr ++ p', dd', false)) (c, [], dd, true)
      c := (if m.pushes then [Term.eff k] else []) ++ c'.drop m.arity
      pr := pr ++ p'.map EffInstr.base ++ [EffInstr.mem m]
      dd := dd'
      k := k + 1
    return (c, pr, dd, k)
  -- goal deepest first; an effect is emitted just before the first term that needs it
  let keep := if bottom then commonBottom init goal else 0
  let st ← (goal.take (goal.length - keep)).reverse.foldlM (fun st t =>
      if !bottom && st.1.contains t then some st else do
      let (c, pr, dd, k) ← flush t.effBound st
      let (c', p', dd') ← emit f t c dd (if reserve then .top else .topKeep)
      return (c', pr ++ p'.map EffInstr.base, dd', k)) (init, [], demand, 0)
  let (cur, prog, _, _) ← flush effs.size st
  let fix ← shuffle cur goal
  return fromSentinel (pre0.map EffInstr.base ++ prog ++ fix.map EffInstr.base)

def EffBlock.greedy (f : Fork) (b : EffBlock) : Option EffBlock :=
  [false, true].flatMap (fun p => [false, true].flatMap fun q => [(p, q, false), (p, q, true)])
  |>.foldl (fun best (pre, bot, res) =>
    match (EffBlock.greedyWith pre bot res f b).filter (EffBlock.check f b ·), best with
    | some c, some x => if EffBlock.score f c < EffBlock.score f x then some c else some x
    | some c, none => some c
    | none, x => x) none

/-- Cheapest-first search for effect blocks: effects only in their original order and only on
    arguments equal (after normalisation) to the original's. -/
def EffBlock.search (f : Fork) (b0 : EffBlock) (maxNodes : Nat := 5000) : Option EffBlock := Id.run do
  let b := toSentinel b0
  let some X := EffBlock.lift f b | return none
  let target := X.S.ts.map norm
  let effs := (normE X.E).toArray
  let all := target ++ effs.toList.flatMap (·.2)
  let subs : Std.HashMap Term Unit := (all.flatMap Term.subterms).foldl (fun m t => m.insert t ()) {}
  let consts := (all.flatMap Term.subterms).filterMap fun | .const v => some v | _ => none
  let ops := ((all.flatMap Term.subterms).filterMap Term.op?).eraseDups
  let envs := ((all.flatMap Term.subterms).filterMap fun
    | .env0 e | .env1 e _ => some e | _ => none).eraseDups
  let pushes := (consts.eraseDups.map (pushOf f)).filter (·.static f)
  let budget := EffBlock.cost f b
  let sizeBudget := EffBlock.size b
  let moves (T : EffSState) : List EffInstr :=
    let avail := T.S.ts.length + (X.S.d - T.S.d)
    (((List.range 16).filterMap fun n =>
      if h : n < 16 then if n < avail then some (Instr.dup ⟨n, h⟩) else none else none) ++
    ((List.range 16).filterMap fun n =>
      if h : n < 16 then if n + 1 < avail then some (Instr.swap ⟨n, h⟩) else none else none) ++
    (if 0 < avail then [Instr.pop] else []) ++ pushes ++
    (ops.filterMap fun o => if o.arity ≤ avail then some (Instr.op o) else none) ++
    (envs.filterMap fun e => if e.arity ≤ avail then some (Instr.env e) else none)).map .base ++
    (match effs[T.E.length]? with
     | some (m, _) => if m.arity ≤ avail then [.mem m] else []
     | none => [])
  let useful (x : EffInstr) (T : EffSState) : Bool :=
    match x with
    | .base (.op _) | .base (.env _) => match T.S.ts.head? with
      | some t => subs.contains t
      | none => false
    | .mem _ => (T.E.getLast?.map fun e => (e.1, e.2.map norm)) == effs[T.E.length - 1]?
    | _ => true
  let mut frontier : Std.TreeMap Nat (List (EffSState × List EffInstr × Nat)) :=
    Std.TreeMap.empty.insert 0 [(EffSState.init, [], 0)]
  let mut seen : Std.HashMap (List Term × Nat × Nat) Nat := {}
  let mut nodes := 0
  while nodes < maxNodes do
    let some (g, bucket) := frontier.minEntry? | return none
    match bucket with
    | [] => frontier := frontier.erase g
    | (T, prog, sz) :: rest =>
      frontier := frontier.insert g rest
      nodes := nodes + 1
      if T.E.length == effs.size && reaches X.S T.S then
        let cand := prog.reverse
        return if EffBlock.cost f cand < budget then some (fromSentinel cand) else none
      if prog.length ≥ b.length + 2 then continue
      for x in moves T do
        let g' := g + (match x with | .base i => i.cost f | _ => 0)
        let sz' := sz + x.size
        if g' ≥ budget || sz' > sizeBudget + (budget - g') / 3 then continue
        let some T1 := EffInstr.sstep f x T | continue
        let T' := { T1 with S := normState T1.S }
        if T'.S.d > X.S.d || !useful x T' then continue
        let key := (T'.S.ts, T'.S.d, T'.E.length)
        if (seen.get? key).any (· ≤ g') then continue
        seen := seen.insert key g'
        frontier := frontier.insert g' ((T', x :: prog, sz') :: (frontier.getD g' []))
  return none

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
    (h : EffBlock.run f (assemble ρ b) s0 = some s1) : Good f ρ s0 s1 b := ⟨s1, h, rfl, Nat.le_refl _⟩

theorem EffBlock.tryCand_good {f : Fork} {ρ : Nat → List UInt8} {s0 s1 : State} {b : EffBlock} (hρ : TagsFit ρ)
    (hl : s0.stack.length ≤ 1024) (hg : Good f ρ s0 s1 b) (c : EffBlock) :
    Good f ρ s0 s1 (EffBlock.tryCand f b c) := by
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

/-- The schedulers emit an effect only when something needs it, so a store comes after all
    the stack work and the candidate fails `gasOk`; the pieces between stores are first
    optimised on their own. -/
def EffBlock.optimize (f : Fork) (b : EffBlock) : EffBlock :=
  if maxTermSize b > termSizeLimit then b else
  let ps := splitGasDep b
  optimizeCore f (if ps.length > 1 then EffBlock.tryCand f b (ps.flatMap (optimizeCore f)) else b)

theorem searchStage_good {f : Fork} {ρ : Nat → List UInt8} {s0 s1 : State} {b b2 : EffBlock}
    (hρ : TagsFit ρ) (hl : s0.stack.length ≤ 1024) (hg : Good f ρ s0 s1 b2) :
    Good f ρ s0 s1 (searchStage f b b2) := by
  unfold searchStage; split
  · exact tryOpt_good hρ hl hg _
  · exact hg

theorem windowStage_good {f : Fork} {ρ : Nat → List UInt8} {s0 s1 : State} {b3 : EffBlock}
    (hρ : TagsFit ρ) (hl : s0.stack.length ≤ 1024) (hg : Good f ρ s0 s1 b3) :
    Good f ρ s0 s1 (windowStage f b3) := by
  have h4 : Good f ρ s0 s1 (if b3.length > 12 then EffBlock.tryCand f b3 (windowOpt f b3) else b3) := by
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

/-- **Optimiser soundness.** For every tag assignment, if the assembled original runs from
    `s0` to `s1`, the assembled optimised block reaches `s1` except pc, with no less gas. -/
theorem EffBlock.optimize_sound {f : Fork} {ρ : Nat → List UInt8} {b : EffBlock} {s0 s1 : State}
    (hρ : TagsFit ρ) (hl : s0.stack.length ≤ 1024) (h : EffBlock.run f (assemble ρ b) s0 = some s1) :
    Good f ρ s0 s1 (EffBlock.optimize f b) := by
  unfold EffBlock.optimize
  split
  · exact good_refl h
  have h0 : Good f ρ s0 s1 (let ps := splitGasDep b
      if ps.length > 1 then EffBlock.tryCand f b (ps.flatMap (optimizeCore f)) else b) := by
    dsimp only; split
    · exact EffBlock.tryCand_good hρ hl (good_refl h) _
    · exact good_refl h
  dsimp only at h0 ⊢
  generalize (if (splitGasDep b).length > 1 then
    EffBlock.tryCand f b ((splitGasDep b).flatMap (optimizeCore f)) else b) = b0 at h0 ⊢
  exact optimizeCore_good hρ hl h0


/-- **End-to-end guarantee.** With the assembled optimised block in the code at `pc`, the
    specification steps to the frame the assembled original reaches, except `pc`, with at
    least as much gas left. -/
theorem EffBlock.optimize_spec {ρ : Nat → List UInt8} {b : EffBlock} {s s1 : State} (hρ : TagsFit ρ)
    (hready : Ready s)
    (hcode : CodeAt s.executionEnv.code s.pc.toNat (EffBlock.encode (assemble ρ (EffBlock.optimize s.fork b))))
    (hpc : s.pc.toNat + (EffBlock.encode (assemble ρ (EffBlock.optimize s.fork b))).length < UInt256.size)
    (hl : s.stack.length ≤ 1024) (h : EffBlock.run s.fork (assemble ρ b) s = some s1) :
    ∃ s2, Steps s s2 ∧ s2 = { s1 with gasAvailable := s2.gasAvailable, pc := s2.pc } ∧
      s1.gasAvailable ≤ s2.gasAvailable := by
  obtain ⟨s2, h2, heq, hg⟩ := EffBlock.optimize_sound hρ hl h
  exact ⟨s2, EffBlock.run_spec _ s s2 hready hcode hpc h2, heq, hg⟩


/-- Why `EffBlock.check` rejects, for reports. -/
def EffBlock.checkReason (f : Fork) (b b' : EffBlock) : String :=
  match EffBlock.lift f b, EffBlock.lift f b' with
  | none, _ => "original contains an unsupported instruction"
  | _, none => "candidate contains an unsupported instruction"
  | some X, some X' =>
    if normE X.E != normE X'.E then
      if X.E.map (·.1) == X'.E.map (·.1) then "memory/storage operations get different arguments (e.g. reordered stores; not supported yet)"
      else "candidate drops, adds or reorders memory/storage operations (not supported yet)"
    else if X'.S.d > X.S.d then "candidate reads deeper into the stack than the original"
    else if X.S.slack + ((X.S.d : Int) - X'.S.d) > X'.S.slack then "candidate needs more stack space than the original (could overflow the 1024 limit)"
    else if X'.sc > X.sc then "candidate costs more gas"
    else if EffBlock.check f b b' then "ok"
    else "results differ, or could not be proven equal"

end EvmOpt
