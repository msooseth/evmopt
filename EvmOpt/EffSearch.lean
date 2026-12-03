import EvmOpt.EffCheck
import EvmOpt.Search

/-! Untrusted candidate generators for effect blocks; `Optimize` checks every candidate. -/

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
def EffBlock.greedyWith (pre bottom reserve : Bool) (f : Fork) (b0 :
    EffBlock) : Option EffBlock := do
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
def EffBlock.search (f : Fork) (b0 : EffBlock) (maxNodes : Nat :=
    5000) : Option EffBlock := Id.run do
  let b := toSentinel b0
  let some X := EffBlock.lift f b | return none
  let target := X.S.ts.map norm
  let effs := (normE X.E).toArray
  let all := target ++ effs.toList.flatMap (·.2)
  let subs : Std.HashMap Term Unit := (all.flatMap Term.subterms).foldl (fun m t => m.insert t
      ()) {}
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

end EvmOpt
