import EvmOpt.EffCheck
import Std.Data.HashMap
import Std.Data.TreeMap

/-! Untrusted candidate generators: a greedy scheduler and a cheapest-first search over
    normalised symbolic states. `Optimize` keeps a candidate only if `EffBlock.check` accepts it. -/

namespace EvmOpt
open EvmSemantics EvmSemantics.EVM

/-- Minimal big-endian bytes of `n` (`[]` for 0). -/
partial def natBytes (n : Nat) : List UInt8 :=
  if n = 0 then [] else natBytes (n / 256) ++ [(n % 256).toUInt8]

def push0Ok (f : Fork) : Bool := (Instr.push []).toOp.availableInFork f

def commutative (o : ArithOp) : Bool :=
  match o with
  | .ADD | .MUL | .AND | .OR | .XOR | .EQ => true
  | _ => false

def flipCmp : ArithOp → Option ArithOp
  | .LT => some .GT | .GT => some .LT | .SLT => some .SGT | .SGT => some .SLT
  | _ => none

def StackBlock.size (b : StackBlock) : Nat := (StackBlock.encode b).length

def StackBlock.score (f : Fork) (b : StackBlock) : Nat :=
  StackBlock.cost f b + 3 * StackBlock.size b

/-- Cheapest PUSH of `v` available in `f`. -/
def pushOf (f : Fork) (v : UInt256) : Instr :=
  let bs := natBytes v.toNat
  if bs.isEmpty && !push0Ok f then .push [0] else .push bs

partial def Term.subterms (t : Term) : List Term :=
  t :: match t with
    | .app1 _ a => a.subterms
    | .app2 _ a b => a.subterms ++ b.subterms
    | .app3 _ a b c => a.subterms ++ b.subterms ++ c.subterms
    | .env1 _ a => a.subterms
    | _ => []

def Term.op? : Term → Option ArithOp
  | .app1 o _ | .app2 o _ _ | .app3 o _ _ _ => some o
  | _ => none

/-- Search state: symbolic stack with normalised terms. -/
def normState (S : SState) : SState := { S with ts := S.ts.map norm }

/-- `S'` already denotes the target `S` (same test as `StackBlock.check`, minus gas). -/
def reaches (S S' : SState) : Bool :=
  decide (S'.d ≤ S.d) && decide (S.slack + ((S.d : Int) - S'.d) ≤ S'.slack) &&
  (S.ts.map norm == (S'.ts ++ vars S'.d (S.d - S'.d)).map norm)

def Term.args : Term → List Term
  | .app1 _ a | .env1 _ a => [a]
  | .app2 _ a b => [a, b]
  | .app3 _ a b c => [a, b, c]
  | _ => []

def Term.instr : Term → Option Instr
  | .app1 o _ | .app2 o _ _ | .app3 o _ _ _ => some (.op o)
  | .env0 e | .env1 e _ => some (.env e)
  | _ => none

def countIn (t : Term) (l : List Term) : Nat := l.countP (· == t)

def dupAt (p : Nat) : Option Instr := if h : p < 16 then some (.dup ⟨p, h⟩) else none
def swapAt (p : Nat) : Option Instr :=
  if h : 1 ≤ p ∧ p ≤ 16 then some (.swap ⟨p - 1, by omega⟩) else none

/-- Cheapest way (gas + 3·bytes) to materialise constant `v`; solc uses the same tricks. -/
def constRecipe (f : Fork) (v : UInt256) : StackBlock := Id.run do
  let n := v.toNat
  let p1 (k : Nat) : Instr := pushOf f (UInt256.ofNat k)
  let mut cands : List StackBlock := [[pushOf f v]]
  if n = UInt256.size - 1 then cands := [pushOf f (UInt256.ofNat 0), .op .NOT] :: cands
  cands := [p1 (UInt256.size - 1 - n), .op .NOT] :: cands
  for k in [8:256:8] do
    if n = 2 ^ k - 1 then
      cands := [p1 1, .dup ⟨0, by decide⟩, p1 k, .op .SHL, .op .SUB] :: cands
  for s in [8:256:8] do
    if n % 2 ^ s = 0 && 0 < n then
      cands := [p1 (n / 2 ^ s), p1 s, .op .SHL] :: cands
  return cands.foldl (fun best c =>
    if StackBlock.score f c < StackBlock.score f best then c else best) [pushOf f v]

/-- Remaining uses of each term (goal occurrences + uses as an operand). -/
abbrev Demand := Std.HashMap Term Nat

def Demand.get (d : Demand) (t : Term) : Nat := d.getD t 0
def Demand.dec (d : Demand) (t : Term) : Demand := d.insert t (d.get t - 1)

/-- Where an operand is emitted: at top level, as an operation's deepest operand, or as a
    later operand (directly above the previous one), possibly of a commutative operation. -/
inductive EMode | top | topKeep | first | later | laterComm
  deriving BEq

/-- Put `t` on top of `cur` (top first). Uses an existing copy in place on its last use where
    possible; otherwise DUPs it; otherwise computes it. -/
partial def emit (f : Fork) (t : Term) (cur : List Term) (d : Demand) (mode : EMode := .top) :
    Option (List Term × List Instr × Demand) :=
  -- a goal placement reserves its copy: not counted as a use, no spare kept
  let d := if mode == .top then d else d.dec t
  let lastUse := d.get t == 0 && countIn t cur == 1
  -- a constant no dearer than a DUP is pushed afresh rather than fetched from the stack
  let cheapConst := match t with
    | .const v => StackBlock.cost f (constRecipe f v) ≤ 3 && StackBlock.size (constRecipe f v) ≤ 2
    | _ => false
  match (if cheapConst && !(lastUse && cur.head? == some t) then none else cur.idxOf? t) with
  | some 0 =>
    if lastUse then some (cur, [], d)
    else some (t :: cur, [.dup ⟨0, by decide⟩], d)
  | some p =>
    if lastUse && mode == .first then
      (swapAt p).map fun i => ((cur.exchange 0 p).getD cur, [i], d)
    -- last use right below the operand just placed: swap it up, or leave it (commutative)
    else if lastUse && p == 1 && mode == .laterComm then some (cur, [], d)
    else if lastUse && p == 1 && mode == .later then
      some ((cur.exchange 0 1).getD cur, [.swap ⟨0, by decide⟩], d)
    else (dupAt p).map fun i => (t :: cur, [i], d)
  | none =>
    -- keep a copy below when more uses remain (CSE)
    let keep := fun (c : List Term) (pr : List Instr) (dd : Demand) =>
      if mode != .top && dd.get t > 0 then (t :: c, pr ++ [.dup ⟨0, by decide⟩], dd)
      else (c, pr, dd)
    match t with
    | .const v =>
      let r := constRecipe f v
      if StackBlock.cost f r > 3 then some (keep (t :: cur) r d) else some (t :: cur, r, d)
    | .var _ => none
    | _ => do
      let i ← t.instr
      let comm := match t with | .app2 o _ _ => commutative o | _ => false
      let go := fun (args : List Term) => args.reverse.foldlM (fun (c, pr, dd, first) a => do
        let m : EMode := if first then .first else if comm then .laterComm else .later
        let (c', p', dd') ← emit f a c dd m
        return (c', pr ++ p', dd', false)) (cur, [], d, true)
      let best := match go t.args, (if comm then go t.args.reverse else none) with
        | some x, some y =>
          if StackBlock.cost f y.2.1 < StackBlock.cost f x.2.1 then some y else some x
        | some x, none => some x
        | none, y => y
      let (cur', prog, d', _) ← best
      return keep (t :: cur'.drop t.args.length) (prog ++ [i]) d'

/-- Rearrange `cur` into exactly `goal` (both top first, over the same untouched rest). -/
partial def shuffle (cur goal : List Term) (fuel : Nat := 200) : Option (List Instr) :=
  if cur == goal then some [] else
  if fuel = 0 then none else
  -- a missing copy: DUP it
  match goal.find? (fun t => countIn t cur < countIn t goal) with
  | some t => do
    let p ← cur.idxOf? t
    let i ← dupAt p
    let rest ← shuffle (t :: cur) goal (fuel - 1)
    return i :: rest
  | none =>
  -- a surplus copy: bring it up and POP it
  match cur.findIdx? (fun t => countIn t cur > countIn t goal) with
  | some 0 => do let rest ← shuffle cur.tail goal (fuel - 1); return .pop :: rest
  | some p => do
    let i ← swapAt p
    let cur' := ((cur.exchange 0 p).getD cur)
    let rest ← shuffle cur' goal (fuel - 1)
    return i :: rest
  | none =>
  -- same multiset and length: cycle-sort with SWAPs from the top
  let wrong := fun q => cur[q]? != goal[q]?
  let top := cur.head?
  let dest := (List.range cur.length).find? fun q => 0 < q && goal[q]? == top && wrong q
  let q := match dest with
    | some q => some q
    | none => (List.range cur.length).find? fun q => 0 < q && wrong q
  match q with
  | some q => do
    let i ← swapAt q
    let rest ← shuffle ((cur.exchange 0 q).getD cur) goal (fuel - 1)
    return i :: rest
  | none => none

/-- Length of the longest common bottom part of two stacks (top first). -/
def commonBottom (a b : List Term) : Nat :=
  ((a.reverse.zip b.reverse).takeWhile fun (x, y) => x == y).length

/-- Drop stack items with no remaining use before computing (`POP`, or `SWAPk POP`). -/
partial def preclean (cur : List Term) (d : Demand) (fuel : Nat := 64) : List Term × List Instr :=
  if fuel = 0 then (cur, []) else
  match cur with
  | t :: rest =>
    if d.get t == 0 then
      let (c, p) := preclean rest d (fuel - 1); (c, .pop :: p)
    else
    -- a run of j ≥ 2 dead items right below the top: SWAPj then j POPs
    let j := (rest.takeWhile fun u => d.get u == 0).length
    if 2 ≤ j ∧ j ≤ 16 then
      match swapAt j with
      | some i =>
        let (c, p) := preclean (t :: rest.drop j) d (fuel - 1)
        (c, i :: List.replicate j .pop ++ p)
      | none => (cur, [])
    else
      let dead := fun (q : Nat) => decide (0 < q) && (cur[q]?.any fun u => d.get u == 0)
      match (List.range (min 17 cur.length)).find? dead with
      | some q =>
        match swapAt q with
        | some i =>
          let c := ((cur.exchange 0 q).getD cur).tail
          let (c', p) := preclean c d (fuel - 1); (c', i :: .pop :: p)
        | none => (cur, [])
      | none => (cur, [])
  | [] => ([], [])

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

/-- Greedy lowering that emits the effects in their original order. -/
def EffBlock.greedyWith (pre bottom reserve : Bool) (f : Fork)
    (b0 : EffBlock) : Option EffBlock := do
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
def EffBlock.search (f : Fork) (b0 : EffBlock)
    (maxNodes : Nat := 5000) : Option EffBlock := Id.run do
  let b := toSentinel b0
  let some X := EffBlock.lift f b | return none
  let target := X.S.ts.map norm
  let effs := (normE X.E).toArray
  let all := target ++ effs.toList.flatMap (·.2)
  let subs : Std.HashMap Term Unit :=
    (all.flatMap Term.subterms).foldl (fun m t => m.insert t ()) {}
  let consts := (all.flatMap Term.subterms).filterMap fun | .const v => some v | _ => none
  let ops := ((all.flatMap Term.subterms).filterMap Term.op?).eraseDups
  let ops := (ops ++ ops.filterMap flipCmp).eraseDups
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
