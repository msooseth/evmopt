import EvmOpt.RetSize

/-! Untrusted: the rewrite, and the certificate for `RetSize.check` from the two programs. -/

namespace EvmOpt.RetSize
open EvmSemantics EvmSemantics.EVM EvmOpt

def joinVal : AVal → AVal → AVal
  | some a, some b =>
    let l := a ++ b.filter (!a.contains ·)
    if l.length ≤ 256 then some l else none
  | _, _ => none

/-- Where `A` at `p` can go next; `none` if the step is not understood. -/
def succs (code : ByteArray) (p : Nat) (A : AStk) : Option (List (Nat × AStk)) := do
  let i ← decodeP code p
  let dests (ds : AVal) (r : AStk) : Option (List (Nat × AStk)) := ds.map fun l =>
    (l.filter fun d => code[d.toNat]? == some 0x5b).map fun d => (d.toNat, r)
  match i, A with
  | .eff (.base b), A => return [(p + i.size, ← astep b A)]
  | .eff (.mem m), A =>
    guard (m.arity ≤ A.length)
    return [(p + i.size, (if m.pushes then [none] else []) ++ A.drop m.arity)]
  | .pc, A => return [(p + 1, some [UInt256.ofNat p] :: A)]
  | .jumpdest, A => return [(p + 1, A)]
  | .jump, ds :: r => dests ds r
  | .jumpi, ds :: _ :: r => return (p + 1, r) :: (← dests ds r)
  | .stop, _ | .ret, _ | .revert, _ | .invalid, _ => return []
  | _, _ => none

partial def fixpoint (code : ByteArray) (T : Table) : List (Nat × AStk) → Except String Table
  | [] => .ok T
  | (p, A) :: work =>
    let here := T.at p
    match here.find? (·.length == A.length) with
    | some B =>
      if leStk A B then fixpoint code T work
      else go p (List.zipWith joinVal B A) (here.filter (·.length != A.length)) work
    | none => go p A here work
where
  go (p : Nat) (A : AStk) (rest : List AStk) (work : List (Nat × AStk)) : Except String Table :=
    if p ≥ code.size then .error s!"control runs off the end of the code" else
    match succs code p A with
    | none => .error s!"instruction at {p} is not supported, or a jump there is not resolved"
    | some l => fixpoint code (T.set! p (A :: rest)) (l ++ work)

/-- Pair up the instructions of a block at `p` in the original and `x` in the rewrite. -/
partial def walk (code code' : ByteArray) (sl p x : Nat) (L : Layout) : Layout :=
  let L := { L with pm := L.pm.set! p x, sl := L.sl.set! p sl }
  match decodeP code p, decodeP code' x with
  | some i, some j =>
    if i matches .jump | .stop | .ret | .revert | .invalid then L
    else if code[p + i.size]? == some 0x5b then L
    else walk code code' sl (p + i.size) (x + j.size) L
  | _, _ => L

def certify (code code' : ByteArray) : Except String Cert := do
  let some (.eff (.base (.push tb))) := decodeP code' 0 | throw "no entry jump"
  let T := (pushVal tb).toNat
  let some (.eff (.base (.push kb))) := decodeP code' (T + 3) | throw "no identity call at entry"
  let table ← fixpoint code (.replicate code.size []) [(0, [])]
  let zeros := Array.replicate code.size 0
  let L := walk code code' 11 0 (T + (primeCode kb).length) ⟨zeros, zeros⟩
  let L := (List.range code.size).foldl (init := L) fun L p =>
    if p != 0 && code[p]? == some 0x5b && !(table.at p).isEmpty then walk code code' 0 p p L else L
  return { target := tb, const := kb, table, layout := L }

/-- What `check` rejects, for the error message. -/
def explain (c : Cert) (code code' : ByteArray) : String :=
  let K := pushVal c.const
  let bad := (List.range code.size).find? fun p =>
    !(stepOk c.layout c.table K code code' p && destOk c.layout c.table code code' p &&
      (c.table.at p).all (factOk c.table code p))
  match bad with
  | some p => s!"the programs differ, or a fact fails, at {p} (moved to {c.layout.to p})"
  | none => "the entry sequence is not the expected one"

/-- `retsize_spec` holds for the pair if this returns a constant. -/
def verify (code code' : ByteArray) : Except String UInt256 := do
  let c ← certify code code'
  if check c code code' then return pushVal c.const else throw (explain c code code')

/-- How often each pc runs when `code` is called with `calldata`. -/
partial def profile (f : Fork) (code calldata : ByteArray) : Array Nat :=
  let s : State := default
  go { s with
    gasAvailable := 30000000, halt := .Running, stack := [], pc := UInt256.ofNat 0
    executionEnv := { s.executionEnv with code, calldata, fork := f } } (.replicate code.size 0)
where
  go (s : State) (n : Array Nat) : Array Nat :=
    let p := s.pc.toNat
    match decodeP s.executionEnv.code p with
    | none => n
    | some i =>
      let n := n.modify p (· + 1)
      match i.exec s with
      | some s' => go s' n
      | none => n

/-- A linear sweep: each instruction's pc and bytes. -/
partial def sweep (code : ByteArray) (p : Nat := 0) (acc : Array (Nat × List UInt8) := #[]) :
    Array (Nat × List UInt8) :=
  if h : p < code.size then
    let b := code[p].toNat
    let n := if 0x60 ≤ b ∧ b ≤ 0x7f then b - 0x5f else 0
    sweep code (p + 1 + n) (acc.push (p, (code.extract p (p + 1 + n)).toList))
  else acc

def isPush : List UInt8 → Bool
  | b :: _ :: _ => 0x60 ≤ b && b ≤ 0x7f
  | _ => false

def ends (bs : List UInt8) : Bool := bs.head?.any [0x00, 0x56, 0xf3, 0xfd, 0xfe].contains

/-- Instructions a changed length must not cross. -/
def fixes (bs : List UInt8) : Bool := ends bs || bs.head?.any [0x57, 0x58, 0x5b].contains

/-- The constant the instruction at `p` always pushes. -/
def constAt (T : Table) (p : Nat) (bs : List UInt8) : Option UInt256 :=
  match T.at p with
  | [] => none
  | As@(A :: _) =>
    if isPush bs then some (pushVal bs.tail) else
    match bs with
    | [b] =>
      if 0x80 ≤ b && b ≤ 0x8f then
        let n := b.toNat - 0x80
        match A[n]? with
        | some (some [v]) => if As.all (·[n]? == some (some [v])) then some v else none
        | _ => none
      else none
    | _ => none

/-- A `PUSH` near instruction `i` that can take `n` more bytes. -/
def widener (is : Array (Nat × List UInt8)) (used : Nat → Bool) (i n : Nat) : Option Nat :=
  let near (js : List Nat) := js.takeWhile fun j => !(is[j]?.any (fixes ·.2))
  (near (List.range' (i + 1) (min 200 (is.size - i - 1))) ++
    near ((List.range' (i - min 200 i) (min 200 i)).reverse)).find? fun j =>
      is[j]?.any fun (_, bs) => isPush bs && bs.length + n ≤ 33 && !used j

/-- The code with `K` read from `RETURNDATASIZE`, and the pcs where it is. -/
def rewrite (code : ByteArray) (T : Table) (cnt : Array Nat) (K : UInt256) :
    Except String (ByteArray × List Nat) := do
  let is := sweep code
  let sites := (List.range is.size).filter fun i =>
    is[i]?.any fun (p, bs) => constAt T p bs == some K
  let count (i : Nat) : Nat := (is[i]?.bind fun x => cnt[x.1]?).getD 0
  let mut out := is
  let mut used : Std.HashSet Nat := {}
  let mut done : List Nat := []
  for i in sites.mergeSort (count · ≥ count ·) do
    if used.contains i then continue
    let some (p, bs) := is[i]? | continue
    if isPush bs then
      let n := bs.length - 1
      let kSites := used.insertMany sites
      let some w := (widener is kSites.contains i n).orElse fun _ => widener is used.contains i n
        | continue
      let some (q, ws) := is[w]? | continue
      out := out.set! w (q, (Instr.push (List.replicate n 0 ++ ws.tail)).bytes)
      used := used.insert w
    out := out.set! i (p, [0x3d])
    used := used.insert i
    done := p :: done
  let body := out.foldl (fun b (_, bs) => bs.foldl ByteArray.push b) ByteArray.empty
  let push2 (n : Nat) : List UInt8 := [0x61, (n / 256).toUInt8, n.toUInt8, 0x56]
  if body.size + 100 ≥ 65536 then throw "the code is too long"
  let ls := (sweep body).toList
  let mut moved : List UInt8 := []
  let mut tail : List UInt8 := []
  for (p, bs) in ls do
    if p != 0 && bs == [0x5b] then tail := push2 p; break
    moved := moved ++ bs
    if ends bs then break
  let some (cut, _) := ls.find? (·.1 ≥ 4) | throw "the code is too short"
  if moved.length < cut then throw "the entry block is too short"
  let kb := (Data.Bytes.natToBytesPadded K.toNat 2).toList.dropWhile (· == 0)
  let bytes := push2 body.size ++ List.replicate (cut - 4) 0 ++ (body.extract cut body.size).toList ++
    primeCode kb ++ moved ++ tail
  return (⟨bytes.toArray⟩, done)

structure Proposal where
  const : UInt256
  uses : Nat
  /-- What the entry sequence costs. -/
  cost : Nat
  code : ByteArray

/-- The rewrite for a constant the user names. -/
def proposeConst (code : ByteArray) (K : UInt256) : Except String (ByteArray × Nat) := do
  let T ← fixpoint code (.replicate code.size []) [(0, [])]
  let (new, sites) ← rewrite code T #[] K
  if sites.isEmpty then throw s!"nothing to replace: no instruction always pushes {K.toNat}"
  let _ ← verify code new
  return (new, sites.length)

/-- The rewrite that saves most over the profiled calls, if any does; it has passed `check`. -/
def propose (code : ByteArray) (cnts : Array (Array Nat)) : Except String (Option Proposal) := do
  let T ← fixpoint code (.replicate code.size []) [(0, [])]
  let cnt := cnts.foldl (fun a b => Array.zipWith (· + ·) a b) (Array.replicate code.size 0)
  let mut uses : Std.HashMap Nat Nat := {}
  for (p, bs) in sweep code do
    if let some v := constAt T p bs then
      if 0 < v.toNat ∧ v.toNat ≤ 4096 then
        uses := uses.insert v.toNat (uses.getD v.toNat 0 + cnt[p]!)
  let mut best : Option Proposal := none
  let mut err : Option String := none
  let warm : State := default
  let warm := { warm with
    substate := { warm.substate with accessedAccounts := [Precompile.identityAddress] }
    executionEnv := { warm.executionEnv with fork := .Cancun } }
  let gain (r : Proposal) : Int := (r.uses : Int) - r.cost * cnts.size
  for (k, _) in (uses.toList.mergeSort (·.2 ≥ ·.2)).take 3 do
    let K := UInt256.ofNat k
    match (do let r ← rewrite code T cnt K; let _ ← verify code r.1; return r : Except String _) with
    | .error e => err := err <|> some e
    | .ok (new, sites) =>
      let r := { const := K, uses := (sites.map (cnt[·]!)).sum, cost := primeGas warm K + 11, code := new }
      if gain r > 0 && best.all (gain r > gain ·) then best := some r
  match best, err with
  | none, some e => throw e
  | b, _ => return b

end EvmOpt.RetSize
