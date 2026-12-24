import EvmOpt.RetSize

/-! Untrusted: the certificate for `RetSize.check`, from the two programs. -/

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

end EvmOpt.RetSize
