import EvmOpt.EffCheck

/-! Diagnostics for rejected rewrites: the checker's reason and random concrete counterexamples. -/

namespace EvmOpt
open EvmSemantics EvmSemantics.EVM

/-- Why `EffBlock.check` rejects, for reports. -/
def EffBlock.checkReason (f : Fork) (b b' : EffBlock) : String :=
  match EffBlock.lift f b, EffBlock.lift f b' with
  | none, _ => "original contains an unsupported instruction"
  | _, none => "candidate contains an unsupported instruction"
  | some X, some X' =>
    if !effMatch (normE X.E) (normE X'.E) X.G X'.G then
      if normE X.E == normE X'.E then "candidate spends more gas before an SSTORE"
      else if X.E.map (·.1) == X'.E.map (·.1) then
        "memory/storage operations get different arguments (only stores to disjoint constant ranges may swap)"
      else "candidate drops, adds or reorders memory/storage operations (not supported yet)"
    else if X'.S.d > X.S.d then "candidate reads deeper into the stack than the original"
    else if X.S.slack + ((X.S.d : Int) - X'.S.d) > X'.S.slack then
      "candidate needs more stack space than the original (could overflow the 1024 limit)"
    else if X'.sc > X.sc then "candidate costs more gas"
    else if EffBlock.check f b b' then "ok"
    else "results differ, or could not be proven equal"

/-- Why `StackBlock.check` rejected, for the report. -/
def StackBlock.checkReason (f : Fork) (b b' : StackBlock) : String :=
  EffBlock.checkReason f (b.map .base) (b'.map .base)

def mix (x : UInt64) : UInt64 :=
  let x := x ^^^ (x <<< 13)
  let x := x ^^^ (x >>> 7)
  x ^^^ (x <<< 17)

def interesting : Array Nat :=
  #[0, 1, 2, 3, 31, 32, 255, 256, 2 ^ 160 - 1, 2 ^ 255, 2 ^ 256 - 1, 2 ^ 256 - 2]

def randWord (seed : UInt64) : UInt256 :=
  let s1 := mix seed
  if s1 % 3 == 0 then UInt256.ofNat interesting[(s1 >>> 8).toNat % interesting.size]!
  else
    let s2 := mix s1; let s3 := mix s2; let s4 := mix s3
    UInt256.ofNat (s1.toNat + s2.toNat * 2 ^ 64 + s3.toNat * 2 ^ 128 + s4.toNat * 2 ^ 192)

def randStack (seed : UInt64) (n : Nat) : List UInt256 :=
  (List.range n).map fun i => randWord (mix (seed + UInt64.ofNat (i * 7919 + 1)))

/-- A concrete input on which `b` succeeds but `b'` does not produce the same stack. -/
def StackBlock.counterexample (f : Fork) (b b' : StackBlock) (tries : Nat := 300) :
    Option (List UInt256 × List UInt256 × Option (List UInt256)) :=
  (List.range tries).findSome? fun t =>
    let stk := randStack (UInt64.ofNat (t * 104729 + 17)) 40
    match StackBlock.run f default b stk with
    | some r => if StackBlock.run f default b' stk = some r then none else some (stk, r,
        StackBlock.run f default b' stk)
    | none => none


def randBytes (seed : UInt64) (n : Nat) : ByteArray :=
  ⟨((List.range n).map fun i => (mix (seed + UInt64.ofNat (i * 2654435761 + 7))).toUInt8).toArray⟩

/-- A frame with random stack and memory; small offsets are common in the test values. -/
def randFrame (f : Fork) (seed : UInt64) : State :=
  { (default : State) with
    stack := randStack seed 40
    memory := randBytes (mix seed) 512
    activeWords := UInt256.ofNat 16
    gasAvailable := 10 ^ 12
    executionEnv := { (default : ExecutionEnv) with fork := f } }

def padTo (n : Nat) (b : ByteArray) : List UInt8 := b.toList ++ List.replicate (n - b.size) 0

/-- Differences between two final frames that matter semantically. -/
def frameDiff (s1 s2 : State) : Option String :=
  let n := max s1.memory.size s2.memory.size
  if s1.stack != s2.stack then some "stack"
  else if padTo n s1.memory != padTo n s2.memory then some "memory"
  else if s1.activeWords != s2.activeWords then some "memory size (MSIZE/gas)"
  else none

/-- A random frame on which `b` runs but `b'` ends differently. -/
def EffBlock.counterexample (f : Fork) (b b' : EffBlock) (tries : Nat := 200) :
    Option (String × List UInt256) :=
  (List.range tries).findSome? fun t =>
    let s := randFrame f (UInt64.ofNat (t * 104729 + 17))
    match EffBlock.run f b s with
    | some s1 =>
      match EffBlock.run f b' s with
      | some s2 => (frameDiff s1 s2).map fun d => (d, s.stack.take 6)
      | none => some ("candidate fails", s.stack.take 6)
    | none => none

end EvmOpt
