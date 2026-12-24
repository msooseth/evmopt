import EvmOpt
import EvmOpt.Asm
import EvmOpt.SolcAsm
import EvmOpt.Web

open Lean EvmOpt EvmSemantics EvmSemantics.EVM

/-- `g` on every element, on `jobs` threads; results in input order. -/
def parMap {α β : Type} (jobs : Nat) (g : α → β) (xs : Array α) : IO (Array β) := do
  let next ← IO.mkRef 0
  let res ← IO.mkRef (Array.replicate xs.size (none : Option β))
  let rec worker : Nat → IO Unit
    | 0 => pure ()
    | fuel + 1 => do
      let i ← next.modifyGet fun i => (i, i + 1)
      if h : i < xs.size then
        let y ← IO.lazyPure fun _ => g xs[i]
        res.modify (·.set! i (some y))
        worker fuel
  let ts ← (List.range (min jobs xs.size)).mapM fun _ =>
    IO.asTask (worker (xs.size + 1)) .dedicated
  for t in ts do IO.ofExcept (← IO.wait t)
  return (← res.get).filterMap id

def optimizeFile (jobs : Nat) (f : Fork) (path : String) : IO Unit := do
  let text ← IO.FS.readFile path
  let blocks := ((text.splitOn "\n").filter (·.trimAscii.toString ≠ "")).toArray.map parseBlock
  for (items, out) in blocks.zip (← parMap jobs (optimizeItems f) blocks) do
    IO.println s!"in:  {showItems items}"
    IO.println s!"out: {showItems out}"
    IO.println s!"     gas {itemsCost f items} -> {itemsCost f out}, \
      bytes {itemsSize items} -> {itemsSize out}"

def hexWord (v : UInt256) : String :=
  "0x" ++ String.ofList (Nat.toDigits 16 v.toNat)

/-- Is `cand` a correct (and no more expensive) replacement for `orig`? -/
def verifyPair (f : Fork) (a b : String) : IO UInt32 := do
  let pa := tagItems [] (parseBlock a)
  let pb := pa.bind fun (_, tbl) => tagItems tbl (parseBlock b)
  match pa.map (·.1), pb.map (·.1) with
  | some x, some y =>
    if max (maxTermSize x) (maxTermSize y) > termSizeLimit then
      IO.println s!"not checked: a symbolic term exceeds {termSizeLimit} nodes"
      return 2
    let ok := EffBlock.check f x y
    if ok then
      IO.println s!"verified: equivalent, gas {EffBlock.cost f x} -> {EffBlock.cost f y}"
      return 0
    IO.println s!"rejected: {EffBlock.checkReason f x y}"
    let hasTag := (x ++ y).any (· matches .tag _)
    -- show only the inputs the original reads and the outputs it produces
    let (din, dout) := ((EffBlock.lift f x).map fun X => (X.S.d, X.S.ts.length)).getD (4, 4)
    let shw := fun (n : Nat) (l : List UInt256) =>
      "[" ++ ", ".intercalate ((l.take n).map hexWord) ++ "]"
    match x.mapM EffInstr.base?, y.mapM EffInstr.base? with
    | some bx, some by_ =>
      match StackBlock.counterexample f bx by_ with
      | some (stk, r, r') =>
        IO.println s!"  counterexample: input stack (top first) {shw din stk}"
        IO.println s!"    original  -> {shw dout r}"
        IO.println s!"    candidate -> {(r'.map (shw dout)).getD "fails"}"
      | none => IO.println "  (no concrete counterexample found)"
    | _, _ =>
      match (if hasTag then none else EffBlock.counterexample f x y) with
      | some (what, stk) =>
        IO.println s!"  counterexample: input stack (top first) {shw din stk}: {what} differs"
      | none => IO.println "  (no concrete counterexample found)"
    return 1
  | _, _ =>
    IO.eprintln "unsupported instruction (only straight-line code: no jumps, calls, logs, …)"
    return 2

def loadJson (path : String) : IO Lean.Json := do
  match Lean.Json.parse (← IO.FS.readFile path) with
  | .ok j => return j
  | .error e => throw (IO.userError s!"{path}: {e}")

def showBlock (b : StackBlock) : String := " ".intercalate (b.map Instr.show)
def showEff (b : EffBlock) : String := " ".intercalate (b.map EffInstr.show)

/-- gasol's runs where `EffBlock.check` validates them, the original's elsewhere; the whole original
    if the barriers differ. -/
def validRuns (f : Fork) (xo xg : List Item) : List (List Item) :=
  let ro := runs xo; let rg := runs xg
  let pick : Sum (List Item) String → Sum (List Item) String → Option (List Item)
    | .inl a, .inl b =>
      let ok := sameItems a b || match tagItems [] a with
        | some (x, t) => match tagItems t b with
          | some (y, _) => EffBlock.check f x y
          | none => false
        | none => false
      some (if ok then b else a)
    | .inr s, .inr s' => if s == s' then some [] else none
    | _, _ => none
  if ro.length != rg.length then [xo]
  else ((ro.zip rg).mapM fun (a, b) => pick a b).getD [xo]

/-- Validate gasol's optimised asm against the original, block by block. -/
def gasolCmp (f : Fork) (orig opt : String) (verbose : Bool) : IO Unit := do
  let jo ← loadJson orig
  let jg ← loadJson opt
  let co := contractCodes jo
  let cg := contractCodes jg
  let mut nSame := 0; let mut nOk := 0; let mut nRej := 0; let mut nBug := 0
  let mut nMixed := 0; let mut nMis := 0; let mut gasBefore := 0; let mut gasAfter := 0
  let mut gOrig := 0; let mut gGasol := 0; let mut gOurs := 0
  let mut oursBetter := 0; let mut gasolBetter := 0
  let mut nEff := 0; let mut nEffSame := 0; let mut nEffOk := 0; let mut nEffBad := 0
  let mut nEffUnval := 0
  let mut mGas := (0, 0, 0); let mut mSize := (0, 0, 0)
  for (name, codesO) in co do
    let some codesG := cg.lookup name | continue
    for (ao, ag) in codesO.zip codesG do
      let bo := splitBlocks (ao.toList.map (solcItem f))
      let bg := splitBlocks (ag.toList.map (solcItem f))
      if bo.length != bg.length then
        nMis := nMis + 1
        if verbose then IO.println s!"[mismatch] {name}: {bo.length} vs {bg.length} blocks"
        continue
      for (xo, xg) in bo.zip bg do
        let xv := validRuns f xo xg
        if verbose then
          for (a, b) in (runs xo).zip (runs xg) do
            if let (.inl a, .inl b) := (a, b) then
              if let (some (x, t)) := tagItems [] a then
                if let some (y, _) := tagItems t b then
                  if !sameItems a b && !EffBlock.check f x y then
                    IO.println s!"[run rejected] {EffBlock.checkReason f x y}"
        mGas := (mGas.1 + itemsCost f xo, mGas.2.1 + itemsCost f xg,
          mGas.2.2 + (xv.map (itemsCost f)).sum)
        mSize := (mSize.1 + itemsSize xo, mSize.2.1 + itemsSize xg,
          mSize.2.2 + (xv.map itemsSize).sum)
        match stackOnly (body xo), stackOnly (body xg) with
        | some b, some b' =>
          let ours := EffBlock.optimize f (b.map .base)
          let gasolOk := b == b' || StackBlock.check f b b'
          let cg := if gasolOk then StackBlock.cost f b' else StackBlock.cost f b
          gOrig := gOrig + StackBlock.cost f b; gGasol := gGasol + cg
          gOurs := gOurs + EffBlock.cost f ours
          if EffBlock.cost f ours < cg then oursBetter := oursBetter + 1
          else if cg < EffBlock.cost f ours then
            gasolBetter := gasolBetter + 1
            if verbose then
              IO.println s!"[gasol better] {showBlock b}\n  gasol: {showBlock b'}\n  ours:  {showEff ours}"
          if b == b' then nSame := nSame + 1
          else if StackBlock.check f b b' then
            nOk := nOk + 1
            gasBefore := gasBefore + StackBlock.cost f b; gasAfter := gasAfter + StackBlock.cost f b'
          else
            nRej := nRej + 1
            let cex := StackBlock.counterexample f b b'
            if cex.isSome then nBug := nBug + 1
            IO.println s!"[{if cex.isSome then "WRONG" else "unvalidated"}] {StackBlock.checkReason f b b'}"
            IO.println s!"  orig:  {showBlock b}"
            IO.println s!"  gasol: {showBlock b'}"
            if let some (stk, r, r') := cex then
              IO.println s!"  input (top first): {stk.take 8}"
              IO.println s!"  orig result: {r.take 8}"
              IO.println s!"  gasol result: {r'.map (·.take 8)}"
        | _, _ =>
          match effectBlock (body xo), effectBlock (body xg) with
          | some b, some b' =>
            nEff := nEff + 1
            if b == b' then nEffSame := nEffSame + 1
            else if EffBlock.check f b b' then nEffOk := nEffOk + 1
            else match EffBlock.counterexample f b b' with
              | some (what, stk) =>
                nEffBad := nEffBad + 1
                IO.println s!"[WRONG effect block: {what}] input top {stk}"
                IO.println s!"  orig:  {showEff b}"
                IO.println s!"  gasol: {showEff b'}"
              | none => nEffUnval := nEffUnval + 1
          | _, _ => nMixed := nMixed + 1
  IO.println s!"blocks: unchanged {nSame}, validated {nOk} (gas {gasBefore} -> {gasAfter}), \
    rejected {nRej} (with concrete counterexample: {nBug}), non-stack {nMixed}, \
    code-level block-count mismatches {nMis}"
  IO.println s!"effect blocks: {nEff} (unchanged {nEffSame}, validated {nEffOk}, \
    wrong {nEffBad}, effects changed and no counterexample found {nEffUnval})"
  IO.println s!"stack-only blocks gas: original {gOrig}, gasol (validated only) {gGasol}, \
    ours {gOurs}; ours better on {oursBetter}, gasol better on {gasolBetter}"
  IO.println s!"measured: stack-op gas {mGas.1} -> {mGas.2.1} (validated only {mGas.2.2}), \
    stack-op bytes {mSize.1} -> {mSize.2.1} (validated only {mSize.2.2})"

/-- Our optimizer over every block of a solc asm json. -/
def statsJson (jobs : Nat) (f : Fork) (path : String) : IO Unit := do
  let j ← loadJson path
  let blocks := ((contractCodes j).flatMap fun (_, codes) =>
    codes.flatMap fun code => splitBlocks (code.toList.map (solcItem f))).toArray
  let mut before := 0; let mut after := 0; let mut sb := 0; let mut sa := 0
  for (blk, out) in blocks.zip (← parMap jobs (optimizeItems f) blocks) do
    before := before + itemsCost f blk; after := after + itemsCost f out
    sb := sb + itemsSize blk; sa := sa + itemsSize out
  IO.println s!"{path}: {blocks.size} blocks, stack-op gas {before} -> {after}, stack-op bytes {sb} -> {sa}"

def optimizeAsm (jobs : Nat) (fork path : String) : IO UInt32 := do
  let input ← IO.FS.readFile path
  match webItems input with
  | .error e => IO.eprintln s!"{path}: {e}"; return 1
  | .ok bs =>
    match (← parMap jobs (webOptimizeItems fork) bs).mapM id with
    | .ok res => IO.println (webRebuild input (Json.arr res).compress); return 0
    | .error e => IO.eprintln s!"{path}: {e}"; return 1

def readHex (path : String) : IO ByteArray := do
  match ofHex (← IO.FS.readFile path) with
  | some b => return b
  | none => throw (IO.userError s!"{path}: not hex")

def verifyRetsize (a b : String) : IO UInt32 := do
  match RetSize.verify (← readHex a) (← readHex b) with
  | .ok K => IO.println s!"valid: RETURNDATASIZE is {K.toNat}"; return 0
  | .error e => IO.println s!"rejected: {e}"; return 1

/-- With `K`, for that constant and stored byte `low`; without, for those the calls use most. -/
def retsize (jobs : Nat) (f : Fork) (K low : Option String) (path out : String) (calls : List String) :
    IO UInt32 := do
  if ¬ f ≥ .Shanghai then IO.eprintln "retsize needs Shanghai or later"; return 1
  let code ← readHex path
  let res ← match K with
    | some k => pure ((RetSize.proposeConst code (k.toNat?.getD 0) (low.map (·.toNat?.getD 256))).map fun r => some (r, none))
    | none =>
      let cnts ← parMap jobs (RetSize.profile f code) (← calls.toArray.mapM readHex)
      pure ((RetSize.propose code cnts).map (·.map fun (r, saved) => (r, some saved)))
  match res with
  | .error e => IO.eprintln s!"{path}: {e}"; return 1
  | .ok none => IO.println "no constant pays for the call"; return 0
  | .ok (some (r, saved)) =>
    IO.FS.writeFile out (toHex r.code)
    let saved := (saved.map fun n => s!"about {n} gas saved per call; ").getD ""
    let low := if r.lowSites.isEmpty then "" else
      s!"CODESIZE ends in byte {r.code.size % 256} in {r.lowSites.length} places; "
    IO.println s!"RETURNDATASIZE is {r.const.toNat} in {r.sites.length} places; {low}{saved}\
      {r.cost} gas spent at entry; bytes {code.size} -> {r.code.size}"
    return 0

/-- `-j N` and `--fork F`, in any order, before the command. -/
partial def parseOpts : Nat → String → List String → Option (Nat × String × List String)
  | _, fork, "-j" :: n :: rest => match n.toNat? with
    | some (n + 1) => parseOpts (n + 1) fork rest
    | _ => none
  | jobs, _, "--fork" :: name :: rest => parseOpts jobs name rest
  | jobs, fork, rest => some (jobs, fork, rest)

def main (args : List String) : IO UInt32 := do
  let (jobs, fork, args) := (parseOpts 1 "cancun" args).getD (1, "cancun", [])
  let f := (parseFork fork).getD .Cancun
  match args with
  | ["optimize-asm", path] => optimizeAsm jobs fork path
  | ["gasolcmp", a, b] => gasolCmp f a b false; return 0
  | ["gasolcmp", "-v", a, b] => gasolCmp f a b true; return 0
  | "stats" :: paths => for p in paths do statsJson jobs f p
                        return 0
  | ["optimize", path] => optimizeFile jobs f path; return 0
  | ["verify", a, b] => verifyPair f a b
  | ["retsize", "--const", k, path, out] => retsize jobs f (some k) none path out []
  | ["retsize", "--const", k, "--codesize", b, path, out] => retsize jobs f (some k) (some b) path out []
  | "retsize" :: path :: out :: c :: calls => retsize jobs f none none path out (c :: calls)
  | ["verify-retsize", a, b] => verifyRetsize a b
  | _ =>
    IO.eprintln "usage: evmopt [-j THREADS] [--fork F] (optimize <blocks.txt> | optimize-asm <asm.json> | verify \"<original>\" \"<candidate>\" | retsize (--const K [--codesize B] <runtime.hex> <out.hex> | <runtime.hex> <out.hex> <calldata.hex>...) | verify-retsize <original.hex> <candidate.hex> | stats <asm.json>... | gasolcmp [-v] <orig.json> <gasol.json>)"
    return 2
