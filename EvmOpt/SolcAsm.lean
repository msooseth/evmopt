import Lean.Data.Json
import EvmOpt.Asm

namespace EvmOpt
open Lean EvmSemantics EvmSemantics.EVM

/-- One solc `--combined-json asm` item. `PUSH v` gets the minimal width (solc's assembler
    does the same); `PUSH 0` is `PUSH1 0` unless the fork has PUSH0. -/
def solcItem (f : Fork) (j : Json) : Item :=
  let name := (j.getObjValAs? String "name").toOption.getD "?"
  let value := (j.getObjValAs? String "value").toOption
  if name = "PUSH" then
    match value.bind (fun v => parseNum ("0x" ++ v)) with
    | some n =>
      let bs := natBytes n
      if bs.length ≤ 32 then
        .ins (.base (.push (if bs.isEmpty && !push0Ok f then [0] else bs)))
      else .other s!"PUSH {value.getD ""}"
    | none => .other s!"PUSH {value.getD ""}"
  else if name = "PUSH0" then .ins (.base (.push []))
  else match effOpName? name, value with
    | some i, none => .ins i
    | _, some v => if name.startsWith "PUSH" then .ptag s!"{name} {v}" else .other s!"{name} {v}"
    | _, none => if name.startsWith "PUSH" then .ptag name else .other name

partial def collectCodes (j : Json) : List (Array Json) :=
  let here := match j.getObjValAs? (Array Json) ".code" with
    | .ok c => [c]
    | .error _ => []
  let sub := match j.getObjVal? ".data" with
    | .ok (.obj kvs) => kvs.toList.flatMap fun (_, v) => collectCodes v
    | _ => []
  here ++ sub

/-- Codes per contract, keyed by `file.sol:Contract` (path prefix dropped). -/
def contractCodes (j : Json) : List (String × List (Array Json)) :=
  match j.getObjVal? "contracts" with
  | .ok (.obj kvs) => kvs.toList.map fun (name, c) =>
    ((name.splitOn "/").getLast!, match c.getObjVal? "asm" with
      | .ok a => collectCodes a
      | .error _ => [])
  | _ => []

def endsBlock (s : String) : Bool :=
  ["JUMP", "JUMPI", "STOP", "RETURN", "REVERT", "INVALID", "SELFDESTRUCT"].contains s

def startsBlock (s : String) : Bool := s.startsWith "tag" || s == "JUMPDEST"

/-- Split at control flow: tags/JUMPDESTs start a block, jumps and halts end one. -/
def splitBlocks (items : List Item) : List (List Item) :=
  let step := fun (acc : List (List Item) × List Item) (it : Item) =>
    let (done, cur) := acc
    match it with
    | .other s =>
      if startsBlock s then
        ((if cur.isEmpty then done else cur.reverse :: done), [it])
      else if endsBlock s then ((it :: cur).reverse :: done, [])
      else (done, it :: cur)
    | _ => (done, it :: cur)
  let (done, cur) := items.foldl step ([], [])
  (if cur.isEmpty then done else cur.reverse :: done).reverse

def stackOnly (b : List Item) : Option StackBlock :=
  b.mapM fun | .ins (.base i) => some i | _ => none

def effectBlock (b : List Item) : Option EffBlock :=
  b.mapM fun | .ins x => some x | _ => none

/-- Strip a leading tag/JUMPDEST and trailing jump/halt so the stack-only body remains. -/
def body (b : List Item) : List Item :=
  let b := b.dropWhile fun | .other s => startsBlock s | _ => false
  (b.reverse.dropWhile fun | .other s => endsBlock s | .ptag _ => true | _ => false).reverse

end EvmOpt
