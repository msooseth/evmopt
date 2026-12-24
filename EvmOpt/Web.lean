import EvmOpt.SolcAsm

/-! String-in, string-out entry points of the website (`web/`); `evmopt optimize-asm` runs
    the same three steps in sequence. -/

namespace EvmOpt
open Lean EvmSemantics EvmSemantics.EVM

def errJson (e : String) : String := (Json.mkObj [("error", Json.str e)]).compress

/-- The blocks of a `--combined-json asm` document, in `mapAsm` order. -/
@[export evmopt_blocks]
def webBlocks (input : String) : String :=
  match Json.parse input with
  | .error e => errJson s!"not JSON: {e}"
  | .ok j =>
    let bs := ((mapAsm (fun name code => do
      modify (· ++ (codeBlocks code).toArray.map fun b =>
        Json.mkObj [("contract", Json.str name), ("items", .arr b)])
      pure code) j).run #[]).2
    (Json.mkObj [("blocks", .arr bs)]).compress

/-- One block (a JSON array of solc items) optimised: asm and cost before and after, and the
    optimised items if they differ. -/
@[export evmopt_optimize_block]
def webOptimizeBlock (fork block : String) : String :=
  match Json.parse block >>= (·.getArr?) with
  | .error e => errJson e
  | .ok orig =>
    let f := (parseFork fork).getD .Cancun
    let items := orig.toList.map (solcItem f)
    let out := optimizeItems f items
    Json.compress <| Json.mkObj <|
      [("before", Json.str (showItems items)), ("after", Json.str (showItems out)),
       ("gas", toJson [itemsCost f items, itemsCost f out]),
       ("bytes", toJson [itemsSize items, itemsSize out])] ++
      if sameItems items out then [] else [("items", Json.arr (itemsJson f orig out))]

/-- The document with each block replaced by its entry of `results`, a JSON array in
    `webBlocks` order (`null` keeps the block). -/
@[export evmopt_rebuild]
def webRebuild (input results : String) : String :=
  match Json.parse input, Json.parse results >>= (·.getArr?) with
  | .ok j, .ok rs =>
    let out := ((mapAsm (fun _ code => do
      let mut acc : Array Json := #[]
      for b in codeBlocks code do
        let i ← get
        set (i + 1)
        acc := acc ++ match (rs[i]? : Option Json) with | some (.arr r) => r | _ => b
      pure acc) j).run 0).1
    out.compress
  | .error e, _ => errJson e
  | _, .error e => errJson e

/-- The items of each block of `webBlocks`. -/
def webItems (input : String) : Except String (Array Json) := do
  let bs ← Json.parse (webBlocks input)
  if let .ok e := bs.getObjValAs? String "error" then throw e
  (← bs.getObjValAs? (Array Json) "blocks").mapM (·.getObjVal? "items")

/-- The optimised items of one block, `null` if unchanged. -/
def webOptimizeItems (fork : String) (items : Json) : Except String Json := do
  let r ← Json.parse (webOptimizeBlock fork items.compress)
  pure ((r.getObjVal? "items").toOption.getD .null)

/-- `webItems`, `webOptimizeItems` on each block, `webRebuild`; `.error` on bad input. -/
def webOptimizeAll (fork input : String) : Except String String := do
  let res ← (← webItems input).mapM (webOptimizeItems fork)
  pure (webRebuild input (Json.arr res).compress)

end EvmOpt
