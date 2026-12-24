import EvmOpt.Web

open EvmOpt Lean

def doc : String := r#"{"contracts":{"a.sol:A":{"asm":{".code":[{"begin":0,"end":9,"name":"tag","source":0,"value":"1"},{"begin":0,"end":9,"name":"JUMPDEST","source":0},{"begin":1,"end":2,"name":"PUSH","source":0,"value":"5"},{"begin":3,"end":4,"name":"PUSH","source":0,"value":"3"},{"begin":5,"end":6,"name":"ADD","source":0},{"begin":7,"end":8,"name":"PUSH [tag]","source":0,"value":"1"},{"begin":7,"end":8,"name":"JUMP","source":0}],".data":{"0":{".code":[{"begin":2,"end":3,"name":"DIFFICULTY","source":1},{"begin":4,"end":5,"name":"SWAP1","source":1},{"begin":4,"end":5,"name":"SWAP1","source":1},{"begin":6,"end":7,"name":"STOP","source":1}]}}}},"c.sol:C":{}},"version":"0.8.30"}"#

-- no results: the document comes back unchanged
#guard webRebuild doc "[]" == (Json.parse doc).toOption.get!.compress

#guard ((Json.parse (webBlocks doc)).toOption.bind fun j =>
  (j.getObjValAs? (Array Json) "blocks").toOption.map (·.size)) == some 3

#guard (webBlocks "nonsense").startsWith "{\"error\":"

-- the new PUSH gets the block's first location; the tag push and DIFFICULTY keep their items
#guard (webOptimizeAll "cancun" doc).toOption == some r#"{"contracts":{"a.sol:A":{"asm":{".code":[{"begin":0,"end":9,"name":"tag","source":0,"value":"1"},{"begin":0,"end":9,"name":"JUMPDEST","source":0},{"begin":0,"end":9,"name":"PUSH","source":0,"value":"8"},{"begin":7,"end":8,"name":"PUSH [tag]","source":0,"value":"1"},{"begin":7,"end":8,"name":"JUMP","source":0}],".data":{"0":{".code":[{"begin":2,"end":3,"name":"DIFFICULTY","source":1},{"begin":6,"end":7,"name":"STOP","source":1}]}}}},"c.sol:C":{}},"version":"0.8.30"}"#

#guard (webRetsize "cancun" "0x603e5f505b805f5260205ff3" "62" "" "").startsWith "{\"bytes\":[12,31],"
#guard (webRetsize "cancun" "0x603e5f505b805f5260205ff3" "" "" "").startsWith "{\"error\":"
#guard (webRetsize "london" "0x603e5f505b805f5260205ff3" "62" "" "").startsWith "{\"error\":"
