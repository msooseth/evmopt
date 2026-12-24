import EvmOpt

open EvmOpt EvmSemantics

def hex (s : String) : ByteArray := (ofHex s).get!

def accepts (a b : String) : Bool := (RetSize.verify (hex a) (hex b)).toOption.isSome

-- PUSH1 62 PUSH0 POP | JUMPDEST DUP1 PUSH0 MSTORE PUSH1 32 PUSH0 RETURN
def orig := "603e5f50 5b805f5260205ff3"
def prime := "5b5f5f603e5f60045afa50"

#guard accepts orig ("61000c56 5b3d5f5260205ff3" ++ prime ++ "603e5f50 61000456")
-- a wider PUSH elsewhere in the block pays for the bytes of a replaced one
#guard accepts "603e5f50 5b603e5f5260205ff3" ("61000d56 5b3d5f526100205ff3" ++ prime ++ "603e5f50 61000456")
-- the slot holds 61
#guard !accepts "603d5f50 5b805f5260205ff3" ("61000c56 5b3d5f5260205ff3" ++ prime ++ "603d5f50 61000456")
-- RETURN became REVERT
#guard !accepts orig ("61000c56 5b3d5f5260205ffd" ++ prime ++ "603e5f50 61000456")
-- the call goes to MODEXP
#guard !accepts orig ("61000c56 5b3d5f5260205ff3" ++ "5b5f5f603e5f60055afa50" ++ "603e5f50 61000456")
-- the jump back misses the JUMPDEST
#guard !accepts orig ("61000c56 5b3d5f5260205ff3" ++ prime ++ "603e5f50 61000556")
-- the original reads RETURNDATASIZE, or GAS
#guard !accepts "603e5f50 5b3d5f5260205ff3" ("61000c56 5b3d5f5260205ff3" ++ prime ++ "603e5f50 61000456")
#guard !accepts "603e5f50 5b5a5f5260205ff3" ("61000c56 5b5a5f5260205ff3" ++ prime ++ "603e5f50 61000456")
-- a bad jump of the original (to 8) would land on the added JUMPDEST; one to 12 stays bad
#guard !accepts "603e5f50 5b600856" ("61000856 5b600856" ++ prime ++ "603e5f50 61000456")
#guard accepts "603e5f50 5b600c56" ("61000856 5b600c56" ++ prime ++ "603e5f50 61000456")
-- INVALID stays INVALID
#guard accepts "603e5f50 5bfe" ("61000656 5bfe" ++ prime ++ "603e5f50 61000456")
#guard !accepts "603e5f50 5bfe" ("61000656 5b00" ++ prime ++ "603e5f50 61000456")

def proposed (a : String) (runs : Nat) : Option Nat :=
  match RetSize.propose (hex a) #[.replicate (hex a).size runs] with
  | .ok (some (r, _)) => if accepts a (toHex r.code) then some r.const.toNat else none
  | _ => none

-- 32 and 62 tie: either can go if the other is widened, or its DUP becomes a PUSH
#guard (proposed orig 1000).any [32, 62].contains
#guard (proposed "603e5f50 5b603e5f5260205ff3" 1000).any [32, 62].contains
#guard proposed orig 10 = none
#guard proposed "603e5f50 5b5a5f5260205ff3" 1000 = none

#guard (RetSize.proposeConst (hex orig) 62).toOption.any (·.sites.length == 1)
#guard (RetSize.proposeConst (hex orig) 61).toOption.isNone
#guard (RetSize.proposeConst (hex orig) 0).toOption.isNone

-- PUSH1 62 PUSH0 POP | JUMPDEST PUSH1 14 PUSH1 41 MSTORE8 DUP1 PUSH0 MSTORE STOP; 33 bytes, then padding
def stored := "603e5f50 5b600e602953805f5200"
def lowCode (mid : String) (pad : Nat) : String :=
  "61000e56 5b" ++ mid ++ "5f5200" ++ prime ++ "603e5f50 61000456" ++ String.join (List.replicate pad "00")

#guard accepts stored (lowCode "3861002953 80" 237)
-- one byte more or less of padding, a wrong offset, MSTORE for MSTORE8, or another opcode
#guard !accepts stored (lowCode "3861002953 80" 236)
#guard !accepts stored (lowCode "3861002953 80" 238)
#guard !accepts stored (lowCode "3861002853 80" 237)
#guard !accepts stored (lowCode "3861002952 80" 237)
#guard !accepts stored (lowCode "3661002953 80" 237)
-- CODESIZE where the whole word is used
#guard !accepts "603e5f50 5b600e5f5260205ff3" ("61000d56 5b385f526100205ff3" ++ prime ++ "603e5f50 61000456" ++
  String.join (List.replicate 238 "00"))
#guard (RetSize.proposeConst (hex stored) 62 (some 14)).toOption.any fun r =>
  r.lowSites.length == 1 && r.code.size % 256 == 14
#guard (RetSize.proposeConst (hex stored) 62 (some 15)).toOption.isNone
#guard (RetSize.proposeConst (hex stored) 62 (some 256)).toOption.isNone

-- a DUP of a slot that always holds 62 as a PUSH, for the byte freed by RETURNDATASIZE
#guard accepts "603e5f50 5b603e81015f5200" ("61000c56 5b3d603e015f5200" ++ prime ++ "603e5f50 61000456")
#guard !accepts "603e5f50 5b603e81015f5200" ("61000c56 5b3d603d015f5200" ++ prime ++ "603e5f50 61000456")
