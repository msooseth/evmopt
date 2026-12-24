import EvmOpt

open EvmOpt

def hex (s : String) : ByteArray :=
  let d (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
  let rec go : List Char → ByteArray → ByteArray
    | a :: b :: r, acc => go r (acc.push (UInt8.ofNat (16 * d a + d b)))
    | _, acc => acc
  go (s.toList.filter (· != ' ')) .empty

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
