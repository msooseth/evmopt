import EvmOpt
import EvmOpt.Asm

open EvmOpt EvmSemantics EvmSemantics.EVM

def blk (s : String) : StackBlock :=
  (parseBlock s).filterMap fun | .ins (.base i) => some i | _ => none

def opt (s : String) (f : Fork := .Cancun) : String :=
  " ".intercalate ((EffBlock.optimize f ((blk s).map .base)).map EffInstr.show)

def ok (a b : String) (f : Fork := .Cancun) : Bool := StackBlock.check f (blk a) (blk b)

#guard opt "SWAP1 SWAP1" = ""
#guard opt "SWAP3 SWAP3 DUP1" = "DUP1"
#guard opt "DUP3 POP" = ""
#guard opt "PUSH1 0x05 POP" = ""
#guard opt "ADD POP" = "POP POP"
#guard opt "ADDMOD POP" = "POP POP POP"
#guard opt "PUSH1 0x05 PUSH1 0x03 ADD" = "PUSH1 0x08"
#guard opt "PUSH1 0x03 PUSH1 0x05 SUB" = "PUSH1 0x02"
-- folding to a PUSH32 would grow the code: kept
#guard opt "PUSH1 0x01 PUSH1 0x00 SUB" = "PUSH0 NOT"
#guard opt "PUSH1 0x07 PUSH1 0x05 PUSH1 0x03 ADDMOD" = "PUSH1 0x01"
#guard opt "PUSH1 0x00 ISZERO" = "PUSH1 0x01"
#guard opt "PUSH0 ADD" = ""
#guard opt "PUSH1 0x01 MUL" = ""
#guard opt "PUSH0 MUL" = "POP PUSH0"
#guard opt "PUSH0 SWAP1 SUB" = ""
#guard opt "PUSH1 0x01 SWAP1 DIV" = ""
#guard opt "DUP1 SUB" = "POP PUSH0"
#guard opt "DUP1 XOR" = "POP PUSH0"
-- saves 1 gas for 1 extra byte: rejected by the size policy
#guard opt "DUP1 EQ" = "DUP1 EQ"
#guard opt "DUP1 AND" = ""
#guard opt "SWAP1 ADD" = "ADD"
#guard opt "SWAP1 LT" = "GT"
#guard opt "SWAP1 SGT" = "SLT"
#guard opt "NOT NOT" = ""
#guard opt "ISZERO ISZERO ISZERO" = "ISZERO"
#guard opt "PUSH0 SHL" = ""
#guard opt "PUSH0 SHR" = ""
#guard opt "PUSH0 EQ" = "ISZERO"
#guard opt "PUSH1 0x01 SWAP1 LT" = "ISZERO"
#guard opt "PUSH1 0x01 GT" = "ISZERO"
#guard opt "PUSH0 SWAP1 LT" = "POP PUSH0"
#guard opt "PUSH0 GT" = "POP PUSH0"
#guard opt "PUSH2 0x0005" = "PUSH1 0x05"
#guard opt "PUSH1 0x00" = "PUSH0"
-- PUSH0 does not exist before Shanghai.
#guard opt "PUSH1 0x00" (f := .Berlin) = "PUSH1 0x00"
#guard opt "PUSH0 MUL" (f := .Berlin) = "PUSH0 MUL"
-- cascading: PUSH a PUSH b ADD then the folded constant feeds MUL by 1
#guard opt "PUSH1 0x02 PUSH1 0x03 ADD PUSH1 0x01 MUL" = "PUSH1 0x05"

-- gasol's claimed optimum for examples/blocks/redundant_swap.txt validates.
#guard ok "SWAP1 SWAP4 DUP5 SWAP2 SWAP1" "DUP2 SWAP5"
#guard !ok "SWAP1 SWAP4 DUP5 SWAP2 SWAP1" "DUP2 SWAP4"
-- gasol-bugs.md 1-3: the buggy rules' outputs are rejected, the correct ones accepted.
#guard !ok "DUP1 DIV" "POP PUSH1 0x01"
#guard !ok "PUSH0 SHL" "POP PUSH0"
#guard ok "PUSH0 SWAP1 SHL" "POP PUSH0"
#guard !ok "PUSH0 SWAP1 SHL" ""
-- candidates must not read deeper or cost more
#guard !ok "POP" "SWAP1 POP POP PUSH0 ADD"
#guard !ok "DUP1" "DUP2"
-- gasol outputs validated via absorption / cancellation rules
#guard ok "DUP2 DUP2 OR DUP3 OR" "DUP1 DUP3 OR"
#guard ok "DUP1 DUP3 XOR DUP3 XOR" "DUP1"
#guard ok "DUP2 DUP2 AND DUP3 OR" "DUP2 POP DUP2"
-- gasol-bugs.md A-D: gasol's wrong constant folds are rejected
#guard !ok "PUSH1 0x03 PUSH32 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff DIV"
  "PUSH32 0x5555555555555400000000000000000000000000000000000000000000000000"
#guard !ok "PUSH1 0x03 PUSH32 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff SMOD"
  "PUSH0"
#guard opt "PUSH1 0x03 PUSH32 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff DIV"
  = "PUSH32 0x" ++ String.join (List.replicate 32 "55")

-- search (validated by check) finds gasol's optimum and removes dead computation
#guard opt "SWAP1 SWAP4 DUP5 SWAP2 SWAP1" = "DUP2 SWAP5"
#guard opt "DUP3 DUP3 ADD SWAP2 POP SWAP1 POP" = "SWAP1 POP"
#guard opt "SWAP2 SWAP1 SWAP2 SWAP1" = "SWAP1 SWAP2"
#guard opt "PUSH1 0x01 DUP2 ADD SWAP1 POP" = "PUSH1 0x01 ADD"
#guard opt "DUP1 DUP3 XOR DUP3 XOR" = "DUP1"

-- env reads (gasol interesting_examples/caller_redundant_check.txt)
#guard opt "CALLER PUSH20 0xffffffffffffffffffffffffffffffffffffffff AND PUSH1 0x00" = "CALLER PUSH0"
#guard ok "CALLER PUSH20 0xffffffffffffffffffffffffffffffffffffffff AND" "CALLER"
#guard !ok "CALLVALUE PUSH20 0xffffffffffffffffffffffffffffffffffffffff AND" "CALLVALUE"
#guard opt "CALLER CALLER EQ" = "PUSH1 0x01"
#guard opt "PUSH0 CALLDATALOAD DUP1 POP" = "PUSH0 CALLDATALOAD"

-- DUP of a known zero becomes PUSH0 (gasol corpus pattern)
#guard opt "PUSH0 DUP1 PUSH1 0x40 DUP4 DUP6 SUB SLT ISZERO" = "PUSH0 PUSH0 PUSH1 0x40 DUP4 DUP6 SUB SLT ISZERO"
#guard opt "PUSH0 DUP1 PUSH0 DUP1 PUSH1 0x80 DUP6 DUP8 SUB SLT ISZERO" = "PUSH0 PUSH0 PUSH0 PUSH0 PUSH1 0x80 DUP6 DUP8 SUB SLT ISZERO"
#guard opt "PUSH1 0x00 DUP1" (f := .Berlin) = "PUSH1 0x00 DUP1"
-- greedy scheduler with CSE and solc-style constant recipes (gasol corpus block)
#guard opt "DUP2 PUSH1 0x01 PUSH1 0x01 PUSH1 0xa0 SHL SUB AND DUP4 PUSH1 0x01 PUSH1 0x01 PUSH1 0xa0 SHL SUB AND EQ"
  = "PUSH1 0x01 DUP1 PUSH1 0xa0 SHL SUB DUP1 DUP5 AND SWAP1 DUP4 AND EQ"
-- the mask stays a short recipe (folding to PUSH20 would add 13 bytes); DUP1 saves a byte
#guard opt "PUSH1 0x01 PUSH1 0x01 PUSH1 0xa0 SHL SUB" = "PUSH1 0x01 DUP1 PUSH1 0xa0 SHL SUB"
-- gasol type-2 rules
#guard ok "DUP2 DUP2 XOR ISZERO" "DUP2 DUP2 EQ"
#guard ok "DUP2 DUP2 SUB ISZERO" "DUP2 DUP2 EQ"
#guard ok "PUSH0 SWAP1 GT ISZERO" "ISZERO"
#guard ok "ISZERO PUSH1 0x01 EQ" "ISZERO"
#guard ok "LT ISZERO ISZERO" "LT"
#guard !ok "ADD ISZERO ISZERO" "ADD"
#guard ok "PUSH1 0x01 SWAP1 SHL MUL" "SHL"
#guard ok "PUSH1 0x01 SWAP1 SHL SWAP1 DIV" "SHR"
#guard opt "SUB ISZERO" = "EQ"
#guard opt "XOR ISZERO" = "EQ"

-- effect blocks: stack code around memory/storage ops is optimised, effects keep their order
def eblk (s : String) : EffBlock :=
  (parseBlock s).filterMap fun | .ins x => some x | _ => none

def eopt (s : String) (f : Fork := .Cancun) : String :=
  " ".intercalate ((EffBlock.optimize f (eblk s)).map EffInstr.show)

#guard eopt "CALLER PUSH1 0x00 MSTORE PUSH1 0x20 PUSH1 0x00 KECCAK256 SLOAD DUP1 PUSH1 0x01 ADD SWAP1 POP"
  = "CALLER PUSH0 MSTORE PUSH1 0x20 PUSH0 KECCAK256 SLOAD PUSH1 0x01 ADD"
#guard eopt "PUSH1 0x08 SLOAD SWAP1 MLOAD SWAP1 DUP2 MSTORE SWAP1 DUP2 SWAP1 PUSH1 0x20 DUP3 ADD SWAP1"
  = "PUSH1 0x08 SLOAD SWAP1 MLOAD SWAP1 DUP2 MSTORE PUSH1 0x20 DUP2 ADD DUP2 SWAP3"
-- effects may not be dropped or reordered (milestone 1)
#guard !EffBlock.check .Cancun (eblk "PUSH0 MLOAD POP") (eblk "")
#guard !EffBlock.check .Cancun (eblk "PUSH0 SLOAD PUSH1 0x01 SLOAD") (eblk
    "PUSH1 0x01 SLOAD PUSH0 SLOAD SWAP1")
#guard EffBlock.check .Cancun (eblk "PUSH0 MLOAD DUP1 ADD") (eblk "PUSH0 MLOAD DUP1 ADD")
-- adjacent MSTOREs to disjoint constant 32-byte ranges commute (Solidity's mapping slot)
#guard EffBlock.check .Cancun (eblk "CALLER PUSH0 MSTORE PUSH1 0x01 PUSH1 0x20 MSTORE")
  (eblk "PUSH1 0x01 PUSH1 0x20 MSTORE CALLER PUSH0 MSTORE")
#guard (EffBlock.counterexample .Cancun (eblk "PUSH1 0x01 PUSH0 MSTORE PUSH0 NOT PUSH1 0x20 MSTORE")
  (eblk "PUSH0 NOT PUSH1 0x20 MSTORE PUSH1 0x01 PUSH0 MSTORE")).isNone
#guard !EffBlock.check .Cancun (eblk "PUSH1 0x01 PUSH0 MSTORE PUSH0 NOT PUSH1 0x10 MSTORE")
  (eblk "PUSH0 NOT PUSH1 0x10 MSTORE PUSH1 0x01 PUSH0 MSTORE")
#guard (EffBlock.counterexample .Cancun (eblk "PUSH1 0x01 PUSH0 MSTORE PUSH0 NOT PUSH1 0x10 MSTORE")
  (eblk "PUSH0 NOT PUSH1 0x10 MSTORE PUSH1 0x01 PUSH0 MSTORE")).isSome
#guard !EffBlock.check .Cancun (eblk "CALLER DUP2 MSTORE PUSH1 0x01 PUSH1 0x20 MSTORE")
  (eblk "PUSH1 0x01 PUSH1 0x20 MSTORE CALLER DUP2 MSTORE")
#guard !EffBlock.check .Cancun (eblk "CALLER PUSH0 MSTORE8 PUSH1 0x01 PUSH1 0x20 MSTORE")
  (eblk "PUSH1 0x01 PUSH1 0x20 MSTORE CALLER PUSH0 MSTORE8")
-- concrete differential on effect blocks catches overlap-unaware store-to-load forwarding
#guard (EffBlock.counterexample .Cancun
  (eblk "DUP1 PUSH0 MSTORE DUP2 PUSH1 0x10 MSTORE PUSH0 MLOAD")
  (eblk "DUP1 PUSH0 MSTORE DUP2 PUSH1 0x10 MSTORE DUP1")).isSome
#guard (EffBlock.counterexample .Cancun
  (eblk "DUP1 PUSH0 MSTORE DUP2 PUSH1 0x20 MSTORE PUSH0 MLOAD")
  (eblk "DUP1 PUSH0 MSTORE DUP2 PUSH1 0x20 MSTORE DUP1")).isNone

-- assembler constants are opaque atoms: blocks are no longer cut at them
def topt (s : String) (f : Fork := .Cancun) : String :=
  " ".intercalate ((optimizeItems f (parseBlock s)).map Item.show)

#guard topt "PUSH [tag] 7 SWAP1 SWAP1 PUSH1 0x01 PUSH1 0x02 ADD" = "PUSH [tag] 7 PUSH1 0x03"
#guard topt "PUSH [tag] 7 DUP1 POP" = "PUSH [tag] 7"
-- a tag is not a known constant: no folding through it
#guard topt "PUSH [tag] 7 PUSH1 0x00 ADD" = "PUSH [tag] 7"
#guard topt "PUSH [tag] 7 PUSH [tag] 8 EQ" = "PUSH [tag] 7 PUSH [tag] 8 EQ"

-- 5-wide windows find in-place updates at depth (gasol's SWAP3 PUSH1 0x20 ADD SWAP3 form)
#guard eopt "SWAP8 POP PUSH1 0x20 DUP4 ADD SWAP3 POP POP PUSH1 0x01 ADD"
  = "SWAP8 POP SWAP2 PUSH1 0x20 ADD SWAP2 POP PUSH1 0x01 ADD"
-- exponential term trees are left alone instead of hanging the optimiser
def dupAdd (n : Nat) : String := "CALLER" ++ String.join (List.replicate n " DUP1 ADD")
#guard maxTermSize (eblk (dupAdd 24)) > termSizeLimit
#guard eopt (dupAdd 24) = "CALLER" ++ String.join (List.replicate 24 " DUP1 ADD")

-- SSTORE/TSTORE are effects, not barriers
#guard eopt "PUSH1 0x01 PUSH1 0x02 ADD PUSH0 SSTORE DUP1 POP" = "PUSH1 0x03 PUSH0 SSTORE"
#guard eopt "CALLER DUP1 PUSH0 TSTORE POP" = "CALLER PUSH0 TSTORE"
#guard !EffBlock.check .Cancun (eblk "PUSH1 0x01 PUSH0 SSTORE PUSH1 0x02 PUSH0 SSTORE")
  (eblk "PUSH1 0x02 PUSH0 SSTORE PUSH1 0x01 PUSH0 SSTORE")
-- the SSTORE sentry sees the gas left: no stack work may move in front of an SSTORE
#guard !EffBlock.check .Cancun (eblk "PUSH1 0x01 PUSH0 SSTORE PUSH1 0x02 PUSH1 0x03 ADD")
  (eblk "PUSH1 0x05 PUSH1 0x01 PUSH0 SSTORE")
#guard EffBlock.check .Cancun (eblk "PUSH1 0x02 PUSH1 0x03 ADD PUSH1 0x01 PUSH0 SSTORE")
  (eblk "PUSH1 0x05 PUSH1 0x01 PUSH0 SSTORE")
