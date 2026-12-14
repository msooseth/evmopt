# Split EVM bytecode into evmopt basic blocks, one "<pc>\t<block>" per line (cut -f2 for evmopt optimize).
# usage: blocks.py <file.bin> <start> [<end>]
import sys
from evmdis import disasm, read_code

ENDS = {"JUMPDEST", "JUMP", "JUMPI", "STOP", "RETURN", "REVERT", "INVALID", "SELFDESTRUCT", "CALL",
        "CALLCODE", "DELEGATECALL", "STATICCALL", "CREATE", "CREATE2", "PC", "GAS", "EXP", "CALLDATACOPY",
        "CODECOPY", "EXTCODECOPY", "RETURNDATACOPY", "MCOPY", "MSIZE", "RETURNDATASIZE",
        "LOG0", "LOG1", "LOG2", "LOG3", "LOG4"}

code = read_code(sys.argv[1])[int(sys.argv[2]):int(sys.argv[3]) if len(sys.argv) > 3 else None]
cur, start = [], 0
for pc, op, imm in disasm(code) + [(len(code), "STOP", b"")]:
    if op in ENDS or op.startswith("UNK"):
        if len(cur) > 1:
            print(f"{start}\t{' '.join(cur)}")
        cur = []
        continue
    if not cur:
        start = pc
    cur.append(f"{op} 0x{imm.hex()}" if imm else op)
