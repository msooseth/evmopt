import string

NAMES = {0x00: "STOP", 0x01: "ADD", 0x02: "MUL", 0x03: "SUB", 0x04: "DIV", 0x05: "SDIV", 0x06: "MOD",
         0x07: "SMOD", 0x08: "ADDMOD", 0x09: "MULMOD", 0x0a: "EXP", 0x0b: "SIGNEXTEND", 0x10: "LT",
         0x11: "GT", 0x12: "SLT", 0x13: "SGT", 0x14: "EQ", 0x15: "ISZERO", 0x16: "AND", 0x17: "OR",
         0x18: "XOR", 0x19: "NOT", 0x1a: "BYTE", 0x1b: "SHL", 0x1c: "SHR", 0x1d: "SAR", 0x20: "KECCAK256",
         0x30: "ADDRESS", 0x31: "BALANCE", 0x32: "ORIGIN", 0x33: "CALLER", 0x34: "CALLVALUE",
         0x35: "CALLDATALOAD", 0x36: "CALLDATASIZE", 0x37: "CALLDATACOPY", 0x38: "CODESIZE",
         0x39: "CODECOPY", 0x3a: "GASPRICE", 0x3b: "EXTCODESIZE", 0x3c: "EXTCODECOPY",
         0x3d: "RETURNDATASIZE", 0x3e: "RETURNDATACOPY", 0x3f: "EXTCODEHASH", 0x40: "BLOCKHASH",
         0x41: "COINBASE", 0x42: "TIMESTAMP", 0x43: "NUMBER", 0x44: "PREVRANDAO", 0x45: "GASLIMIT",
         0x46: "CHAINID", 0x47: "SELFBALANCE", 0x48: "BASEFEE", 0x49: "BLOBHASH", 0x4a: "BLOBBASEFEE",
         0x50: "POP", 0x51: "MLOAD", 0x52: "MSTORE", 0x53: "MSTORE8", 0x54: "SLOAD", 0x55: "SSTORE",
         0x56: "JUMP", 0x57: "JUMPI", 0x58: "PC", 0x59: "MSIZE", 0x5a: "GAS", 0x5b: "JUMPDEST",
         0x5c: "TLOAD", 0x5d: "TSTORE", 0x5e: "MCOPY", 0xa0: "LOG0", 0xa1: "LOG1", 0xa2: "LOG2",
         0xa3: "LOG3", 0xa4: "LOG4", 0xf0: "CREATE", 0xf1: "CALL", 0xf2: "CALLCODE", 0xf3: "RETURN",
         0xf4: "DELEGATECALL", 0xf5: "CREATE2", 0xfa: "STATICCALL", 0xfd: "REVERT", 0xfe: "INVALID",
         0xff: "SELFDESTRUCT"}
for _i in range(1, 17):
    NAMES[0x7f + _i] = f"DUP{_i}"
    NAMES[0x8f + _i] = f"SWAP{_i}"


def read_code(path):
    """Raw bytes, or hex text (with or without 0x) as solc writes it."""
    data = open(path, "rb").read()
    text = data.strip().removeprefix(b"0x")
    if text and all(chr(c) in string.hexdigits for c in text):
        return bytes.fromhex(text.decode())
    return data


def disasm(code):
    """[(pc, name, immediate bytes)]; unknown opcodes are named UNKxx."""
    out, i = [], 0
    while i < len(code):
        op = code[i]
        if 0x5f <= op <= 0x7f:
            k = op - 0x5f
            out.append((i, "PUSH0" if k == 0 else f"PUSH{k}", code[i + 1:i + 1 + k]))
            i += 1 + k
        else:
            out.append((i, NAMES.get(op, f"UNK{op:02x}"), b""))
            i += 1
    return out
