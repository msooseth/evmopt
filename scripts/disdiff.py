# Diff two EVM binaries by instruction, explaining changed jump targets and code lengths by the pc shift.
# usage: disdiff.py [--code-start N] [--listings DIR] <old.bin> <new.bin>
#   --code-start: where the code that jump targets index starts (12 for a geas -a deploy binary)
import argparse, difflib
from evmdis import disasm, read_code

ap = argparse.ArgumentParser()
ap.add_argument("--code-start", type=int, default=0)
ap.add_argument("--listings")
ap.add_argument("old")
ap.add_argument("new")
args = ap.parse_args()
off = args.code_start

ca, cb = read_code(args.old), read_code(args.new)
a, b = disasm(ca), disasm(cb)
if args.listings:
    for name, d in (("old", a), ("new", b)):
        with open(f"{args.listings}/{name}.asm", "w") as f:
            f.writelines(f"{pc:5d}  {op} 0x{imm.hex()}\n" if imm else f"{pc:5d}  {op}\n" for pc, op, imm in d)

sm = difflib.SequenceMatcher(None, [x[1:] for x in a], [x[1:] for x in b], autojunk=False)
ops = sm.get_opcodes()
pcmap = {len(ca): len(cb)}
for t, i1, i2, j1, j2 in ops:
    if t == "equal" or (t == "replace" and i2 - i1 == j2 - j1):
        pcmap.update((a[i1 + k][0], b[j1 + k][0]) for k in range(i2 - i1))

def show(x):
    return f"{x[0]:5d}  {x[1]} {'0x' + x[2].hex() if x[2] else ''}".rstrip() if x else "    -"

diffs, unexplained = [], []
for t, i1, i2, j1, j2 in ops:
    if t == "equal":
        continue
    for k in range(max(i2 - i1, j2 - j1)):
        x = a[i1 + k] if i1 + k < i2 else None
        y = b[j1 + k] if j1 + k < j2 else None
        line = f"old {show(x):28s} | new {show(y)}"
        if x and y and x[1] == y[1] and x[2]:
            u, v = int.from_bytes(x[2], "big") + off, int.from_bytes(y[2], "big") + off
            if pcmap.get(u) == v:
                diffs.append(line + ("   code length" if u == len(ca) else "   jump target, remapped"))
                continue
        diffs.append(line)
        unexplained.append(line)

print("\n".join(diffs))
print(f"\n{len(diffs)} differing instructions, {len(unexplained)} not explained by the pc shift:")
print("\n".join(unexplained))
