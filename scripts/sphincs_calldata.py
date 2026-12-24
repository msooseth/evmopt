# Write verify(bytes,bytes,bytes) calldata for every reference vector. usage: sphincs_calldata.py <vectors.fe> <outdir>
import re
import sys

VERIFY = bytes.fromhex("de8f50a1")


def word(n):
    return n.to_bytes(32, "big")


def encode(args):
    head, tail = b"", b""
    for arg in args:
        head += word(32 * len(args) + len(tail))
        tail += word(len(arg)) + arg + bytes(-len(arg) % 32)
    return VERIFY + head + tail


source = open(sys.argv[1]).read()
count = 0
for name, body in re.findall(r"fn (\w+)\(\) -> \(Bytes, Bytes, Bytes, bool\) \{(.*?)\n\}", source, re.S):
    args = [bytes.fromhex(h) for h in re.findall(r'decode_hex\("([0-9a-f]*)"\)', body)]
    valid = re.search(r"(true|false)\)\s*$", body.strip())
    if len(args) != 3 or not valid:
        sys.exit(f"cannot read vector {name}")
    with open(f"{sys.argv[2]}/{count:02d}-{name}-{valid[1]}.hex", "w") as f:
        f.write(encode(args).hex())
    count += 1
print(f"{count} calldata files")
