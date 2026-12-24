# Make RETURNDATASIZE (2 gas) a constant with one identity call at entry, and use it for the PUSH/DUPs (3 gas)
# of that constant; traces of the calldata files (needs geth's evm) pick the constant. Writes only what
# `evmopt verify-retsize` (run `lake build` first) accepts.
# usage: retsize.py <runtime.hex> <out.hex> <calldata.hex>...
import sys, os, json, subprocess, collections, tempfile, concurrent.futures as F
from evmdis import disasm, read_code
code=read_code(sys.argv[1]); ins=disasm(code); at={p:i for i,(p,_,_) in enumerate(ins)}
BAD={"CALL","CALLCODE","DELEGATECALL","STATICCALL","CREATE","CREATE2","RETURNDATASIZE","RETURNDATACOPY","MSIZE","GAS","CODESIZE","CODECOPY","EXTCODECOPY"}
HALT={"STOP","RETURN","REVERT","INVALID","SELFDESTRUCT"}; M=2**256; LIM=64
ARITY=dict(ADD=2,MUL=2,SUB=2,DIV=2,SDIV=2,MOD=2,SMOD=2,ADDMOD=3,MULMOD=3,EXP=2,SIGNEXTEND=2,LT=2,GT=2,SLT=2,SGT=2,EQ=2,ISZERO=1,AND=2,OR=2,XOR=2,NOT=1,BYTE=2,SHL=2,SHR=2,SAR=2,KECCAK256=2,
 ADDRESS=0,BALANCE=1,ORIGIN=0,CALLER=0,CALLVALUE=0,CALLDATALOAD=1,CALLDATASIZE=0,GASPRICE=0,EXTCODESIZE=1,EXTCODEHASH=1,BLOCKHASH=1,COINBASE=0,TIMESTAMP=0,NUMBER=0,PREVRANDAO=0,GASLIMIT=0,CHAINID=0,SELFBALANCE=0,BASEFEE=0,BLOBHASH=1,BLOBBASEFEE=0,MLOAD=1,SLOAD=1,TLOAD=1)
NORES=dict(POP=1,MSTORE=2,MSTORE8=2,SSTORE=2,TSTORE=2,CALLDATACOPY=3,MCOPY=3,LOG0=2,LOG1=3,LOG2=4,LOG3=5,LOG4=6)
def byte(i,x): return (x>>(8*(31-i)))&255 if i<32 else 0
FN={"ADD":lambda a,b:(a+b)%M,"SUB":lambda a,b:(a-b)%M,"MUL":lambda a,b:a*b%M,"AND":lambda a,b:a&b,"OR":lambda a,b:a|b,"XOR":lambda a,b:a^b,
    "SHL":lambda a,b:(b<<a)%M if a<256 else 0,"SHR":lambda a,b:b>>a if a<256 else 0,"BYTE":byte}
def op(o,a):
    if o=="BYTE" and a[0] is None and a[1]: return cap({byte(i,x) for x in a[1] for i in range(33)})
    if o=="AND" and (a[0] is None)!=(a[1] is None):
        m=a[0] or a[1]
        if max(m)<LIM: return frozenset(range(max(m)+1))
    if o in FN and all(x is not None for x in a) and len(a[0])*len(a[1])<=4096: return cap({FN[o](x,y) for x in a[0] for y in a[1]})
    return None
def cap(s): return frozenset(s) if len(s)<=256 else None
# value sets for every stack slot at every (pc, height); None = unknown value
def analyse():
    st={(0,0):()}; work=[(0,0)]; slot=collections.defaultdict(set); steps=0
    while work:
        k=work.pop(); s=list(st[k]); i=at[k[0]]
        def go(p):
            kk=(p,len(s)); old=st.get(kk); new=tuple(s)
            if old is not None: new=tuple(None if x is None or y is None else cap(x|y) for x,y in zip(old,new))
            if new!=old: st[kk]=new; work.append(kk)
        while True:
            steps+=1
            if steps>5_000_000: sys.exit("analysis did not converge")
            p,o,im=ins[i]
            if o.startswith("PUSH"): s.append(frozenset([int.from_bytes(im,"big")]))
            elif o.startswith("DUP"):
                n=int(o[3:]); 
                if n>len(s): break
                s.append(s[-n]); slot[p].add(s[-1])
            elif o.startswith("SWAP"):
                n=int(o[4:])
                if n+1>len(s): break
                s[-1],s[-1-n]=s[-1-n],s[-1]
            elif o=="PC": s.append(frozenset([p]))
            elif o=="JUMPDEST": pass
            elif o in("JUMP","JUMPI"):
                t=s.pop(); 
                if o=="JUMPI": s.pop()
                if t is None: sys.exit(f"unresolved jump at {p}")
                for q in t:
                    if q in at and ins[at[q]][1]=="JUMPDEST": go(q)
                if o=="JUMPI": go(ins[i+1][0])
                break
            elif o in HALT or o.startswith("UNK"): break
            elif o in ARITY:
                n=ARITY[o]
                if n>len(s): break
                a=[s.pop() for _ in range(n)]; s.append(op(o,a))
            elif o in NORES:
                if NORES[o]>len(s): break
                for _ in range(NORES[o]): s.pop()
            else: sys.exit("unsupported "+o)
            i+=1
            if i>=len(ins): break
            if ins[i][1]=="JUMPDEST": go(ins[i][0]); break
    return st,slot
def run(codehex,f,trace=False):
    with tempfile.NamedTemporaryFile("w",suffix=".hex") as t:
        t.write(codehex); t.flush()
        r=subprocess.run(["evm","run","--codefile",t.name,"--inputfile",f,"--gas","10000000"]+(["--trace","--trace.nostack"] if trace else ["--statdump"]),capture_output=True,text=True)
    out=r.stderr+r.stdout
    if trace: return collections.Counter(json.loads(l)["pc"] for l in out.splitlines() if l.startswith('{"pc"'))
    g=int([l for l in out.splitlines() if "gas used" in l][0].split()[-1]); return g,[l for l in out.splitlines() if l.startswith("0x") or "error" in l]
st,slot=analyse(); reach={p for p,_ in st}
# opcodes only matter where control can reach; the block of each reached entry
live=set()
for p in reach:
    i=at[p]
    while i<len(ins):
        live.add(ins[i][0]); o=ins[i][1]
        if o in HALT or o in("JUMP",) or o.startswith("UNK"): break
        i+=1
        if i<len(ins) and ins[i][1]=="JUMPDEST": break
bad={o for p,o,_ in ins if p in live and o in BAD}
if bad: sys.exit(f"not applicable: uses {bad}")
print(f"{len(st)} abstract states, {len(live)} live instructions")
vec=sys.argv[3:]
with F.ThreadPoolExecutor(10) as ex: cnts=list(ex.map(lambda f:run(code.hex(),f,True),vec))
cnt=collections.Counter(); [cnt.update(c) for c in cnts]
cand=collections.defaultdict(list); lost=collections.Counter()
for i,(p,o,im) in enumerate(ins):
    if p not in live or not cnt[p]: continue
    if o.startswith("DUP") and len(slot[p])==1:
        v=next(iter(slot[p]))
        if v is not None and len(v)==1: cand[next(iter(v))].append((p,None))
    elif o.startswith("PUSH") and len(im)>=1 and 0<int.from_bytes(im,"big"):
        # keep the block's length: widen a neighbouring push by the freed bytes, never moving PC/JUMPDEST
        free=len(im); w=None; END=("PC","JUMP","JUMPI","JUMPDEST")
        for r in (range(i+1,len(ins)),range(i-1,-1,-1)):
            for j in r:
                q,o2,im2=ins[j]
                if o2 in END or o2 in HALT: break
                if o2.startswith("PUSH") and im2 and len(im2)+free<=32 and w is None: w=q
            if w is not None: break
        if w is not None: cand[int.from_bytes(im,"big")].append((p,w))
best=sorted(((sum(cnt[p] for p,_ in v)/len(vec),K,len(v)) for K,v in cand.items()),reverse=True)
print("constants by uses per call:",[(hex(K),round(u),f"{n} sites") for u,K,n in best[:5]])
def build(K):
    new={p:(o,im) for p,o,im in ins}; used=set()
    for p,w in cand[K]:
        if w is None: new[p]=("RETURNDATASIZE",b"")
        elif w not in used and new[p][0]!="RETURNDATASIZE" and p not in used and new[w][0]!="RETURNDATASIZE":
            n=len(new[p][1]); im=bytes(n)+new[w][1]
            if len(im)>32: continue
            new[p]=("RETURNDATASIZE",b""); new[w]=(f"PUSH{len(im)}",im); used.add(w)
    enc=lambda o,im: (bytes([0x3d]) if o=="RETURNDATASIZE" else bytes([0x5f+len(im)])+im if o.startswith("PUSH") else None)
    out=bytearray()
    for p,o,im in ins:
        e=enc(*new[p]) ; out+= e if e is not None else code[p:p+1]
    out=bytes(out); assert len(out)==len(code)
    # move the entry block behind the end, after the priming call
    moved=bytearray(); i=0; tail=b""
    od=disasm(out)
    while True:
        p,o,im=od[i]; assert o!="PC"
        moved+=out[p:p+1+len(im)]; i+=1
        if o in HALT or o=="JUMP": break
        if o=="JUMPI" or od[i][1]=="JUMPDEST":
            q=od[i][0]
            if od[i][1]!="JUMPDEST": sys.exit("entry falls through to a non-JUMPDEST")
            tail=b"\x61"+q.to_bytes(2,"big")+b"\x56"; break
    assert len(moved)>=4
    k=K.to_bytes(max(1,(K.bit_length()+7)//8),"big"); pk=bytes([0x5f+len(k)])+k
    prime=bytes.fromhex("5b5f5f")+pk+bytes.fromhex("5f60045afa50")
    # the rest of the instruction cut at byte 4 must not decode as a PUSH that swallows a JUMPDEST
    cut=next(p for p,_,_ in od if p>=4)
    new=b"\x61"+len(out).to_bytes(2,"big")+b"\x56"+bytes(cut-4)+out[cut:]+prime+bytes(moved)+tail
    jd=lambda c,lo,hi:[p for p,o,_ in disasm(c) if o=="JUMPDEST" and lo<=p<hi]
    assert jd(new,cut,len(code))==jd(code,cut,len(code))
    return new
with F.ThreadPoolExecutor(10) as ex:
    base=list(ex.map(lambda f:run(code.hex(),f),vec)); res=[]
    for u,K,n in best[:3]:
        if K>4096: continue
        b=build(K); r=list(ex.map(lambda f:run(b.hex(),f),vec)); ok=all(x[1]==y[1] for x,y in zip(base,r))
        d=sum(x[0]-y[0] for x,y in zip(base,r))/len(vec); res.append((d,K,b,r)); print(f"K={hex(K)}: mean saving {d:.0f} gas, {'results agree' if ok else 'RESULTS DIFFER'}, bytes {len(code)} -> {len(b)}")
d,K,b,r=max(res); 
if d>0:
    evmopt=os.path.join(os.path.dirname(os.path.abspath(__file__)),"../.lake/build/bin/evmopt")
    with tempfile.NamedTemporaryFile("w",suffix=".hex") as t:
        t.write(b.hex()); t.flush()
        v=subprocess.run([evmopt,"verify-retsize",sys.argv[1],t.name],capture_output=True,text=True)
    print("evmopt:",(v.stdout+v.stderr).strip())
    if v.returncode: sys.exit("not written")
    open(sys.argv[2],"w").write("0x"+b.hex()); print("wrote",sys.argv[2],"max gas",max(x[0] for x in base),"->",max(x[0] for x in r))
else: print("no constant pays for the call")
