#!/usr/bin/env python3
"""Compile solc-bench's fast suite to legacy asm, then run `evmopt stats` on it.

Usage: scripts/solc_bench.py compile [--solc S] [--bench DIR] [--jobs N]
       scripts/solc_bench.py stats [--jobs N] > solc-bench-stats.md
"""
import argparse
import concurrent.futures as cf
import json
import os
import re
import subprocess
import time
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EVMOPT = ROOT / ".lake/build/bin/evmopt"
OUT = ROOT / "solc-bench-contracts"
PIPELINES = {"evmasm": False, "via-ir": True}
TOML_NAME = {"evmasm": "evmasm", "via-ir": "ir"}
FORKS = ["london", "paris", "shanghai", "cancun", "prague", "osaka"]
STATS = re.compile(r": (\d+) blocks, stack-op gas (\d+) -> (\d+), stack-op bytes (\d+) -> (\d+)")


def load(d, prefix=""):
    t = tomllib.loads((d / "benchmarks.toml").read_text())
    out = {}
    for inc in t.pop("include", []):
        out.update(load(d / inc, prefix + inc + "/"))
    for k, v in t.items():
        out[prefix + k] = v
    return out


def physical_cores():
    out = subprocess.run(["lscpu", "-p=core"], capture_output=True, text=True).stdout
    return len({l for l in out.splitlines() if not l.startswith("#")}) or os.cpu_count()


def solc_version(solc):
    out = subprocess.run([solc, "--version"], capture_output=True, text=True).stdout
    return out.split("Version: ", 1)[1].strip()


def compile_one(solc, version, bench, name, pipeline):
    data = json.loads((bench / f"{name}.json").read_text())
    s = data.setdefault("settings", {})
    s["optimizer"] = {"enabled": True, "runs": 200}
    s["viaIR"] = PIPELINES[pipeline]
    s["metadata"] = {"bytecodeHash": "none", "appendCBOR": False}
    # keep the per-file keys: subsets request codegen only for their roots
    sel = s.get("outputSelection")
    if not sel:
        return name, pipeline, "skipped: no codegen requested"
    s["outputSelection"] = {f: {"*": ["evm.legacyAssembly"]} for f in sel}
    r = subprocess.run([solc, "--standard-json", "--allow-paths", str(bench)], input=json.dumps(data),
                       capture_output=True, text=True)
    res = json.loads(r.stdout)
    errs = [e["formattedMessage"] for e in res.get("errors", []) if e["severity"] == "error"]
    if errs:
        return name, pipeline, f"error: {errs[0].splitlines()[0]}"
    contracts = {f"{f}:{c}": {"asm": v["evm"]["legacyAssembly"]}
                 for f, cs in res.get("contracts", {}).items() for c, v in cs.items()
                 if v.get("evm", {}).get("legacyAssembly")}
    if not contracts:
        return name, pipeline, "no code"
    fork = s.get("evmVersion") or "osaka"
    dst = OUT / pipeline / f"{name.replace('/', '__')}.json_solc"
    dst.parent.mkdir(parents=True, exist_ok=True)
    dst.write_text(json.dumps({"solcVersion": version, "evmVersion": fork, "contracts": contracts}))
    return name, pipeline, f"{len(contracts)} contracts, {fork}"


def cmd_compile(a):
    bench = Path(a.bench).resolve()
    version = solc_version(a.solc)
    # a benchmark's `pipelines` leaves out the ones solc fails or hangs on
    jobs = [(n, p) for n, v in load(bench).items() if "fast" in v.get("tags", [])
            for p in PIPELINES if TOML_NAME[p] in v.get("pipelines", TOML_NAME.values())]
    with cf.ThreadPoolExecutor(a.jobs) as ex:
        for f in cf.as_completed([ex.submit(compile_one, a.solc, version, bench, *j) for j in jobs]):
            name, p, msg = f.result()
            print(f"{p:7} {name}: {msg}", flush=True)


def stats_one(path):
    meta = json.loads(path.read_text())
    fork = meta.get("evmVersion", "cancun")
    fork = fork if fork in FORKS else "osaka"
    t0 = time.perf_counter()
    out = subprocess.run([str(EVMOPT), "--fork", fork, "stats", str(path)],
                         stdout=subprocess.PIPE, text=True, check=True).stdout
    m = STATS.search(out)
    if m is None:
        raise RuntimeError(f"unexpected evmopt output for {path}: {out!r}")
    return path.stem, tuple(map(int, m.groups())), time.perf_counter() - t0, meta.get("solcVersion", "?")


def pct(b, a):
    return f"{100 * (b - a) / b:.2f}%" if b else "-"


def cmd_stats(a):
    files = {p: sorted((OUT / p).glob("*.json_solc")) for p in PIPELINES}
    t0 = time.perf_counter()
    with cf.ThreadPoolExecutor(a.jobs) as ex:
        futs = {p: [ex.submit(stats_one, f) for f in fs] for p, fs in files.items()}
        results = {p: [f.result() for f in fs] for p, fs in futs.items()}
    wall = time.perf_counter() - t0
    versions = sorted({r[3] for rows in results.values() for r in rows})
    print(f"# evmopt on solc-bench (fast tag)\n\nsolc {', '.join(versions)}, optimizer on, runs 200.\n")
    for p, rows in results.items():
        print(f"## {p}\n\n| benchmark | blocks | gas before | gas after | saved | bytes before | bytes after | saved |")
        print("|---|--:|--:|--:|--:|--:|--:|--:|")
        tot = [0] * 5
        for name, (n, gb, ga, sb, sa), _, _ in rows:
            tot = [x + y for x, y in zip(tot, (n, gb, ga, sb, sa))]
            print(f"| {name} | {n} | {gb} | {ga} | {pct(gb, ga)} | {sb} | {sa} | {pct(sb, sa)} |")
        n, gb, ga, sb, sa = tot
        print(f"| **total** | {n} | {gb} | {ga} | {pct(gb, ga)} | {sb} | {sa} | {pct(sb, sa)} |\n")
    secs = {p: {r[0]: r[2] for r in rows} for p, rows in results.items()}
    names = sorted({n for d in secs.values() for n in d})
    print(f"## evmopt time\n\n{a.jobs} jobs in parallel, {wall / 60:.1f} min wall-clock in all.\n")
    print("| benchmark | " + " | ".join(f"{p} (s)" for p in PIPELINES) + " |")
    print("|---|" + "--:|" * len(PIPELINES))
    for n in names:
        print(f"| {n} | " + " | ".join(f"{secs[p][n]:.1f}" if n in secs[p] else "-" for p in PIPELINES) + " |")
    print("| **total** | " + " | ".join(f"{sum(secs[p].values()):.1f}" for p in PIPELINES) + " |")


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("compile")
    c.add_argument("--solc", default=str(ROOT.parent / "solidity/build/solc/solc"))
    c.add_argument("--bench", default=str(ROOT.parent / "solc-bench/benchmark_data"))
    c.add_argument("--jobs", type=int, default=physical_cores())
    s = sub.add_parser("stats")
    s.add_argument("--jobs", type=int, default=physical_cores())
    a = ap.parse_args()
    cmd_compile(a) if a.cmd == "compile" else cmd_stats(a)


if __name__ == "__main__":
    main()
