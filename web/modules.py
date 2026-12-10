#!/usr/bin/env python3
"""Lean modules to link into the wasm build of ROOT. Usage: modules.py OUTDIR ROOT

Writes OUTDIR/core.txt (toolchain modules, whose C we generate), OUTDIR/project.txt (C files
Lake generated) and OUTDIR/stubs.c (no-op initialisers for the compile-time-only modules cut off:
tactics, linters and the `Lean` elaborator they pull in)."""
import os, re, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PREFIX = subprocess.run(['lean', '--print-prefix'], capture_output=True, text=True,
                        cwd=ROOT, check=True).stdout.strip()
CORE = os.path.join(PREFIX, 'src', 'lean')
PACKAGES = [(ROOT, ROOT + '/.lake/build/ir'),
            (ROOT + '/evm-semantics', ROOT + '/evm-semantics/.lake/build/ir'),
            (ROOT + '/.lake/packages/batteries', ROOT + '/.lake/packages/batteries/.lake/build/ir'),
            (CORE, None)]
IMPORT = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)', re.M)
HEADER_END = re.compile(r'\n(?:def|theorem|namespace|section|open|variable|/--|@\[|set_option)\b')


def locate(m):
    for src, ir in PACKAGES:
        p = os.path.join(src, *m.split('.')) + '.lean'
        if os.path.exists(p):
            return p, ir
    sys.exit(f'modules.py: cannot find {m}')


def imports(m):
    head = HEADER_END.split(open(locate(m)[0]).read())[0]
    deps = IMPORT.findall(head)
    if not re.search(r'^\s*prelude\b', head, re.M) and m != 'Init':
        deps.append('Init')
    return deps


def closure(roots, cut=lambda m: False):
    seen, cuts, todo = [], set(), list(roots)
    while todo:
        m = todo.pop()
        if m in seen or m in cuts:
            continue
        if cut(m):
            cuts.add(m)
            continue
        seen.append(m)
        todo += imports(m)
    return seen, cuts


def main():
    out, root = sys.argv[1], sys.argv[2]
    json = set(closure(['Lean.Data.Json'])[0])
    mods, cuts = closure([root], lambda m: (m.startswith('Lean.') and m not in json) or
                         m.split('.')[:2] in (['Batteries', 'Tactic'], ['Batteries', 'Util'],
                                              ['EvmSemantics', 'Tactic']))
    core, project = [], []
    for m in sorted(mods):
        ir = locate(m)[1]
        if ir is None:
            core.append(m)
        else:
            project.append(os.path.join(ir, *m.split('.')) + '.c')
    os.makedirs(out, exist_ok=True)
    open(os.path.join(out, 'core.txt'), 'w').write(''.join(m + '\n' for m in core))
    open(os.path.join(out, 'project.txt'), 'w').write(''.join(p + '\n' for p in project))
    stubs = ['#include <lean/lean.h>']
    for p in project:
        text = open(p).read()
        for m in sorted(cuts):
            for pkg in set(re.findall(r'\binitialize_(\w*?)' + m.replace('.', '_') + r'\(', text)):
                for kind in ('initialize', 'runtime_initialize', 'meta_initialize'):
                    stubs.append(f'LEAN_EXPORT lean_object* {kind}_{pkg}{m.replace(".", "_")}'
                                 '(uint8_t builtin) { return lean_io_result_mk_ok(lean_box(0)); }')
    open(os.path.join(out, 'stubs.c'), 'w').write('\n'.join(dict.fromkeys(stubs)) + '\n')
    print(f'{len(core)} core and {len(project)} project modules, {len(cuts)} cut off',
          file=sys.stderr)


main()
