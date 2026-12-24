# EVM block optimizer in Lean

gasol-inspired (`gasol-optimizer/`) basic-block optimizer written in Lean 4, proven against
powdr-labs' `evm-semantics/` (local path dependency). `EVMYulLean/` and `powdr/` are
reference clones only; none of the clones are tracked in this repo.

## Plan tracking
- `plan.md` holds the design decisions and the open work, each item marked `[todo]` or
  `[wip]`; each rewrite rule is its own item.
- Delete an item in the same commit as the work that finishes it. Commit each finished item.
- When the design changes, edit `plan.md` first (Decisions section), then the code.

## Layout
- Trusted (proofs and the definitions they are about): `Instr`, `Decode`, `U256`, `Step`,
  `Term`, `Norm`, `EffRun`, `EffLift`, `EffCheck`, `Optimize`. Untrusted, only proposing
  candidates: `EffSearch`. Frontend and reports: `Asm`, `SolcAsm`, `Web` (the website's entry
  points), `Diag`, `Main`.
- Headline: `EffBlock.optimize_spec` (`Optimize`). It rests on `EffBlock.check_sound_tags`
  (`EffCheck`), `EffBlock.srun_eq_run` (`EffLift`), `EffBlock.run_spec` (`EffRun`) and
  `norm_eval` (`Norm`). `evmopt verify` rests on `EffBlock.check_spec`.
- Whole contracts: `retsize_spec` (`RetSize`), for `retsize` and `verify-retsize`. It rests on `PStep.step` (`Prog`),
  `known_step` (`Facts`, stack values across jumps), `prime_steps` and `sim_halts` (`ProgSim`).
  All trusted, with `Sim` and `Prime`; `RetSearch` (the rewrite and its certificate) is not.
- One checker: `EffBlock.check`; `StackBlock.check` is it on base instructions.
- Naming: stack-only blocks are `StackBlock` (instructions `Instr`), blocks with memory/storage
  effects are `EffBlock` (instructions `EffInstr`); each family's functions live in its type's
  namespace. Theorem suffixes: `_spec` concludes `Steps` in evm-semantics; `_sound` concludes
  same result, no more gas, at block level (`EffBlock.run`); `_eq_` names an equality.

## Build and check
- `lake build` from the repo root (Lean v4.33, Batteries only, no Mathlib) builds the library,
  `Checks.lean` (axiom pins), `Tests/` (`#guard` regression tests) and `evmopt`.
- `lake exe evmopt optimize <blocks.txt>` optimises gasol-format blocks (one per line);
  `lake exe evmopt optimize-asm <asm.json>` a `solc --combined-json asm` document;
  `lake exe evmopt verify "<original>" "<candidate>"` validates a claimed rewrite;
  `lake exe evmopt retsize --const K <runtime.hex> <out.hex>` keeps K in `RETURNDATASIZE`
  (`--codesize B` after K: a byte stored by `MSTORE8` in `CODESIZE`, by padding; calldata
  files after `<out.hex>` instead of `--const K` pick the constant); `verify-retsize <original.hex> <candidate.hex>` checks such a rewrite.
  `optimize`, `optimize-asm` and `stats` take `-j N` (before the command) to use N threads; default 1.
- Run builds, sweeps and benchmarks on about as many cores as the machine has: physical cores
  (`lscpu -p=core | grep -v '^#' | sort -u | wc -l`), less one or two if someone is working on it
  (10 on the 12-core box). `LEAN_NUM_THREADS=N lake build`, `xargs -P N`, `JOBS=N
  web/build-wasm.sh`. Don't build while a sweep is being timed.
- Website (`web/`, deployed by `.github/workflows/pages.yml`): after `lake build`,
  `web/build-wasm.sh` builds `web/dist/` (Lean as wasm64; caches under `web/.build/`), and
  `node web/test.mjs cancun <asm.json>` (Node 24+) must print what `evmopt optimize-asm` prints.
- No `sorry`, no new axioms: trusted theorems must print only
  `[propext, Classical.choice, Quot.sound]` under `#print axioms`.
- Refactors must leave `evmopt stats` output unchanged on the corpus
  (`gasol-optimizer/examples/jsons-solc`, 30 contracts); benchmarks: `HOWTO-compare.md`.

## gasol bugs
gasol is a reference, not ground truth. When a proof attempt or a differential test shows
gasol's rule/folding/output is wrong w.r.t. the EVM semantics, record it in
`gasol-bugs.md`: file:line, the rule, a concrete counterexample (input stack/values),
expected vs. gasol result, and how it was found.
