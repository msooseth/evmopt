# EVM block superoptimizer in Lean

A gasol-inspired (`gasol-optimizer/`) basic-block superoptimizer for EVM, written in Lean 4
and proven correct against powdr-labs' `evm-semantics` (`evm-semantics/`).

Open items are marked `[todo]` or `[wip]`; finished items are deleted (git history keeps them).

## Decisions

- **Spec:** `evm-semantics`. Its `StepRunning` rules give each opcode's post-state as an
  explicit `{ s with … }` update, `Step` is deterministic (`step_iff_stepF`), and `stepF`
  is a proven-equivalent executable for differential testing.
- **Level:** we rewrite solc assembly (symbolic `tag`s), not raw bytecode, so the optimised
  block may change length; the assembler resolves jump targets. A relocation-correctness
  proof for the assembler is out of scope for now.
- **Trust = translation validation.** Every rewriter (peephole, SSA passes, lowering) is
  untrusted. One trusted checker lifts original and candidate blocks to symbolic terms,
  normalises both, and compares terms, input depth, stack-limit slack, gas and fork
  availability. Algebraic rules live in the normaliser, each with an eval-preservation
  proof. A candidate the checker rejects is replaced by the original block.
- **One checker:** `EffBlock.check`. A stack-only block is an effect block without effects, so
  `StackBlock.check b b'` is `EffBlock.check` on `b.map .base`. The separate stack-only
  checker and its proofs were removed once the effect-block proofs covered them; on the
  corpus both checkers agreed on all 45,317 stack-only pairs before the switch.
- **Guarantee (per block `B` rewritten to `B'`):** from any state with ≤ 1024 stack items
  where `B` runs to its end without an exception, `B'` also runs to its end and reaches
  the same state, except `pc`, code, and more-or-equal remaining gas.
- **Not preserved:** behaviour from states where `B` throws (underflow, OOG, stack
  overflow). solc code has statically known stack heights so underflow is unreachable;
  OOG differing is inherent to using less gas. Same stance as gasol.
- **Excluded from blocks:** `PC`, `GAS` (they observe pc/gas), `EXP` (value-dependent gas,
  for now), `RETURNDATACOPY` (bounds check on its arguments, 192 gas of stack shuffling next to
  it on the corpus), and anything that ends a block (`JUMP`, `JUMPI`, `JUMPDEST`, halts, calls,
  creates). Self-code observation (`CODECOPY` over the contract's own code) is assumed not
  to depend on the optimised bytes.
- **Website:** a static GitHub Pages site in `web/`: plain HTML + JS (no npm, no build step),
  input `solc --combined-json asm` only, output the optimised asm JSON (for
  `solc --import-asm-json`), default fork as the CLI, no gasol. Lean runs as wasm64
  (Emscripten Memory64): Lean dropped its wasm32 target after v4.15. Recent browsers only.

## Open work

### 1. Block semantics [todo]
- [todo] Differential test of `EffBlock.run` vs. iterated `stepF` on random blocks/frames.

### 4. Normaliser rules (each proven eval-preserving) [wip]
gasol's SFS rules (`sfs_generator/gasol_optimization.py`), `X` = any term:
- [todo] `AND(X,NOT(X)) → 0`, `OR(X,NOT(X)) → 2^256-1`, `AND(SHL(X,Y),SHL(X,Z)) → SHL(X,AND(Y,Z))`
- [todo] `BALANCE(ADDRESS) → SELFBALANCE` (needs BALANCE: dynamic gas)
- not taken: gasol's `DIV(X,X) → 1` / `SDIV(X,X) → 1` (unsound, `gasol-bugs.md` 3)
- (EXP rules `EXP(X,0)`, `EXP(X,1)`, `EXP(1,X)` wait for EXP support)

### 8. Memory, storage, KECCAK [wip]
Goal: optimise blocks with effects beyond keeping the effects fixed, and validate gasol's
memory/storage rewrites (its alias analysis looks wrong: `gasol-bugs.md` 16-18).
- [todo] gasolcmp on effect blocks: `EffBlock.check` for gasol's effect-preserving rewrites, and a
  concrete differential (random frames incl. memory/storage, `EffBlock.run`) for the rest, to
  confirm or refute `gasol-bugs.md` 16-19.
- [todo] Effect-changing rewrites (next milestone): dynamic gas comparison (memory expansion
  telescopes to the final high-water mark; SLOAD cold surcharge depends on the key set) and
  final-state equality up to the access list's membership (dropping an SLOAD of a warm slot
  leaves out a duplicate in `accessedStorageKeys`; evm-semantics reads it only via
  `isWarmStorageKey`). A first attempt (`MemFacts.lean`, `MemReduce.lean`: forward pass
  dropping loads whose result is known, proof unfinished) is in commit 30095b8, removed since.
- [todo] Normaliser/checker rules, each proven: load-after-store forwarding with
  provably equal / provably disjoint addresses (constant offsets with 32-byte ranges for
  memory; MSTORE8 single byte), dead-store elimination, `store(k, load(k))` removal, KECCAK
  CSE when no intervening memory write overlaps its range.
- [todo] Scheduler/search: keep effects in a legal order; emit loads/stores from the
  effect list.
- Priority, measured on the 30-contract corpus (static) and the Fe SPHINCS-160 verifier: within
  the runs evmopt sees, redundant loads/stores/KECCAKs are worth about 270 gas on the corpus and 0
  on the verifier, so the three items above are low priority. Across blocks with one known
  predecessor, repeated SLOADs of the same slot are worth about 16,000 (item 9).
- [todo] Reordering independent effects. Tried and reverted (7684858, af3414d): swapping
  adjacent MSTOREs to disjoint constant ranges (proven, ~150 lines in `EffCheck`) left
  evmopt's output unchanged and validated only 258 more gas of gasol's rewrites; most of
  gasol's reorderings also need more stack headroom. Revisit once headroom is relaxed.
- [todo] Corpus re-run vs gasol including its memory/storage blocks (gasol temp dir inside
  the scratchpad, deleted afterwards: one run left 11G in /tmp); log confirmed bugs.

### 9. SSA-CFG (whole function) [todo]
- [todo] CFG of SSA blocks with block arguments; jump-target resolution (constant tags,
  pushed return-address tags); unresolved dynamic jumps keep their region unoptimised.
- [todo] Cross-block rewrites; lowering agrees on each edge's stack layout.
- [todo] Simulation theorem across blocks on `Steps`.

### 10. Constant in RETURNDATASIZE (whole contract) [wip]
`scripts/retsize.py`: an identity call at entry makes `RETURNDATASIZE` (2 gas) a constant K, which
replaces `PUSH K` and `DUP`s of slots that always hold K (3 gas). Pays from about 150 uses per call;
Fe SPHINCS-160: 538-549 gas. Opt-in and not proven: calls that use K rarely get dearer (about 165 gas
on early reverts), so it is outside "no more gas". Applies only without calls, creates, `GAS`,
`MSIZE`, returndata or code-reading opcodes in live code, and with every jump resolved.
- [todo] Block checker with assumptions: `check` under `RETURNDATASIZE = K` and `stack[i] = K`
  (substituted into the lifted terms, as tags are), sound for states that satisfy them.
- [todo] Invariant on `Steps`: `returnData` is unchanged by every opcode but calls and creates.
- [todo] The identity call sets `returnData.size = K`. It fails at call depth 1024 or with under 22 gas
  left for it, and then K reads as 0: either hypotheses of the theorem or a check in the code.
- [todo] Stack facts across jumps (item 9); until proven, only the `PUSH K` sites can be verified.
- [todo] The same for solc asm, where the assembler places the entry code.

### Later [todo]
EXP (value-dependent gas), BALANCE/EXTCODE* (warm/cold gas), size criterion option,
relocation-correctness of the assembler.
