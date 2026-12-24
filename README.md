# evmopt: a proven EVM block optimizer

> **Acknowledgement.** This project is inspired by and builds on the ideas of
> [GASOL](https://github.com/costa-group/gasol-optimizer), the EVM superoptimizer by
> **Elvira Albert, Pablo Gordillo, Alejandro Hernández-Cerezo, Albert Rubio and Maria A. Schett**
> (COSTA group). The stack functional specification (SFS) representation of a block, the
> simplification rules and the overall approach (lift a block, simplify, re-synthesise cheaper
> code) come from their work:
>
> - Elvira Albert, Pablo Gordillo, Alejandro Hernández-Cerezo, Albert Rubio.
>   [*A Max-SMT Superoptimizer for EVM handling Memory and Storage*](https://doi.org/10.1007/978-3-030-99524-9_11).
>   TACAS 2022, LNCS 13243, Springer.
> - Elvira Albert, Pablo Gordillo, Alejandro Hernández-Cerezo, Albert Rubio, Maria A. Schett.
>   [*Super-Optimization of Smart Contracts*](https://doi.org/10.1145/3506800).
>   ACM Transactions on Software Engineering and Methodology 31(4), 2022.
>
> The correctness proofs are against powdr-labs'
> [evm-semantics](https://github.com/powdr-labs/evm-semantics), a formal EVM semantics in Lean 4,
> which in turn builds on Nethermind's [EVMYulLean](https://github.com/NethermindEth/EVMYulLean).
> We thank both teams: without a precise, executable and conformance-tested model of the EVM,
> proving the optimiser correct would not be possible.

A gasol-inspired superoptimizer for EVM basic blocks, written in Lean 4. Every rewrite is checked
by a validator whose soundness is proven against powdr-labs'
[evm-semantics](https://github.com/powdr-labs/evm-semantics).

Try it in the browser: [msooseth.github.io/evmopt](https://msooseth.github.io/evmopt/). Paste the
output of `solc --combined-json asm` and get it back with every block optimised; it runs locally,
compiled to WebAssembly (needs Chrome/Edge 133+ or Firefox 134+).

## Requirements

- git
- [elan](https://github.com/leanprover/elan) (Lean toolchain manager); the Lean version
  (4.33.0) is pinned in `lean-toolchain` and installed by elan on first build. The toolchain
  bundles its own clang and linker. On macOS, if linking `evmopt` fails for a missing SDK,
  install the Xcode command line tools (`xcode-select --install`).
- Python 3.9+ (the scripts use only the standard library)

## Setup

```sh
git clone https://github.com/msooseth/evmopt && cd evmopt
git clone https://github.com/powdr-labs/evm-semantics
git -C evm-semantics checkout 2f8714d6ba960a3de67720019b54513f5bc1a2e3
git clone https://github.com/costa-group/gasol-optimizer
git -C gasol-optimizer checkout ff5efe78581df35c1c1e49b9d92f4a338f3744ca
lake build
```

`lake build` checks all proofs (`Checks.lean` pins the axioms of the main theorems), runs the
regression tests in `Tests/`, and builds `.lake/build/bin/evmopt`. The first build compiles
evm-semantics and takes a few minutes.

## Using evmopt

`optimize` reads blocks in gasol's text format, one per line, and prints a cheaper equivalent
of each (gas counts the stack instructions; memory/storage operations are kept as they are):

```
$ lake exe evmopt optimize gasol-optimizer/examples/blocks/order_load_instructions.txt
in:  PUSH1 0x08 SLOAD SWAP1 MLOAD SWAP1 DUP2 MSTORE SWAP1 DUP2 SWAP1 PUSH1 0x20 DUP3 ADD SWAP1
out: PUSH1 0x08 SLOAD SWAP1 MLOAD SWAP1 DUP2 MSTORE DUP1 PUSH1 0x20 ADD DUP2 SWAP3
     gas 33 -> 27, bytes 16 -> 14
```

`optimize-asm` does the same for a whole `solc --combined-json asm` document, as the website does,
and prints it with every block optimised. Assemble a contract from it with
`solc --experimental --import-asm-json` (solc 0.8.35 and later; up to 0.8.34 it is
`solc --import-asm-json`, which rejects `--experimental`), giving it that contract's `asm` object.

Both take `-j N` before the command to optimise blocks on N threads (default 1).

For bytecode without solc assembly (Geas, Huff, deployed code), `scripts/blocks.py <file.bin> <start>
[<end>] | cut -f2` splits it into basic blocks for `optimize`. A byte saved by shortening a pushed
jump target (`PUSH2 0x00a6` to `PUSH1 0xa6`) is not a real saving there: in raw bytecode every target
after a change moves. To check a change applied to the source, `scripts/disdiff.py <old.bin> <new.bin>`
lists every differing instruction that is not a jump target or code length moved by the shift.

`evmopt retsize --const K <runtime.hex> <out.hex>` is a separate, opt-in step for contracts
that make no calls and use one constant hundreds of times per call, such as hash loops: it keeps the
constant K in `RETURNDATASIZE`. If you don't know which constant is hot, give sample calls instead of
`--const`: `evmopt retsize <runtime.hex> <out.hex> <calldata.hex>...` runs them, with empty storage and
no value, and picks the one that saves most.

`--codesize B`, after `--const K`, does the same for a byte B that is often stored with `MSTORE8`: the code
is padded until its size ends in B, and `CODESIZE` replaces the `PUSH`. It costs no gas at run time, but up to
255 more bytes to deploy, at 200 gas each. With sample calls, evmopt picks B itself, if it
pays for the padding within 1000 calls.

The website does all of this too, for bytecode pasted in hex. The output has passed the same proven check (`retsize_spec`, below) as
`evmopt verify-retsize <original.hex> <candidate.hex>` runs. Calls that use the constant rarely cost
more.

## What is proven

The main theorem is `EffBlock.optimize_spec` in `EvmOpt/Optimize.lean`:

```lean
theorem EffBlock.optimize_spec {ρ : Nat → List UInt8} {b : EffBlock} {s s1 : State}
    (hρ : TagsFit ρ) (hready : Ready s)
    (hcode : CodeAt s.executionEnv.code s.pc.toNat
      (EffBlock.encode (assemble ρ (EffBlock.optimize s.fork b))))
    (hpc : s.pc.toNat + (EffBlock.encode (assemble ρ (EffBlock.optimize s.fork b))).length
      < UInt256.size)
    (hl : s.stack.length ≤ 1024)
    (h : EffBlock.run s.fork (assemble ρ b) s = some s1) :
    ∃ s2, Steps s s2 ∧
      s2 = { s1 with gasAvailable := s2.gasAvailable, pc := s2.pc } ∧
      s1.gasAvailable ≤ s2.gasAvailable
```

If the original block `b` runs from state `s` to `s1` (`h`), then evm-semantics runs the
optimised block from `s` to some `s2` (`Steps`) where:

- `s2` is `s1` apart from `pc` and gas: same stack, memory, storage, logs, … (**correct**)
- `s2` has at least as much gas left (**improved**, or at least never worse)

`ρ` gives the jump labels (`PUSH [tag]`) their addresses; any 1–32-byte addresses will do, so
the result holds whatever layout the assembler picks. The other hypotheses say the frame is
running, the optimised bytes sit at `pc`, and the stack holds at most 1024 items.
`EffBlock.run` is evmopt's executable model of a block, proven to agree with evm-semantics by
`EffBlock.run_spec`. Byte size is not part of the theorem.

The search itself (`EffSearch`) is untrusted. Each candidate `c` it proposes passes through

```lean
def EffBlock.tryCand (f : Fork) (b c : EffBlock) : EffBlock :=
  if EffBlock.check f b c && decide (EffBlock.score f c < EffBlock.score f b) then c else b
```

so it replaces the current block `b` only if the checker accepts it and it is cheaper
(gas + 3·bytes). `EffBlock.check_sound_tags` proves that whatever `check` accepts is correct
and no more expensive in gas, so nothing needs to be proven about how candidates are found.
`evmopt verify "<original>" "<candidate>"` runs the same checker on a rewrite you supply
(`EffBlock.check_spec`).

`retsize_spec` in `EvmOpt/RetSize.lean` is the theorem about whole contracts, for `retsize` and `verify-retsize`: if
the original halts (`STOP`, `RETURN`, `REVERT`, `INVALID` or a bad jump), then the accepted rewrite,
given `primeGas + 11` more gas for its entry sequence, halts the same way with the same output,
storage, balances, logs and refunds, and no less gas left. It assumes Shanghai or later, call depth
below 1024 and the identity precompile in place. It says nothing about runs where the original runs out
of gas, overflows the stack or breaks a static call.

## Comparing with gasol

The 28 contracts of gasol's corpus that gasol finishes (24426 blocks); evmopt at af3414d, gasol
at ff5efe78. Gas and bytes are measured by evmopt on both outputs. "gasol, validated" counts only
the rewrites our checker accepts; "gasol, unvalidated" is everything gasol's output saves,
including rewrites that may be wrong or that the checker cannot prove.

| | evmopt | gasol, validated | gasol, unvalidated |
|---|---:|---:|---:|
| total time, sum over contracts | 2234 s | 12190 s | 12190 s |
| per-contract time, median / max | 80 s / 141 s | 466 s / 874 s | 466 s / 874 s |
| gas saved | 21966 | 12389 | 16075 |
| bytes saved | 6233 | 4127 | 5510 |

Per contract: [`benchmark-details.md`](benchmark-details.md); to reproduce, see [`HOWTO-compare.md`](HOWTO-compare.md).

## Layout

- `EvmOpt/` — the optimizer. Trusted (proven): `Instr`, `Decode`, `U256`, `Step`, `Term`,
  `Norm`, `EffRun`, `EffLift`, `EffCheck`, `Optimize`. Untrusted candidate generators:
  `EffSearch`. Frontend and reports: `Asm`, `SolcAsm`, `Web`, `Diag`, `Main.lean`.
- `Checks.lean` — axiom pins of the headline theorems.
- `Tests/` — `#guard` regression tests, kernel-checked gasol counterexamples.
- `scripts/` — `benchmark.py`, `run_gasol.py`, `gasol_tmp.py`, `gasol_diff.sh`; for raw bytecode
  `blocks.py`, `disdiff.py` (sharing the disassembler `evmdis.py`).
- `web/` — the website: `build-wasm.sh` compiles evmopt to WebAssembly after `lake build`;
  `test.mjs` runs that build under Node 24+; `.github/workflows/pages.yml` deploys it.

## License

AGPL-3.0; see `LICENSE`. The evm-semantics dependency is Apache-2.0.
