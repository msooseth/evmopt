# Benchmark details

The 28 contracts of `gasol-optimizer/examples/jsons-solc` that gasol finishes (24426 blocks).
evmopt at 7684858, `--fork cancun`, 12 in parallel; gasol ff5efe78 (`bench/gasol-ff5efe78/`),
`-solver z3`, 2 s/block, 8 in parallel. AMD Ryzen AI 9 HX 370, Lean 4.33.0. Gas and bytes
are measured by evmopt; gasol's are its validated rewrites only. Reproduce: `HOWTO-compare.md`.

| contract | blocks | evmopt s | gasol s | evmopt gas saved | gasol gas saved | evmopt bytes saved | gasol bytes saved | evmopt better |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| 0x08B02C0B | 888 | 60.4 | 444 | 734 | 378 | 188 | 126 | both |
| 0x0c9C2e96 | 1850 | 129.2 | 838 | 1286 | 879 | 295 | 312 | gas |
| 0x140A4455 | 788 | 84.2 | 374 | 595 | 321 | 162 | 106 | both |
| 0x15754A1c | 950 | 125.3 | 466 | 870 | 542 | 285 | 164 | both |
| 0x1E77fbE7 | 775 | 109.6 | 552 | 876 | 364 | 253 | 122 | both |
| 0x1d29Bafa | 895 | 90.0 | 659 | 1088 | 469 | 280 | 139 | both |
| 0x1f2cF791 | 400 | 24.8 | 188 | 353 | 177 | 89 | 58 | both |
| 0x20e7Efc1 | 733 | 55.7 | 211 | 556 | 428 | 145 | 170 | gas |
| 0x32E6C34C | 1245 | 142.4 | 624 | 972 | 531 | 274 | 185 | both |
| 0x351B9532 | 720 | 65.7 | 306 | 570 | 327 | 176 | 118 | both |
| 0x363c4219 | 278 | 26.7 | 97 | 172 | 123 | 42 | 40 | both |
| 0x3BfcE6D6 | 624 | 44.5 | 364 | 503 | 328 | 147 | 115 | both |
| 0x3E873439 | 469 | 33.4 | 169 | 442 | 331 | 106 | 114 | gas |
| 0x444DBcb1 | 1020 | 76.0 | 317 | 745 | 582 | 231 | 209 | both |
| 0x6237CeA6 | 1007 | 117.3 | 484 | 897 | 557 | 294 | 165 | both |
| 0x62AB956D | 951 | 82.7 | 565 | 1020 | 615 | 340 | 183 | both |
| 0x63B72a67 | 724 | 70.5 | 408 | 930 | 300 | 240 | 86 | both |
| 0x6488216d | 1028 | 65.0 | 496 | 1022 | 605 | 219 | 217 | both |
| 0x6FD61714 | 734 | 77.6 | 374 | 594 | 317 | 161 | 104 | both |
| 0x7aa21657 | 5 | 0.5 | 0 | 1 | 1 | 0 | 0 | - |
| 0x7d657Cf5 | 980 | 103.9 | 536 | 1015 | 589 | 308 | 173 | both |
| 0x81AFa8AC | 943 | 102.1 | 471 | 871 | 526 | 286 | 154 | both |
| 0x8551fe60 | 825 | 52.3 | 204 | 647 | 368 | 189 | 130 | both |
| 0x8C3c2547 | 967 | 108.7 | 874 | 1190 | 498 | 401 | 162 | both |
| 0x8CFeA40E | 1326 | 70.0 | 590 | 1409 | 892 | 413 | 299 | both |
| 0x8DBEaDAD | 1006 | 71.6 | 490 | 891 | 515 | 215 | 177 | both |
| 0x8f16c864 | 1343 | 81.9 | 626 | 847 | 557 | 209 | 207 | both |
| 0xC2bb2D28 | 952 | 76.7 | 465 | 870 | 527 | 285 | 156 | both |

- contracts: 28, blocks: 24426
- evmopt: sum of per-contract wall times 2149.0 s, wall 222.9 s with 12 jobs
- evmopt stack-op gas 310399 -> 288433 (saved 21966), bytes 204232 -> 197999 (saved 6233)
- gasol: 28 finished, total 12190 s
- on the 28 gasol finished, gas / bytes saved: evmopt 21966 / 6233, gasol validated 12647 / 4191, gasol unvalidated 16075 / 5510
- gasol stack-only rewrites: unchanged 12869, validated 1260 (14515 -> 13138 gas), rejected 137 (with counterexample 0), other blocks 8263, block-count mismatches 0
- gasol effect-block rewrites: 1897 blocks, unchanged 1006, validated 703, wrong 0, effects changed without counterexample 188
- same stack-only blocks: original 43328, gasol (validated) 41951, evmopt 41007; evmopt better on 125, gasol better on 5
