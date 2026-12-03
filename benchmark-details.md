# Benchmark details

The 28 contracts of `gasol-optimizer/examples/jsons-solc` that gasol finishes (24426 blocks).
evmopt at 5e4203b, `--fork cancun`, 12 in parallel; gasol ff5efe78 (`bench/gasol-ff5efe78/`),
`-solver z3`, 2 s/block, 8 in parallel. AMD Ryzen AI 9 HX 370, Lean 4.33.0. Gas and bytes
are measured by evmopt; gasol's are its validated rewrites only. Reproduce: `HOWTO-compare.md`.

| contract | blocks | evmopt s | gasol s | evmopt gas saved | gasol gas saved | evmopt bytes saved | gasol bytes saved | evmopt better |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| 0x08B02C0B | 888 | 84.9 | 444 | 734 | 378 | 188 | 126 | both |
| 0x0c9C2e96 | 1850 | 147.4 | 838 | 1286 | 874 | 295 | 310 | gas |
| 0x140A4455 | 788 | 87.1 | 374 | 595 | 321 | 162 | 106 | both |
| 0x15754A1c | 950 | 78.7 | 466 | 870 | 527 | 285 | 159 | both |
| 0x1E77fbE7 | 775 | 113.3 | 552 | 876 | 352 | 253 | 118 | both |
| 0x1d29Bafa | 895 | 93.9 | 659 | 1088 | 404 | 280 | 137 | both |
| 0x1f2cF791 | 400 | 43.8 | 188 | 353 | 177 | 89 | 58 | both |
| 0x20e7Efc1 | 733 | 58.6 | 211 | 556 | 428 | 145 | 170 | gas |
| 0x32E6C34C | 1245 | 126.7 | 624 | 972 | 531 | 274 | 185 | both |
| 0x351B9532 | 720 | 58.2 | 306 | 570 | 327 | 176 | 118 | both |
| 0x363c4219 | 278 | 27.5 | 97 | 172 | 114 | 42 | 36 | both |
| 0x3BfcE6D6 | 624 | 46.9 | 364 | 503 | 321 | 147 | 114 | both |
| 0x3E873439 | 469 | 46.4 | 169 | 442 | 331 | 106 | 114 | gas |
| 0x444DBcb1 | 1020 | 48.9 | 317 | 745 | 582 | 231 | 209 | both |
| 0x6237CeA6 | 1007 | 111.4 | 484 | 897 | 542 | 294 | 160 | both |
| 0x62AB956D | 951 | 113.2 | 565 | 1020 | 585 | 340 | 172 | both |
| 0x63B72a67 | 724 | 97.3 | 408 | 930 | 294 | 240 | 86 | both |
| 0x6488216d | 1028 | 103.7 | 496 | 1022 | 605 | 219 | 217 | both |
| 0x6FD61714 | 734 | 78.9 | 374 | 594 | 317 | 161 | 104 | both |
| 0x7aa21657 | 5 | 0.5 | 0 | 1 | 1 | 0 | 0 | - |
| 0x7d657Cf5 | 980 | 78.2 | 536 | 1015 | 566 | 308 | 166 | both |
| 0x81AFa8AC | 943 | 105.8 | 471 | 871 | 504 | 286 | 147 | both |
| 0x8551fe60 | 825 | 34.8 | 204 | 647 | 368 | 189 | 130 | both |
| 0x8C3c2547 | 967 | 125.9 | 874 | 1190 | 478 | 401 | 156 | both |
| 0x8CFeA40E | 1326 | 76.3 | 590 | 1409 | 887 | 413 | 298 | both |
| 0x8DBEaDAD | 1006 | 73.7 | 490 | 891 | 515 | 215 | 177 | both |
| 0x8f16c864 | 1343 | 88.7 | 626 | 847 | 548 | 209 | 203 | both |
| 0xC2bb2D28 | 952 | 71.7 | 465 | 870 | 512 | 285 | 151 | both |

- contracts: 28, blocks: 24426
- evmopt: sum of per-contract wall times 2222.4 s, wall 232.7 s with 12 jobs
- evmopt stack-op gas 310399 -> 288433 (saved 21966), bytes 204232 -> 197999 (saved 6233)
- gasol: 28 finished, total 12190 s
- on the 28 gasol finished, gas / bytes saved: evmopt 21966 / 6233, gasol validated 12389 / 4127, gasol unvalidated 16075 / 5510
- gasol stack-only rewrites: unchanged 12869, validated 1260 (14515 -> 13138 gas), rejected 137 (with counterexample 0), other blocks 8263, block-count mismatches 0
- gasol effect-block rewrites: 1897 blocks, unchanged 1006, validated 687, wrong 0, effects changed without counterexample 204
- same stack-only blocks: original 43328, gasol (validated) 41951, evmopt 41007; evmopt better on 125, gasol better on 5
