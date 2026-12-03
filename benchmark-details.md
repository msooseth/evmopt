# Benchmark details

The 28 contracts of `gasol-optimizer/examples/jsons-solc` that gasol finishes (24426 blocks).
evmopt at af3414d, `--fork cancun`, 12 in parallel; gasol ff5efe78 (`bench/gasol-ff5efe78/`),
`-solver z3`, 2 s/block, 8 in parallel. AMD Ryzen AI 9 HX 370, Lean 4.33.0. Gas and bytes
are measured by evmopt. gasol's plain columns count only the rewrites our checker validates; the
"unvalidated" columns count everything its output saves, wrong or unprovable rewrites included.
"evmopt better" compares with the validated columns. Reproduce: `HOWTO-compare.md`.

| contract | blocks | evmopt s | gasol s | evmopt gas saved | gasol gas saved | gasol gas saved, unvalidated | evmopt bytes saved | gasol bytes saved | gasol bytes saved, unvalidated | evmopt better |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 0x08B02C0B | 888 | 67.7 | 444 | 734 | 378 | 488 | 188 | 126 | 172 | both |
| 0x0c9C2e96 | 1850 | 130.5 | 838 | 1286 | 874 | 1111 | 295 | 310 | 399 | gas |
| 0x140A4455 | 788 | 52.2 | 374 | 595 | 321 | 413 | 162 | 106 | 145 | both |
| 0x15754A1c | 950 | 98.4 | 466 | 870 | 527 | 669 | 285 | 159 | 213 | both |
| 0x1E77fbE7 | 775 | 110.0 | 552 | 876 | 352 | 531 | 253 | 118 | 192 | both |
| 0x1d29Bafa | 895 | 141.3 | 659 | 1088 | 404 | 645 | 280 | 137 | 194 | both |
| 0x1f2cF791 | 400 | 43.6 | 188 | 353 | 177 | 226 | 89 | 58 | 79 | both |
| 0x20e7Efc1 | 733 | 59.0 | 211 | 556 | 428 | 535 | 145 | 170 | 226 | gas |
| 0x32E6C34C | 1245 | 97.0 | 624 | 972 | 531 | 702 | 274 | 185 | 256 | both |
| 0x351B9532 | 720 | 61.4 | 306 | 570 | 327 | 432 | 176 | 118 | 119 | both |
| 0x363c4219 | 278 | 17.0 | 97 | 172 | 114 | 133 | 42 | 36 | 42 | both |
| 0x3BfcE6D6 | 624 | 73.3 | 364 | 503 | 321 | 409 | 147 | 114 | 155 | both |
| 0x3E873439 | 469 | 45.9 | 169 | 442 | 331 | 413 | 106 | 114 | 144 | gas |
| 0x444DBcb1 | 1020 | 78.8 | 317 | 745 | 582 | 737 | 231 | 209 | 288 | both |
| 0x6237CeA6 | 1007 | 117.7 | 484 | 897 | 542 | 678 | 294 | 160 | 214 | both |
| 0x62AB956D | 951 | 90.1 | 565 | 1020 | 585 | 772 | 340 | 172 | 245 | both |
| 0x63B72a67 | 724 | 73.9 | 408 | 930 | 294 | 303 | 240 | 86 | 87 | both |
| 0x6488216d | 1028 | 90.9 | 496 | 1022 | 605 | 759 | 219 | 217 | 281 | both |
| 0x6FD61714 | 734 | 80.9 | 374 | 594 | 317 | 410 | 161 | 104 | 144 | both |
| 0x7aa21657 | 5 | 0.5 | 0 | 1 | 1 | 1 | 0 | 0 | 0 | - |
| 0x7d657Cf5 | 980 | 113.7 | 536 | 1015 | 566 | 741 | 308 | 166 | 227 | both |
| 0x81AFa8AC | 943 | 101.8 | 471 | 871 | 504 | 631 | 286 | 147 | 200 | both |
| 0x8551fe60 | 825 | 57.1 | 204 | 647 | 368 | 451 | 189 | 130 | 173 | both |
| 0x8C3c2547 | 967 | 113.6 | 874 | 1190 | 478 | 686 | 401 | 156 | 224 | both |
| 0x8CFeA40E | 1326 | 83.5 | 590 | 1409 | 887 | 1155 | 413 | 298 | 379 | both |
| 0x8DBEaDAD | 1006 | 74.4 | 490 | 891 | 515 | 658 | 215 | 177 | 233 | both |
| 0x8f16c864 | 1343 | 84.2 | 626 | 847 | 548 | 734 | 209 | 203 | 274 | both |
| 0xC2bb2D28 | 952 | 75.6 | 465 | 870 | 512 | 652 | 285 | 151 | 205 | both |

- contracts: 28, blocks: 24426
- evmopt: sum of per-contract wall times 2233.9 s, wall 233.7 s with 12 jobs
- evmopt stack-op gas 310399 -> 288433 (saved 21966), bytes 204232 -> 197999 (saved 6233)
- gasol: 28 finished, total 12190 s
- on the 28 gasol finished, gas / bytes saved: evmopt 21966 / 6233, gasol validated 12389 / 4127, gasol unvalidated 16075 / 5510
- gasol stack-only rewrites: unchanged 12869, validated 1260 (14515 -> 13138 gas), rejected 137 (with counterexample 0), other blocks 8263, block-count mismatches 0
- gasol effect-block rewrites: 1897 blocks, unchanged 1006, validated 687, wrong 0, effects changed without counterexample 204
- same stack-only blocks: original 43328, gasol (validated) 41951, evmopt 41007; evmopt better on 125, gasol better on 5
