# Fixed frame and window instruction selection

Across eight mainnet ELFs, full x86-64 hot code fell by **203.7 KiB**. The complete ARM64 images shrank by **1,052,496 bytes**. The comparison isolates the frame, window and branch changes against `dc1e982`. Both targets compiled on x86-64. Native execution used x86-64.

| ELF | x86-64 bias (B) | x86-64 hot KiB before → after | ARM64 image bytes before → after | Load / store macros | ARM64 pairs |
|---|---:|---:|---:|---:|---:|
| jupiter_v6 | 3,968 | 2,290.5 → 2,198.3 | 7,868,628 → 7,502,352 | 388 / 116 | 4,076 |
| lean_proof_market | 135 | 32.3 → 31.6 | 111,028 → 109,616 | 77 / 49 | 94 |
| meteora_dlmm | 128 | 2,192.2 → 2,143.0 | 7,679,888 → 7,485,704 | 453 / 323 | 2,611 |
| orca_whirlpool | 128 | 1,522.8 → 1,505.1 | 5,493,784 → 5,336,036 | 450 / 162 | 2,079 |
| pump_fun | 128 | 1,952.0 → 1,927.3 | 7,077,108 → 6,847,536 | 672 / 233 | 2,969 |
| raydium_cpmm | 128 | 768.3 → 756.1 | 2,859,304 → 2,793,244 | 219 / 94 | 814 |
| spl_token | 2,191 | 139.2 → 137.2 | 591,184 → 582,952 | 94 / 0 | 142 |
| spl_token_2022 | 128 | 600.7 → 595.7 | 2,152,900 → 2,123,888 | 92 / 31 | 465 |
| **Total** | | **9,498.0 → 9,294.3** | **33,833,824 → 32,781,328** | **2,445 / 1,008** | **13,250** |

The x86-64 totals sum rounded hot section sizes. Complete x86-64 images fell from 23,097,693 to 22,889,160 bytes. Applying Jupiter's bias everywhere grew corpus hot code by 63 KiB. A sliding histogram chooses the densest signed disp8 interval for each program and leaves small gains alone.

## ARM64 instruction counts

Walking the planned slices with the emitter's selection rules gives static counts. Execution frequency depends on the inputs and branches taken.

* Rebasing and pairing frame accesses saved 82,803 hot words on Jupiter (331,212 bytes) and 212,800 across the corpus (851,200 bytes), before setup. This includes 2,420 frame pairs on Jupiter and 3,231 overall.
* Of the 3,453 window macros, 3,356 fit the paired addressing mode. Another 6,663 adjacent scalar window pairs qualified within a guarded slice. Each pair replaces two transfers with one.
* Jupiter had 6,191 zero comparisons, including 299 dead-result bit tests. The corpus had 37,531 zero comparisons, including 1,226 bit tests. Of those, 1,195 used direct 14-bit displacements. The rest used an inverted bit test over a long branch. All recorded short displacements fit.
* The complete image sizes also include helpers, cold code and data. They cannot be divided by four to infer executed instructions.

## Comparison semantics and checks

None of these ELFs has the exact 16-slot XOR/OR comparison. Jupiter has 253 sequences of four load/load/branch triples. Those can stop on a mismatch and have different fault and CU behavior. The full pipeline selected `pubkeyEqBranch` in 12 differential cases. The focused test checks two 32-byte guards and the split before the final jump. The replay test includes an early mismatch followed by a fault on the last load.

The full preset passed 18 mainnet scenarios and 2,012 differential programs. The cold replay suite passed 849 checks, and the C ABI passed 10/10 including dynamic loading. To inspect a build on Linux, run the following from the project root.

```sh
lake build trjitt libleansvm_jit
.lake/build/bin/trjitt bench-mainnet corpus/mainnet --full --breakdown --stages --exec
.lake/build/bin/trjitt fuzz 2000
lake env lean -M 8000 --load-dynlib=.lake/build/lib/libleansvm_jit.so --run tests/PairSelection.lean
```
