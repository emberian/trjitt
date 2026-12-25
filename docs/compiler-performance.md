# Packed sBPF compiler and host benchmarks

The x86-64 C ABI compiled **1,043,149 instructions in 2.331 s**, down from 2.912 s. All eight programs compiled faster. ARM64 compilation fell from 4.143 s to 2.141 s, with the same emitted size and FNV-64 hash for each program. Removing redundant fault descriptors saved 438,000 bytes across the x86-64 images.

The original comparisons show **before → after** and used a single isolated Zen 5 core at 4 GHz with the same eight mainnet ELFs, Lean 4.37.0-rc2 and release builds of solana-sbpf. Both targets were compiled on x86-64. Native execution used x86-64.

## Mainnet slot 482,653,434

The [baseline](mainnet-block-bench.md) and [new run](compiler-performance/replays.csv) used the same recorded syscalls and the same [106 ELF inputs](compiler-performance/programs.csv). The 2,960 invocations covered 557 transactions and 30,662,986 exclusive CU. The replay checked exit status, r0, CU and writable bytes across engines. It measures VM work with recorded host calls. The block harness invokes trjitt through the checked ELF C interface. The Rust direct entry is measured separately below.

| Metric | Before | After |
|---|---:|---:|
| Cold compile, 8,746,777 instructions | 29,050.546 ms | 19,213.369 ms |
| Compiler throughput | 0.301 Minsn/s | 0.455 Minsn/s |
| Compiler CPU instructions | 413,525,448,026 | 298,559,211,344 |
| Compiler cycles | 96,096,660,338 | 75,138,483,376 |
| Native bytes | 690,229,384 | 686,738,328 |
| First replay | 61.853 ms | 60.663 ms |
| Median of 24 warm replays | 61.368 ms | 58.831 ms |
| Warm range | 58.650–67.423 ms | 56.739–60.685 ms |
| Median cycles/CU | 8.028 | 7.710 |

Cold compilation took 33.9% less time. The 4.1% difference in warm medians is descriptive. The ranges overlap, and the Agave and Rust control medians also fell between runs. The baseline already included the v3 address correction. The block observer source and record order were unchanged, with a fresh release binary linked against the updated library.

## What changed

- The compiler reads each packed slot with two unaligned little-endian loads. Defining the inline decoder after the verified reader rewrite makes the optimized loads propagate to its callers. DCE and macro fusion now call the verified sparse liveness solver. Macro matching reuses its initial flag scan.
- Only `lean_proof_market.so` has no callx and skips the indirect-call table entirely. For the other seven images the planner writes leaders and interior destinations into a single table. Macro fusion can clear interior leaders, so machine planning still takes fresh block bounds.
- The x86-64 finalizer skips zero-valued offsets, remaps each target once and derives the PC map from the remapped prefix. Both native C ABI paths skip the artifact PC map. The x86-64 fault table starts at the first descriptor actually referenced by a stub.
- Recording the position of a label returns ownership of the code buffer to the next emitter. This prevents the compiler from moving a size read past the next append. The effect is especially large for consecutive ARM64 window guards.
- The Rust wrapper borrows an optional entry pointer for the lifetime of its compiled program. It validates guest ranges while filling descriptors and on mapping changes, including after copy-on-write callbacks. The checked C entry point remains available. Semantics handles return a null entry. The small invocation frame holds up to five descriptors. Direct mappings have room for 48 before spilling to a vector.

## Method

The eight-program baseline used trjitt `92f9d32` with the stage timers and the pre-DCE projection exposed, plus solana-sbpf `5aac2e1` with the same invocation benchmark. The updated builds used trjitt `3148300` and solana-sbpf `4e8294b`. The updated compiler includes the concurrent v3 ELF text-address fix from `527662e`. Both comparison builds use the same benchmark sysvars. The original harness supplied an empty sysvar table to the interpreters while its native handler supplied rent and clock. Matching those fixtures restored the proof-market and mint-state checks.

[Raw samples](compiler-performance/corpus.csv) record nanoseconds, exact sizes and output hashes. Each compiler cell uses the median of three samples per program. Totals sum the medians. Runs alternated order between builds. Throughput uses decoded sBPF instructions, counting LDDW once. Each aggregate rate divides the total instruction count by the total time.

The split compiler measures verification and lift through finalized bytes. The combined forward and window pass shares its CFG and flow analysis. The forward-only column repeats the forward pass independently for diagnosis and is excluded from totals. The separate C ABI measurement includes ELF loading, relocation, code generation, executable mapping and host allocation. Each corpus pass starts in a new process, reads each file before timing it and releases each program immediately after compilation. The first program also pays runtime initialization. Whole-pass C ABI times ranged from 2.884 to 2.972 s before and 2.326 to 2.373 s after. Code sizes in the compiler tables come from the split benchmark with a fixed text address. The ELF interface additionally uses the loader’s relocated address, which affected the baseline v3 Jupiter image.

## Rust invocation and compilation

The [release test samples](compiler-performance/host.csv) use a shared executable for each process. The test reuses a VM and executes a two-instruction program that loads the final input region and exits. The input regions are separate eight-byte buffers at 17-byte intervals. Each of six samples times 500,000 calls through `execute_program` per layout and 1,000 recompilations of the same executable, including replacement of the previous mapping. Times are in nanoseconds per operation.

| Operation | Before median | After median | Reduction | Before range | After range |
|---|---|---|---|---|---|
| Compile | 43,772.00 | 40,637.00 | 7.16% | 43120.00–44241.00 | 39731.00–41784.00 |
| Invoke, 1 input | 68.08 | 54.87 | 19.40% | 66.55–68.41 | 54.54–55.37 |
| Invoke, 21 inputs | 124.00 | 116.89 | 5.73% | 123.80–126.90 | 115.84–122.46 |
| Invoke, 40 inputs | 233.06 | 170.33 | 26.92% | 231.27–235.28 | 168.32–175.41 |

## Native memory and finalization

A separate [Linux probe](compiler-performance/mappings.csv) took the actual emitted x86-64 bytes and timed 11 fresh map, publish and release cycles per program. Each row sums the eight per-program means. The total includes page faults, the single copy and timer overhead. The three system calls were timed separately within each cycle.

| Operation | Before ms | After ms |
|---|---|---|
| mmap | 0.041 | 0.047 |
| mprotect | 0.774 | 0.673 |
| munmap | 1.727 | 1.729 |
| Total including copy | 21.425 | 21.124 |

The allocation probe counted pushes to nonexclusive byte arrays of at least 16 KiB, summing the lengths of the old buffers. For Jupiter’s ARM64 address-delta emitter, 2,651 such appends accounted for 21,109,154,812 bytes before and zero after. The probe still saw large copies in 32-bit and 64-bit slab writes. ARM64 translation and window helpers still search extended regions linearly. Both x86-64 helpers already use binary search.

The mapping cycle at `3148300` was about 0.91% of corpus compilation time. Each program received a dedicated mapping with one RW-to-RX transition.

### Follow-up on packed fixups and executable pages

The [eight-program follow-up](compiler-performance/fixups.csv) compares the tuple representation at `438265d` with the nine-byte fixup records and machine-width immediate shifts at `24fb848`. All eight x86-64 image hashes matched across representations, covering 90,622,431 emitted bytes. The median time to compile the corpus fell **7.64%**, from 3.251 s to 3.003 s. This comparison combines both compiler changes.

Each column of times is a fresh process running `scripts/bench_host_compile.py` on one shared CPU. The columns are in run order. Sum the eight compile times per process, then take the median of each build's three sums. The shared CPU makes these timings unsuitable for direct comparison with the isolated measurements above.

Both builds use the Linux x86-64 allocator introduced at `438265d`. Small images take disjoint whole pages from a 2 MiB writable reservation. The allocator never reopens published pages. Each image has its own RX transition and can be unmapped independently. Large images start on a 2 MiB boundary, with the final allocation rounded only to the system page size. Allocation pressure can trigger an ordinary mapping instead.

The allocator requests transparent huge pages before copying images with mappings of at least 256 KiB. In a separate run with the tuple build, the RX mappings reported 78 MiB in `/proc/self/smaps` under `AnonHugePages` (the `hugeKiB` column). A second host returned zero for the same images. The advice does not guarantee huge pages or establish an instruction TLB speedup.

### Shared liveness graph and x86-64 cursor emission

The full preset removed **3,147 additional dead definitions** across the eight pinned ELFs on its second sweep, including 794 on Jupiter. The two sweeps and the macro scanner share one predecessor graph. Each solves liveness from scratch so a deleted consumer can expose a dead producer. (One sweep does this since 2026-12-24: [below](#one-liveness-solution).)

| Corpus | Preset | Before | After | Change | Native bytes before | Native bytes after |
|---|---|---:|---:|---:|---:|---:|
| 8 ELFs | Full | 3.108 s | 2.569 s | −17.4% | 23,097,693 | 23,087,269 |
| 8 ELFs | Quick | 1.897 s | 1.681 s | −11.3% | 23,458,484 | 23,445,724 |
| 106 ELFs | Full | 29.477 s | 21.352 s | −27.6% | 197,767,314 | 197,772,139 |
| 106 ELFs | Quick | 16.770 s | 11.884 s | −29.1% | 199,180,537 | 199,035,453 |

The [per-ELF samples](compiler-performance/two-sweep.csv) compare `dc1e982` with the same sources plus the compiler changes in `091ca25` and `d4c137c`. Both builds retained the baseline frame layout, cold pool and indirect-call policy, including the flag check that skips macro flow construction for indirect calls. The full preset included dominator window hoisting. Quick skips hoisting, DCE and macro fusion.

Run `trjitt bench-mainnet <dir> --breakdown` on the pinned programs and on the [106 programs from slot 482,653,434](compiler-performance/programs.csv). Each process measures verification through finalized x86-64 code, quick then full per ELF, excluding file I/O and ELF parsing. The table averages two corpus sums per binary in before, after, after, before order. Each process used the same shared logical CPU. Load varied substantially. For example, the two full runs on eight ELFs took 3.722 and 2.495 seconds before, 3.027 and 2.110 seconds after. Mean user plus system CPU time for the entire two-preset process fell from 5.200 to 4.469 seconds on eight ELFs and from 45.970 to 33.620 seconds on 106. Hardware counters were unavailable.

The full preset was faster on average on 96 of 106 programs. The combined image grew by 4,825 bytes. Immediate short back edges keep intervening branch widths fixed so later relaxation preserves their displacements. DCE can also change which macros match. Code sizes were stable across repetitions of each build. Both presets matched the interpreter on all 18 execution scenarios, including CU and writable memory. The last CSV column comes from a separate `--stages` run on the eight pinned programs.

## One liveness solution

Compile cost of the 106 programs of slot 482,653,434, one thread, verification to finished x86-64 image (`imageFor`), on an isolated Zen 5 core at
4.0 GHz. Old and new ran back to back for each program, best of two rounds. Quick's image is the same to the byte for all 106.

| | time before | after | instructions before | after | image before | after |
|---|---:|---:|---:|---:|---:|---:|
| Quick | 6,701 ms | 5,736 ms (−14.4%) | 93.0 G | 81.3 G (−12.6%) | 185.71 MB | 185.71 MB |
| Full | 11,283 ms | 9,060 ms (−19.7%) | 171.2 G | 135.3 G (−20.9%) | 241.76 MB | 241.76 MB |

* **Dead definitions in one sweep.** An operand of a pure definition counts as live only if the definition's result does. The least solution finds whole
  chains of dead definitions at once, where two sweeps found chains of two. It is also the ordinary liveness of the program that is left
  (`sweepLive_live`), so the fusion pass uses it. Full solved the equations three times before.
* **No stored plan on x86-64.** The emitter reads each block three times and never the planner's fault table. Blocks are made once, from their headers
  (`x64Bytes_eq`).
* **Byte primitives inlined.** `ffi/trjitt_inline.h` goes in front of every generated C file. As calls the slab reads and writes took 4 to 7% of the
  instructions.

### A table copied once for every function

For part of 24 December 2026 x86-64 compiles took time in proportion to a program's length times the number of functions it calls directly. The step that
writes a prologue's label took a function that still read the emitter's state from before the write. So that state was alive, the table of label
offsets had two owners, and each write copied all of it. One number read in front of the write removes the copies. Machine code of the three programs is the
same to the byte in both presets. CPU seconds for a compile through the C interface, one thread, one run, shared machine:

| Program | Functions called | Full before | after | Quick before | after |
|---|---:|---:|---:|---:|---:|
| 527,653 slots | 2,157 | 10.2 | 2.5 | 9.5 | 1.6 |
| 601,084 slots | 2,982 | 14.2 | 1.8 | 14.5 | 1.1 |
| 931,219 slots | 30 | 3.9 | 4.1 | 3.3 | 3.5 |

`tests/compile_callees.c` compiles two programs with the same blocks, one whose calls all go to one function and one whose calls go to 5,000, and wants
about the same time for both. Before the change the second took 23 and 36 times as long.

### Why Full is larger than Quick, and what dropping the difference does

Full's images are 30.2% larger than Quick's, and nearly all of the excess is cold. A branch around a move (`cond ? 1 : 0`, a conditional move,
minimum, maximum, saturating difference, 128-bit carry) costs the guest less on one side, so a block with such an idiom has no fixed cost. The shared
stream for blocks that cannot be paid for holds straight runs only, and each such block gets a native replay, about 750 bytes for each idiom: 60.9 MB for
80,802 idioms, of which 6,930 ran at all in 2,960 recorded runs. Full also shares window checks between neighbouring blocks (`chainWindowPass`), which adds
1.5 MB of hot code, 86 bytes for each of 17,567 pairs.

Neither is worth dropping for speed. Medians of six passes over the 128 blocks of the [block race](running-block-race.md), one isolated core:

| Series | Build | Instructions | Cycles | Inside programs | Image, 106 programs |
|---|---|---:|---:|---:|---:|
| 1 | Quick | 10.78 G | 7.27 G | 1,391 ms | 185.71 MB |
| 1 | Full | 10.64 G | 7.31 G | 1,403 ms | 241.76 MB |
| 1 | Full, no idioms with two costs | 10.71 G | 7.34 G | 1,416 ms | 185.50 MB |
| 2 | Quick | 10.78 G | 7.24 G | 1,384 ms | 185.71 MB |
| 2 | Full | 10.64 G | 7.24 G | 1,411 ms | 241.76 MB |
| 2 | Full, neither these nor shared checks | 10.75 G | 7.33 G | 1,429 ms | 182.91 MB |

Full executes 1.3% fewer instructions than Quick and is not faster.

## Eight-program compiler comparison

### x86-64

| Program | Compiler ms | Minsn/s | KiB | B/insn |
|---|---|---|---|---|
| jupiter_v6 | 659.935 → 518.670 | 0.391 → 0.498 | 21,479.08 → 21,384.04 | 85.204 → 84.827 |
| meteora_dlmm | 640.555 → 514.369 | 0.373 → 0.464 | 20,506.81 → 20,401.22 | 87.994 → 87.541 |
| pump_fun | 566.449 → 458.731 | 0.384 → 0.475 | 20,049.78 → 19,958.97 | 94.296 → 93.869 |
| orca_whirlpool | 440.264 → 354.110 | 0.382 → 0.476 | 14,377.70 → 14,306.13 | 87.430 → 86.995 |
| raydium_cpmm | 208.071 → 164.459 | 0.387 → 0.490 | 6,888.48 → 6,853.14 | 87.551 → 87.102 |
| spl_token_2022 | 162.071 → 128.590 | 0.396 → 0.499 | 4,461.46 → 4,434.97 | 71.201 → 70.778 |
| spl_token | 32.829 → 26.039 | 0.367 → 0.463 | 919.69 → 918.33 | 78.083 → 77.968 |
| lean_proof_market | 9.600 → 8.228 | 0.360 → 0.420 | 242.85 → 241.33 | 71.998 → 71.546 |
| total | 2719.774 → 2173.197 | 0.384 → 0.480 | 88,925.86 → 88,498.12 | 87.293 → 86.874 |

### ARM64

| Program | Compiler ms | Minsn/s | KiB | B/insn |
|---|---|---|---|---|
| jupiter_v6 | 1332.247 → 510.516 | 0.194 → 0.506 | 18,561.89 → 18,561.89 | 73.632 → 73.632 |
| meteora_dlmm | 1013.072 → 502.653 | 0.236 → 0.475 | 17,190.59 → 17,190.59 | 73.765 → 73.765 |
| pump_fun | 813.005 → 445.541 | 0.268 → 0.489 | 16,931.18 → 16,931.18 | 79.629 → 79.629 |
| orca_whirlpool | 530.473 → 346.403 | 0.317 → 0.486 | 12,088.95 → 12,088.95 | 73.512 → 73.512 |
| raydium_cpmm | 235.834 → 165.974 | 0.342 → 0.485 | 5,686.23 → 5,686.23 | 72.271 → 72.271 |
| spl_token_2022 | 174.944 → 134.139 | 0.367 → 0.478 | 3,706.57 → 3,706.57 | 59.154 → 59.154 |
| spl_token | 34.599 → 27.901 | 0.349 → 0.432 | 815.25 → 815.25 | 69.216 → 69.216 |
| lean_proof_market | 9.183 → 7.811 | 0.376 → 0.442 | 188.53 → 188.53 | 55.893 → 55.893 |
| total | 4143.358 → 2140.938 | 0.252 → 0.487 | 75,169.20 → 75,169.20 | 73.789 → 73.789 |

### C ABI on x86-64

| Program | sBPF instructions | Slots | Callx entries after | Compile ms | Minsn/s | Free ms |
|---|---|---|---|---|---|---|
| jupiter_v6 | 258139 | 264934 | 264934 | 734.327 → 577.408 | 0.352 → 0.447 | 0.445 → 0.445 |
| meteora_dlmm | 238640 | 251660 | 251660 | 671.543 → 543.921 | 0.355 → 0.439 | 0.425 → 0.419 |
| pump_fun | 217728 | 225689 | 225689 | 599.839 → 483.793 | 0.363 → 0.450 | 0.410 → 0.412 |
| orca_whirlpool | 168395 | 173943 | 173943 | 468.552 → 373.867 | 0.359 → 0.450 | 0.309 → 0.310 |
| raydium_cpmm | 80568 | 84997 | 84997 | 221.832 → 178.759 | 0.363 → 0.451 | 0.183 → 0.183 |
| spl_token_2022 | 64164 | 66455 | 66455 | 171.600 → 136.811 | 0.374 → 0.469 | 0.136 → 0.136 |
| spl_token | 12061 | 12826 | 12826 | 34.922 → 28.257 | 0.345 → 0.427 | 0.036 → 0.040 |
| lean_proof_market | 3454 | 3545 | 0 | 9.719 → 8.144 | 0.355 → 0.424 | 0.019 → 0.017 |
| total | 1043149 | 1084049 | 1080504 | 2912.334 → 2330.960 | 0.358 → 0.448 | 1.963 → 1.962 |

### Optimizer

| Milliseconds | Verify and lift | Forward and windows | Dead definitions | Macro fusion | Forward alone |
|---|---|---|---|---|---|
| jupiter_v6 | 17.817 → 17.679 | 157.193 → 141.801 | 58.024 → 28.747 | 103.542 → 57.797 | 60.942 → 54.433 |
| meteora_dlmm | 17.147 → 17.041 | 149.379 → 138.594 | 55.463 → 29.988 | 95.482 → 55.240 | 57.294 → 48.487 |
| pump_fun | 15.188 → 15.041 | 132.787 → 119.820 | 42.572 → 24.739 | 75.367 → 45.693 | 50.465 → 45.714 |
| orca_whirlpool | 12.013 → 11.757 | 106.289 → 97.932 | 38.066 → 19.282 | 64.514 → 36.158 | 39.298 → 35.014 |
| raydium_cpmm | 5.761 → 5.743 | 51.361 → 46.424 | 18.661 → 9.609 | 31.775 → 18.058 | 18.286 → 16.353 |
| spl_token_2022 | 4.802 → 4.705 | 43.823 → 40.217 | 15.289 → 8.029 | 27.218 → 15.803 | 14.775 → 13.147 |
| spl_token | 0.954 → 0.949 | 9.404 → 8.586 | 3.306 → 1.682 | 5.073 → 2.834 | 2.694 → 2.384 |
| lean_proof_market | 0.446 → 0.423 | 2.670 → 2.457 | 0.498 → 0.384 | 1.841 → 1.329 | 0.980 → 0.905 |
| total | 74.128 → 73.337 | 652.907 → 595.832 | 231.878 → 122.459 | 404.813 → 232.912 | 244.734 → 216.436 |

| Minsn/s | Verify and lift | Forward and windows | Dead definitions | Macro fusion | Forward alone |
|---|---|---|---|---|---|
| jupiter_v6 | 14.489 → 14.601 | 1.642 → 1.820 | 4.449 → 8.980 | 2.493 → 4.466 | 4.236 → 4.742 |
| meteora_dlmm | 13.918 → 14.004 | 1.598 → 1.722 | 4.303 → 7.958 | 2.499 → 4.320 | 4.165 → 4.922 |
| pump_fun | 14.335 → 14.475 | 1.640 → 1.817 | 5.114 → 8.801 | 2.889 → 4.765 | 4.314 → 4.763 |
| orca_whirlpool | 14.017 → 14.323 | 1.584 → 1.720 | 4.424 → 8.733 | 2.610 → 4.657 | 4.285 → 4.809 |
| raydium_cpmm | 13.986 → 14.028 | 1.569 → 1.735 | 4.317 → 8.385 | 2.536 → 4.462 | 4.406 → 4.927 |
| spl_token_2022 | 13.362 → 13.638 | 1.464 → 1.595 | 4.197 → 7.992 | 2.357 → 4.060 | 4.343 → 4.880 |
| spl_token | 12.636 → 12.716 | 1.282 → 1.405 | 3.649 → 7.171 | 2.378 → 4.255 | 4.477 → 5.059 |
| lean_proof_market | 7.736 → 8.171 | 1.294 → 1.406 | 6.937 → 9.000 | 1.876 → 2.600 | 3.523 → 3.818 |
| total | 14.072 → 14.224 | 1.598 → 1.751 | 4.499 → 8.518 | 2.577 → 4.479 | 4.262 → 4.820 |

### Code generation

| Milliseconds | Block bounds | Planning | x86-64 emission | x86-64 finalization | ARM64 emission | ARM64 fixups |
|---|---|---|---|---|---|---|
| jupiter_v6 | 4.404 → 4.538 | 49.473 → 30.741 | 188.644 → 169.513 | 80.839 → 67.854 | 915.714 → 202.357 | 26.081 → 26.856 |
| meteora_dlmm | 4.477 → 4.420 | 52.018 → 32.934 | 186.893 → 168.062 | 79.697 → 68.090 | 611.866 → 197.220 | 27.242 → 27.216 |
| pump_fun | 3.873 → 3.845 | 46.811 → 30.009 | 173.818 → 152.248 | 76.033 → 67.336 | 471.157 → 181.331 | 25.250 → 25.064 |
| orca_whirlpool | 2.981 → 3.022 | 35.896 → 23.554 | 127.347 → 114.732 | 53.158 → 47.673 | 253.102 → 137.321 | 17.612 → 17.377 |
| raydium_cpmm | 1.498 → 1.495 | 17.937 → 11.417 | 59.120 → 52.902 | 21.958 → 18.811 | 101.700 → 66.436 | 7.141 → 6.791 |
| spl_token_2022 | 1.225 → 1.209 | 14.086 → 9.095 | 41.478 → 37.131 | 14.150 → 12.401 | 63.842 → 50.606 | 4.659 → 4.475 |
| spl_token | 0.229 → 0.222 | 3.248 → 2.243 | 8.025 → 7.345 | 2.590 → 2.179 | 11.337 → 10.347 | 1.049 → 1.039 |
| lean_proof_market | 0.065 → 0.063 | 0.804 → 0.486 | 2.540 → 2.470 | 0.736 → 0.617 | 2.599 → 2.411 | 0.259 → 0.259 |
| total | 18.752 → 18.815 | 220.271 → 140.477 | 787.866 → 704.403 | 329.159 → 284.961 | 2431.316 → 848.029 | 109.293 → 109.077 |

| Minsn/s | Block bounds | Planning | x86-64 emission | x86-64 finalization | ARM64 emission | ARM64 fixups |
|---|---|---|---|---|---|---|
| jupiter_v6 | 58.613 → 56.884 | 5.218 → 8.397 | 1.368 → 1.523 | 3.193 → 3.804 | 0.282 → 1.276 | 9.898 → 9.612 |
| meteora_dlmm | 53.307 → 53.986 | 4.588 → 7.246 | 1.277 → 1.420 | 2.994 → 3.505 | 0.390 → 1.210 | 8.760 → 8.768 |
| pump_fun | 56.211 → 56.621 | 4.651 → 7.255 | 1.253 → 1.430 | 2.864 → 3.233 | 0.462 → 1.201 | 8.623 → 8.687 |
| orca_whirlpool | 56.486 → 55.725 | 4.691 → 7.149 | 1.322 → 1.468 | 3.168 → 3.532 | 0.665 → 1.226 | 9.561 → 9.691 |
| raydium_cpmm | 53.783 → 53.888 | 4.492 → 7.057 | 1.363 → 1.523 | 3.669 → 4.283 | 0.792 → 1.213 | 11.283 → 11.863 |
| spl_token_2022 | 52.392 → 53.068 | 4.555 → 7.055 | 1.547 → 1.728 | 4.534 → 5.174 | 1.005 → 1.268 | 13.771 → 14.339 |
| spl_token | 52.700 → 54.371 | 3.714 → 5.378 | 1.503 → 1.642 | 4.657 → 5.535 | 1.064 → 1.166 | 11.498 → 11.607 |
| lean_proof_market | 53.500 → 54.540 | 4.296 → 7.114 | 1.360 → 1.398 | 4.696 → 5.596 | 1.329 → 1.432 | 13.319 → 13.327 |
| total | 55.630 → 55.442 | 4.736 → 7.426 | 1.324 → 1.481 | 3.169 → 3.661 | 0.429 → 1.230 | 9.544 → 9.563 |

## Checks

The 915-job build included the ARM64 memory and call proofs, the x86-64 proofs and the decompiler. All 18 corpus execution scenarios passed. The native C conformance suite, ELF host smoke test, decompiler checks, 149 Rust execution tests, five host unit tests, six semantics callx tests and the 24-region direct-mapping test passed. ARM64 numbers cover compilation on x86-64. Native ARM64 execution was outside this measurement.

## Reproduce

For block replay, follow the [record preparation procedure](mainnet-block-bench.md) and use the updated trjitt and solana-sbpf revisions above in the prepared directory. Use the same ELF directory and a consistent CPU affinity for both builds. The standard benchmark also runs the reference verifier, a comparison pipeline and statistics collection. Use the stage flag for isolated compiler measurements.

```sh
lake build trjitt libleansvm_jit
.lake/build/bin/trjitt bench-mainnet corpus/mainnet --stages
.lake/build/bin/trjitt bench-mainnet corpus/mainnet --exec --full
python3 scripts/bench_host_compile.py .lake/build/lib/libleansvm_jit.so corpus/mainnet
python3 scripts/check_no_sins.py
python3 scripts/check_lean_perf.py
export TRJITT_LIB="$PWD/.lake/build/lib/libleansvm_jit.so"
export SBPF_JIT_BACKEND=trjitt
cd ../sbpf
cargo test --release --no-default-features --features jit,trjitt-jit --test trjitt_overhead -- --ignored --nocapture
```
