# Solana mainnet slot 482,653,434

**trjitt quick replayed the slot in 49.22 ms**, the fastest general-purpose engine in this test. That is `trjitt` at `dc1e982`, 20 December 2026; later versions were not timed on the whole slot. It is **2.04×** Agave JIT throughput and **1.17×** the closest competitor, lazy lean-svm-jit. Quick beat full in 23 of 24 warm rounds and had a lower median on 100 of 106 programs. For this mix I would use quick when the compiled programs stay resident. The [same-slot LLVM experiment](#how-the-engines-ran) reached 43.76 ms with advance knowledge of the paths taken.

**Firedancer beat Agave on 86 of 106 program medians**, yet took 116.53 ms for the whole slot against Agave’s 100.60 ms. The difference comes down to one program. `dammHkt7jm` accounts for 1,526 calls and 60.97% of VM CU. Firedancer spent 76.27 ms there and Agave spent 59.00 ms. Summing the other 105 programs within each warm pass gives 40.15 ms for Firedancer and 41.53 ms for Agave at the median. Firedancer won that subtotal in all 24 rounds. The [per-pass breakdown](mainnet-block-bench/phase2-mix.csv) uses the original order with all programs present.

**Startup changes the choice.** With all 106 programs cold, Firedancer’s load, verification and first replay totaled **169 ms**. Lazy lean-svm-jit took **232 ms**, Agave JIT **476 ms** and quick **8,118 ms**. Assuming the same mix and no evictions or upgrades, quick recovers the difference at about 150 total replays against Agave or 952 against lazy lean-svm-jit. These estimates use the measured first pass and constant warm medians thereafter.

## Phase 2 execution

On one isolated Zen 5 core at 4.000 GHz, the runner made a first pass with each engine and then rotated and reversed the order over 24 warm rounds. Each round covers the whole block. Throughput is the Agave JIT median divided by the row median.

| Engine | First ms | Warm median ms | Warm range ms | ns/CU | Throughput vs Agave JIT |
|---|---:|---:|---:|---:|---:|
| trjitt full | 50.544 | 51.612 | 49.760–55.333 | 1.683 | 1.95× |
| trjitt tiered | 5,243.244 | 51.121 | 49.757–2,913.412 | 1.667 | 1.97× |
| trjitt quick | 48.331 | 49.222 | 47.853–53.720 | 1.605 | 2.04× |
| trjitt Phase 1 | 53.598 | 53.443 | 51.160–57.850 | 1.743 | 1.88× |
| lean-svm-jit eager | 60.109 | 59.013 | 57.693–63.534 | 1.925 | 1.70× |
| lean-svm-jit lazy | 117.302 | 57.515 | 56.197–61.189 | 1.876 | 1.75× |
| Agave x86-64 | 102.053 | 100.597 | 99.199–104.428 | 3.281 | 1.00× |
| Agave interpreter | 191.834 | 191.249 | 189.794–195.559 | 6.237 | 0.53× |
| Firedancer C | 117.590 | 116.531 | 115.506–119.720 | 3.800 | 0.86× |
| LLVM, profiled | 82.574 | 43.757 | 41.635–48.361 | 1.427 | 2.30× |

Lean runFuel took 19,062.374 ms (621.67 ns/CU) in its single pass. LLVM used a profile collected on these same inputs. Its result measures the benefit of specializing to known paths.

### Warm hardware counters

Each count is a separate median per block across the 24 warm rounds, in user mode.

| Engine | Instructions | Cycles | Insn/CU | Cycles/CU | Branches | Branch misses |
|---|---:|---:|---:|---:|---:|---:|
| trjitt full | 297,363,663 | 207,181,665 | 9.70 | 6.76 | 71,689,411 | 321,939 |
| trjitt tiered | 297,464,301.5 | 205,186,234 | 9.70 | 6.69 | 71,707,171 | 321,681 |
| trjitt quick | 282,765,229.5 | 197,427,161 | 9.22 | 6.44 | 66,146,170.5 | 285,583.5 |
| trjitt Phase 1 | 306,654,615 | 213,817,091 | 10.00 | 6.97 | 63,326,470 | 312,244 |
| lean-svm-jit eager | 330,121,007 | 237,024,366 | 10.77 | 7.73 | 71,121,617 | 799,207.5 |
| lean-svm-jit lazy | 329,087,916 | 231,017,795.5 | 10.73 | 7.53 | 70,586,484 | 777,888.5 |
| Agave x86-64 | 894,281,853.5 | 404,172,121 | 29.16 | 13.18 | 176,332,998 | 1,675,818.5 |
| Agave interpreter | 2,329,413,670.5 | 768,571,432 | 75.97 | 25.07 | 435,134,960.5 | 7,408,248 |
| Firedancer C | 682,596,186.5 | 468,253,426 | 22.26 | 15.27 | 127,113,344 | 5,942,100.5 |
| LLVM, profiled | 208,327,333.5 | 175,460,742 | 6.79 | 5.72 | 41,721,277 | 350,442 |

## Phase 2 cold compilation

The corpus contains 8,746,777 sBPF instructions, counting each LDDW once. Each row sums 106 measured ELF loads, verification and any upfront native compilation. The runner rotates compiler order for each program and retains every handle. The first use of the Phase 2 Lean runtime falls on full. The previous library has its own runtime.

| Engine | Total ms | M insn/s | Native bytes | Instructions | Cycles |
|---|---:|---:|---:|---:|---:|
| trjitt full | 14,882.797 | 0.588 | 197,767,314 | 244,842,155,962 | 59,277,242,926 |
| trjitt quick | 8,069.977 | 1.084 | 199,180,537 | 117,231,170,236 | 32,212,331,980 |
| trjitt tiered | 8,063.827 | 1.085 | 199,180,537 | 117,266,163,546 | 32,147,453,325 |
| trjitt Phase 1 | 24,187.196 | 0.362 | 690,229,384 | 413,523,934,079 | 95,504,185,247 |
| lean-svm-jit eager | 388.740 | 22.500 | 110,991,246 | 3,465,644,145 | 1,332,533,957 |
| lean-svm-jit lazy | 114.636 | 76.300 | 0 | 937,881,886 | 365,766,961 |
| Agave x86-64 | 373.563 | 23.414 | 235,811,304 | 3,751,783,510 | 1,148,312,806 |
| Firedancer C | 51.375 | 170.254 | 0 | 279,548,653 | 166,587,096 |

Firedancer loads and verifies the ELF for interpretation. Lazy lean-svm-jit defers code generation until execution. Its active code after the first block totaled 10,773,284 bytes. Eager lean-svm-jit and Agave include native code generation upfront.

### What changed since Phase 1

The [original Phase 1 measurement](#phase-1-results) was 29,050.55 ms, 690,229,384 bytes and 413.53 billion retired instructions. Rerunning that compiler in this process reproduced the exact byte count and almost identical instructions in 24,187.20 ms. The paired baseline is the more useful time comparison. Full cut wall time by **38.5%**, instructions by **40.8%** and emitted bytes by **71.3%**. Quick cut wall time by **66.6%** and instructions by **71.7%**. Both now emit less code than Agave, although quick still takes 21.6× as long to compile.

### When promotion costs appear

Tiered starts each ELF in quick mode and compiles full synchronously on its eighth use. Its **51.12 ms warm median hides a 461.58 ms warm mean**. The first block promoted 28 programs and took 5,243 ms. The next three warm passes promoted 26, 11 and 19 more, taking 2,913, 1,896 and 2,545 ms. Warm pass 7 promoted the last 22 and took 2,698 ms. All other warm passes took under 55 ms. The median for passes 8–24 was 51.10 ms.

The runner checked each tiered handle’s active size against the corresponding quick or full size after every pass. Once all programs promoted, active code totaled 197,767,314 bytes. The handles also retain their original mappings until release, so both generations together contain 396,947,851 emitted bytes. Including initial compilation and all 25 executions, tiered took 24.38 s, full 16.18 s and quick 9.31 s. On this workload promotion spent more CPU time and did not improve the steady-state median over quick.

### How much did the syscall hint save?

A separate [paired test](mainnet-block-bench/phase2-hints.csv) used the same intermediate library (`438265d`) twice with identical emitted sizes. One callback refreshed the input view and allowed generated code to rebuild the region table on every return. The other reused both on successful calls with unchanged mappings. Across three interleaved warm replays, the median fell from 307,675,010 to 290,867,834 retired instructions, a **5.46% reduction**. The median time moved from 54.502 to 54.179 ms. This small timing difference is less convincing than the instruction count given the process-to-process variation [observed earlier](#repeatability).

## How the engines ran

The benchmark used an AMD Ryzen AI 9 HX PRO 370 on Linux 7.0.0-48. CPU 2 was isolated, its SMT sibling was idle and background jobs ran on other cores. One-minute load at launch was 7.02. All 711 busy samples reported 4,000 MHz. Peak Tctl was 73.9 °C.

The runner loaded **106 ELFs** and checked **2,960 invocations** in entry order on each pass. All used the same recorded memory layout, syscall arguments, byte edits and mapping changes. Every pass checked the full event stream, exit kind, r0 even on error, remaining CU, stack, heap and final writable inputs. This includes the five syscall failures, two CU exhaustion faults and all 46 v3 programs. The [capture description](#what-ran) explains the **30,662,986 CU** denominator.

As in Phase 1, the execution clock includes VM invocation, event replay and per-call timestamps. It excludes buffer and region preparation, file I/O and final byte comparisons. The replay applies recorded syscall effects and excludes live syscall bodies and the rest of bank processing.

* **trjitt** used separate handles from the explicit full, quick and tiered ELF compiler modes. The host marks successful callbacks with unchanged mappings so generated code can reuse its region table. Length or permission changes refresh the table. The original Phase 1 library ran in a separate glibc link namespace with the conservative callback behavior. Full uses the fused optimizer including macro fusion and x64 branch relaxation. Quick uses one forward pass, local frame and window lowering, and a single rel32 fixup pass. Both share the verified frontend, packed branch fixups and compact cold paths. Both full and quick passed the 442 additional [CU-boundary checks](../tests/cold_replay.c) before timing.
* **Firedancer** used the [upstream interpreter](https://github.com/firedancer-io/firedancer/blob/c1c84d9128907024a4fa3554debe7f1c72121029/src/flamenco/vm/fd_vm_interp_core.c) with the conditional-branch assembly hint, compiled with Clang 21.1.8, `-O3 -march=znver5 -mtune=znver5 -falign-loops=64`. The checkout contained no x86-64 VM JIT. Its own sBPF loader relocates the ELF and `fd_vm_validate` verifies it. The adapter checks entry PC, text length and version against Agave. It calls `fd_vm_init` and `fd_vm_exec_notrace`, supplying prepared stack and heap storage, one descriptor per input and replay callbacks in the syscall table. Only recorded events may resize regions. The adapter invalidates the cached input translation on mapping changes.
* **lean-svm-jit** ran through the pinned Rust bridge in `solana-sbpf`, with distinct eager and lazy executables. The standalone C context has one input pointer and length. Only 18 captures have a single input region. The Rust bridge supports the full mapping, including region updates. Both backends were selected explicitly, as were the Agave x86-64 JIT and Rust interpreter. The single **Lean runFuel** pass executed trjitt’s formal semantics.
* **LLVM** is an offline, same-slot experiment. An instrumented Rust replay collected 541,479 distinct (program, function, PC) sites across 5,574 functions, reached branches, indirect call targets, address classes and exhaustion boundaries. The [generator](../scripts/block-replay/oracle.py) emits C for those sites and Clang compiles it with `-O3 -march=znver5 -fPIC`. It executes the operations against each fresh input, charges CU, checks memory permissions and replays the same events. The profile contains no syscall results, register snapshots or account contents. Unseen paths can abort. The 16,333,737-byte executable text covers only observed code. Training and offline compilation are excluded, so it has no whole-ELF compile row.

The [program table](mainnet-block-bench/phase2-programs.csv) retains per-image code sizes, compilation counts, first timings and warm summaries. The [replay table](mainnet-block-bench/phase2-replays.csv) preserves the actual order of the measured blocks. [Active code sizes](mainnet-block-bench/phase2-active.csv) track the changing tiers. Independent [perf stat counts](mainnet-block-bench/phase2-perf.csv) sum 106 compilation intervals or three warm passes in fresh processes, except for the single Lean pass. For quick, perf counted 848,196,324 instructions across three warm blocks, or 282.73 million per block, within 0.02% of the grouped median. The tiered perf process includes promotions in warm passes 1–3. The tables above use per-interval user-mode counter groups and reject multiplexing. The separate Zen 5 DRAM/IO event is available in the CSV files. LLC load misses were unsupported.

### Reproduce Phase 2

Use the same SOLCAP01 input and repository pins as [the original run](#reproduce). Set `REV` to `dc1e982` and `FIREDANCER_DIR` to an external checkout at `c1c84d9128907024a4fa3554debe7f1c72121029`. Use Linux x86-64 with glibc, user PMU access, a fixed-frequency Zen 5 core, Clang 21 and the pinned Lean and Rust toolchains. Run the first command from this repository. Reuse an existing validated records directory read-only in place of the dump and census commands if available.

```bash
bash scripts/block-replay/prepare.sh "$OUT" "$SVM_REPO" "$SBPF_REPO" "$REV"
cd "$OUT"
(cd svm && lake build svm-test)
(cd baseline && lake build libleansvm_jit)
(cd trjitt && lake build libleansvm_jit)
svm/.lake/build/bin/svm-test dump-block "$CONTEXT" records
python3 bench/census.py "$CONTEXT" records
export BLOCK_BASELINE="$PWD/baseline/.lake/build/lib/libleansvm_jit.so"
export BLOCK_LLVM="$PWD/oracle.so"
(cd bench && cargo fetch && env -u FIREDANCER_DIR bash build.sh --features llvm-profile)
mkdir profiles
BLOCK_ENGINES=Rust taskset -c 2 bash bench/run.sh 0 > profile.log
CLANG=clang-21 python3 bench/oracle.py profiles "$BLOCK_LLVM"
(cd bench && CC=clang-21 bash build.sh --firedancer "$FIREDANCER_DIR" --features lean-jit,llvm)
export BLOCK_ENGINES=Trjitt,Quick,Tiered,Baseline,Agave,Rust,Firedancer,LeanJit,LeanLazy,Llvm,Lean
taskset -c 2 bash bench/campaign.sh phase2
```

With `FIREDANCER_DIR` unset, a default build needs no Firedancer checkout. Setting the variable at build time is equivalent to the `--firedancer` argument. Enabling the `lean-jit` feature uses [lean-svm-jit](https://github.com/aeyakovenko/lean-svm-jit/tree/423fc4adb2ee86c25664fa6180cca1e23cf3912c) through Cargo.lock. To omit the LLVM experiment, skip profiling and offline generation, remove the `llvm` feature and omit `Llvm` from the list. Regenerate the profile for each corpus and load only trusted native libraries.

## Phase 1 results

On one pinned Zen 5 core, trjitt replayed all **2,960 sBPF invocations in 61.37 ms** at the median of 24 warm passes. That is **1.75×** the throughput of the solana-sbpf (Agave) x86-64 JIT and **3.33×** the Rust interpreter’s. All four engines matched the recorded exit kind, r0, remaining CU and writable memory on every invocation. This measures sBPF execution with recorded syscall effects. It excludes the rest of block processing.

### Execution

| Engine | First ms | Warm median ms | Warm mean ms | Warm range ms | ns/CU |
|---|---:|---:|---:|---:|---:|
| trjitt x86-64 | 61.853 | 61.368 | 61.682 | 58.65–67.42 | 2.001 |
| Agave x86-64 | 110.207 | 107.464 | 108.258 | 106.04–128.10 | 3.505 |
| Rust interpreter | 204.244 | 204.215 | 204.575 | 202.73–211.44 | 6.660 |
| Lean runFuel | 20,552.841 | — | — | — | 670.282 |

Counters are medians per warm block, except for the single Lean pass. IPC and per-CU ratios use the displayed counter totals.

| Engine | Instructions | Cycles | Branches | Mispredictions | DRAM/IO fills | Insn/CU | Cycles/CU | IPC |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| trjitt x86-64 | 303,425,287.5 | 246,147,121.0 | 62,843,694.0 | 310,309.5 | 560,593.5 | 9.90 | 8.03 | 1.23 |
| Agave x86-64 | 893,836,835.5 | 430,485,288.0 | 176,306,346.0 | 1,678,911.5 | 514,220.5 | 29.15 | 14.04 | 2.08 |
| Rust interpreter | 2,355,447,238.0 | 815,688,604.0 | 438,505,526.0 | 7,521,820.0 | 567,299.0 | 76.82 | 26.60 | 2.89 |
| Lean runFuel | 98,843,286,566.0 | 78,967,013,753.0 | 12,936,524,888.0 | 34,853,530.0 | 21,216,296.0 | 3223.54 | 2575.32 | 1.25 |

### Cold compilation

The 106 invoked ELFs contain 9,108,963 eight-byte text slots and 8,746,777 instructions, counting each LDDW once. Both compilers accepted every image.

| Compiler | Total ms | M insn/s | Native bytes | Instructions | Cycles |
|---|---:|---:|---:|---:|---:|
| trjitt x86-64 | 29,050.55 | 0.301 | 690,229,384 | 413,525,448,026 | 96,096,660,338 |
| Agave x86-64 | 409.17 | 21.377 | 236,011,769 | 3,753,179,307 | 1,155,125,912 |

Compilation is the main cost. trjitt took 71.0× as long and emitted 2.92× as many bytes. Reusing exactly these programs and this mix would take about 621 replays to recover the compile-time difference. That estimate assumes no cache eviction or program upgrades.

### Program mix

The table shows the ten largest programs by exclusive CU, plus Jupiter v6 and SPL Token. Times are medians of per-program sums within a warm pass. The [full program table](mainnet-block-bench/programs.csv) includes complete keys, ELF sizes and SHA-256, counts, cold compiler counters and per-program throughput. The [block samples](mainnet-block-bench/replays.csv) retain execution order and raw counters.

| Key prefix | Version | Calls | Top level | CU | CU share | trjitt ms | Agave ms | Rust ms |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `dammHkt7jm` | v0 | 1,526 | 1,526 | 18,694,277 | 60.97% | 38.723 | 63.508 | 133.951 |
| `pAMMBay6oc` | v0 | 85 | 36 | 2,856,217 | 9.31% | 2.987 | 8.392 | 12.377 |
| `ATokenGPvb` | v0 | 93 | 89 | 1,071,831 | 3.50% | 0.820 | 2.478 | 4.776 |
| `DiabLokxis` | v3 | 6 | 6 | 675,813 | 2.20% | 0.878 | 2.320 | 5.279 |
| `CAMMCzo5YL` | v0 | 10 | 3 | 456,604 | 1.49% | 0.976 | 1.874 | 2.965 |
| `phDEVv4w6B` | v3 | 27 | 7 | 455,272 | 1.48% | 0.751 | 1.548 | 3.303 |
| `TokenzQdBN` | v0 | 155 | 29 | 433,915 | 1.42% | 0.958 | 2.005 | 3.540 |
| `2ygRa2JZre` | v3 | 2 | 2 | 411,534 | 1.34% | 0.588 | 1.141 | 2.401 |
| `whirLbMiic` | v0 | 13 | 10 | 383,036 | 1.25% | 0.929 | 1.896 | 2.705 |
| `8Tww5R7ZqE` | v0 | 10 | 10 | 333,792 | 1.09% | 0.440 | 0.939 | 1.741 |
| `JUP6LkbZbj` | v3 | 26 | 13 | 125,467 | 0.41% | 0.546 | 0.860 | 0.991 |
| `TokenkegQf` | v0 | 483 | 86 | 61,955 | 0.20% | 0.945 | 1.020 | 1.358 |

One program dominates the workload. `dammHkt7jm` accounts for 60.97% of VM CU and 63.1% of trjitt's mean block time. A different program mix could change the ranking.

### Repeatability

The tables use the second run, which recorded region permissions directly. The CPU stayed at 4,000 MHz in all 150 busy samples. System load at launch was 29.99 over one minute, with background jobs confined to other cores. Shared memory traffic and code placement can still affect time. All samples are included.

An earlier process reconstructed permissions from account ownership changes. All 2,960 records matched the direct dump byte for byte. The earlier medians across 24 warm passes were 56.86 ms for trjitt, 104.79 ms for Agave and 200.89 ms for Rust. The trjitt median moved 7.9% between the two runs even though retired instructions agreed to within 0.01%. Both runs used this same slot. The [earlier samples](mainnet-block-bench/repeat.csv) include the first-pass times.

In separate processes, [perf stat](mainnet-block-bench/perf.csv) counted only the selected intervals. Process set 1 used the reconstructed records and set 2 used the direct dump. Each execution row sums three warm replays, except Lean, which ran once in set 2. Each compilation row covers all 106 images once. For trjitt, set 2 measured 303.43 million instructions and 246.78 million cycles per warm replay. The main tables use the per-interval PMU group so each row has both a clock and counter measurement from the same run.

## What ran

The model replayed 557 signed transactions and reproduced bank hash `EqZNUYsJ5bnJMobqTwG3WduF7NSzuNRqqAe12rztoQDF`. Of those transactions, 456 succeeded and 101 returned a transaction error. All 557 were non-votes by the top-level Vote program criterion, and 545 entered sBPF. The 461 Compute Budget and 215 System instructions at the top level are builtins, so they contribute no separate sBPF program times.

The capture has 7,652 accounts and 156 distinct executable images. The 106 invoked images total 119,715,901 bytes. There were 60 v0 and 46 v3 programs. Each recorded ELF must match exactly one executable account by bytes, including upgradeable account padding. The census also checks the program key in the serialized input. All 2,960 entries use packed 4 KiB frames. Of these, 2,942 have more than one input region, with up to 125. The runner preserves each region's address, length, write permission and host alignment modulo 16.

The denominator is **30,662,986 CU**. Sum entry minus exit CU over the 2,194 top-level VMs. For attribution, subtract each direct child's inclusive CU from its parent. The 766 nested VMs therefore contribute once. Removing all syscall charges instead leaves 25,626,941 instruction CU. The transaction meter charged 30,752,086 CU including work outside those VMs.

Each pass executes all entries in transaction and VM entry order. At a cross-program invocation (CPI), the parent receives the recorded syscall effects. The child then runs separately from its own captured entry. The runner checks the syscall key, all five arguments and pre-call CU before applying the recorded result, post-call CU, byte changes and region updates. It checks the entire event stream, exit kind, r0, CU left and every byte of the final writable regions, stack and heap after timing. There were 2,953 regular exits (97 with nonzero returns), five syscall errors and two compute exhaustion faults. The records include 153,030 syscalls. Of those, 79 changed region lengths and two changed mapping permissions.

## Phase 1 measurement boundaries

* AMD Ryzen AI 9 HX PRO 370 (Zen 5), Linux 7.0.0-48, one isolated core pinned at 4.000 GHz with `isolcpus` and `nohz_full`, SMT sibling idle. The runner uses one thread. It alternates which compiler goes first per ELF and rotates and reverses the engine order over 24 warm rounds.
* Cold compilation starts with bytes in memory, includes relocation, verification, optimization where applicable and creation of executable mappings, and retains the result. The first use of the Lean runtime is included. Totals sum the individual intervals. Size counts emitted code, excluding page rounding and separate ELF data. Agave uses default immediate sanitization and randomized padding, so code size and counters can vary between processes.
* The first execution uses newly compiled code without a forced cache flush. A block interval includes VM invocation, recorded syscall replay and two timestamp reads per entry for attribution. File I/O, buffer allocation, page preparation, building the region maps and final byte comparisons are outside it. The native host takes prepared descriptors, while the Rust engines use a prepared `MemoryMapping` and create an `EbpfVm` at entry. Lean includes the host bridge's memory snapshots at syscall boundaries. These figures exclude live syscall implementations, signatures, scheduling and bank updates.
* The trjitt ELF C ABI uses `loadRelocatedElf`, the proved `verifyRawToPackedExact` substitution, `optimizePackedFusedFull`, block bounds, `buildMachPlan` and `compileX64` with bulk slice copies. It does not select the standalone arena pipeline. The Lean proof connects verified sBPF to optimized packed semantics and specifies the emitter output. Native agreement here is a differential measurement. The C ABI, loader, host callbacks and machine execution remain part of the trusted environment.
* The new ELF host API runs the same handle it compiled with its own relocated read-only image. The v3 loader fix keeps text at the executable address when read-only data starts at zero. Without it, transaction 156 halted on an indirect call. The staged Rust build saves r0 in the JIT error epilogue and on interpreter return because the ordinary error result omits it. Both JITs use explicit native dispatch. The Lean baseline alone requests the semantics backend.
* Per-thread user-mode PMU groups bracket the same intervals, rejecting multiplexing. The requested `LLC-load-misses:u` returned `<not supported>`. The CSV reports the distinct Zen 5 event `ls_dmnd_fills_from_sys.dram_io_all:u` (event 0x43, mask 0x48), demand data fills from DRAM or I/O. It cannot establish an LLC miss count.

## Reproduce

For the original Phase 1 comparison, use the [harness](../scripts/block-replay/) with Linux x86-64, the pinned Git objects, Lean toolchains from the two project files, rustc 1.98.0-nightly (13f1859f2), a C compiler, Python 3.10+ and user PMU access. The script creates a private tree from Git archives. It uses the compiler at `eec111a` with the two Lean files from `527662e` and the Rust fork at `5aac2e1`. The model combines `1a8ed54` with the VM observer and dump writer from `a658c9d`. The input is a standalone SOLCAP01 capture, with matching `.wire` and `.footer` next to the context.

Set `OUT` to a fresh directory, `SVM_REPO` and `SBPF_REPO` to the local repositories and `CONTEXT` to the absolute context path. Pin the CPU frequency and isolate CPU 2 before running.

```bash
bash scripts/block-replay/prepare.sh "$OUT" "$SVM_REPO" "$SBPF_REPO"
cd "$OUT"
(cd svm && lake build svm-test)
(cd trjitt && lake build libleansvm_jit Trjitt.EndToEnd)
python3 bench/smoke.py trjitt/.lake/build/lib/libleansvm_jit.so
(cd bench && cargo fetch && cargo build --frozen --release)
svm/.lake/build/bin/svm-test dump-block "$CONTEXT" records
python3 bench/census.py "$CONTEXT" records
taskset -c 2 bash bench/run.sh 24 > run.log
python3 bench/summarize.py records run.log results
for engine in Trjitt Agave Rust compile-Trjitt compile-Agave; do
  n=3
  if [[ "$engine" == compile-* ]]; then n=0; fi
  taskset -c 2 bash bench/run.sh "$n" "$engine" > "$engine.log" 2>&1
done
taskset -c 2 bash bench/run.sh 0 Lean > Lean.log 2>&1
python3 bench/perf_summary.py results .
```

The additional runs independently gate `perf stat` with its control pipe. Each name selects three warm block intervals, a single Lean pass or one set of cold ELF compilations. Use the perf totals for these checks, as the inner PMU group is disabled in this mode. The raw capture and run records stay local.

| Input | SHA-256 |
|---|---|
| Context | `a1b3c41f8c52e650445f1b81493e6c30eaee1ac6062969fc4ee915c917a0f691` |
| Signed wire | `35f544448794f8682cd7e1e792ca0aefc81796e9960dd6443c204c67f1fa32a7` |
| Footer | `59fcced663adcf44f0b7d279f28ceed2831f536f8eb75a5e158705204db78060` |
