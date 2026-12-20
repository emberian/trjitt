# Solana Mainnet Slot 482,653,434

On one pinned Zen 5 core, trjitt replayed all **2,960 sBPF invocations in 61.37 ms** at the median of 24 warm passes. That is **1.75×** the throughput of the solana-sbpf (Agave) x86-64 JIT and **3.33×** the Rust interpreter’s. All four engines matched the recorded exit kind, r0, remaining CU and writable memory on every invocation. This measures sBPF execution with recorded syscall effects. It excludes the rest of block processing.

## Execution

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

## Cold compilation

The 106 invoked ELFs contain 9,108,963 eight-byte text slots and 8,746,777 instructions, counting each LDDW once. Both compilers accepted every image.

| Compiler | Total ms | M insn/s | Native bytes | Instructions | Cycles |
|---|---:|---:|---:|---:|---:|
| trjitt x86-64 | 29,050.55 | 0.301 | 690,229,384 | 413,525,448,026 | 96,096,660,338 |
| Agave x86-64 | 409.17 | 21.377 | 236,011,769 | 3,753,179,307 | 1,155,125,912 |

Compilation is the main cost. trjitt took 71.0× as long and emitted 2.92× as many bytes. Reusing exactly these programs and this mix would take about 621 replays to recover the compile-time difference. That estimate assumes no cache eviction or program upgrades.

## Program mix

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

## Repeatability

The tables use the second run, which recorded region permissions directly. The CPU stayed at 4,000 MHz in all 150 busy samples. System load at launch was 29.99 over one minute, with background jobs confined to other cores. Shared memory traffic and code placement can still affect time. All samples are included.

An earlier process reconstructed permissions from account ownership changes. All 2,960 records matched the direct dump byte for byte. The earlier medians across 24 warm passes were 56.86 ms for trjitt, 104.79 ms for Agave and 200.89 ms for Rust. The trjitt median moved 7.9% between the two runs even though retired instructions agreed to within 0.01%. Both runs used this same slot. The [earlier samples](mainnet-block-bench/repeat.csv) include the first-pass times.

In separate processes, [perf stat](mainnet-block-bench/perf.csv) counted only the selected intervals. Process set 1 used the reconstructed records and set 2 used the direct dump. Each execution row sums three warm replays, except Lean, which ran once in set 2. Each compilation row covers all 106 images once. For trjitt, set 2 measured 303.43 million instructions and 246.78 million cycles per warm replay. The main tables use the per-interval PMU group so each row has both a clock and counter measurement from the same run.

## What ran

The model replayed 557 signed transactions and reproduced bank hash `EqZNUYsJ5bnJMobqTwG3WduF7NSzuNRqqAe12rztoQDF`. Of those transactions, 456 succeeded and 101 returned a transaction error. All 557 were non-votes by the top-level Vote program criterion, and 545 entered sBPF. The 461 Compute Budget and 215 System instructions at the top level are builtins, so they contribute no separate sBPF program times.

The capture has 7,652 accounts and 156 distinct executable images. The 106 invoked images total 119,715,901 bytes. There were 60 v0 and 46 v3 programs. Each recorded ELF must match exactly one executable account by bytes, including upgradeable account padding. The census also checks the program key in the serialized input. All 2,960 entries use packed 4 KiB frames. Of these, 2,942 have more than one input region, with up to 125. The runner preserves each region's address, length, write permission and host alignment modulo 16.

The denominator is **30,662,986 CU**. Sum entry minus exit CU over the 2,194 top-level VMs. For attribution, subtract each direct child's inclusive CU from its parent. The 766 nested VMs therefore contribute once. Removing all syscall charges instead leaves 25,626,941 instruction CU. The transaction meter charged 30,752,086 CU including work outside those VMs.

Each pass executes all entries in transaction and VM entry order. At a cross-program invocation (CPI), the parent receives the recorded syscall effects. The child then runs separately from its own captured entry. The runner checks the syscall key, all five arguments and pre-call CU before applying the recorded result, post-call CU, byte changes and region updates. It checks the entire event stream, exit kind, r0, CU left and every byte of the final writable regions, stack and heap after timing. There were 2,953 regular exits (97 with nonzero returns), five syscall errors and two compute exhaustion faults. The records include 153,030 syscalls. Of those, 79 changed region lengths and two changed mapping permissions.

## Measurement boundaries

* AMD Ryzen AI 9 HX PRO 370 (Zen 5), Linux 7.0.0-48, one isolated core pinned at 4.000 GHz with `isolcpus` and `nohz_full`, SMT sibling idle. The runner uses one thread. It alternates which compiler goes first per ELF and rotates and reverses the engine order over 24 warm rounds.
* Cold compilation starts with bytes in memory, includes relocation, verification, optimization where applicable and creation of executable mappings, and retains the result. The first use of the Lean runtime is included. Totals sum the individual intervals. Size counts emitted code, excluding page rounding and separate ELF data. Agave uses default immediate sanitization and randomized padding, so code size and counters can vary between processes.
* The first execution uses newly compiled code without a forced cache flush. A block interval includes VM invocation, recorded syscall replay and two timestamp reads per entry for attribution. File I/O, buffer allocation, page preparation, building the region maps and final byte comparisons are outside it. The native host takes prepared descriptors, while the Rust engines use a prepared `MemoryMapping` and create an `EbpfVm` at entry. Lean includes the host bridge's memory snapshots at syscall boundaries. These figures exclude live syscall implementations, signatures, scheduling and bank updates.
* The trjitt ELF C ABI uses `loadRelocatedElf`, the proved `verifyRawToPackedExact` substitution, `optimizePackedFusedFull`, block bounds, `buildMachPlan` and `compileX64` with bulk slice copies. It does not select the standalone arena pipeline. The Lean proof connects verified sBPF to optimized packed semantics and specifies the emitter output. Native agreement here is a differential measurement. The C ABI, loader, host callbacks and machine execution remain part of the trusted environment.
* The new ELF host API runs the same handle it compiled with its own relocated read-only image. The v3 loader fix keeps text at the executable address when read-only data starts at zero. Without it, transaction 156 halted on an indirect call. The staged Rust build saves r0 in the JIT error epilogue and on interpreter return because the ordinary error result omits it. Both JITs use explicit native dispatch. The Lean baseline alone requests the semantics backend.
* Per-thread user-mode PMU groups bracket the same intervals, rejecting multiplexing. The requested `LLC-load-misses:u` returned `<not supported>`. The CSV reports the distinct Zen 5 event `ls_dmnd_fills_from_sys.dram_io_all:u` (event 0x43, mask 0x48), demand data fills from DRAM or I/O. It cannot establish an LLC miss count.

## Reproduce

Use the [harness](../scripts/block-replay/) with Linux x86-64, the pinned Git objects, Lean toolchains from the two project files, rustc 1.98.0-nightly (13f1859f2), a C compiler, Python 3.10+ and user PMU access. The script creates a private tree from Git archives. It uses the compiler at `eec111a` with the two Lean files from `527662e` and the Rust fork at `5aac2e1`. The model combines `1a8ed54` with the VM observer and dump writer from `a658c9d`. The input is a standalone SOLCAP01 capture, with matching `.wire` and `.footer` next to the context.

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
