# Mainnet block replay on Agave, Firedancer and RDNA 2

**All 17 Firedancer bank hashes matched the captured mainnet footers.** Quick, Compact, Lazy and Full produced the same serialized BlockEffects as the interpreter. All four also matched the stock Agave JIT on every slot's transaction and account digest, with one and eight workers. Across engines, all 9,791 transactions agreed on success or failure and the exact CU charge.

On repeated block 482,653,434, **Full cut Agave execution from 124.66 to 67.91 ms** (1.84×). **Quick cut the Firedancer API call from 226.25 to 164.34 ms** (1.38×), including protobuf decoding, bank restoration and teardown. Inside that call the block runtime fell from 155.85 to 93.79 ms and VM time from 100.00 to 38.36 ms.

For a cold 16-slot catch-up, the stock engines won. Lazy had the lowest catch-up time and smallest active code footprint among the four trjitt modes. On one core it used 32.63 MB of code on Agave and 33.13 MB on Firedancer. Compiling the whole working set with Full took longer than executing the stream with the stock engines.

| Capture | Transactions | Success | Failure | Charged CU | VM invocations | Inner instructions |
|---|---:|---:|---:|---:|---:|---:|
| 482,653,434 | 557 | 456 | 101 | 30,752,086 | 2,960 | 872 |
| 482,658,242–482,658,257 | 9,234 | 4,216 | 5,018 | 250,140,690 | 29,988 | 17,552 |

The CU figures are transaction charges, including work outside the VM. The independent Agave and Firedancer measurements both gave 30.752 million CU for the single block. The GPU consumed a stock Agave trace and replayed account digests. Its wall time measures a different task from validator execution.

## Warm block

Each warm test process executed one cold block followed by ten repetitions from the same pre-state. The warm columns are medians of the ten. Code sizes are active decimal MB. Measurements used a Ryzen AI 9 HX PRO 370 on Linux. CPU 1 was an isolated Zen 5 core pinned at 4,000 MHz. The parallel runs used Zen 5c CPUs 4–11, adding their SMT siblings 16–23 for 16 workers. The parallel configurations change both core type and worker count.

### Agave program runtime 4.3.2 through LiteSVM 0.18.3

| Workers | JIT | Verify ms | Setup ms | First execution ms | Warm execution ms | Code MB |
|---:|---|---:|---:|---:|---:|---:|
| 1 | stock | 35.15 | 466.42 | 128.18 | 124.66 | 236.49 |
| 1 | quick | 35.05 | 6,194.16 | 73.88 | 69.50 | 187.03 |
| 1 | compact | 35.09 | 2,067.37 | 83.39 | 76.73 | 93.01 |
| 1 | lazy | 35.12 | 371.27 | 301.37 | 82.09 | 9.38 |
| 1 | full | 35.15 | 11,397.27 | 70.95 | 67.91 | 248.35 |
| 8 | stock | 6.12 | 558.78 | 169.85 | 165.44 | 235.74 |
| 8 | quick | 7.27 | 7,589.54 | 90.65 | 90.47 | 187.03 |
| 8 | compact | 5.92 | 2,666.64 | 109.91 | 100.48 | 93.01 |
| 8 | lazy | 5.95 | 457.66 | 395.57 | 108.12 | 9.38 |
| 8 | full | 15.91 | 14,283.99 | 97.59 | 93.05 | 248.35 |

Setup includes capture I/O, decoding, account import, transaction sanitization, address resolution and initial program loading. Signature verification and message hashing were measured separately once per process. Every signed transaction round-tripped byte for byte. Execution includes budget and age checks, account loads, instruction processing, CPI, fees, rollback and commit. Lazy compilation during execution stays on the clock. Restoring the warm snapshot and computing the comparison digest are outside the execution interval.

The 541 nonempty PoH entries in the single block became **550 batches for 557 transactions**. Transactions 56–58 (zero-based range 56..59) were the first entry with an overlapping lock. The runner splits on read/write or write/write conflicts after resolving lookup tables. It executes a batch against one shared read-only view and commits in order before the next batch. The chain had 8,697 nonempty entries and 9,049 batches. There was little work available in parallel within these boundaries. Eight workers improved signature verification but were slower on execution.

### Firedancer c1c84d9 through sol_compat_block_execute_v1

| VM | Cold API ms | Warm API ms | Block runtime ms | VM Mticks | VM ms | Ginst | Gcycles | Code MB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| stock | 274.97 | 226.25 | 155.85 | 199.62 | 100.00 | 1.58 | 0.88 | 0 |
| quick | 6,431.39 | 164.34 | 93.79 | 76.58 | 38.36 | 1.29 | 0.63 | 187.02 |
| compact | 2,260.14 | 174.24 | 104.26 | 97.21 | 48.70 | 1.41 | 0.67 | 93.00 |
| lazy | 795.63 | 177.21 | 106.89 | 102.39 | 51.29 | 1.41 | 0.68 | 9.37 |
| full | 11,667.30 | 166.31 | 95.91 | 79.74 | 39.94 | 1.29 | 0.64 | 248.34 |

The API timer starts with the context and extracted footer in memory. It includes rebuilding the input bank, checking the harness's reserialized transactions against the wire file, executing the block, verifying and applying the footer, encoding effects and retiring the fork. The nested runtime timer encloses `fd_solfuzz_block_ctx_exec`, including transaction trace output. The VM timer uses the difference in `vm_exec_cum_ticks` across that call. Outer VM spans include syscalls and nested invocations once. The invariant TSC ran near 1.996 GHz, calibrated against elapsed nanoseconds inside each run. User-space instructions and cycles are perf stat totals over the ten warm calls divided by ten. Counter control excludes cold startup and compilation. Firedancer does not run a separate transaction signature verification pass in this API.

## Streaming consecutive slots

Each row starts in a fresh process. Each slot contributes its Agave setup plus execution time or its Firedancer API time, as defined above. Total is the sum of those intervals. It excludes separate signature checks, digest comparison and external file staging for Firedancer. Compare modes within one engine. The two harnesses have different boundaries and only Firedancer finalizes consensus state.

The median, nearest-rank p95 and max cover slots 2–16, so p95 is the maximum of 15 observations. Code is measured at the end. Peak is the process resident high-water mark in MiB, including the live bank, code cache, input buffers and allocator retention. Both runners release each input before loading its successor. The 16-worker Firedancer runs give the compiler 16 hardware threads. The block harness still executes its transaction loop serially. Stock has no trjitt compiler workers.

| Engine | Workers | Mode | Slot 1 ms | Median ms | p95 ms | Max ms | Total ms | Code MB | Peak MiB |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|
| Agave | 1 | stock | 549.43 | 188.99 | 298.85 | 298.85 | 3,499.45 | 653.06 | 1,900.55 |
| Agave | 1 | quick | 6,959.17 | 612.21 | 2,402.38 | 2,402.38 | 20,312.44 | 522.02 | 1,914.87 |
| Agave | 1 | compact | 2,277.46 | 270.79 | 845.17 | 845.17 | 7,829.00 | 258.32 | 1,915.22 |
| Agave | 1 | lazy | 622.69 | 201.14 | 359.88 | 359.88 | 3,838.43 | 32.63 | 1,729.34 |
| Agave | 1 | full | 12,896.17 | 1,021.64 | 4,336.11 | 4,336.11 | 36,247.92 | 686.35 | 2,110.57 |
| Agave | 8 | stock | 687.65 | 241.96 | 388.89 | 388.89 | 4,444.06 | 652.61 | 1,911.65 |
| Agave | 8 | quick | 8,552.88 | 757.17 | 2,953.70 | 2,953.70 | 25,000.00 | 522.02 | 2,192.80 |
| Agave | 8 | compact | 3,013.28 | 351.80 | 1,131.07 | 1,131.07 | 10,375.12 | 258.33 | 2,083.18 |
| Agave | 8 | lazy | 779.38 | 244.91 | 434.84 | 434.84 | 4,741.36 | 32.63 | 1,738.17 |
| Agave | 8 | full | 16,193.34 | 1,293.86 | 5,445.45 | 5,445.45 | 45,675.58 | 686.35 | 2,327.34 |
| Firedancer | 1 | stock | 315.98 | 126.59 | 240.90 | 240.90 | 2,344.59 | 0 | 4,558.31 |
| Firedancer | 1 | quick | 6,831.01 | 474.18 | 2,098.64 | 2,098.64 | 18,944.79 | 515.82 | 5,208.74 |
| Firedancer | 1 | compact | 2,418.60 | 252.00 | 782.60 | 782.60 | 7,573.23 | 255.37 | 5,173.25 |
| Firedancer | 1 | lazy | 852.75 | 183.17 | 347.17 | 347.17 | 3,819.49 | 33.13 | 4,990.48 |
| Firedancer | 1 | full | 12,577.14 | 802.33 | 3,878.77 | 3,878.77 | 33,848.15 | 679.09 | 5,367.86 |
| Firedancer | 16 | stock | 364.27 | 152.44 | 275.25 | 275.25 | 2,817.38 | 0 | 4,559.15 |
| Firedancer | 16 | quick | 8,445.34 | 576.98 | 2,528.27 | 2,528.27 | 23,259.62 | 515.82 | 5,407.65 |
| Firedancer | 16 | compact | 3,172.30 | 306.51 | 1,055.69 | 1,055.69 | 9,940.21 | 255.38 | 5,367.62 |
| Firedancer | 16 | lazy | 1,041.17 | 226.13 | 453.99 | 453.99 | 4,735.83 | 33.13 | 4,989.56 |
| Firedancer | 16 | full | 15,619.10 | 1,029.58 | 4,805.70 | 4,805.70 | 42,054.69 | 679.09 | 5,597.94 |

## RX 6750 XT schedule and digest replay

| Blocks | DAG levels | Wall ms | Blocks/s | Tx/s | GCU/s¹ | Device buffers MiB | Peak host MiB | Mismatches |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 191 | 4.3616 | 229.27 | 127,705 | 7.051 | 0.78 | 72.11 | 0 |
| 16 | 2,132 | 37.1133 | 431.11 | 248,806 | 6.740 | 19.20 | 92.99 | 0 |

¹ GCU/s counts simulated work. The kernel runs one integer recurrence step per charged CU, divided across 256 lanes per transaction. It consumes CPI program indices, parent instruction indices and stack heights. It checks recorded SHA-256 account fingerprints on reads and applies the recorded post-state fingerprints for writable accounts, including fee and rollback results. It cannot independently derive those writes, execute arbitrary sBPF or verify a bank hash. A validator speedup ratio from this table would be misleading.

A serial CPU oracle walks original wire order. The GPU follows a different order within each slot. Reads wait for the last writer, writes wait for all previous accesses, and Vulkan barriers separate dependency levels. Each slot starts from its recorded initial fingerprints in a separate buffer range. The chain measures 16 ordered schedules in one submission. The oracle checks each transaction's work checksum, every pre-state comparison flag and the final fingerprints of all 1,985 or 40,511 slot-local keys. The reference and GPU receive the same recorded transitions.

Mesa RADV 24.2.8 on NAVI22 used the COMPUTE profile and subgroup size 32. Host load averages were 1.68, 1.80 and 2.31. Times are medians of eleven submissions after one warm-up. They include copying the prepared work and initial state into coherent device-local memory, dispatch and queue completion. They exclude trace generation, CPU graph construction, command recording and validation. Device memory is the sum of requested Vulkan buffer sizes, excluding driver allocations.

## What made the captures replayable

* The unmodified shared library built with Clang 21, `-O3 -march=znver5`, but its fuzz runner exhausted the 1,024-account limit on the first block. The stock Firedancer row uses the original interpreter in the same expanded harness as trjitt. The harness reserves 131,072 accounts and writes per slot, enables the compaction buffer, and advances a 512 MiB program cache at the root instead of clearing it on every call.
* Only the first slot contains its full parent state. Later contexts omit previously seen accounts and repeat some snapshot values. The Firedancer adapter retains one account database fork, carries capitalization, parent signatures, bank and lattice hashes, updates the blockhash queue and restores stake delegations. Agave retains accounts, the program cache and recent hashes, advances Clock using the preceding footer timestamp and inserts the captured parent hash in SlotHashes. This runner targets these consecutive same-epoch captures.
* The default fuzz harness clears the hard-fork list. That overwrote LastRestartSlot with zero. A swap diverged and transaction 461 of slot 482,658,242 lost its fee payer. Restoring the captured restart slot resolved the mismatch. The collector's sidecar supplies epoch validator keys and the original shreds supply the signed footer marker and shred version. Firedancer ranks the validators and performs its normal certificate verification, reward application and bank hashing. The expected bank hash locates the footer in the shred payloads and checks the result. It never replaces the computed hash.
* The trjitt loader uses the current program key, deployment and feature slots, syscall set, entry, version and text layout as its cache identity on one linear history. It builds legacy registries from Firedancer's syscall gates and call destinations. Each invocation maps the current read-only image, initialized stack, heap and input regions. The callback runs the registered Firedancer syscall, synchronizes compute units and refreshes mappings. First stores go through Firedancer's touched-account bookkeeping.
* Both integrations use **6ae5f6a plus a benchmark-only x64 change** in [growth.py](../scripts/solcap-block-bench/growth.py). Without it four transactions failed with InvalidRealloc, first at transaction 359 of 482,658,245. Stores beyond current data length now reach the existing host callback for an account growth decision and retry. The validator checks the reservation and transaction growth budget. This build is specific to these callbacks. The production compiler tree is unchanged.
* LiteSVM uses Agave's program runtime and cache, with a staged adapter separating execution from commit. The runner initializes captured feature IDs known to that release at slot zero and uses the rent-exempt epoch sentinel for imported accounts. It compares ordered statuses, CU, fees, inclusion, inner instructions and all sorted resident accounts. Its digest covers LiteSVM state. It does not rebuild the Agave Bank, process Alpenglow rewards or verify PoH. The entries supply transaction boundaries and the terminal hash check.

## Reproduction

Use a fresh Linux build directory and absolute environment paths. Set `TRJITT_ROOT` to this repository, `FIREDANCER_DIR` to c1c84d9128907024a4fa3554debe7f1c72121029 and `SOLCAP_DIR` to the parent of `block-482653434`, `chain2-482658242` and `blocks`. The latter holds the original length-prefixed data shreds. Set `SWARM_SLOT`, `SWARM_BUILD` and `BENCH_MODE` to the build-slot, memory-scope and CPU-isolation executables. The build requires Lean 4.37.0-rc2, Clang 21, GNU make, Python 3.10+, Rust, and cached Cargo sources for solana-sbpf 0.23.0 and LiteSVM 0.18.3.

```bash
set -euo pipefail
export RESULTS=results
bash "$TRJITT_ROOT/scripts/solcap-block-bench/build.sh"
for mode in stock quick compact lazy full; do
  bash run.sh ag 1 "$mode"
  bash run.sh ag 8 "$mode"
  bash run.sh fd 1 "$mode"
  bash run.sh fd 16 "$mode" chain
done
python3 report.py "$RESULTS"
```

Generate schedules separately so fingerprint collection stays outside the timed runs. The checker compares every exported transaction's success and CU to Firedancer and the aggregate to Agave. Compare its output with [the per-slot evidence](../scripts/solcap-block-bench/evidence.tsv).

```bash
for spec in "block-482653434 482653434 1" "chain2-482658242 482658242 16"; do
  read -r sub start count <<< "$spec"
  SWARM_MEM_MAX=24G "$SWARM_BUILD" taskset -c 4-11 env \
    SOLCAP_DIR="$SOLCAP_DIR/$sub" EXPORT=1 RAYON_NUM_THREADS=8 \
    SBPF_JIT_BACKEND=agave target/release/solcap-replay "$start" "$count" 1
done
python3 check_export.py "$RESULTS" > observed.tsv
diff -u evidence.tsv observed.tsv
```

On the GPU host, put the 17 schedules beside `schedule.c`, `schedule.comp` and `gpu.sh`. Set `GPU_SRC` to the directory containing the repository's `gpu/trjitt_gpu_runner.c` and `reference.h`. Select only the Radeon RADV ICD with `VK_DRIVER_FILES`, confirm the COMPUTE profile, and run `bash gpu.sh` with the same build wrappers. This requires Vulkan 1.3 headers, the Vulkan loader, GCC and glslangValidator.
