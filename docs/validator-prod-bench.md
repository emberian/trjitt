# Validator execution and consecutive mainnet replay

The [producer results](#producer-execution) measure the execution stage of two validator runtimes with signatures already verified. The [chain results](#streaming-mainnet-replay) measure VM execution and compilation as programs first arrive in 27 recorded mainnet slots. The [original LiteSVM measurements](#original-litesvm-measurements) include synchronous signature verification and provide a separate deployment and single-transaction baseline.

**W2 showed the largest throughput gains.** With eight workers, Agave Full reached **153,937 TPS** (1.94× stock) and Firedancer Quick reached **177,493 TPS** (2.56× stock). On one worker those speedups were 2.06× and 3.36×. For W1, the best eight-worker gains were 6% on Agave and 4% on Firedancer. Agave Compact and Firedancer Quick lost throughput on that lighter stream.

**Lazy completed all 27 slots under 400 ms each** on the isolated core, with a 348.679 ms cold slot, 62.549 ms warm median and **617.68 MiB** retained. Stock Agave took 434.577 ms cold and retained 1,323.00 MiB. With the 16-CPU mask, Compact also stayed under 400 ms on every slot.

## Measurement setup

All new measurements used Linux 7.0.0-48 on a Ryzen AI 9 HX PRO 370. Each engine ran in a fresh process. The single-worker configuration used isolated Zen 5 CPU 1 at 4.000 GHz. The eight-worker configuration used CPUs 4–11 in the normal scheduler domain. The 16T replay mask also included SMT siblings 16–23. These masks change core type and clock as well as parallelism. Compare engines within a configuration. Short 8T samples are particularly sensitive to scheduling.

Producer runs and the Lazy and Compact chain rows use trjitt `6ae5f6a`. The other chain rows use `7b23715`, before the x64 Lazy and Compact changes. Some isolated chain runs overlapped normal-domain work on separate CPUs. The producer used Rust 1.99.1 in release mode, Agave `solana-svm 4.3.2`, the existing instrumented `solana-sbpf 0.23.0`, and Firedancer `c1c84d9` built with Clang 21.1.8, `-O3 -march=znver5`. The chain used `solana-sbpf 0.28.0` and `lean-svm-jit 423fc4ad` with Rust nightly 1.98.0 and the same Firedancer revision.

## Producer execution

Each stream has 20 blocks of 1,000 successful signed transactions. The [fixture generator](../scripts/validator-bench/src/producer.rs) uses LiteSVM to initialize the mints, token accounts and upgradeable programs, rebases deployment to slot zero, then signs for the test banks’ common genesis blockhash. Each transaction has one signer and pays 5,000 lamports. Both engines consume the same serialized accounts and transaction bytes.

* **W1** uses 350 classic SPL transfers, 200 Token-2022 transfers with 170-byte ImmutableOwner accounts, 150 with 182-byte fee accounts, and 300 two-hop router calls into classic SPL and fee-bearing Token-2022 per block. The stream makes 32,000 VM calls and uses 56,444,000 CU, or 2,822,200 CU per block.
* **W2** uses the [router’s 19-byte tag 1 instruction](../scripts/validator-bench/cpi-router/src/lib.rs). It derives a vault PDA, runs 64/128-bit constant-product quotes, updates pool reserves and a price accumulator, then calls the mainnet Token-2022 ELF via `sol_invoke_signed_c` for TransferChecked. The mint charges 100 bps capped at 5,000 units. There are 40,000 VM calls and **959,200,777 CU**, or 47,960 CU per transaction. Block 1 uses 47,941,035 CU. Blocks range from 47,935,237 to 47,979,117 CU. This is a synthetic compute-density target. Measured execution CU excludes block admission costs.
* **Scheduling** uses global index `g = 0..19999`, pair `g % 64`, worker `g % workers` and amount `1000 + 137*g % 50000`. The W1 buckets repeat every 20 transactions and the second transfer uses `2500 + 97*g % 40000`. W2 starts each side of each pool at 10¹², sets the base fee to 30 bps, alternates direction every 64 transactions and runs 94 quote rounds except for 93 when `g % 4 == 0`. A wave of 64 transactions has no overlapping pair accounts. A pair stays on one worker for all 20 blocks.

### What the clocks include

The upstream Rayon pool verifies each Ed25519 signature via `Transaction::verify` on eight threads. Key generation, signing and fixture I/O are outside that interval.

| Stream | Signatures | Wall (ms) | Signatures/s |
|---|---:|---:|---:|
| W1 | 20,000 | 115.438 | 173,253.0 |
| W2 | 20,000 | 110.889 | 180,361.3 |

These are the verification passes for the 8T fixtures. W1 execution exceeds this verifier’s throughput. Sustaining the reported W1 execution rate would require additional upstream verification capacity.

The execution timer starts after parsing, sanitization or wire decoding and worker assignment. It includes worker dispatch and synchronization, account loading, VM setup, real syscalls and CPI, and successful writes. It excludes signature verification, bank setup, slot finalization, hashing and a 64-transaction warm-up whose writes are discarded. TPS divides 20,000 by the sum of 20 block times. Each row uses the middle of three fresh-process streams ranked by that sum. The median and nearest-rank p95 describe that same stream. Speedups use the same runtime, workload and worker count.

* **Agave** calls `TransactionBatchProcessor::load_and_execute_sanitized_transactions` on batches of up to 64 transactions at 1T or eight per worker at 8T. Each worker commits writable accounts to its own in-memory shard. All workers share the processor’s global program cache across slots. The harness supplies checked fee and budget inputs and a linear fork graph. This measures the SVM component used by BankingStage and ReplayStage, excluding packet ingress, scheduling, AccountsDB persistence and consensus.
* **Firedancer** uses [one C execution bank per thread](../scripts/validator-bench/fd-block-producer/producer.c), with `fd_svm_mini` provisioning the banks, account databases and program caches. The timer includes `fd_runtime_prepare_and_execute_txn` and `fd_runtime_commit_txn`. The stock path enters `fd_vm_interp`. A linker wrapper around `fd_vm_exec_notrace` substitutes one shared set of compiled handles for the three immutable programs, including nested invocations. Both paths use Firedancer’s loader, VM setup, real syscall table and CPI handlers.
* **Adapter scope** is limited to these successful, fixed-size transfers and swaps. The JIT eagerly initializes stack and heap, maps input regions, refreshes mappings after CPI and marks writable token and pool data as touched because direct stores bypass the interpreter’s first-store handler. This relies on every such region being written in these fixtures. Arbitrary account resizing, fault recovery and program upgrades need additional integration.

### W1 payments and two-hop CPI

| Runtime | Workers | Engine | 20 blocks (ms) | TPS | vs stock | p50 (ms) | p95 (ms) |
|---|---:|---|---:|---:|---:|---:|---:|
| Agave | 1 | Stock JIT | 330.793 | 60,460.7 | 1.00× | 16.514 | 16.588 |
| Agave | 1 | Quick | 294.534 | 67,904.0 | 1.12× | 14.699 | 14.757 |
| Agave | 1 | Compact | 310.481 | 64,416.2 | 1.07× | 15.522 | 15.605 |
| Agave | 1 | Lazy | 307.214 | 65,101.2 | 1.08× | 15.348 | 15.380 |
| Agave | 1 | Full | 296.774 | 67,391.2 | 1.11× | 14.776 | 14.867 |
| Firedancer | 1 | Stock C | 251.165 | 79,628.9 | 1.00× | 12.502 | 13.324 |
| Firedancer | 1 | Quick | 242.359 | 82,522.2 | 1.04× | 12.100 | 13.039 |
| Firedancer | 1 | Compact | 247.314 | 80,868.9 | 1.02× | 12.367 | 13.295 |
| Firedancer | 1 | Lazy | 248.281 | 80,554.0 | 1.01× | 12.383 | 13.481 |
| Agave | 8 | Stock JIT | 69.369 | 288,314.9 | 1.00× | 3.361 | 3.772 |
| Agave | 8 | Quick | 65.494 | 305,370.0 | 1.06× | 3.157 | 4.099 |
| Agave | 8 | Compact | 73.361 | 272,625.4 | 0.95× | 3.348 | 4.978 |
| Agave | 8 | Lazy | 66.691 | 299,889.8 | 1.04× | 3.135 | 4.203 |
| Agave | 8 | Full | 66.901 | 298,948.1 | 1.04× | 3.021 | 4.884 |
| Firedancer | 8 | Stock C | 67.885 | 294,613.8 | 1.00× | 3.651 | 4.229 |
| Firedancer | 8 | Quick | 74.626 | 268,004.6 | 0.91× | 3.745 | 4.629 |
| Firedancer | 8 | Compact | 66.883 | 299,028.0 | 1.01× | 3.617 | 4.064 |
| Firedancer | 8 | Lazy | 65.436 | 305,641.9 | 1.04× | 3.584 | 4.054 |

### W2 AMM pricing, PDA and settlement

| Runtime | Workers | Engine | 20 blocks (ms) | TPS | vs stock | p50 (ms) | p95 (ms) |
|---|---:|---|---:|---:|---:|---:|---:|
| Agave | 1 | Stock JIT | 1,260.059 | 15,872.3 | 1.00× | 62.977 | 63.185 |
| Agave | 1 | Quick | 617.252 | 32,401.7 | 2.04× | 30.829 | 31.076 |
| Agave | 1 | Compact | 744.541 | 26,862.2 | 1.69× | 37.237 | 37.384 |
| Agave | 1 | Lazy | 748.786 | 26,709.9 | 1.68× | 37.432 | 37.489 |
| Agave | 1 | Full | 612.088 | 32,675.1 | 2.06× | 30.582 | 30.767 |
| Firedancer | 1 | Stock C | 1,373.862 | 14,557.5 | 1.00× | 68.840 | 69.360 |
| Firedancer | 1 | Quick | 408.582 | 48,949.8 | 3.36× | 20.383 | 21.572 |
| Firedancer | 1 | Compact | 539.505 | 37,071.0 | 2.55× | 27.132 | 27.997 |
| Firedancer | 1 | Lazy | 542.442 | 36,870.3 | 2.53× | 27.044 | 28.187 |
| Agave | 8 | Stock JIT | 252.691 | 79,148.2 | 1.00× | 11.322 | 18.554 |
| Agave | 8 | Quick | 134.260 | 148,964.3 | 1.88× | 6.332 | 9.690 |
| Agave | 8 | Compact | 145.797 | 137,176.9 | 1.73× | 7.176 | 8.209 |
| Agave | 8 | Lazy | 145.342 | 137,606.5 | 1.74× | 7.228 | 7.752 |
| Agave | 8 | Full | 129.923 | 153,937.4 | 1.94× | 6.286 | 7.695 |
| Firedancer | 8 | Stock C | 288.687 | 69,279.2 | 1.00× | 14.528 | 17.608 |
| Firedancer | 8 | Quick | 112.680 | 177,493.1 | 2.56× | 6.072 | 6.539 |
| Firedancer | 8 | Compact | 133.014 | 150,360.2 | 2.17× | 7.244 | 7.814 |
| Firedancer | 8 | Lazy | 140.598 | 142,249.5 | 2.05× | 7.502 | 8.199 |

### Parity and the GPU comparison

Every row checks the successful transaction count, VM calls and the SHA-256 of all 20,000 little-endian u64 CU charges in transaction order. The state digest covers the key, owner, lamports and unpadded data of all 576 pair-local accounts in fixture order. Both streams debit 100,000,000 lamports. W1 withholds 2,126,900 token units. W2 withholds 2,707,031, updates 64 pools 20,000 times in total and records 518,530,000 input units.

* **W1** state `90fce4e9384ced77a413f0a4d3994a5a438910269c3639466ccf78bc235f555f`

  CU sequence `53e1ad7ca4d8bd1e2816d5cdcb21e7d4aff0cf9c988f828743417876f6db67da`
* **W2** state `c0744ae486257ec06f0cbe6e3abf42091d43d9b971564a01420052ba2a2f2097`

  CU sequence `2b049818f2f30c7ae24c467f35ea80aebda5338238b67c9e95c8cfe29a959a13`

The [RX 6750 XT suite](rdna2-block-megakernel.md) independently reproduces both state digests. Its specialized kernels start from decoded records. The CPU paths above run the sBPF ELFs and validator services. The common state and CU denominator allow workload comparisons, while execution boundaries differ.

<details>
<summary>Initial producer sweep at 7b23715</summary>

The initial sweep used the same fixtures. Some W2 8T runs shared the normal scheduler domain with another replay. Use the final tables above for the comparison between engines. Differences between sweeps also reflect scheduler load.

### W1 payments and two-hop CPI

| Runtime | Workers | Engine | 20 blocks (ms) | TPS | vs stock | p50 (ms) | p95 (ms) |
|---|---:|---|---:|---:|---:|---:|---:|
| Agave | 1 | Stock JIT | 339.052 | 58,988.1 | 1.00× | 16.938 | 17.032 |
| Agave | 1 | Quick | 300.996 | 66,446.0 | 1.13× | 15.026 | 15.095 |
| Agave | 1 | Compact | 298.543 | 66,992.1 | 1.14× | 14.905 | 14.962 |
| Agave | 1 | Lazy | 310.064 | 64,502.8 | 1.09× | 15.459 | 15.566 |
| Agave | 1 | Full | 295.234 | 67,742.8 | 1.15× | 14.728 | 14.811 |
| Firedancer | 1 | Stock C | 253.603 | 78,863.4 | 1.00× | 12.728 | 13.357 |
| Firedancer | 1 | Quick | 243.888 | 82,004.7 | 1.04× | 12.043 | 13.327 |
| Firedancer | 1 | Compact | 252.864 | 79,094.0 | 1.00× | 12.500 | 13.653 |
| Firedancer | 1 | Lazy | 256.925 | 77,843.7 | 0.99× | 12.892 | 13.716 |
| Agave | 8 | Stock JIT | 71.792 | 278,582.0 | 1.00× | 3.373 | 4.357 |
| Agave | 8 | Quick | 65.775 | 304,067.0 | 1.09× | 3.235 | 3.475 |
| Agave | 8 | Compact | 62.381 | 320,607.9 | 1.15× | 3.002 | 3.483 |
| Agave | 8 | Lazy | 77.713 | 257,358.5 | 0.92× | 3.746 | 5.028 |
| Agave | 8 | Full | 67.332 | 297,037.2 | 1.07× | 2.923 | 4.951 |
| Firedancer | 8 | Stock C | 72.105 | 277,372.0 | 1.00× | 3.875 | 4.383 |
| Firedancer | 8 | Quick | 66.049 | 302,803.5 | 1.09× | 3.561 | 3.866 |
| Firedancer | 8 | Compact | 59.915 | 333,804.3 | 1.20× | 3.354 | 3.725 |
| Firedancer | 8 | Lazy | 67.022 | 298,409.3 | 1.08× | 3.435 | 4.221 |

### W2 AMM pricing, PDA and settlement

| Runtime | Workers | Engine | 20 blocks (ms) | TPS | vs stock | p50 (ms) | p95 (ms) |
|---|---:|---|---:|---:|---:|---:|---:|
| Agave | 1 | Stock JIT | 1,264.994 | 15,810.4 | 1.00× | 63.329 | 63.509 |
| Agave | 1 | Quick | 620.432 | 32,235.6 | 2.04× | 31.037 | 31.137 |
| Agave | 1 | Compact | 750.021 | 26,665.9 | 1.69× | 37.435 | 37.668 |
| Agave | 1 | Lazy | 796.595 | 25,106.9 | 1.59× | 39.820 | 40.077 |
| Agave | 1 | Full | 619.172 | 32,301.2 | 2.04× | 30.930 | 31.064 |
| Firedancer | 1 | Stock C | 1,379.712 | 14,495.8 | 1.00× | 68.968 | 69.848 |
| Firedancer | 1 | Quick | 410.573 | 48,712.4 | 3.36× | 20.646 | 21.527 |
| Firedancer | 1 | Compact | 552.171 | 36,220.7 | 2.50× | 27.543 | 28.662 |
| Firedancer | 1 | Lazy | 582.995 | 34,305.6 | 2.37× | 29.176 | 30.075 |
| Agave | 8 | Stock JIT | 369.867 | 54,073.5 | 1.00× | 17.849 | 22.173 |
| Agave | 8 | Quick | 192.476 | 103,908.8 | 1.92× | 9.063 | 11.671 |
| Agave | 8 | Compact | 212.365 | 94,177.5 | 1.74× | 10.200 | 12.962 |
| Agave | 8 | Lazy | 230.817 | 86,648.9 | 1.60× | 10.933 | 13.568 |
| Agave | 8 | Full | 189.051 | 105,791.5 | 1.96× | 9.236 | 10.603 |
| Firedancer | 8 | Stock C | 351.551 | 56,890.8 | 1.00× | 17.312 | 19.343 |
| Firedancer | 8 | Quick | 123.550 | 161,878.4 | 2.85× | 6.144 | 6.787 |
| Firedancer | 8 | Compact | 154.768 | 129,225.6 | 2.27× | 7.779 | 8.115 |
| Firedancer | 8 | Lazy | 175.900 | 113,700.8 | 2.00× | 8.418 | 10.420 |

</details>

## Streaming mainnet replay

Each process replays slots **482,658,242–482,658,268** with one cache. The 16,539 transactions contain 55,841 recorded VM invocations and 474,931,777 top-level VM CU. Slot 1 introduces 105 programs. The other 26 introduce 264 more. This harness applies recorded syscall events and checks each execution against its snapshot. Bank hashes, capitalization and LtHash were checked when the original chain packs were captured.

### Why peak RSS changed

The old harness already dropped each slot. Two individual packs were about 2.1 GiB each. Reading a whole pack, copying inputs and expected outputs, expanding trimmed stacks and heaps and pre-touching a second VM image for every invocation drove the old 7.11 GiB Firedancer and 7.40 GiB Lazy peaks.

The [reader](../scripts/validator-bench/chain-replay/records.rs) now scans record headers and seeks over blobs to index first appearances. The [driver](../scripts/validator-bench/chain-replay/main.rs) loads only missing ELFs, calls `lean_svm_jit_compile_batch_with_mode` once per slot for trjitt, and releases the ELF batch. It then decodes, prepares, executes, verifies and drops at most eight runs at a time. After closing each pack it calls glibc `malloc_trim(0)`.

**Peak** is whole-process `VmHWM`, including transient ELF batches, compilation and VM buffers. **Retained** is `VmRSS` after the last trim with all 369 cache entries still live. It includes the runtime, libraries, allocator and worker pools. Both are MiB. Code is active native code in decimal MB.

Times are milliseconds. Cold is slot 1, warm covers slots 2–27 and Σ covers all 27. Total adds compilation and execution, including on-demand emission. Fixture I/O, VM image construction, parity checks and trimming are outside the timers. The 400 ms column counts totals at or above that threshold. **16T** enables automatic batch compilation using the affinity mask with `TRJITT_THREADS` unset. Invocation replay stays ordered and serial. Comparator compilation also stays serial.

### 1T affinity

| Engine | Cold compile | Cold exec | Cold total | Warm p50 | Warm p95 | Warm max | ≥400 ms | Σ compile | Σ exec | Σ total | Code MB | Peak MiB | Retained MiB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Agave | 400.901 | 33.675 | 434.577 | 77.314 | 155.993 | 174.632 | 1 | 1187.378 | 1476.304 | 2663.681 | 749.95 | 1,335.96 | 1,323.00 |
| Firedancer | 57.421 | 31.495 | 88.916 | 49.964 | 117.962 | 127.496 | 0 | 172.926 | 1454.574 | 1627.500 | 0.00 | 315.47 | 301.28 |
| LeanJit | 419.513 | 17.564 | 437.076 | 49.710 | 127.399 | 153.871 | 1 | 1248.660 | 740.021 | 1988.681 | 356.13 | 1,056.77 | 1,043.68 |
| LeanLazy | 124.267 | 66.470 | 190.736 | 40.048 | 78.839 | 85.236 | 0 | 369.557 | 969.656 | 1339.213 | 46.71 | 734.69 | 720.36 |
| TrjittQuick | 6459.249 | 14.689 | 6473.938 | 360.088 | 1624.320 | 1960.982 | 12 | 19382.390 | 604.483 | 19986.873 | 601.12 | 902.41 | 843.91 |
| TrjittCompact | 1937.159 | 18.057 | 1955.216 | 127.023 | 495.321 | 623.647 | 4 | 5819.987 | 722.217 | 6542.204 | 297.19 | 836.31 | 822.05 |
| TrjittLazy | 139.837 | 208.843 | 348.679 | 62.549 | 148.541 | 154.725 | 0 | 377.346 | 1841.793 | 2219.139 | 40.51 | 630.73 | 617.68 |
| TrjittFull | 12153.764 | 14.942 | 12168.707 | 693.526 | 3002.900 | 3708.299 | 19 | 36275.397 | 617.583 | 36892.980 | 796.58 | 1,089.46 | 1,049.23 |
| TrjittTiered | 6432.616 | 3273.357 | 9705.973 | 721.960 | 3778.308 | 4114.649 | 20 | 19302.581 | 20114.684 | 39417.264 | 698.93 | 1,207.06 | 1,186.04 |

### 16T affinity

| Engine | Cold compile | Cold exec | Cold total | Warm p50 | Warm p95 | Warm max | ≥400 ms | Σ compile | Σ exec | Σ total | Code MB | Peak MiB | Retained MiB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Agave | 485.211 | 44.786 | 529.996 | 103.964 | 203.031 | 221.527 | 1 | 1449.005 | 1996.140 | 3445.146 | 748.12 | 1,333.15 | 1,321.16 |
| Firedancer | 66.822 | 40.784 | 107.606 | 63.732 | 154.969 | 169.816 | 0 | 206.792 | 1896.062 | 2102.854 | 0.00 | 315.13 | 301.26 |
| LeanJit | 522.107 | 25.789 | 547.896 | 69.467 | 166.444 | 196.550 | 1 | 1564.592 | 1163.033 | 2727.625 | 356.13 | 1,056.39 | 1,043.68 |
| LeanLazy | 156.196 | 93.097 | 249.293 | 56.396 | 114.898 | 117.262 | 0 | 456.880 | 1423.472 | 1880.352 | 46.71 | 734.29 | 720.34 |
| TrjittQuick | 1119.747 | 22.968 | 1142.716 | 235.596 | 555.674 | 679.193 | 6 | 6973.333 | 917.533 | 7890.865 | 601.12 | 1,435.18 | 1,246.16 |
| TrjittCompact | 307.019 | 25.659 | 332.678 | 100.768 | 192.740 | 231.938 | 0 | 2078.718 | 1032.079 | 3110.797 | 297.19 | 1,166.26 | 1,105.34 |
| TrjittLazy | 64.107 | 271.603 | 335.709 | 78.629 | 164.278 | 171.659 | 0 | 189.331 | 2484.139 | 2673.470 | 40.51 | 696.91 | 684.11 |
| TrjittFull | 2133.982 | 20.934 | 2154.917 | 388.057 | 1005.087 | 1246.434 | 13 | 13218.948 | 895.241 | 14114.189 | 796.58 | 1,617.71 | 1,465.00 |
| TrjittTiered | 1175.635 | 4864.148 | 6039.783 | 937.766 | 3360.004 | 3919.082 | 21 | 7062.552 | 28768.655 | 35831.208 | 698.93 | 1,716.98 | 1,697.05 |

### Effect of the x64 update

Comparing the same chain before and after `6ae5f6a`, Lazy’s 1T execution time fell from 1,895.535 to 1,841.793 ms while its active code grew from 36.42 to 40.51 MB. Compact’s execution fell from 765.154 to 722.217 ms, but compilation increased from 4,933.254 to 5,819.987 ms. That increased Compact’s total time. With the 16T mask its cold compile took 307.019 ms and its cold total stayed within budget. The two processor masks have different serial performance.

<details>
<summary>Original 7b23715 Lazy and Compact chain results</summary>

### 1T affinity

| Engine | Cold compile | Cold exec | Cold total | Warm p50 | Warm p95 | Warm max | ≥400 ms | Σ compile | Σ exec | Σ total | Code MB | Peak MiB | Retained MiB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| TrjittCompact | 1642.108 | 17.575 | 1659.683 | 111.170 | 424.929 | 533.549 | 4 | 4933.254 | 765.154 | 5698.408 | 306.13 | 843.23 | 827.36 |
| TrjittLazy | 141.146 | 187.286 | 328.432 | 65.932 | 145.359 | 146.125 | 0 | 379.312 | 1895.535 | 2274.846 | 36.42 | 625.16 | 611.40 |

### 16T affinity

| Engine | Cold compile | Cold exec | Cold total | Warm p50 | Warm p95 | Warm max | ≥400 ms | Σ compile | Σ exec | Σ total | Code MB | Peak MiB | Retained MiB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| TrjittCompact | 246.055 | 24.583 | 270.638 | 98.462 | 191.969 | 227.880 | 0 | 1829.294 | 1161.431 | 2990.725 | 306.13 | 1,171.03 | 1,105.46 |
| TrjittLazy | 64.009 | 244.310 | 308.319 | 84.707 | 161.792 | 163.014 | 0 | 189.006 | 2619.090 | 2808.096 | 36.42 | 694.84 | 682.09 |

</details>

### Per-slot totals and retained memory

Times below are compile plus execution in ms. RSS is measured after releasing each slot.

| Slot | Txs | VM calls | New | Cached | Agave 1T | Lazy 1T | Lazy 16T | Compact 16T | Lazy 1T RSS (MiB) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 482658242 | 533 | 1297 | 105 | 105 | 434.577 | 348.679 | 335.709 | 332.678 | 319.02 |
| 482658243 | 614 | 1418 | 38 | 143 | 134.211 | 154.725 | 171.659 | 141.078 | 351.62 |
| 482658244 | 616 | 2571 | 23 | 166 | 174.632 | 148.541 | 164.278 | 176.105 | 408.00 |
| 482658245 | 502 | 1721 | 18 | 184 | 112.524 | 109.025 | 122.740 | 144.949 | 418.72 |
| 482658246 | 538 | 1690 | 6 | 190 | 96.359 | 71.092 | 84.735 | 231.938 | 443.75 |
| 482658247 | 764 | 2316 | 14 | 204 | 79.418 | 83.917 | 106.469 | 75.843 | 453.25 |
| 482658248 | 358 | 1290 | 9 | 213 | 44.453 | 45.850 | 55.319 | 39.960 | 456.28 |
| 482658249 | 555 | 1745 | 23 | 236 | 144.046 | 128.969 | 151.859 | 186.953 | 494.82 |
| 482658250 | 488 | 1622 | 13 | 249 | 64.219 | 63.702 | 80.011 | 70.134 | 508.13 |
| 482658251 | 477 | 1274 | 6 | 255 | 41.152 | 37.975 | 52.912 | 58.125 | 511.42 |
| 482658252 | 1101 | 3642 | 16 | 271 | 125.003 | 115.095 | 149.471 | 129.272 | 516.57 |
| 482658253 | 489 | 1427 | 6 | 277 | 57.268 | 53.434 | 67.304 | 103.932 | 540.63 |
| 482658254 | 501 | 1796 | 6 | 283 | 48.827 | 39.562 | 52.891 | 47.356 | 542.45 |
| 482658255 | 571 | 1835 | 3 | 286 | 71.797 | 46.806 | 67.425 | 192.740 | 543.59 |
| 482658256 | 450 | 2092 | 9 | 295 | 61.621 | 39.110 | 51.853 | 102.967 | 546.91 |
| 482658257 | 677 | 2252 | 10 | 305 | 89.165 | 66.566 | 86.620 | 93.473 | 553.24 |
| 482658258 | 511 | 1640 | 8 | 313 | 50.159 | 45.148 | 59.978 | 56.654 | 555.23 |
| 482658259 | 752 | 2212 | 6 | 319 | 75.211 | 55.914 | 71.081 | 98.570 | 570.71 |
| 482658260 | 595 | 2477 | 2 | 321 | 87.495 | 70.824 | 93.510 | 110.113 | 565.98 |
| 482658261 | 823 | 3483 | 10 | 331 | 155.993 | 112.360 | 144.972 | 176.240 | 588.29 |
| 482658262 | 842 | 3416 | 6 | 337 | 132.227 | 89.101 | 123.690 | 175.021 | 589.88 |
| 482658263 | 790 | 3021 | 11 | 348 | 111.135 | 95.451 | 119.033 | 104.876 | 606.89 |
| 482658264 | 833 | 2793 | 7 | 355 | 87.336 | 61.396 | 77.246 | 87.939 | 614.92 |
| 482658265 | 509 | 1767 | 5 | 360 | 52.997 | 43.999 | 57.111 | 47.482 | 616.27 |
| 482658266 | 551 | 1654 | 3 | 363 | 45.936 | 36.421 | 48.616 | 31.850 | 616.99 |
| 482658267 | 498 | 1340 | 3 | 366 | 32.624 | 22.288 | 30.681 | 24.247 | 617.20 |
| 482658268 | 601 | 2050 | 3 | 369 | 53.298 | 33.190 | 46.295 | 70.304 | 617.68 |

### Multi-Slot Runtime Edge Cases Exposed & Verified

The original replay of 27 consecutive mainnet slots (`55,841` invocations) surfaced three real runtime behaviors not present in single-block `482,653,434`:

1. **Guest-Side Direct-Mapping `AccountInfo::realloc` Stores (`slot 482,658,245 tx 359 run 0`)**:
   Between `sol_get_clock_sysvar` (`ev[1]`) and `sol_get_rent_sysvar` (`ev[2]`), a mainnet program expanded a writable account from `8,184 B` into its `18,424 B` (`8,184 + 10,240`) reserved virtual address space via pure guest stores (`0x400002058`) before invoking CPI (`ev[3]`, which settled the account length to `8,216 B`). Because only `sol_invoke_signed_{c,rust}` can resize accounts inside a syscall, `scripts/validator-bench/chain-replay/records.rs` attributes non-CPI shape expansions (`n > prev_size`, `n <= reserved`, `writable`) to the preceding guest interval, matching Agave's live `AccessViolationHandler` across all nine engines.
2. **Compute-Exhaustion (`ExceededMaxInstructions`, `status = 10`) Checkpoint vs. Single-Step Boundaries**:
   On `status = 0` (normal exit) and `status = 2` (syscall abort), all nine engines match `(status, r0, remaining_cu)`, the complete syscall stream, `stack`, `heap`, and every writable account byte 100% bit-for-bit. On `status = 10` (`ExceededMaxInstructions`, e.g., `slot 482,658,243 tx 364 run 0`, `slot 482,658,244 tx 30 run 0`, `slot 482,658,259 tx 285 run 25`), Solana consensus discards `r0` and rolls back all transaction memory (`ProgramResult::Err(EbpfError::ExceededMaxInstructions)` skips `deserialize_parameters`). All nine engines agree on `(status = 10, remaining_cu = 0)` and the pre-fault syscall stream; `TrjittLazy` (via its precise slow-entry single-step OOC path), `TrjittFull`, and `TrjittCompact` additionally match the single-instruction interpreter's dead `r0` and uncommitted `heap` bytes on `slot 482,658,259 tx 285 run 25` where Stock Agave x86-64 JIT (`instruction_meter_checkpoint_distance`) and Firedancer `fd_vm` stop at block/checkpoint boundaries.
3. **Identical-`.text` / Distinct-`.rodata` Template Deployments**:
   At slot 28 (`482,658,269 tx 15`), a second mainnet contract arrived with byte-identical `.text` (`textHash = 2eabd5c6a0831a3e`) to an earlier slot's contract but distinct `.rodata` constants. Because the upstream `TraceStats` observer keys cached ELFs by `.text` hash alone, the contiguous collision-free window from `482,658,242` under `.text`-only keying is slots `482,658,242 .. 482,658,268` (`27` consecutive blocks, `16,539` transactions, `55,841` runs).

---

## Original LiteSVM measurements

These historical results used `94c7758` on CPU 4 with LiteSVM 0.18.3 and Rust 1.99.1. Scenario 1B measures signed transactions sent individually through LiteSVM. It includes synchronous signature verification. The new producer results above use a different router, worker schedule and timing boundary.

### Scenario 1A: Fresh Smart-Contract Deploy Inside a 400 ms Slot Deadline

Each of the 5 iterations per `(engine, contract)` creates a cold `LiteSVM` instance with Solana mainnet feature gates, builtins, sysvars, `sigverify = true`, `blockhash_check = true`, and zero preloaded user/SPL sBPF programs in `ProgramCache`:

1. **On-Chain Signed `BPFLoaderUpgradeable::Upgrade` Deploy Transaction (`deploy_med_ms`)**: Verifies the Ed25519 authority signature, copies the full mainnet ELF from an upgradeable `Buffer` account into `ProgramData` (`2,520 CU`), executes `Executable::load` + `RequisiteVerifier::verify` + `Executable::jit_compile()` inside `solana-bpf-loader-program 4.3.2`, and installs the `Loaded` entry into Agave's `ProgramCache`.
2. **First Signed Contract Transaction (`first_tx_med_ms`, after `DELAY_VISIBILITY_SLOT_OFFSET = 1` slot step)**:
   * `spl_token_2022.so` (`1,382,016 B`, v0): Creates and initializes a Token-2022 Mint, creates two `170 B` `ImmutableOwner` token accounts, and mints `1,000,000` tokens (`7,731 CU`); warm follow-up executes `TransferChecked` of `250,000` tokens (`2,180 CU`).
   * `orca_whirlpool.so` (`10,485,715 B`, v0 — maximum 10 MiB Solana program size): Executes Anchor `set_default_protocol_fee_rate(400)` mutating an on-chain `WhirlpoolsConfig` account (`1,650 CU`); warm follow-up updates the fee rate to `250` (`1,650 CU`).
   * `jupiter_v6.so` (`2,892,224 B`, v3): Executes Anchor `create_token_ledger`, invoking `SystemProgram::CreateAccount` via CPI and initializing a 40-byte `TokenLedger` account (`1,728 CU`); warm follow-up initializes a second `TokenLedger` (`1,728 CU`).
   * `lean_proof_market.so` (`28,696 B`, v3): Invokes the v3 proof-market entrypoint including live `sol_get_clock_sysvar` dispatch (`353 CU`).

`total_cold_med_ms` is the median of `deploy_tx_ms + first_tx_ms` across 5 cold instances.

| Engine | Contract | ELF Bytes | Deploy + JIT Med (ms) | JIT-Only Med (ms) | First Tx Med (ms) | Total Cold Med (ms) | Min–Max (ms) | % of 400 ms Slot | `< 400 ms`? | Warm Tx Med (ms) | Active Code Bytes |
|---|---|---:|---:|---:|---:|---:|---:|---:|:---:|---:|---:|
| **Stock Agave JIT** | `spl_token_2022.so` | 1,382,016 | 5.703 | 1.711 | 0.366 | **6.069** | 5.937–9.159 | 1.52% | Yes | 0.098 | 1,657,459 |
| **`trjitt-lazy`** | `spl_token_2022.so` | 1,382,016 | 5.360 | 1.479 | 1.515 | **6.872** | 6.808–8.413 | 1.72% | Yes | 0.465 | **44,399** |
| **`trjitt-compact`** | `spl_token_2022.so` | 1,382,016 | 19.416 | 15.533 | 0.367 | **19.783** | 19.364–20.862 | 4.95% | Yes | 0.083 | 707,505 |
| **`trjitt-quick`** | `spl_token_2022.so` | 1,382,016 | 64.971 | 61.305 | 0.370 | **65.342** | 65.214–66.929 | 16.34% | Yes | 0.081 | 1,461,736 |
| **`trjitt-tiered`** | `spl_token_2022.so` | 1,382,016 | 65.387 | 61.673 | 0.376 | **65.774** | 65.468–66.906 | 16.44% | Yes | 0.084 | 1,461,736 |
| **`trjitt-full`** | `spl_token_2022.so` | 1,382,016 | 117.598 | 113.864 | 0.371 | **117.966** | 116.746–118.621 | 29.49% | Yes | 0.086 | 1,607,201 |
| **Stock Agave JIT** | `orca_whirlpool.so` | 10,485,715 | 24.617 | 4.064 | 0.145 | **24.761** | 22.402–31.160 | 6.19% | Yes | 0.076 | 4,645,284 |
| **`trjitt-lazy`** | `orca_whirlpool.so` | 10,485,715 | 24.618 | **3.896** | 0.707 | **25.341** | 23.128–29.287 | 6.34% | Yes | 0.097 | **16,481** |
| **`trjitt-compact`** | `orca_whirlpool.so` | 10,485,715 | 56.904 | 35.945 | 0.150 | **57.053** | 54.710–60.863 | 14.26% | Yes | 0.076 | 1,859,972 |
| **`trjitt-quick`** | `orca_whirlpool.so` | 10,485,715 | 175.129 | 153.760 | 0.154 | **175.284** | 173.501–179.913 | 43.82% | Yes | 0.068 | 3,658,161 |
| **`trjitt-tiered`** | `orca_whirlpool.so` | 10,485,715 | 174.049 | 153.350 | 0.149 | **174.199** | 171.864–179.284 | 43.55% | Yes | 0.067 | 3,658,161 |
| **`trjitt-full`** | `orca_whirlpool.so` | 10,485,715 | 304.801 | 284.476 | 0.154 | **304.955** | 303.527–307.389 | 76.24% | Yes | 0.068 | 5,348,760 |
| **Stock Agave JIT** | `jupiter_v6.so` | 2,892,224 | 9.794 | 5.572 | 0.191 | **9.987** | 9.803–10.906 | 2.50% | Yes | 0.107 | 6,664,518 |
| **`trjitt-lazy`** | `jupiter_v6.so` | 2,892,224 | **5.986** | **2.333** | 0.511 | **6.502** | 6.456–7.559 | **1.63%** | Yes | 0.136 | **8,341** |
| **`trjitt-compact`** | `jupiter_v6.so` | 2,892,224 | 50.807 | 47.179 | 0.198 | **50.997** | 50.780–52.435 | 12.75% | Yes | 0.118 | 2,682,547 |
| **`trjitt-quick`** | `jupiter_v6.so` | 2,892,224 | 222.675 | 218.956 | 0.208 | **222.883** | 222.141–228.431 | 55.72% | Yes | 0.112 | 5,053,418 |
| **`trjitt-tiered`** | `jupiter_v6.so` | 2,892,224 | 221.280 | 216.996 | 0.207 | **221.486** | 219.044–222.997 | 55.37% | Yes | 0.112 | 5,053,418 |
| **`trjitt-full`** | `jupiter_v6.so` | 2,892,224 | 412.707 | 408.970 | 0.217 | **412.913** | 404.431–420.192 | 103.23% | No | 0.112 | 6,002,911 |
| **Stock Agave JIT** | `lean_proof_market.so` | 28,696 | 0.219 | 0.097 | 0.067 | **0.286** | 0.281–0.381 | 0.07% | Yes | 0.057 | 96,417 |
| **`trjitt-lazy`** | `lean_proof_market.so` | 28,696 | **0.153** | **0.037** | 0.207 | **0.360** | 0.282–0.441 | 0.09% | Yes | 0.068 | **4,878** |
| **`trjitt-compact`** | `lean_proof_market.so` | 28,696 | 0.880 | 0.758 | 0.070 | **0.949** | 0.929–1.191 | 0.24% | Yes | 0.056 | 43,223 |
| **`trjitt-quick`** | `lean_proof_market.so` | 28,696 | 3.845 | 3.696 | 0.110 | **3.949** | 3.832–4.181 | 0.99% | Yes | 0.061 | 81,779 |
| **`trjitt-tiered`** | `lean_proof_market.so` | 28,696 | 3.781 | 3.633 | 0.105 | **3.884** | 3.839–4.198 | 0.97% | Yes | 0.064 | 81,779 |
| **`trjitt-full`** | `lean_proof_market.so` | 28,696 | 6.475 | 6.286 | 0.136 | **6.611** | 6.421–6.770 | 1.65% | Yes | 0.062 | 88,175 |

**Exact CU and post-state SHA-256 verification across all 6 engines:**
* `spl_token_2022.so`: `deploy_cu = 2,520`, `first_tx_cu = 7,731`, `warm_tx_cu = 2,180`, `state_sha256 = 563862e69d332b16b513f4d820739f5a8efa3200cb3007f12ab07414510b31ba`
* `orca_whirlpool.so`: `deploy_cu = 2,520`, `first_tx_cu = 1,650`, `warm_tx_cu = 1,650`, `state_sha256 = 97f52c8a4e1b1293224d568eece2c9b0d43249e37518ee93dfd92cf2f7f30e0a`
* `jupiter_v6.so`: `deploy_cu = 2,520`, `first_tx_cu = 1,728`, `warm_tx_cu = 1,728`, `state_sha256 = 51aeef0984e26285a10ca53f5e88de2dc6cb7a4da3383bf830db289ee7903d54`
* `lean_proof_market.so`: `deploy_cu = 2,520`, `first_tx_cu = 353`, `warm_tx_cu = 353`, `state_sha256 = 9c249fa47df0e2877b63494da322415969db6d44381a3cfea34dae14a061dd9a`

(`orca_whirlpool.so`'s 10.49 MB image includes ~7.3 MB of trailing `ProgramData` zero padding and ~3.1 MB of `.text`/`.rodata`, whereas `jupiter_v6.so`'s 2.89 MB image is dense sBPF v3 `.text`, explaining why eager codegen spends slightly longer on `jupiter_v6.so` than `orca_whirlpool.so` while `deploy_tx_ms` copies all 10.49 MB of `orca_whirlpool.so` into `ProgramData`.)

---

### Scenario 1B: Sustained Full-Load Validator Block Stream (`20 × 1,000` Real Signed Transactions)

Each engine runs in a fresh OS process executing **20 consecutive 1,000-transaction blocks (`20,000` Ed25519-signed transactions, `32,000` sBPF VM invocations, `55,694,000` CU)** across 32 distinct funded user keypairs and 96 token accounts, advancing the `Clock` slot (`warp_to_slot`) and rotating `latest_blockhash` (`expire_blockhash`) at every block boundary. Each 1,000-transaction block contains:

* **350 txs (35%)**: `corpus/mainnet/spl_token.so` `TransferChecked` across classic 165-byte SPL Token accounts;
* **200 txs (20%)**: `corpus/mainnet/spl_token_2022.so` `TransferChecked` across **170-byte `ImmutableOwner` ATAs**;
* **150 txs (15%)**: `corpus/mainnet/spl_token_2022.so` `TransferChecked` across **182-byte `ImmutableOwner + TransferFeeAmount` accounts** on a `TransferFeeConfig` mint (`100 bps` = 1.00% fee, `5,000` cap);
* **300 txs (30%)**: **`cpi_router.so` two-hop CPI** (`sol_invoke_signed_c` into `spl_token.so` `TransferChecked` followed by `sol_invoke_signed_c` into `spl_token_2022.so` `TransferChecked` on the `TransferFeeConfig` accounts — 3 sBPF VM invocations per transaction).

| Engine | Signed Txs | sBPF VM Calls | Total 20-Block Wall (ms) | LiteSVM TPS | Median Block (ms) | p95 Block (ms) | p99 Block (ms) | Min–Max Block (ms) | Active Code Bytes | Peak RSS `VmHWM` (MiB) | State Parity (`SHA-256` prefix) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---:|
| **Stock Agave JIT** | 20,000 | 32,000 | 1,336.401 | **14,965.6** | 66.675 | 67.288 | 67.862 | 66.478–67.862 | 2,007,541 | 15.35 | `3b78b2cbc2e2...` |
| **`trjitt-lazy`** | 20,000 | 32,000 | 1,315.681 | **15,201.3** | 65.552 | 66.986 | 67.520 | 65.281–67.520 | **87,427** | 145.57 | `3b78b2cbc2e2...` |
| **`trjitt-compact`** | 20,000 | 32,000 | 1,303.598 | **15,342.2** | 64.946 | 66.553 | 66.850 | 64.746–66.850 | **873,299** | 168.00 | `3b78b2cbc2e2...` |
| **`trjitt-quick`** | 20,000 | 32,000 | 1,295.397 | **15,439.3** | 64.653 | 65.217 | 65.986 | 64.474–65.986 | 1,825,882 | 165.86 | `3b78b2cbc2e2...` |
| **`trjitt-tiered`** | 20,000 | 32,000 | 1,293.533 | **15,461.5** | **64.538** | 65.266 | **65.978** | 64.025–65.978 | 1,999,852 | 180.54 | `3b78b2cbc2e2...` |
| **`trjitt-full`** | 20,000 | 32,000 | 1,309.031 | **15,278.5** | 65.207 | 66.700 | 67.396 | 64.748–67.396 | 1,999,852 | 170.37 | `3b78b2cbc2e2...` |

**Conservation and state parity checks (identical across all 6 engines):**
* Total compute units charged: `55,694,000 CU` (`2,784,700 CU` per 1,000-tx block).
* Classic SPL Token supply: `320,000,000,000` conserved; Token-2022 `ImmutableOwner` supply: `320,000,000,000` conserved; Token-2022 `TransferFeeConfig` supply: `319,997,873,100` circulating + `2,126,900` withheld in `TransferFeeAmount` extensions = `320,000,000,000` exact.
* Final user lamports across 32 fee-paying signers: `3,199,900,000,000` (`100,000,000` lamports = `20,000 × 5,000` lamport base fees debited).

## Reproduction

Use a Linux x86-64 host with Zen 5 instructions for the supplied Firedancer target. Set `FIREDANCER_DIR` to a clean checkout at `c1c84d9` and `SBPF_028_REPO` to the comparator checkout at `38b9492`. Install Clang 21 and cargo-build-sbf with platform-tools v1.53. The router ELF used here has SHA-256 `61f1fa94034a555c61e0d2969f0f8011a265b1b2622ff911efeebab0294ddc00`. Changes in sBPF code generation can change CU.

```bash
lake build libleansvm_jit
export TRJITT_ROOT="$PWD" CC=clang-21
export FIREDANCER_DIR
cd scripts/validator-bench
python3 prepare_sbpf.py "$SBPF_028_REPO"
cargo-build-sbf --manifest-path cpi-router/Cargo.toml --sbf-out-dir "$PWD/target/sbf"
cargo build --release --bin litesvm-prod-bench
bash fd-block-producer/build.sh
(cd chain-replay && cargo +nightly build --release --features lean-jit)

# Run with ordinary affinity or append --bench-mode "$ISOLATION_LAUNCHER"
# for an isolated CPU 1. Adjust both CPU selections to the host topology.
python3 run_producers.py --cpu 1 --cpus 4-11 --repeat 3
```

The C build uses a private source copy under `target/fd`. The runner writes fixtures, verification rates, per-stream logs and `producer.csv` under `target/producer-results`. It rejects mismatched post-state, CU totals, ordered CU hashes or VM counts. The C executable accepts only trusted harness fixtures. The W2 calibration uses the 19-byte tag 1 format and 94 as the upper round count.

To generate chain packs, apply `scripts/block-replay/instrument.py` followed by `scripts/validator-bench/instrument_chain.py` to a private SVM checkout and build `svm-test`. With an existing capture, use a fresh output directory for the dump. The following commands run from `scripts/validator-bench`. The isolated run uses a launcher supporting `exec --cpu 1 --`. Ordinary affinity can use `taskset -c 1` instead.

```bash
"$SVM_TEST_BIN" dump-chain "$CHAIN_CAPTURE_DIR" 482658242 27 "$SCRATCH_CHAIN_OUT"
common=(--mode bench2 --chain-bin chain-replay/target/release/chain-replay-bench
        --chain-dir "$SCRATCH_CHAIN_OUT" --max-slots 27
        --trjitt-lib "$TRJITT_ROOT/.lake/build/lib/libleansvm_jit.so")
"$ISOLATION_LAUNCHER" exec --cpu 1 -- env TRJITT_THREADS=1 \
  python3 run_benchmarks.py "${common[@]}" --out-dir target/chain-1
env -u TRJITT_THREADS python3 run_benchmarks.py "${common[@]}" \
  --cpu 4-11,16-23 --out-dir target/chain-16
```

For the historical LiteSVM scenarios use the original router and checkout at `75fccf4` with the shared library from `94c7758`. The current router contains extra dispatch code and changes the CU count.

```bash
python3 run_benchmarks.py --mode bench1 --litesvm-bin target/release/litesvm-prod-bench \
  --corpus ../../corpus/mainnet --router-elf target/sbf/cpi_router.so \
  --trjitt-lib "$TRJITT_ROOT/.lake/build/lib/libleansvm_jit.so" \
  --cold-iters 5 --blocks 20 --txs-per-block 1000 --cpu 4 --out-dir target/litesvm
```
