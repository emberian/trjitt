# Real-ELF sBPF execution on RDNA 2

**Slot 482,653,434 passed recorded-syscall replay across 2,960 VM calls.** Four complete instruction sequences and two additional Jupiter routes passed with live GPU syscalls. At 16,384 independent Whirlpool simulations, the GPU sustained 65,394 swaps/s with the captured mint and 62,510 swaps/s with a counterfactual Token-2022 transfer fee. The narrow W1 workload regressed by 31%. The wide version gained 12% and used 66% less device memory.

The [runner](../gpu/elf_megakernel/runner.c) targets trusted verified programs on a Radeon RX 6750 XT (gfx1031, 40 CUs, 12 GiB, Resizable BAR, COMPUTE profile). These runs used RADV 24.2.8, Vulkan 1.3 and required Wave32. The CPU was a Core i9-12900. Times are in ms, buffer sizes in MiB. GCU/s uses total consumed CU divided by total elapsed seconds and one billion. All reported parity checks passed.

## Slot replay and live execution

[Recorded replay](../gpu/elf_megakernel/replay.h) loads the 106 ELFs into one program cache. The loader checks the embedded ELF, entry slot, instruction count and version for each invocation. The [replay shader](../gpu/elf_megakernel/replay.comp) interprets sBPF, checks each syscall hash, all five argument registers and CU on entry, then applies the recorded result, CU, region shape and byte changes. Regions can change permission or grow during an event. Final comparisons cover status, 64-bit r0, remaining CU, event exhaustion, region shapes, every final writable input byte and the entire stack and heap. Negative controls corrupt copies of expected receipts and region bytes to check that the comparator rejects them.

| Programs | Decoded cache bytes | VM calls | Meteora calls | Events | GPU ms | Mismatches |
|---:|---:|---:|---:|---:|---:|---:|
| 106 | 186,289,024 | 2,960 | 1,526 | 153,030 | 1,426.260 | 0 |

The GPU time sums timestamps over batches of up to 128 calls. It excludes capture parsing, upload and readback. Nested VM calls also run separately. This measurement cannot establish live bank throughput.

**Live mode** uses [capture.py](../gpu/elf_megakernel/capture.py) to match top-level program IDs and instruction bytes against the block context. Each account enters the bank at its first observed instruction preimage. Only the expected output file uses recorded effects, including edits to foreign accounts that the parent could only read. The GPU gets no syscall events. The clock takes the parent context's timestamp and epoch fields and advances the slot from 482,653,433 to 482,653,434. Rent and epoch schedule also come from the context.

| Transaction index | Scope | Instructions | Entries including builtins | CU | GPU | Wall | Mismatches |
|---|---|---:|---:|---:|---:|---:|---:|
| 40 | ComputeBudget, ATA, System, PumpSwap, Token, Token-2022, close | 8 | 19 | 119,031 | 67.346 | 68.129 | 0 |
| 49 | ComputeBudget and Meteora | 9 | 9 | 98,154 | 117.037 | 118.197 | 0 |
| 285 | Whirlpool and two subsequent instructions | 3 | 5 | 47,787 | 39.077 | 39.537 | 0 |
| 356 | Raydium CLMM | 1 | 2 | 40,342 | 28.438 | 28.803 | 0 |
| 296 | Jupiter through Raydium, run 4 only | 1 | 5 | 55,293 | 39.745 | 40.170 | 0 |
| 302 | Jupiter through Whirlpool, run 4 only | 1 | 5 | 37,262 | 31.817 | 32.207 | 0 |

The top four rows execute all instruction packets in order on one private bank with a shared CU budget, one command buffer and one submit. The harness checks final owner, balance, length, payload, success and total CU. A failed stage prevents later stages from executing and the harness discards that private bank. The last two rows cover nested C and Rust CPI including wrapped-SOL transfers. A child's entry balance stays immutable while the validation snapshot follows its own children. Using the snapshot for both purposes lost the grandchild's lamport delta on these routes.

These are post-admission simulations. Signature verification, address-table resolution, fee collection, block-wide transaction ordering, bank hashes and wire ingestion are outside the test. No live result is claimed for the rest of the slot. The capture converter accepts successful top-level records with the aligned input ABI and an instruction pointer in r2. It does not reconstruct arbitrary native-only account inputs.

## Counterfactual swap sweep

The [CPU oracle](../gpu/elf_megakernel/cpu/main.rs) runs LiteSVM 0.18.3 with one and eight Rayon workers. Each item starts from transaction 285's Whirlpool preimage. The first requested input is 78,810,664 and subsequent requests add one per item, retaining the original slippage threshold. The captured 45,838-CU invocation calls both token programs. Its Token-2022 mint lacks TransferFeeConfig. The **fee** variant appends TransferFeeConfig to that mint and TransferFeeAmount to its vault and recipient, with identical 100 bp schedules capped at 5,000. The oracle asserts 5,000 withheld units on each destination. The ELFs stay unchanged.

| Mint | Swaps | Total CU | 1T swaps/s | 1T GCU/s | 8T swaps/s | 8T GCU/s | GPU swaps/s | GPU GCU/s | GPU ms | Wall ms | VRAM |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Captured | 1,024 | 47,052,688 | 4,423 | 0.203 | 27,673 | 1.272 | 19,462 | 0.894 | 47.609 | 52.615 | 423.10 |
| Captured | 4,096 | 188,211,088 | 4,651 | 0.214 | 29,850 | 1.372 | 47,211 | 2.169 | 63.962 | 86.760 | 1,596.17 |
| Captured | 16,384 | 752,844,688 | 4,653 | 0.214 | 34,647 | 1.592 | 65,394 | 3.005 | 189.114 | 250.545 | 3,160.26 |
| Fee | 1,024 | 58,035,088 | 3,883 | 0.220 | 26,001 | 1.474 | 20,443 | 1.159 | 44.977 | 50.090 | 423.12 |
| Fee | 4,096 | 232,140,688 | 3,923 | 0.222 | 28,402 | 1.610 | 46,339 | 2.626 | 67.481 | 88.392 | 1,596.26 |
| Fee | 16,384 | 928,563,088 | 4,170 | 0.236 | 29,146 | 1.652 | 62,510 | 3.543 | 200.105 | 262.101 | 3,160.45 |

Both CPU runs and the GPU agree on CU and account output for every item. This measures many independent amounts on one route. It does not model competing swaps changing one pool in sequence. Read-only payloads share storage within each GPU tile. Writable data has independent backing. The quote specialization reserves the original rounded payload lengths and up to 512 dirty lines per lane. One tile holds up to 8,192 swaps, so the largest sweep uses two submissions.

GPU rates use wall time including packing, BAR transfer, command recording, execution, readback and wait. CPU times include transaction cloning and simulation, with prepared messages, a separate funded payer, signature and blockhash checks disabled. Both exclude program installation, output comparison and reference-file I/O. These are single batch observations. One-minute load averages at launch were 2.15 for both CPU sweeps and 10.50 for the integrated GPU sweep. At 1,024 swaps the eight-worker CPU won both comparisons.

## W1 remeasurement

The before rows rerun the original sorted minimum-PC shader. Fixed pairs use 20 consecutive blocks with 64 writable pairs. Wide uses 11 blocks of independent pairs. Wall includes packet preparation, scheduling, bank and receipt readback and queue wait. VRAM sums requested device-local buffers, excluding driver allocations. The programs were resident. One-minute load averages were 3.12 before and 7.99 after.

| Work | Tx/block | Version | GPU p50 | Wall p50 | Wall sum | TPS | GCU/s | VRAM |
|---|---:|---|---:|---:|---:|---:|---:|---:|
| Fixed pairs | 1,000 | Before | 58.130 | 58.517 | 1,172.648 | 17,055 | 0.048134 | 107.472 |
| Fixed pairs | 1,000 | After, sorted | 83.930 | 84.677 | 1,698.009 | 11,779 | 0.033241 | 81.096 |
| Fixed pairs | 1,000 | After, ready queues | 113.669 | 114.425 | 2,289.343 | 8,736 | 0.024655 | 81.461 |
| Rollback | 1,000 | After, sorted | 86.518 | 87.235 | 1,728.985 | 11,568 | 0.031413 | 81.096 |
| Wide | 16,384 | Before | 9.077 | 12.381 | 138.924 | 1,297,289 | 3.661132 | 4,050.754 |
| Wide | 16,384 | After, sorted | 5.987 | 10.924 | 123.747 | 1,456,391 | 4.110140 | 1,373.305 |

The narrow result misses the throughput target. Four partially filled waves per frontier offer little parallel work to hide virtual-memory lookups and additional dispatches. Sorting remains the default. The new wide tile holds the entire padded block, so the improvement also includes fewer tiles. No isolated speedup is attributed to PDA, CoW or memcpy.

The sorted and queued W1 runs each checked 32,000 invocations, 56,444,000 CU and 2,126,900 withheld units. Status, call counts and the independent reference bank are checked every block. The two digests cover the 20 × 1,000 workload only.

| Check | SHA-256 |
|---|---|
| State | `90fce4e9384ced77a413f0a4d3994a5a438910269c3639466ccf78bc235f555f` |
| Ordered CU | `53e1ad7ca4d8bd1e2816d5cdcb21e7d4aff0cf9c988f828743417876f6db67da` |
| Rollback, 1,000 failed second hops | `9ef1cd5d5d94c205d05978d1d0817c068b9c5b536771d139c8eaf8f83f3de6e5` |

## Shader stats and execution model

RADV reported these static allocation limits with `RADV_DEBUG=shaderstats`. Waves per SIMD indicate the compiler's residency limit. They do not measure how many waves stayed active. The original shader reported zero spills. The hot shader missed the 48–64 VGPR target.

| Shader | VGPRs | Wave32/SIMD | Spilled VGPRs | Spilled SGPRs |
|---|---:|---:|---:|---:|
| Original block | 144 | 7 | 0 | 0 |
| Recorded replay | 80 | 12 | 0 | 0 |
| Live VM hot loop | 96 | 10 | 0 | 0 |
| Cooperative service | 144 | 7 | 0 | 129–133 |
| Setup, dispatch and commit | 192 | 5 | 0 | 0 |

* [vm_hot.comp](../gpu/elf_megakernel/vm_hot.comp) issues instructions with registers in lane-private LDS columns, one CU per decoded instruction and a straight-line path for common ALU operations. Memory syscalls and single loads/stores share a masked word port. Equal alignment permits a four-byte body, with byte heads and tails, reverse overlapping moves and the first differing byte for memcmp.
* [vm_service.comp](../gpu/elf_megakernel/vm_service.comp) runs a wave per pending crypto or signed invocation. PDA candidates descend by lane, with ballot and first-set-bit selection. Search charges the serial prefix through the winner. SHA-256, Keccak-256 and BLAKE3 accept up to 4,096 concatenated bytes. The [continuation](../gpu/elf_megakernel/continuation.glsl) stores the program, frame chain, PC, r0–r10, CU, stack depth, heap and execution state.
* A third shader, [block.comp](../gpu/elf_megakernel/block.comp), processes setup, unsigned CPI, sysvars, return data, log data, child return and final validation across independent lanes. The Rust instruction has two 24-byte vectors and an inline key at offset 48. The account meta is 34 bytes and AccountInfo is 48 bytes. The Rc payload begins at byte 24. The C ABI has separate layouts. Return data retains up to 1,024 bytes and the producing program. Logs are charged and discarded.
* [Account views](../gpu/elf_megakernel/accounts.glsl) map original payloads directly to the bank arena. The 88-byte headers, duplicates, rent and trailer occupy small frame slots. First writes allocate 64-byte lines shared across the CPI tree. Publishing walks metadata and dirty lines. Failure discards the write set. This avoids payload copy-in at CPI entry. Host staging and output DMA still copy bytes. The harness enforces a conservative 10 KiB cumulative growth allowance, per-account capacity and an absolute 10 MiB length limit.
* The [conflict graph](../gpu/elf_megakernel/dag.h) includes the payer, last writers and outstanding readers, deduplicating predecessor IDs. The default uses sorted DAG levels. With `READY_QUEUE=1`, [GPU workers](../gpu/elf_megakernel/queue.glsl) claim spans of ready packets using atomics and release successors as dependencies complete. Four queues group W1 classes. Admission and retirement use separate dispatches. Workers persist in VRAM across bounded rounds. There is no global spin barrier.

### Limits

The harness accepts prevalidated packets with up to 40 top-level metas and a shared 248-byte space for metas and instruction data. The live profile allows 64 child metas, 1,024 CPI bytes, 2,048 dirty lines and up to 256 KiB of guest heap. The quote and W1 profiles use smaller physical page pools. Exhaustion fails the check. The System path covers CreateAccount, Assign, Transfer, Allocate and CreateAccountWithSeed. Capture preparation folds ComputeBudget limits, price and heap requests into the post-admission scenario. Price does not trigger a second fee debit. Generic sysvar access covers clock, rent and epoch schedule. Only the exercised cases have parity evidence.

Instruction stages use a bounded number of continuation rounds. Too few rounds leave an unfinished receipt and fail validation. Host yields preserve unknown import hashes and registers, with no host runtime attached in this harness. No fallback supplies successful live outputs. A complete validator would also need hostile-input verification, full native and syscall coverage, account loading and transaction-wide bank publication.

## Reproduction

Use Linux with Vulkan development files, the RADV ICD, OpenSSL, glslangValidator, spirv-val, Rust and cargo-build-sbf. Set `RECORDS` to a read-only directory containing `order.txt`, `elf/` and `tx*/run-*.bin`, and `BLOCKCTX` to the matching block context. Set `ROUTER_ELF` to the built C CPI router. Run the CPU stage before the GPU stage. The six reference streams require about 3.4 GiB. Set `RUN_WRAPPER` to a runtime wrapper if needed.

```bash
cd gpu/elf_megakernel
mkdir -p build/router
cp -R ../../scripts/validator-bench/cpi-router/{Cargo.toml,src} build/router/
cargo-build-sbf --manifest-path build/router/Cargo.toml --sbf-out-dir "$PWD/build"
export ROUTER_ELF="$PWD/build/cpi_router.so"
bash build.sh
CARGO_TARGET_DIR="$PWD/build/cpu" cargo build --release --manifest-path cpu/Cargo.toml
bash mainnet.sh prepare
bash mainnet.sh cpu
export VK_DRIVER_FILES=/usr/share/vulkan/icd.d/radeon_icd.x86_64.json
export RADV_DEBUG=shaderstats
bash mainnet.sh gpu
build/runner build/vm1.spv "$ROUTER_ELF" 1 1000 20 0
READY_QUEUE=1 build/runner build/vm1.spv "$ROUTER_ELF" 1 1000 20 0
build/runner build/vm1.spv "$ROUTER_ELF" 1 1000 20 1
build/runner build/vm1.spv "$ROUTER_ELF" 1 16384 11 2
build/runner build/vm1.spv "$ROUTER_ELF" 1 1 1 3
```

The runner chooses direct private storage for the narrow sorted v0 fixture, sparse private pages for wide W1, and a smaller page pool for quotes. For fresh shader statistics set `MESA_SHADER_CACHE_DISABLE=true`. Scenarios 0–3 select fixed pairs, rollback, wide and probes. Scenarios 4 and 5 select recorded and live execution. The v0–v3 probes cover recursion at heights 5, 9 and 16, trace and privilege faults, rollback, budget exhaustion, growth and oversized realloc, overlapping memory and known Keccak/BLAKE3 outputs.

## Historical measurements at `94da20f`

The following baseline tables describe the original single-dispatch implementation.

### Block measurements

AMD Radeon RX 6750 XT, gfx1031, 40 CUs, 12 GiB, COMPUTE profile, Resizable BAR. Mesa RADV 24.2.8, Vulkan 1.3, required subgroup size 32, glslang 14.3.0, GCC 14.2.0. Each row ran in a fresh process with driver caching enabled. Times are milliseconds. The p50 column uses the upper middle sample for even counts.

* **W1 and rollback** use 20 consecutive blocks each. The 4,096 and 16,384 rows marked **64 pairs** continue the same generator for five blocks and preserve all payer dependencies. They have 64 and 256 sequential frontiers per block.
* **Wide** uses 11 consecutive blocks with one independent pair per transaction. Additional groups of 64 have distinct synthetic account and mint keys. Amounts and classes follow the same global index, including partial periods of the 20-transaction mix. One block of 4,096 fits into one padded tile. At 16,384 it takes four tiles.
* **Naive** issues lane PCs independently. **Sorted** changes only the ordering and padding. **Sorted + min** also uses minimum-PC issue. **Flat CPI** uses sorting and minimum-PC issue with the fixed 1,000 CU invocation cost. Speedups divide sustained TPS by the matching naive result.
* **GPU p50** uses Vulkan timestamps around all dispatches, scratch cursor resets and barriers. **Wall** includes packet generation, sorting, BAR writes, command recording, a single submit, full bank and receipt DMA to cached host memory, and queue wait. Sum is total timed wall time. TPS and GCU/s use the sum and include failures. ELF setup, signatures, preloading the bank and CPU verification between blocks are outside the timer. VRAM is the sum of requested device-local buffer sizes including the 32 MiB cache, excluding driver internals. HWM is process VmHWM, including initialization. Both are MiB.

| Work | Tx/block | Schedule | GPU p50 | Wall p50 | Sum | TPS | GCU/s | VRAM | HWM | Speedup |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| W1 | 1,000 | Naive | 93.0959 | 93.7060 | 1874.7615 | 10,668 | 0.030107 | 77.344 | 134.512 | 1.00× |
| W1 | 1,000 | Sorted | 67.3098 | 67.9569 | 1349.7815 | 14,817 | 0.041817 | 107.472 | 134.520 | 1.39× |
| W1 | 1,000 | Sorted + min | 58.2262 | 58.9053 | 1163.8691 | 17,184 | 0.048497 | 107.472 | 134.531 | 1.61× |
| Rollback | 1,000 | Naive | 93.4110 | 93.9532 | 1879.7780 | 10,640 | 0.028893 | 77.344 | 134.484 | 1.00× |
| Rollback | 1,000 | Sorted + min | 60.2456 | 60.9731 | 1220.0254 | 16,393 | 0.044518 | 107.472 | 134.520 | 1.54× |
| 64 pairs | 4,096 | Naive | 373.4506 | 374.4625 | 1872.9734 | 10,935 | 0.030859 | 77.722 | 134.352 | 1.00× |
| 64 pairs | 4,096 | Sorted + min | 230.3436 | 231.3808 | 1157.8020 | 17,689 | 0.049921 | 108.222 | 134.551 | 1.62× |
| 64 pairs | 16,384 | Naive | 1486.8406 | 1488.8146 | 7429.1896 | 11,027 | 0.031120 | 79.222 | 134.203 | 1.00× |
| 64 pairs | 16,384 | Sorted + min | 976.8615 | 979.1657 | 4878.0983 | 16,793 | 0.047394 | 111.222 | 134.586 | 1.52× |
| Wide | 256 | Sorted + min | 3.3116 | 3.5677 | 39.6190 | 71,077 | 0.200256 | 257.934 | 134.457 | — |
| Wide | 512 | Sorted + min | 3.2123 | 3.7755 | 41.5382 | 135,586 | 0.382134 | 408.851 | 134.641 | — |
| Wide | 1,024 | Sorted + min | 3.3142 | 3.8220 | 42.8349 | 262,963 | 0.741881 | 725.687 | 134.371 | — |
| Wide | 2,048 | Sorted + min | 3.3349 | 3.9832 | 44.4002 | 507,385 | 1.431495 | 1359.358 | 134.512 | — |
| Wide | 4,096 | Naive | 5.6125 | 6.6531 | 76.1307 | 591,825 | 1.670072 | 2551.685 | 134.441 | 1.00× |
| Wide | 4,096 | Sorted + min | 3.5350 | 4.4688 | 49.6388 | 907,677 | 2.561377 | 2611.700 | 134.367 | 1.53× |
| Wide | 16,384 | Naive | 22.7323 | 26.2054 | 291.1788 | 618,946 | 1.746753 | 2670.738 | 134.848 | 1.00× |
| Wide | 16,384 | Sorted | 10.1520 | 13.5666 | 152.0491 | 1,185,301 | 3.345086 | 4050.754 | 134.797 | 1.92× |
| Wide | 16,384 | Sorted + min | 9.0446 | 12.5019 | 140.6262 | 1,281,582 | 3.616804 | 4050.754 | 134.953 | 2.07× |
| W1 | 1,000 | Flat CPI | 57.8929 | 58.5491 | 1170.0930 | 17,093 | 0.048777 | 107.472 | 89.938 | — |

**What limits throughput.** W1 has at most four partially occupied waves per sorted frontier on 40 CUs. A longer block repeats that wait. Sorting alone improved W1 by 1.39× and minimum-PC issue added 1.16×. At 16,384 independent pairs sorting alone gave 1.92× and minimum-PC issue added 1.08×. On the wide workload, padding space matters. A hard 4,096-lane tile split off a short, expensive second dispatch at 4,096 transactions. Reserving up to four additional waves reduced the observed GPU p50 from 6.78 to 3.54 ms.

### CPU context

The [published W1 producer runs](validator-prod-bench.md#w1-payments-and-two-hop-cpi) used a Ryzen AI 9 HX PRO 370. Those runs include validator services outside this GPU harness and always used 64 pairs. These are historical throughput thresholds. A matched wide CPU benchmark would be needed to claim a head-to-head crossover.

| Runtime | 1 worker TPS | 8 workers TPS |
|---|---:|---:|
| Agave stock JIT | 60,461 | 288,315 |
| Agave Quick | 67,904 | 305,370 |
| Firedancer stock | 79,629 | 294,614 |
| Firedancer Quick | 82,522 | 268,005 |

The first sampled wide sizes above **all** listed single-worker and eight-worker rates were 512 and 2,048 respectively. No 64-pair GPU run reached even the lowest CPU rate. The specialized grid's [W1 results](rdna2-block-megakernel.md) and isolated [GPU VM results](rdna2-gpu-bench.md) have different workloads and accounting.

### Program installation

Each install starts with ELF bytes in host RAM and an existing pipeline. The timer covers parsing, relocation, predecode, coherent BAR writes and a host fence. It excludes file I/O, allocation, Vulkan startup and first execution. There are **zero pipeline compilations per ELF**. The live cache and CPU workspace are prefaulted. Fresh is the median first install into a new slot across the 18 ordinary timing processes. Repeat is the median across their 20-install upper medians. The last column is one extra process with prefaulting disabled, loading programs in table order into a shared workspace. Jupiter exceeded 1.5 ms on first touch. Trailing file padding is never decoded as text.

| ELF | File bytes | Payload bytes | Fresh ms | Repeat ms | First touch ms |
|---|---:|---:|---:|---:|---:|
| spl_token.so | 108,600 | 313,168 | 0.119 | 0.083 | 0.244 |
| spl_token_2022.so | 1,382,016 | 1,673,696 | 0.539 | 0.494 | 1.149 |
| cpi_router.so | 14,360 | 40,016 | 0.016 | 0.013 | 0.018 |
| jupiter_v6.so | 2,892,224 | 4,292,256 | 1.352 | 1.296 | 2.879 |
| lean_proof_market.so | 28,696 | 56,720 | 0.027 | 0.018 | 0.040 |
| orca_whirlpool.so | 10,485,715 | 4,278,336 | 1.201 | 1.121 | 2.173 |

| Executed program | File SHA-256 |
|---|---|
| Classic | `8190d3f7ceb6cb7a7a8d8924bff89f9f611e15ce1f806f2b6237f3311a98f697` |
| Token-2022 | `15a2e615a42e20f31714bbaaee43002ae6f1cda2e8d7118243117ab3c1342e2d` |
| Router | `61f1fa94034a555c61e0d2969f0f8011a265b1b2622ff911efeebab0294ddc00` |
