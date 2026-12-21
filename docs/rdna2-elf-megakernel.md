# Real-ELF sBPF block execution on RDNA 2

**W1 matched the Agave and Firedancer account and CU digests.** Program sorting and minimum-PC issue raised throughput from 10,668 to 17,184 TPS on the RX 6750 XT. The original 64-pair workload stays below the single-worker CPU results even in larger blocks. Giving 16,384 transactions independent pairs raised throughput to 1,281,582 TPS at a cost of 4,051 MiB of device buffers.

## Block measurements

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

## Program installation

Each install starts with ELF bytes in host RAM and an existing pipeline. The timer covers parsing, relocation, predecode, coherent BAR writes and a host fence. It excludes file I/O, allocation, Vulkan startup and first execution. There are **zero pipeline compilations per ELF**. The live cache and CPU workspace are prefaulted. Fresh is the median first install into a new slot across the 18 ordinary timing processes. Repeat is the median across their 20-install upper medians. The last column is one extra process with prefaulting disabled, loading programs in table order into a shared workspace. Jupiter exceeded 1.5 ms on first touch. Trailing file padding is never decoded as text.

| ELF | File bytes | Payload bytes | Fresh ms | Repeat ms | First touch ms |
|---|---:|---:|---:|---:|---:|
| spl_token.so | 108,600 | 313,168 | 0.119 | 0.083 | 0.244 |
| spl_token_2022.so | 1,382,016 | 1,673,696 | 0.539 | 0.494 | 1.149 |
| cpi_router.so | 14,360 | 40,016 | 0.016 | 0.013 | 0.018 |
| jupiter_v6.so | 2,892,224 | 4,292,256 | 1.352 | 1.296 | 2.879 |
| lean_proof_market.so | 28,696 | 56,720 | 0.027 | 0.018 | 0.040 |
| orca_whirlpool.so | 10,485,715 | 4,278,336 | 1.201 | 1.121 | 2.173 |

## What ran

The [runner](../gpu/elf_megakernel/runner.c) uploads three unmodified ELFs for W1. It constructs transaction inputs, orders the frontier and records one Vulkan command buffer per block. The GPU interprets every instruction, including both calls out of the router. No host code runs between the calls. The reference transfer routine runs after the timer against a separate bank. No GLSL function implements a token transfer, fee formula or TLV walk.

* The [loader](../gpu/elf_megakernel/elf_loader.h) reads legacy allocated sections and REL types 1, 8 and 10. It resolves legacy relative calls before the PC-hash step and uses symbol values for defined relocations. For v3 it loads the RO and executable segments and maps static syscall hashes. The cache keeps original slot numbers, folds the high half of LDDW, and resolves branches and direct calls. A 16-byte record holds the opcode and registers, leader debit, signed displacement, suffix refund, immediate and high word or target. A budget too low to prepay a block switches to single-step charging. A trap refunds the unused suffix.
* Each lane has a transposed 480 KiB frame. It contains 64 contiguous 4 KiB stack frames, a 32 KiB heap, 176 KiB of input space and bookkeeping. The high address word selects a region. Bounds checks cover the whole access. A bitmap gives untouched 128-byte lines zero semantics. Account serialization includes duplicate indices, 10 KiB growth gaps, rent epochs, instruction length, bytes and program ID. The contiguous input starts at `0x400000000`.
* CPI validates the executable, meta keys, canonical account-info pointers and signer/writable privileges. SHA-256 and the Edwards off-curve check derive PDA signers. Each lane obtains child frames on demand from a dispatch-local pool and reuses the chain on later calls. The saved state includes the program, return PC, depth, r6–r10, heap cursor and input bounds. On success the child updates its parent's view and ownership snapshots. The top level publishes after ownership, read-only, length and lamport checks. The fee debit precedes execution and survives failure.
* The Ticket-DAG here has a closed form. Every transaction on a pair writes its payer, and different pairs share only read-only dependencies. One frontier admits one transaction per pair. Each full W1 frontier has 64 transactions. The sorted path pads classic, plain, fee and router buckets to separate Wave32 boundaries. It broadcasts the first active program, reduces the PC within that program and broadcasts the fetched record. The naive path issues each lane's own PC in input order. Both use the same predecode. A block uses **one queue submission** with barriers between frontiers or tiles, up to 4,224 lanes per tile including padding. W1 has 16 dispatches per block. Each CPI stays in its caller's dispatch.

## Validation and scope

The [producer fixture](validator-prod-bench.md#producer-execution) repeats 350 classic, 200 plain ImmutableOwner, 150 fee-bearing and 300 two-hop transactions per block. Both paths checked every status, VM call count and full stored bank after each block. The CPU independently recomputed the 576-account final state with the existing production reference. The state hash covers keys, owners, balances and unpadded data in pair order. Every stored byte including the other shared records is checked against the runner's fixture before hashing.

| Check | GPU result |
|---|---|
| Successful W1 | 20,000 transactions, 32,000 invocations, 100,000,000 lamports debited |
| W1 state SHA-256 | `90fce4e9384ced77a413f0a4d3994a5a438910269c3639466ccf78bc235f555f` |
| W1 withheld | 2,126,900 |
| W1 CU | 105 / 2,030 / 3,539 / 6,162 per class, 56,444,000 total |
| Ordered little-endian u64 CU SHA-256 | `53e1ad7ca4d8bd1e2816d5cdcb21e7d4aff0cf9c988f828743417876f6db67da` |
| Rollback | 1,000 insufficient-balance second hops, 1,902,600 withheld, all 20,000 fees retained |
| Rollback state SHA-256 | `9ef1cd5d5d94c205d05978d1d0817c068b9c5b536771d139c8eaf8f83f3de6e5` |

The default models the Agave 4.3.2 producer's 946 CU base plus integer translation charges per 250 bytes. The C account-info charge uses 80 bytes per record. W1 therefore pays 947 and 948 CU for its two invocations, including the 278-byte mint on hop two. The optional flat 1,000 CU setting gives 6,267 per router, 57,074,000 overall and the same state. The rollback stream raises the high word of every twentieth transaction's second amount to three. The runner checks program error 1 from Token-2022 after three VM entries. This reproduces the earlier rollback state without adding the specialized grid's artificial cross-pair oracle read.

A separate instrumented W1 pass counted **22,000 entries** at Token-2022 PC 66264 and **9,000 calls** from the [fee multiply site](../Trjitt/Decompile/Multi3.lean) at PC 46376. Plain transfers visited the helper once. Direct fee and routed transfers each visited twice, once through the fee site. The runner checks these counts per transaction. The timed pipelines contain no PC probes.

The separate [probe](../gpu/elf_megakernel/probe.rs) compiles for each of v0, v1, v2 and v3. Both pipelines passed recursive signed self-CPI at heights 5, 9 and 16, checks above the configured height, a trace limit of eight, missing signer, writable escalation, lamport creation, read-only mutation and budget exhaustion. It verifies the derived key and shifted SHA-256 output against OpenSSL after unwinding. Default height is 9 and trace length is 64. These are push-constant fields. The pool needs enough frames for actual simultaneous calls. Exhaustion fails closed.

This is a bounded executor for trusted ELFs and prevalidated packets. The harness constructs the instruction stream after signature verification and bank setup would ordinarily occur. It reconstructs the mints, uses key/executable stubs for invoked programs, and supplies fixture clock and rent values. Logs are charged and discarded. The implementation supports fixed data sizes up to 320 bytes, 16 metas, 32 top-level instruction bytes, 1,024 CPI bytes and 4,096 SHA input bytes. It does not implement realloc, account creation, arbitrary owner changes, Rust CPI, all sysvars, program upgrades, a hostile-input verifier or a general transaction scheduler. Unknown imports trap when reached. Jupiter, Whirlpool and the proof market were installation tests only. The tests establish coverage of these paths only.

## Reproduction

Use Linux with Vulkan headers and loader, the Mesa Radeon ICD, OpenSSL development files, glslangValidator, spirv-val and cargo-build-sbf. The measured router used cargo-build-sbf 4.0.0 with platform-tools v1.53. From the repo root, build the router in a private copy to keep Cargo outputs isolated.

```bash
cd gpu/elf_megakernel
mkdir -p build/router
cp -R ../../scripts/validator-bench/cpi-router/{Cargo.toml,src} build/router/
cargo-build-sbf --manifest-path build/router/Cargo.toml --sbf-out-dir "$PWD/build"
bash build.sh
export ROUTER_ELF="$PWD/build/cpi_router.so"
bash sweep.sh
```

The build script extracts the register and arithmetic routines from the existing interpreter and the compression and field routines from the PDA shader. It validates all three SPIR-V modules. The sweep keeps test pipelines separate from throughput measurements. For a single parity run use `build/runner build/vm1.spv "$ROUTER_ELF" 1 1000 20 0`. The last four parameters are sorting (0 or 1), block size, block count and scenario (0 fixed pairs, 1 rollback, 2 independent, 3 signed probes). Environment overrides include `CPI_HEIGHT`, `CPI_TRACE`, `CPI_1000=1` and `FIRST_TOUCH=1`.

| Executed program | File SHA-256 |
|---|---|
| Classic | `8190d3f7ceb6cb7a7a8d8924bff89f9f611e15ce1f806f2b6237f3311a98f697` |
| Token-2022 | `15a2e615a42e20f31714bbaaee43002ae6f1cda2e8d7118243117ab3c1342e2d` |
| Router | `61f1fa94034a555c61e0d2969f0f8011a265b1b2622ff911efeebab0294ddc00` |
