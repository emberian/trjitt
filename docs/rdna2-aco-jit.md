# Two-Tier sBPF Hot-Contract Compilation on RDNA 2 via Mesa RADV ACO

`gpu/aco_jit/` compiles the hot control-flow graph of an sBPF program to GLSL 460 / SPIR-V and lets Mesa RADV's ACO backend turn it into RDNA 2 machine code (Tier-1), next to a pre-decoded Wave32 interpreter (Tier-0) that runs anything immediately. This document describes the current design and measures it against the first committed version (`0b14ebd`), re-measured on the same card in the same session.

What changed since `0b14ebd`, in one table (16,384 lanes unless noted, every lane checked against the host reference VM and Agave's recorded post-states, 0 mismatches):

| | `0b14ebd` | now |
|---|---:|---:|
| Tier-0 interpreter code | 47,728 B | 22,528 B |
| Tier-1 `spl_token.so` code / VGPRs / waves per SIMD | 72,748 B / 112 / 9 | 20,976 B / 64 / 16 |
| Tier-1 `spl_token_2022.so` code / VGPRs / waves per SIMD | 310,328 B / 112 / 9 | 194,704 B / 80 / 12 |
| Tier-1 `raydium_cpmm.so` code / VGPRs / waves per SIMD | 217,888 B / 256 / 4 | 129,152 B / 80 / 12 |
| `spl_token.so` kernel, 4,096 lanes | 0.0278 ms | 0.0176 ms |
| `spl_token_2022.so` (fee) kernel, 4,096 lanes | 0.634 ms | 0.442 ms |
| `raydium_cpmm.so` kernel | 103.7 ms | 23.8 ms (17.9 ms with a 4,096-instruction budget) |
| `dammHkt7jm` kernel, Tier-1 vs Tier-0 | 36.6 ms vs 29.1 ms (Tier-1 loses) | 23.4 ms vs 24.6 ms |
| Two-hop CPI, 65,536 transactions | 6.97 ms (9.4 M tx/s) | 4.74 ms (13.8 M tx/s) |
| 24-block mixed span, all-warm Tier-1, GPU sum | 890 ms (as documented at `0b14ebd`) | 350 ms |
| `spl_token.so` host-to-host, caller's inputs to results | 47 to 116 ms (141 to 345 k calls/s) on the full-arena path, the only one there was | 1.09 to 1.37 ms (12 to 15 M quotes/s) on the quote path |

The last row is the one that matters to a caller. The kernel-only figures the first version led with (hundreds of millions of transfers per second) are real device times, but a batch on that path also packs, uploads and reads back every lane's whole arena, which made the end-to-end rate about 1,600 times lower than the kernel rate. The shared-base quote path below removes that traffic.

## Hardware and measurement boundary

AMD Radeon RX 6750 XT (RDNA 2 `gfx1031`, 40 CUs, 12 GiB), Mesa RADV 24.2.8, Vulkan 1.3, `local_size_x = 32` with the subgroup size pinned to 32 (Wave32). Shader statistics are RADV's own (`RADV_DEBUG=shaderstats`, shader cache disabled). Host comparisons use the same machine's Core i9-12900 through `libleansvm_jit.so` (`Quick` mode).

The machine was shared and under load (15 to 30 runnable threads) for every run, with nothing else on the GPU. Three different times appear below and they are not interchangeable:

* **Kernel ms**: GPU timestamps around the dispatch chain, median of 11 timed reps after a warm-up (7 for the large DeFi batches). On the full-arena path at 16,384 lanes and above, medians of the larger-arena contracts were bimodal: `spl_token_2022.so` Tier-1 measured 1.5 to 1.7 ms median with a best rep of 0.73 ms, while the same pipelines on the same inputs measured 0.49 ms after an on-device lane build (quote path). The interval follows a staging copy of the whole arena (1.1 GB here), and the slow reps grow with arena size and host load, so the likely cause is that copy overlapping the measured interval; this was not isolated further. The 4,096-lane rows and the quote-path execution times are the stable ones.
* **End-to-end ms, full-arena path**: host packs every lane's inputs into the transposed staging buffer, submits, waits for idle, and reads each lane's `(status, cu, r0)` out of the transposed readback.
* **End-to-end ms, shared-base quote path**: host writes one 32-byte record per quote, submits, waits for idle, and checks every 32-byte receipt.

Scope: post-admission sBPF execution with live in-shader syscalls and CPI continuation yield/resume. Signature verification, address-lookup-table resolution, fee-payer debit, scheduling and bank-hash accumulation are outside this layer.

The captured DeFi inputs deserve a precise name. The 1,526 `dammHkt7jm…` records are every CPI-free invocation of that program in slot 482,653,434: two instruction kinds, 763 each (discriminators `33c29baf6d82606a` and `686f1f50b14f6dbc`, neither is Anchor's `swap`), about 12,250 CU each. They are called "calls" here, not swaps. The eight `raydium_cpmm.so` records are `swap_base_input` invocations captured without CPI events.

## Design

Under [`gpu/aco_jit/`](../gpu/aco_jit/), no Rust, Lean or Python at compile or dispatch time:

* [`aco_jit.h`](../gpu/aco_jit/aco_jit.h), [`aco_jit.c`](../gpu/aco_jit/aco_jit.c): ELF loader/relocator for sBPF v0..v3, the hot-CFG superblock builder (Tarjan SCCs emitted in reverse post-order so diverged lanes reconverge), and the emitters: Tier-0, Tier-1, the crypto service, the quote I/O kernel.
* [`aco_runtime.glsl`](../gpu/aco_jit/aco_runtime.glsl): the Wave32 runtime every shader includes (three SSBOs: program arena, shared arena, lane arena).
* [`trjitt_gpu_quote.h`](../gpu/aco_jit/trjitt_gpu_quote.h), [`trjitt_gpu_quote.c`](../gpu/aco_jit/trjitt_gpu_quote.c), [`aco_cpi.glsl`](../gpu/aco_jit/aco_cpi.glsl), [`quote_bench.c`](../gpu/aco_jit/quote_bench.c): the quote library, its CPI service and its benchmark. They have [their own document](gpu-quote-library.md); compiled code split over several pipelines, return from Tier-0 to compiled code, general CPIs and the touched-only reset exist there and not in the harness below.
* [`aco_runner.c`](../gpu/aco_jit/aco_runner.c): differential harness and benchmarks. `--suites <letters>` selects suites, `--hybrid` switches Tier-1 to the in-shader cold interpreter, `--hot-budget N` sets the Tier-1 instruction budget, `--compile-only` and `--stat-comp <file.comp>` print the driver's static cost of pipelines without running them.

### Tiers and the dispatch chain

A Tier-1 shader is **slim** by default: it holds only the compiled superblocks and the syscall engine. It has no interpreter and no SHA-256 or curve code. A lane that reaches code outside the compiled set parks at `ACO_STATUS_YIELD_COLD`; one that reaches `sol_sha256`, `sol_create_program_address` or `sol_try_find_program_address` parks at `ACO_STATUS_YIELD_CRYPTO`. The batch's command buffer then runs, with no host round-trip:

```
Tier-1  ->  crypto service  ->  Tier-1 (resume)  ->  Tier-0 (resume)  ->  crypto service  ->  Tier-0 (resume)
```

with the crypto stages only for programs that import those syscalls. A resume dispatch runs exactly the lanes parked at `YIELD_COLD`; a service picks up the lanes parked at its own code and moves them to `YIELD_COLD` when its effects are applied. (In `0b14ebd` a resume dispatch ran every lane with any yield code, so chaining dispatches would have resumed a lane past a syscall nobody had serviced.) A stage with nothing to do costs one status load per lane. If a program needs more rounds than the static chain has, the lanes stay parked, the host sees them in the readback and submits drain rounds until none remain; the harness counts those in the timing.

`--hybrid` compiles the interpreter into the Tier-1 shader instead (`inline_cold_interp = 1`). It costs 22 KB of code and takes the shader from 64 to 80 VGPRs up to 96, and it is the better choice only for kernels so short that one extra dispatch shows: `spl_token.so` at 4,096 lanes ran 0.0152 ms hybrid against 0.0176 ms slim. On the DeFi contracts slim was faster (`dammHkt7jm` 23.4 against 28.0 ms, `raydium_cpmm.so` 23.8 against 26.9 ms at 16,384 lanes).

The **crypto service** is one program-independent pipeline with the same dispatch shape as the tiers (one lane per thread). It is the only shader that carries SHA-256 and the Ed25519 on-curve test, so the 192 VGPRs they need (5 waves per SIMD) no longer set the occupancy of every shader of a program that derives one PDA.

### Memory in the hot tier

A superblock resolves each base pointer it uses once, for the byte span its accesses through that pointer cover (a *window*, at most 96 bytes), and then reads and writes words of the lane arena directly. Everything the fast path cannot prove leaves through the exact resolver in Tier-0.

* **Straight-line resolvers.** The resolver is descriptor loads, a mask of range/alignment/permission tests and one select, with no branches. The branchy version it replaces, inlined at every access, was what took `cpi_router.so` from 94 to 166 VGPRs and `spl_token_2022.so` to 192.
* **Two descriptors per 2 KiB page.** The loader lays an account's writable 96-byte header next to its data. With one descriptor per page (as in `0b14ebd`) every page holding both was unmapped in the fast path, which is every read-only account in the captured records.
* **Phase-aligned backing.** Word 0 of a segment's backing holds absolute bytes `[start & ~3, (start & ~3) + 4)`, so the low two bits of a guest address are its byte position inside a word wherever the segment starts. Captured segments start at offsets such as 11,462 while the program's fields are aligned in absolute terms; with alignment judged relative to the segment start, aligned 8-byte reads missed.
* **Unaligned members.** A window starts on a word and assumes its base value is word-aligned, so each member has a compile-time position: word-aligned members are direct loads, the others shift and merge the two or three words they touch (the instruction's amount at `ix_data + 1` is read this way). When the seed profile saw a member at an address that assumption excludes, or when all members are 1 or 2 bytes wide, the window takes the base's position at run time instead. `aco_profile_t.addr_phase_mask` carries that observation.
* **Bounds.** Range tests are written as `span <= len && rel <= len - span`. The `0b14ebd` fast path tested `rel + size > len` in 32 bits, which wraps for an address just below a segment or above the stack and then indexes outside the lane.

Stack slots at a constant offset from `r10` (and from registers tracked as `r10 + k` inside a superblock) are lowered to direct lane words; loads of constant addresses in program rodata are folded at emit time.

### Syscall engine

One streaming loop serves `sol_memcpy_`, `sol_memmove_`, `sol_memset_`, `sol_memcmp_`, logging, the Clock and Rent sysvars and return data, with a single call site of the exact resolver. Each of its 1 to 3 steps derives its parameters from `(syscall id, step, r1..r4)` when it starts. Holding three steps' descriptors in registers across the loop made the engine the peak register demand of every shader that includes it (28 of Tier-0's 106 VGPRs).

### Crypto service arithmetic

The on-curve test computes the Legendre symbol of `(y^2 - 1)(d y^2 + 1)` as a power `2^254 - 10`. It now uses the standard `2^252 - 3` addition chain followed by two squarings and one multiply (269 field multiplications instead of about 507), and the field multiply is 225 fixed 32x32->64 partial products instead of a loop that indexed both operands at run time. Both were checked on the host against big-integer arithmetic before use, and on the device through the captured `sol_try_find_program_address` results.

### Shared-base quote path

A quote is one call against a template uploaded once, so no lane arena crosses the bus. This path became the library described in [gpu-quote-library.md](gpu-quote-library.md), which replaced the zero-fill measured under "End to end" below with a reset of only the touched memory.

## Code size and register demand

`RADV_DEBUG=shaderstats`, shader cache disabled, same card. "Cold ACO ms" is the fastest of the session's uncached pipeline builds (they varied up to 4x with host load). Spilled VGPRs and scratch size are 0 for every pipeline in both columns.

| Pipeline | Hot fns / sbs / insns | Code B before -> now | B per hot insn | VGPRs (pre-sched) before -> now | Waves / SIMD | Cold ACO ms before -> now |
|---|---|---:|---:|---|---:|---:|
| Tier-0 interpreter | — | 47,728 -> 22,528 | — | 96 (91) -> 96 (88) | 10 -> 10 | 233 -> 83 |
| Tier-0 with COW slabs | — | 64,516 -> 24,192 | — | 96 (92) -> 96 (89) | 10 -> 10 | 412 -> 92 |
| Tier-0 for `raydium_cpmm.so` | — | 96,844 -> 22,528 (shared Tier-0) | — | 256 (226) -> 96 (88) | 4 -> 10 | 673 -> shared |
| `spl_token.so` Tier-1 | 1 / 5 / 105 | 72,748 -> 20,976 | 693 -> 200 | 112 (96) -> 64 (62) | 9 -> 16 | 342 -> 86 |
| `spl_token_2022.so` Tier-1 | 40 / 278 / 1,648 | 310,328 -> 194,704 | 188 -> 118 | 112 (96) -> 80 (77) | 9 -> 12 | 3,600 -> 1,880 |
| `dammHkt7jm` Tier-1 | 30 / 158 / 1,024 -> 22 / 186 / 1,024 | 262,008 -> 162,500 | 256 -> 159 | 112 (97) -> 80 (78) | 9 -> 12 | 5,214 -> 1,303 |
| `raydium_cpmm.so` Tier-1 | 27 / 116 / 1,024 -> 23 / 192 / 1,024 | 217,888 -> 129,152 | 213 -> 126 | 256 (231) -> 80 (77) | 4 -> 12 | 10,184 -> 1,036 |
| `raydium_cpmm.so` Tier-1, budget 4,096 | 68 / 551 / 4,096 | — -> 464,344 | 113 | — -> 96 (81) | 10 | — -> 21,025 |
| `cpi_router.so` Tier-1 | 3 / 98 / 512 | 177,376 -> 81,852 | 346 -> 160 | 256 (231) -> 80 (77) | 4 -> 12 | 1,414 -> 442 |
| Crypto service | — | (inlined) -> 50,020 | — | — -> 192 (178) | 5 | — -> 220 |
| Quote I/O kernel | — | — -> 872 | — | — -> 16 (14) | 16 | — -> 2.4 |

Hybrid Tier-1 for comparison: `spl_token.so` 43,220 B / 96 VGPRs / 10 waves, `spl_token_2022.so` 239,236 B / 96 / 10, `dammHkt7jm` 186,612 B / 112 / 9, `raydium_cpmm.so` 110,868 B / 96 / 10.

Only `spl_token.so`'s Tier-1 and the service kernels are under the 32 KiB L1 instruction cache of a work-group processor; the larger hot sets are 118 to 159 bytes per hot instruction. Compile time is superlinear in the size of the one hot function: 1,024 instructions build in 1.0 to 1.3 s, 4,096 in 21 to 61 s.

## Kernel throughput

Measured before stores were marked for the quote library's reset; [that costs](gpu-quote-library.md#how-a-batch-runs) these kernels roughly 4 to 12%, and SPL Token at 16,384 lanes more.

Full-arena path, Tier-1 slim with its chained Tier-0 fallback. "Before" is `0b14ebd` re-measured in the same session. GCU/s is consumed guest compute units per second of median kernel time.

| Contract | Lanes | Tier-0 ms before -> now | Tier-1 ms before -> now | Tier-1 GCU/s now (best rep) | Tier-1 rate now | 1T CPU ms | 8T CPU ms |
|---|---:|---:|---:|---:|---:|---:|---:|
| `spl_token.so` | 4,096 | 0.0944 -> 0.1007 | 0.0278 -> 0.0176 | 24.4 (25.1) | 232 Mtx/s | 3.81 | 1.03 |
| `spl_token.so` | 16,384 | 0.1367 -> 0.1416 | 0.0496 -> 0.0438 | 39.2 (40.0) | 374 Mtx/s | 15.6 | 3.75 |
| `spl_token.so` | 65,536 | 0.4148 -> 0.4766 | 0.2228 -> 0.1823 | 37.8 (39.5) | 360 Mtx/s | 61.0 | 16.0 |
| `spl_token.so` | 262,144 | 3.1012 -> 1.8480 | 2.1626 -> 1.7159 | 16.0 (45.7) | 153 Mtx/s | — | — |
| `spl_token_2022.so` (fee) | 4,096 | 2.2899 -> 2.3182 | 0.6342 -> 0.4416 | 32.8 (33.1) | 9.28 Mtx/s | 12.8 | 3.61 |
| `spl_token_2022.so` (fee) | 16,384 | 3.2074 -> 4.3548 | 1.0271 -> 1.7068 | 34.0 (79.0) | 9.60 Mtx/s | 56.2 | 15.7 |
| `spl_token_2022.so` (fee) | 65,536 | 11.5500 -> 12.7662 | 4.2496 -> 5.6797 | 40.9 (83.4) | 11.5 Mtx/s | 257 | 61.9 |
| `spl_token_2022.so` (fee) | 262,144 | 46.2691 -> 53.5397 | 14.1949 -> 23.3922 | 39.7 (42.3) | 11.2 Mtx/s | — | — |
| `dammHkt7jm` (slot as captured) | 1,526 | 19.73 -> 17.65 | 24.32 -> 16.56 | 1.13 (1.13) | 92.1 k calls/s | 103 | 47.0 |
| `dammHkt7jm` | 4,096 | 21.03 -> 19.07 | 25.77 -> 18.83 | 2.67 (2.79) | 218 k calls/s | 274 | 78.5 |
| `dammHkt7jm` | 16,384 | 29.06 -> 24.64 | 36.56 -> 23.43 | 8.57 (8.58) | 699 k calls/s | 800 | 226 |
| `dammHkt7jm` | 65,536 | 116.57 -> 98.61 | 147.06 -> 93.82 | 8.56 (8.58) | 699 k calls/s | — | — |
| `raydium_cpmm.so` | 4,096 | 46.07 -> 15.60 | 46.64 -> 13.41 | 6.99 (6.99) | 305 k calls/s | 256 | 352 |
| `raydium_cpmm.so` | 16,384 | 101.25 -> 26.60 | 103.66 -> 23.76 | 15.8 (15.8) | 690 k calls/s | — | — |
| `raydium_cpmm.so`, budget 4,096 | 16,384 | — | — -> 17.85 | 21.0 (21.2) | 918 k calls/s | — | — |

Reading the table:

* **Where it is slower.** `spl_token_2022.so` medians at 16,384 lanes and above are worse than `0b14ebd`'s on both tiers (Tier-1 1.71 against 1.03 ms, 5.68 against 4.25, 23.4 against 14.2; Tier-0 4.35 against 3.21) while the best Tier-1 reps are better (0.73 ms, 2.78 ms). These are the bimodal rows described under the measurement boundary. On the quote path the same Tier-1 chain executes 16,384 of these calls in 0.49 ms (118 GCU/s), and hybrid Tier-1 measured 0.60 and 0.75 ms on the full-arena path in two runs. The CPU columns were taken under the same load and are indicative only (the 8-thread `raydium_cpmm.so` figure is slower than the 1-thread one).
* **`spl_token.so` and `spl_token_2022.so`** now complete entirely in the hot shader: with the Tier-1 pipeline alone, no lane parks. In the first working build of the slim design every lane of both programs left the hot path at one instruction, an unaligned 8-byte load of the instruction's amount.
* **`raydium_cpmm.so`** is 4.4x faster at 16,384 lanes with the default budget and 5.8x with 4,096 instructions compiled, almost all of it from the crypto service arithmetic. With the default budget every lane still leaves the 1,024-instruction hot set once (at slot 5,947, a function outside the budget); with 4,096 instructions no lane parks cold.
* **`dammHkt7jm`**: Tier-1 no longer loses to Tier-0, and is 1.56x faster than the old Tier-1, but it is only 5% ahead of Tier-0. Every lane leaves the hot set at one of two function entries (slots 88,377 and 91,622, one per instruction kind) and finishes in the interpreter; a 4,096-instruction budget did not include them either and took 61 s to build. Covering this program needs the hot set split across pipelines so compile time stays linear, which is not done.

## End to end

These are the measurements of the first quote path, which zero-filled every lane. The library's numbers are in [gpu-quote-library.md](gpu-quote-library.md).

Same batches, Tier-1, measured from the caller's inputs to the caller's results. Every receipt of every quote batch is checked against the host reference VM, and the first and last batch of each run also read the whole lane arena back (outside the timed section) and check every writable byte.

| Contract | Lanes | Lane state | Full-arena path ms (rate) | Quote path ms (rate) | Speedup | Quote path: device ms (zero + init / execute) |
|---|---:|---:|---:|---:|---:|---|
| `spl_token.so` | 4,096 | 13,664 B | 13.8 to 33.9 (121 to 296 k/s) | 0.19 to 0.48 (8.5 to 21.8 M/s) | 71x to 96x | 0.106 to 0.117 (0.09 to 0.10 / 0.015 to 0.018) |
| `spl_token.so` | 16,384 | 13,664 B | 47.5 to 116 (141 to 345 k/s) | 1.09 to 1.37 (12.0 to 15.1 M/s) | 44x to 91x | 0.75 to 0.80 (0.73 to 0.78 / 0.020) |
| `spl_token.so` | 65,536 | 13,664 B | 220 to 476 (138 to 298 k/s) | 4.30 to 5.07 (12.9 to 15.2 M/s) | 86x to 94x | 3.17 to 3.27 (3.1 to 3.2 / 0.05) |
| `spl_token_2022.so` (fee) | 4,096 | 67,552 B | 76.8 to 123 (33 to 53 k/s) | 1.47 to 1.57 (2.6 to 2.8 M/s) | 51x to 79x | 1.22 (0.86 / 0.36) |
| `spl_token_2022.so` (fee) | 16,384 | 67,552 B | 310 to 469 (35 to 53 k/s) | 4.66 to 4.88 (3.4 to 3.5 M/s) | 67x to 98x | 4.15 (3.65 / 0.49) |
| `dammHkt7jm` | 4,096 | 145,920 B | 247 to 305 (13.4 to 16.6 k/s) | 19.4 (211 k/s) | 14x to 16x | 19.0 (2.13 / 16.9) |
| `dammHkt7jm` | 16,384 | 145,920 B | 653 to 1,319 (12.4 to 25.1 k/s) | 31.7 to 32.0 (511 to 517 k/s) | 29x to 42x | 31.1 (8.37 / 22.7) |
| `raydium_cpmm.so` | 4,096 | 140,720 B | 162 to 275 (14.9 to 25.3 k/s) | 15.4 (265 k/s) | 17.8x | 15.0 (1.90 / 13.1) |
| `raydium_cpmm.so` | 16,384 | 140,720 B | 746 to 1,130 (14.5 to 22.0 k/s) | 31.4 (522 k/s) | 36.0x | 30.5 (7.54 / 23.0) |

Ranges are the spread over two or three runs under different host load; single values were run once; speedups pair a full-arena run with the quote run that followed it. The token quotes patch the transfer amount into one of 16 account-set templates (256 template/amount pairs, each with its own host-computed expected receipt); the DeFi quotes run captured calls as templates with no patch.

On the full-arena path a batch moves 13.7 to 146 KB per lane in each direction; for `spl_token.so` at 16,384 lanes that is 12.7 ms of packing and 57.8 ms of submit-to-idle around a 0.044 ms kernel. On the quote path the remaining cost for the token programs is the device-side zero-fill of each lane's stack and heap: 0.73 of 0.75 ms for `spl_token.so`, 3.65 of 4.15 ms for `spl_token_2022.so`. A reset that clears only what the previous call touched is the next step and is not implemented. `spl_token_2022.so` at 65,536 lanes does not fit one storage buffer (4.4 GB of lane state) and is skipped on the quote path.

## CPI, cold paths and the 24-block span

**Two-hop CPI** (`cpi_router.so` calls `spl_token.so`, then `spl_token_2022.so` with fee withholding; three VM invocations and 6,163 CU per transaction, all inside one command buffer, every lane's four balances and the withheld fee checked):

| Transactions | Tier-0 ms before -> now | Tier-1 ms before -> now | Tier-1 now |
|---:|---:|---:|---|
| 4,096 | 2.93 -> 2.97 | 1.139 -> 0.818 | 5.0 M tx/s, 30.9 GCU/s |
| 16,384 | 4.28 -> 4.21 | 2.086 -> 1.317 | 12.4 M tx/s, 76.7 GCU/s |
| 65,536 | 13.03 -> 12.96 | 6.973 -> 4.739 | 13.8 M tx/s, 85.3 GCU/s |

That bridge shader was written for this router's account layout and is gone; the table is its record. CPIs now go through the general service in [gpu-quote-library.md](gpu-quote-library.md).

**Cold paths** (4,096 lanes against a `spl_token_2022.so` shader compiled only from fee-transfer profiles: uncompiled instruction tags, error branches taken mid-superblock, CU budgets that run out mid-superblock): 0 mismatches. The batch takes 1.98 ms slim (the cold lanes finish in the chained Tier-0) and 1.47 ms hybrid, against 1.60 ms at `0b14ebd`. Host yield/resume (`ACO_DISPATCH_FLAG_YIELD_ON_COLD`, 224 of 256 lanes yield and resume on Tier-0 bit-exact) and the return-data suite (1,024-byte maximum, truncation, zero capacity, overflow abort, overlap fault, `100 + len / 250` CU) pass on both tiers.

**24-block span** (78,464 calls, 400,305,792 CU, `spl_token_2022.so`, `raydium_cpmm.so` and `dammHkt7jm` deployed cold at blocks 4, 9 and 14):

| Policy | GPU kernel sum ms, at `0b14ebd` -> now | Block p50 ms now |
|---|---:|---:|
| Tier-0 only | 864 -> 455 | 18.5 |
| Tier-0, promoted to Tier-1 by a background thread | 886 -> 368 | 14.2 |
| Tier-1 warm from the start | 890 -> 350 | 12.6 |

The "before" column is the figure documented at `0b14ebd`. Tier-0's own gain is the crypto service; the tiered policies were slower than Tier-0 before and are faster now. Newly deployed programs run on Tier-0 in their first block with no foreground compile and were promoted one or two blocks later (background builds of 180 to 330 ms in this run).

## Limits

* In this harness, coverage is whatever the seed profile and the instruction budget select, a lane that leaves the hot set in slim mode finishes in the interpreter, and there is one hot function per program. The library lifts all three.
* ACO build time grows faster than linearly with the size of a shader, and no hot set above about 130 instructions fits the L1 instruction cache.
* Windows are capped at 96 bytes and resolved per superblock. A window that spans two mapped segments misses as a whole.
* Writes to COW slab accounts always leave the hot tier.
* A lane that outgrows its stack, frame, heap or overlay capacity, or calls a syscall no stage implements, ends as `ACO_STATUS_NEEDS_CPU` (244). It used to be reported as the guest's own access violation or abort.
* Tests run sBPF v0 programs; the v1..v3 lowering paths are not exercised by this harness.

## Reproduction

Linux, Vulkan 1.3 with Mesa RADV, `glslangValidator`, `spirv-val`, OpenSSL, a C17 compiler:

```bash
cd gpu/aco_jit
CORPUS_DIR=/path/to/corpus/mainnet \
RECORDS_DIR=/path/to/slot482653434/records \
FIXTURES_DIR=/path/to/swap/fixtures \
ROUTER_ELF=/path/to/cpi_router.so \
TRJITT_LIB=/path/to/libleansvm_jit.so \
VK_DRIVER_FILES=/usr/share/vulkan/icd.d/radeon_icd.x86_64.json \
./build_and_bench.sh

# one suite, with the driver's per-pipeline statistics in the [COMPILE] lines
RADV_DEBUG=shaderstats MESA_SHADER_CACHE_DISABLE=true \
  ./build/aco_runner --include . --corpus ... --records ... --suites t --max-lanes 16384
```

Suite letters: `t` spl_token, `f` spl_token_2022 fee transfers, `d` dammHkt7jm, `p` raydium_cpmm, `k` cold paths / yield / return data, `s` 24-block span (`--span-policy 0|1|2` for one of its three policies). The emitted SPIR-V modules pass `spirv-val --target-env vulkan1.2`.
