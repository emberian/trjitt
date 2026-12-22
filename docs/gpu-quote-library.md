# libtrjitt_gpu_quote: bulk sBPF quotes on a Vulkan GPU

A quote runs one call (a program, its accounts, its instruction data) with up to 16 bytes of its input replaced, and returns a 64-byte receipt. The library runs thousands of them per batch on a Vulkan 1.3 GPU, including the CPIs they make into other programs. It is C17, exports only the functions in [`trjitt_gpu_quote.h`](../gpu/aco_jit/trjitt_gpu_quote.h), and never exits, aborts or prints.

16,384 quotes per batch on a Radeon RX 6750 XT, every receipt of every batch checked, 0 mismatches:

| Call | Host-to-host ms | Rate | Before |
|---|---:|---:|---|
| Whirlpool swap, 2 CPIs, PDA signer | 27.4 | 597 k/s | 52.2 k/s (interpreter megakernel, same session; 65.4 k/s documented) |
| Whirlpool swap with a Token-2022 transfer fee, 3 CPIs | 34.7 | 472 k/s | 52.6 k/s (same session; 62.5 k/s documented) |
| PumpSwap swap, 7 CPIs | 100.5 | 163 k/s | not measured in bulk |
| `cpi_router`, 2 CPIs | 3.77 | 4.34 M/s | see below |
| `dammHkt7jm` | 11.8 | 1.38 M/s | 31.7 to 32.0 ms |
| `raydium_cpmm`, PDA search | 16.0 | 1.02 M/s | 31.4 ms |
| Token-2022 `TransferChecked` with fee | 1.93 | 8.5 M/s | 4.66 to 4.88 ms |
| SPL Token `TransferChecked` | 0.71 | 23.2 M/s | 1.09 to 1.37 ms |

"Before" for the last four is the first quote path in [rdna2-aco-jit.md](rdna2-aco-jit.md).

## Use

```c
trjitt_gpu_quote_options_t o = {.shader_dir = "gpu/aco_jit", .pipeline_cache = "/var/cache/quotes.bin", .call_levels = 2};
trjitt_gpu_quote_open(&o, &q);
trjitt_gpu_quote_add_program(q, elf, elf_len, program_id, &prog);       /* and every program it can call */
trjitt_gpu_quote_prepare_template(q, &(trjitt_gpu_template_t){.program = prog, .accounts = ..., .data = ...}, &tmpl);
trjitt_gpu_quote_set_probes(q, tmpl, offsets);                          /* four u64s to report, e.g. balances */
trjitt_gpu_quote_compile(q, sample, n_sample, NULL);                    /* optional: same results, faster */
trjitt_gpu_quote_submit(q, quotes, n, receipts, &stats);
```

`build_and_bench.sh` builds `build/libtrjitt_gpu_quote.so` and `.a`. The Vulkan loader is opened when a context is, so nothing links it: without Vulkan, `open` returns an error that says so. At run time the library needs the two `.glsl` files and `glslangValidator` (14.3 and 16.6 were used). It also builds with clang on Windows; [platform.h](../gpu/aco_jit/platform.h) holds what differs.

`trjitt_gpu_quote_new_slot` replaces the Clock and Rent sysvars and drops all templates; programs and pipelines stay. [Gear 3](provider-simulation-engine.md#gear-3-the-gpu) of the simulation engine drives the library this way and finishes on the CPU what the GPU declines.

A receipt holds the status, remaining compute units, `r0`, the four probes, and the length and first 8 bytes of the return data. Status 0 is success and 1 to 10 are the guest's own failures. **`TRJITT_GPU_NEEDS_CPU` (244) means the device cannot run this call exactly**, and the caller should rerun it on a CPU engine. It covers a stack, frame, heap or overlay capacity that ran out, an account growing in place, a syscall or native program the device lacks, and any CPI or account change the service cannot prove legal.

## How a batch runs

```
arguments in -> build lanes -> R x (scheduler -> every stage at once, indirect) -> receipts out
```

Lanes are 32-wide groups with their memory interleaved. A lane waits for exactly one stage: the interpreter, one of the compiled pipelines, the crypto service or the CPI service. The scheduler lists, per stage, the groups that hold a lane waiting for it, and the stages are dispatched indirectly from those lists. A finished group costs nothing, and all stages of a round run concurrently. If lanes remain after R rounds the host submits more.

**Reset.** Every store into a lane's stack or heap marks a chunk in a mask kept with the lane (64 bits for the stack, 32 for the heap). The next batch zeroes exactly the marked chunks. Compiled code marks the `r10`-relative stores of a superblock as one range.

| | Stack and heap per lane | Cleared per lane | Reset and lane build, 16,384 lanes | Zero-fill and lane build before |
|---|---:|---:|---:|---:|
| SPL Token | 45,056 B | 256 B | 0.065 ms | 0.73 to 0.78 ms (12,288 B) |
| Token-2022 with fee | 65,536 B | 10,240 B | 0.72 ms | 3.65 ms |
| `raydium_cpmm` | 131,072 B | 36,864 B | 3.05 ms | 7.54 ms |
| `dammHkt7jm` | 131,072 B | 40,960 B | 3.21 ms | 8.37 ms |

Marking is not free. In the full-arena harness, which never resets on the device, one alternated run of old and new builds put compiled token kernels 11 to 12% slower at 4,096 lanes, SPL Token at 16,384 lanes at 0.064 ms against 0.044, `raydium_cpmm` 4% slower and the interpreter 4 to 12% slower. The quote path gets that back many times over.

**Compiled stages.** `trjitt_gpu_quote_compile` runs sample quotes on a recording interpreter, follows the recorded execution, and cuts the code it visits into pipelines of at most 512 instructions. Code that several pipelines need is put in each. Each slot a pipeline can be entered at carries that pipeline's number in its pre-decoded instruction, which the interpreter loads anyway, so checking for a way back into compiled code costs it no extra load. Quotes are placed on lanes in order of program, instruction tag and template, so that groups share a path; receipts come back in the caller's order.

**One round, one owner.** The stages of a round are not ordered among each other. A lane's status, next stage and the round that wrote them share one header word, and no stage takes a lane written in the current round. Before commit `c009a8e` the three were separate, and a stage could pick up a lane whose registers were still on their way: with 4,096 different amounts of one Meteora swap, 4 to 18 receipts per batch were wrong or needlessly declined. Batches of equal or nearly equal calls hid it.

**Later instructions of the transaction.** `then` in a template lists the top-level calls that follow. When a call returns 0 the next one starts in the lane above, on the units that are left, at stack height 1. The root lane keeps every account the later calls need. The last call may close accounts of its own program: no lamports, no data, owned by System, lamports conserved. That covers the `CloseAccount` that unwraps SOL after a swap.

**CPIs.** A callee runs in the lane one call level above its caller's and is an ordinary lane to every stage. Its input layout depends only on the caller's layout, the callee, the data length and the account metas. The host builds each distinct layout once, on first sight, with the list of words to move. After that the device matches the call against the layouts it has, checks it, and copies. Both `sol_invoke_signed_c` and `sol_invoke_signed_rust` are supported, with up to four PDA signers and the CPI's exact unit cost. The service checks privileges, that each `AccountInfo` points at the serialized account, that owners and lengths are unchanged, and that lamports balance. System transfers are handled in place; other native programs are `NEEDS_CPU`.

## Interpreter against compiled

Device time for 16,384 lanes, reset and lane build included:

| | Stages | Rounds | Interpreter ms | Compiled ms | |
|---|---:|---:|---:|---:|---:|
| `dammHkt7jm`, 64 captured calls | 23 | 32 | 17.6 | 10.8 | 1.63x |
| `raydium_cpmm` | 16 | 19 | 29.6 | 14.9 | 1.99x |
| Whirlpool | 38 | 68 | 53.3 | 25.2 | 2.12x |
| Whirlpool with fee | 45 | 91 | 63.4 | 31.3 | 2.03x |
| PumpSwap | 42 | 130 | 131.8 | 96.4 | 1.37x |
| `cpi_router` | 6 | 12 | 5.30 | 3.13 | 1.69x |
| Token-2022 with fee | 4 | 4 | 4.06 | 1.22 | 3.33x |
| SPL Token | 1 | 1 | 0.290 | 0.124 | 2.34x |

`dammHkt7jm` was the case that motivated the split. With one compiled function its lanes left at slots 88,377 and 91,622 and finished in the interpreter: 23.4 ms of execution for 16,384 lanes, 8.6 billion compute units per second. Execution alone now takes 7.6 ms, or 26 billion. All 1,526 calls captured in the slot take 6.2 ms as one batch, reset included, against 16.6 ms of execution before.

The two-CPI router is slower than the bridge written for that one program was: 3.13 ms with reset and lane build, against 1.32 ms of execution alone.

## NVIDIA GeForce RTX 3080

The same library at commit `b86b2a4`, 16,384 quotes per batch, medians of 9 batches after a warm-up, every receipt checked, 0 mismatches:

| Call | Host-to-host ms | Rate | Device ms, interpreter | Device ms, compiled |
|---|---:|---:|---:|---:|
| PumpSwap swap, 7 CPIs, distinct amounts | 23.2 | 705 k/s | 38.8 | 18.4 |
| Pump.fun bonding curve, distinct amounts | 14.5 | 1.13 M/s | 21.6 | 9.9 |
| Whirlpool swap, distinct amounts | 18.3 | 897 k/s | 31.6 | 14.7 |
| Whirlpool with fee, distinct amounts | 23.4 | 702 k/s | 38.4 | 18.5 |
| `dammHkt7jm`, 64 captured calls | 10.6 | 1.55 M/s | 25.5 (unsteady: 12 to 33 across sessions) | 7.3 |
| `raydium_cpmm`, PDA search | 7.6 | 2.17 M/s | 13.4 | 4.9 |
| Token-2022 `TransferChecked` with fee | 3.6 | 4.61 M/s | 3.2 | 1.48 |
| SPL Token `TransferChecked` | 2.9 | 5.71 M/s | 0.85 | 0.78 |

Ampere, native `Warp32`, driver 610.88 (Vulkan 1.4) on Windows 11, i7-10700KF, a desktop in use with 2% to 25% background load. All suites pass, among them every byte the 1,526 captured `dammHkt7jm` calls could write. The receipts of all 108,224 quotes that [Gear 3](provider-simulation-engine.md#gear-3-the-gpu) submits for the mainnet DeFi fixtures are those of the Radeon: all 64 bytes, and for the 9,080 calls both devices decline, that they do.

Small calls gain least here: for the token rows most of the host-to-host time is outside the device, and building the lanes is most of what is inside it. A first compile is slower than on Mesa, 72 to 153 s per DeFi program with seven compiling at once; from the pipeline cache it takes 4 to 17 s.

Two defects showed on this GPU first or only: push constants set for the wrong shader stage, which Mesa ignores and this driver does not (every receipt read zero), and temporary shader files that sometimes could not be opened right after they were written (the source goes through a pipe now). The Khronos validation layer names the first one on any vendor's driver.

## Checks

* `dammHkt7jm`: all 1,526 CPI-free calls captured in slot 482,653,434, on both tiers. Status, units and `r0` match, and so do all 946,043,700 bytes the calls could write. `raydium_cpmm`: the same for its 8 captured calls.
* Whirlpool: 16,384 different amounts against a CPU reference per amount (units and four balances per quote), and every byte of all 17 accounts on the first 128. The fee version is a counterfactual: the captured mint and accounts with a transfer-fee extension added.
* PumpSwap: one captured swap, repeated. Units and probed balances on every lane, all 26 accounts byte for byte on 128.
* Token sweeps and the router are checked against the transfer and fee arithmetic, and compiled runs must use exactly the units of interpreted ones.
* Reset: 196,608 stores at random stack and heap addresses over 48 batches each found zero first. After every suite the reset ran once more and no lane held a non-zero stack or heap word.
* Later top-level calls: what the second inherits from the first, failure of either, and five ways of closing an account of which only the right one is accepted.
* Refusals: a payer that did not sign, a receiver the caller cannot write, an `AccountInfo` with a moved pointer, an overdrawn System transfer, callee failure, no call level left, callee program missing, a created lamport, stores beyond the lane's capacity against stores beyond the guest's, call depth checked before a bad `callx` target, and `callx` to an unaligned address.

## Limits

* **A first compile is slow.** Uncached, the driver took 19 to 52 s for the four DeFi programs and 5.5 s for Token-2022 on a loaded machine, and single 512-instruction stages took several seconds of it. With the pipeline cache file the same builds take 0.1 to 3 s. Quotes run interpreted until a compile finishes, but the call itself blocks.
* Driver build time grew roughly with the 1.75th power of stage size, which is why stages are small.
* PumpSwap gains least from compiling. It needs 130 rounds, more than one command buffer holds, so each batch takes several submissions.
* Writable accounts above 16 KiB live in overlay lines: stores to them always run interpreted, and passing one to a CPI is `NEEDS_CPU`.
* A CPI that changes an account's length or owner (creating or closing one) is `NEEDS_CPU`. Closing works in the last top-level instruction only.
* All programs tested are sBPF v0. Two GPUs were measured, one AMD and one NVIDIA.
* GLSL includes are looked up in the working directory before `shader_dir`. Do not run from a directory that holds other copies of the shader files.

## Measurement

Radeon RX 6750 XT, Mesa RADV 24.2.8, medians of 5 or 7 batches after a warm-up, pipelines from the cache file, nothing else on the GPU. The host had a load average of 21 to 24 on 24 threads, which affects host-to-host times and build times. Device times are GPU timestamps around the whole batch.

```bash
cd gpu/aco_jit
BUILD_ONLY=1 ./build_and_bench.sh
./build/quote_bench --corpus ... --records ... --fixtures ... --router ... --pipeline-cache build/pipelines.bin --suites w
```

Suites: `h` limits, `t` SPL Token, `f` Token-2022, `d`/`D` dammHkt7jm (timed / every byte), `p`/`P` raydium_cpmm, `c` router, `w` Whirlpool, `x` Whirlpool with fee, `a` PumpSwap. The swap fixtures come from `gpu/elf_megakernel/capture.py`.
