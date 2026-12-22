# libtrjitt_gpu_quote: bulk sBPF quotes on a Vulkan GPU

A quote runs one call (a program, its accounts, its instruction data) with up to 16 bytes of its input replaced, and returns a 64-byte receipt. The library runs thousands of them per batch on a Vulkan 1.3 GPU, including the CPIs they make into other programs. It is C17, exports only the functions in [`trjitt_gpu_quote.h`](../gpu/aco_jit/trjitt_gpu_quote.h), and never exits, aborts or prints.

16,384 quotes per batch on a Radeon RX 6750 XT, every receipt of every batch checked, 0 mismatches. The swaps carry 16,384 different amounts, each checked against a LiteSVM result for that amount:

| Call | Host-to-host ms | Rate | At commit `52e48fc` |
|---|---:|---:|---|
| PumpSwap swap, 7 CPIs | 20.0 | 820 k/s | 100.5 ms, 163 k/s |
| Pump.fun bonding-curve buy, 2 CPIs | 10.8 | 1.52 M/s | not run |
| Whirlpool swap, 2 CPIs, PDA signer | 15.8 | 1.04 M/s | 27.4 ms, 597 k/s |
| Whirlpool swap with a Token-2022 transfer fee, 3 CPIs | 20.0 | 817 k/s | 34.7 ms, 472 k/s |
| `cpi_router`, 2 CPIs | 2.73 | 6.0 M/s | 3.77 ms |
| `dammHkt7jm` | 7.87 | 2.08 M/s | 11.8 ms |
| `raydium_cpmm`, PDA search | 6.37 | 2.57 M/s | 16.0 ms |
| Token-2022 `TransferChecked` with fee | 2.33 | 7.0 M/s | 1.93 ms |
| SPL Token `TransferChecked` | 1.78 | 9.2 M/s | 0.71 ms |

The two token rows are slower host to host than before. Their device time is 1.16 ms (was 1.22) and 0.18 ms (was 0.12): what a batch costs before any lane runs grew by about 0.06 ms, and the host had a load average of 185 on 24 threads during this pass, against 21 to 24 then.

PumpSwap was the target of this round of work: 1 M swaps/s host to host. It is at 820 k/s. Batches of 65,536 in three lane buffers run at the same rate (814 k/s for PumpSwap, 1.41 M/s for Pump.fun), so what is left is the work per lane, not the batch size: see [Where the time goes](#where-the-time-goes).

## Long submissions

A submission larger than one batch keeps two command buffers in flight: while the device runs one batch, the host delivers the receipts of the one before and stages the one after. They share the lane memory, so the device still runs them in turn. A batch that leaves lanes open, asks for a callee layout or posts a program address stops the stream and is run again on the one-at-a-time path; a quote has no side effects, so that is exact.

Commit `fe884ce`, 65,536 quotes per submission in batches of 16,384 (SPL Token: 131,072), host to host, 0 mismatches. Load average 115 to 160 on 24 threads.

| Call | One batch | Long submission |
|---|---:|---:|
| SPL Token `TransferChecked` | 15.6 M/s | 12 to 14 M/s |
| Token-2022 `TransferChecked` with fee | 9.1 M/s | 11.9 M/s |
| `cpi_router`, 2 CPIs | 5.9 M/s | 8.0 M/s |
| `raydium_cpmm`, PDA search | 2.54 M/s | 2.79 M/s |
| `dammHkt7jm`, 64 captured calls | 2.22 M/s | 2.57 M/s |
| Pump.fun buy, distinct amounts | 1.60 M/s | 1.72 M/s |
| Whirlpool swap, distinct amounts | 1.11 M/s | 1.18 M/s |
| Whirlpool with fee, distinct amounts | 864 k/s | 890 k/s |
| PumpSwap swap, distinct amounts, 512-instruction stages | 789 k/s | 870 k/s |

The same through the simulation engine's [Gear 3](provider-simulation-engine.md#gear-3-the-gpu), which answers for the whole transaction. 65,536 quotes, each compared with the CPU's result:

| Transaction | Captured amount | Distinct amounts |
|---|---:|---:|
| Raydium CLMM swap (tx356) | 1.31 M/s | 1.30 M/s |
| Meteora DAMM v2 swap, 7 instructions (tx114) | 2.13 M/s | 922 k/s |
| Meteora DLMM swap, 7 instructions (tx165) | 680 k/s | 323 k/s, with the minimum output set to 0 |

Distinct amounts cost Meteora more than half its rate: its arithmetic branches on the amount, and the 32 lanes of a group then take different paths. With the minimum output left in place, all but 127 of the 65,536 smaller DLMM amounts fail the trader's own limit, on both engines.

`dammHkt7jm` calls make no CPI and are not swaps on their own; a transaction in the slot makes eight of them.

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

**Reset.** Every store into a lane's stack or heap marks a chunk in a mask kept with the lane (256 bits for the stack, 32 for the heap). The next batch zeroes exactly the marked chunks, 256 bytes each for a stack of up to 64 KiB. Compiled code knows the offset of every `r10`-relative store and marks the chunks a superblock's stores hit with one constant.

| | Stack and heap per lane | Cleared per lane | Reset and lane build, 16,384 lanes | Zero-fill and lane build before |
|---|---:|---:|---:|---:|
| SPL Token | 45,056 B | 256 B | 0.12 ms | 0.73 to 0.78 ms (12,288 B) |
| Token-2022 with fee | 65,536 B | 5,632 B | 0.32 ms | 3.65 ms |
| `raydium_cpmm` | 131,072 B | 20,992 B | 1.95 ms | 7.54 ms |
| `dammHkt7jm` | 98,304 B | 18,944 B | 1.87 ms | 8.37 ms |
| Whirlpool, 2 CPIs | 98,304 B per level | 22,016 B | 1.98 ms | |
| PumpSwap, 7 CPIs | 98,304 B per level | 28,160 B | 2.05 ms | |

Marking is not free. In the full-arena harness, which never resets on the device, one alternated run of old and new builds put compiled token kernels 11 to 12% slower at 4,096 lanes, SPL Token at 16,384 lanes at 0.064 ms against 0.044, `raydium_cpmm` 4% slower and the interpreter 4 to 12% slower. The quote path gets that back many times over.

**Compiled stages.** `trjitt_gpu_quote_compile` runs sample quotes on a recording interpreter, follows the recorded execution, and cuts the code it visits into pipelines of at most 512 instructions. Code that several pipelines need is put in each. Each slot a pipeline can be entered at carries that pipeline's number in its pre-decoded instruction, which the interpreter loads anyway, so checking for a way back into compiled code costs it no extra load. Quotes are placed on lanes in order of program, instruction tag and template, so that groups share a path; receipts come back in the caller's order.

**Program addresses.** A PumpSwap swap derives 15 program addresses, and each bump tried costs a SHA-256 and a square-root test in GF(2^255 - 19): 2.95 ms per try for 16,384 lanes, 71 of the 94 ms a batch took. The address is a pure function of the program id and the seeds, so the crypto service posts every derivation it completes, and the host keeps it in a table in the SharedArena under its exact key (kind, seed lengths, program id, seed bytes). The syscall engine of every stage looks the key up in place. A hit makes every check and charge of the exact path first (1,500 units per bump down to the stored one, both output pointers resolved) and only then writes; a miss, a budget that runs out inside the search, or an output it cannot resolve as one span goes to the crypto service as before. The CPI service takes signer addresses from the same table. The table holds 2,048 addresses; later ones keep taking the exact path.

**Memory syscalls.** On this device a load waits for the stores issued before it, whatever buffer they are in. A loop that loads a word and stores it therefore costs a memory round trip per word, about 60 ns for a lane group, and a byte loop two or three per byte: a 32-byte `sol_memcmp_` took 7.5 us and a 32-byte `sol_memcpy_` 2.3 us, where eight additions take 0.07. Copies and compares now move eight words per turn with every load ahead of every store, at any alignment of the source (keys inside packed account data are rarely on a word). Compiled stages first try `fastMem()`, which resolves each operand once as a whole span and goes on to the continuation without leaving the hot loop: 0.9 us for the copy, 1.1 us for the compare. `quote_bench --suites L` measures these shapes one at a time.

**One round, one owner.** The stages of a round are not ordered among each other. A lane's status, next stage and the round that wrote them share one header word, and no stage takes a lane written in the current round. Before commit `c009a8e` the three were separate, and a stage could pick up a lane whose registers were still on their way: with 4,096 different amounts of one Meteora swap, 4 to 18 receipts per batch were wrong or needlessly declined. Batches of equal or nearly equal calls hid it.

**Later instructions of the transaction.** `then` in a template lists the top-level calls that follow. When a call returns 0 the next one starts in the lane above, on the units that are left, at stack height 1. The root lane keeps every account the later calls need. The last call may close accounts of its own program: no lamports, no data, owned by System, lamports conserved. That covers the `CloseAccount` that unwraps SOL after a swap.

**Exact accesses.** Compiled code reads and writes through windows it resolves once per base pointer. Some accesses no window serves, above all stores to accounts whose data lives in overlay lines. The recording interpreter asks the window resolvers about each access it makes; one they refuse ends its superblock and goes through a single exact resolver in the same shader. Slots that execution reaches from another stage begin superblocks as well. `dammHkt7jm`, which appends to a 516 KB ring buffer, went from 5.5 interpreter visits per lane to none and from 32 rounds to 17. Making stages larger did not help it: 23, 11 and 6 stages took 3.64, 3.56 and 4.27 ms at 2,048 lanes.

**CPIs.** A callee runs in the lane one call level above its caller's and is an ordinary lane to every stage. Its input layout depends only on the caller's layout, the callee, the data length and the account metas. The host builds each distinct layout once, on first sight, with the list of words to move. After that the device matches the call against the layouts it has, checks it, and copies. Both `sol_invoke_signed_c` and `sol_invoke_signed_rust` are supported, with up to four PDA signers and the CPI's exact unit cost. The service checks privileges, that each `AccountInfo` points at the serialized account, that owners and lengths are unchanged, and that lamports balance. System transfers are handled in place; other native programs are `NEEDS_CPU`. The meta and `AccountInfo` arrays are resolved once each and read in batches, accounts are found by a key prefix kept in the account table, and a layout by a hash of its signature: a call into a 26-account caller took 0.25 to 0.4 ms of latency before that and takes about 0.1 ms now. Arrays that are not one span of guest memory are `NEEDS_CPU`.

**Several lane buffers.** A storage buffer holds at most 4 GiB, which is 16,384 lanes of a two-level DeFi call. With `lane_bytes` above that, `max_lanes` are spread over up to four buffers of the same layout, run in one command buffer: the scheduler and every stage are dispatched once per buffer inside each round, so the rounds of all buffers overlap on the device. A batch is one submission (96 rounds per command buffer).

## Interpreter against compiled

Device time for 16,384 lanes, reset and lane build included. PumpSwap and Pump.fun are compiled into stages of 2,048 instructions, the others of 512:

| | Stages | Rounds | Interpreter ms | Compiled ms | |
|---|---:|---:|---:|---:|---:|
| PumpSwap | 10 | 44 | 57.4 | 18.3 | 3.14x |
| Pump.fun buy | 7 | 18 | 31.2 | 9.5 | 3.27x |
| Whirlpool | 38 | 56 | 44.9 | 14.3 | 3.15x |
| Whirlpool with fee | 45 | 71 | 54.4 | 18.1 | 3.00x |
| `dammHkt7jm`, 64 captured calls | 23 | 17 | 14.3 | 6.35 | 2.25x |
| `raydium_cpmm` | 16 | 16 | 19.6 | 5.12 | 3.82x |
| `cpi_router` | 6 | 12 | 4.81 | 1.82 | 2.65x |
| Token-2022 with fee | 4 | 4 | 3.83 | 1.16 | 3.32x |
| SPL Token | 1 | 1 | 0.302 | 0.184 | 1.64x |

At commit `52e48fc` PumpSwap took 131.8 ms interpreted and 96.4 ms compiled, in 130 rounds and five submissions.

`dammHkt7jm` was the case that motivated the split. With one compiled function its lanes left at slots 88,377 and 91,622 and finished in the interpreter: 23.4 ms of execution for 16,384 lanes, 8.6 billion compute units per second. Execution alone now takes 7.6 ms, or 26 billion. All 1,526 calls captured in the slot take 6.2 ms as one batch, reset included, against 16.6 ms of execution before.

The two-CPI router is slower than the bridge written for that one program was: 3.13 ms with reset and lane build, against 1.32 ms of execution alone.

## Where the time goes

`options.round_timing` puts a device timestamp after every scheduler round, and `trjitt_gpu_quote_round` returns each round's time and the groups every stage ran in it (`quote_bench --rounds 1`). `--cu-sweep N` cuts the same batch off at growing compute budgets, which shows where time accrues along a call; `--trace FILE` writes the recorded execution for an instruction count. PumpSwap, 16,384 lanes, device ms:

| | `52e48fc` | now |
|---|---:|---:|
| Program-address derivation (crypto service) | 71.1 | 0.05 |
| Compiled stages | 14.8 in 82 rounds | 10.8 in 29 |
| CPI service | 5.7 | 4.2 |
| Interpreter visits, empty rounds | 0.8 | 0.04 |
| Reset and lane build | 3.2 | 3.1 |
| Whole batch | 96.4 | 18.3 |

Two regimes. With few lanes a batch is bound by latency: 1,024 lanes take 9.6 ms, because a lane's 48,500 instructions run one after another and every round costs 0.04 ms even when empty. From about 8,192 lanes on it is bound by throughput: 1.1 us per lane, the same at 16,384 and at 65,536. Of that, clearing memory was the largest single part: at `e51ebda`, the "now" of this table, a quote zeroed about 42 KiB for its own lane, and each CPI zeroes what the callee before it left in the callee lane (two of PumpSwap's seven cost 1.2 and 0.8 ms). Lane 0 holds non-zero data in only 12 KiB of 256-byte stack chunks. The marks were wider than the stores because a superblock's `r10`-relative stores were marked as one range, so a store at each end of a frame marked all 4 KiB of it. Since `fe884ce` the marks are exact: 28 KiB, and reset with lane build takes 2.05 ms in place of 3.1.

Per swap, PumpSwap executes 48,526 instructions (41 % arithmetic, 14 % branches, 21 % loads and stores through pointers, 17 % through `r10`), 885 calls, 161 `sol_memcmp_`, 148 `sol_memcpy_`, 12 address derivations and 7 CPIs. On the device an addition costs about 7 ns of latency for a lane group, a batched stack load or store 12 ns, a store followed by a load that depends on it 135 ns, a load through a pointer 120 ns, a superblock change 28 ns and a call with its return 560 ns.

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
* PumpSwap and Pump.fun: a captured buy with 16,384 and with 65,536 different amounts, against LiteSVM run on each amount with the captured Clock and Rent (`gpu/elf_megakernel/cpu`, which also has to reproduce the capture's own post-state before it writes anything). Status, units, `r0` and four balances on every lane; owner, lamports, length and data of every account (26 and 17) on 128 lanes spread evenly over the batch that was timed. Interpreted and compiled.
* Program-address memo: every suite above runs its first batch without the table and later ones with it, and has to give the same receipts; `--cu-sweep` cuts budgets inside the searches, where a hit must decline.
* Token sweeps and the router are checked against the transfer and fee arithmetic, and compiled runs must use exactly the units of interpreted ones.
* Reset: 196,608 stores at random stack and heap addresses over 48 batches each found zero first. After every suite the reset ran once more and no lane held a non-zero stack or heap word.
* Later top-level calls: what the second inherits from the first, failure of either, and five ways of closing an account of which only the right one is accepted.
* Refusals: a payer that did not sign, a receiver the caller cannot write, an `AccountInfo` with a moved pointer, an overdrawn System transfer, callee failure, no call level left, callee program missing, a created lamport, stores beyond the lane's capacity against stores beyond the guest's, call depth checked before a bad `callx` target, and `callx` to an unaligned address.

## Limits

* **A first compile is slow.** Uncached, the driver took 19 to 52 s for the four DeFi programs and 5.5 s for Token-2022 on a loaded machine, and single 512-instruction stages took several seconds of it. With the pipeline cache file the same builds take 0.1 to 3 s. Quotes run interpreted until a compile finishes, but the call itself blocks.
* Driver build time grew roughly with the 1.75th power of stage size, which is why stages are small.
* The first batch of a template derives its program addresses the long way; the table has them from the second batch on, or from `trjitt_gpu_quote_compile`, which harvests them too.
* `fastMem()` declines destinations off a word boundary and ranges above 4 KiB; those take the syscall engine.
* PumpSwap and Pump.fun need 48 KiB of lane stack (12 frames) and the full 32 KiB heap; with less they are `NEEDS_CPU`. 65,536 lanes of them take 10.9 GiB.
* Writable accounts above 16 KiB live in overlay lines: stores to them go one at a time through the exact resolver, and passing one to a CPI is `NEEDS_CPU`.
* A CPI that changes an account's length or owner (creating or closing one) is `NEEDS_CPU`. Closing works in the last top-level instruction only.
* All programs tested are sBPF v0. Two GPUs were measured, one AMD and one NVIDIA.
* GLSL includes are looked up in the working directory before `shader_dir`. Do not run from a directory that holds other copies of the shader files.

## Measurement

Radeon RX 6750 XT, Mesa RADV 24.2.8, medians of 7 batches after a warm-up, pipelines from the cache file, nothing else on the GPU (80 MiB of its memory in use by others). The host had a load average of 185 on 24 threads during the pass behind the tables above, which affects host-to-host times and build times: the same PumpSwap batch measured 19.9 to 20.6 ms host to host over an hour. Device times are GPU timestamps around the whole batch.

```bash
cd gpu/aco_jit
BUILD_ONLY=1 ./build_and_bench.sh
./build/quote_bench --corpus ... --records ... --fixtures ... --router ... --pipeline-cache build/pipelines.bin --suites w
```

Suites: `h` limits, `t` SPL Token, `f` Token-2022, `d`/`D` dammHkt7jm (timed / every byte), `p`/`P` raydium_cpmm, `c` router, `w` Whirlpool, `x` Whirlpool with fee, `a` PumpSwap, `b` Pump.fun, `L` single instruction shapes. `--stream 65536` adds a long submission. `--stage-insns 2048` for the two Pump suites; `--lanes 65536 --stack-bytes 49152 --lane-gib 11` for the large batches. The swap fixtures come from `gpu/elf_megakernel/capture.py`.
