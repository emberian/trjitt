# libtrjitt_gpu_quote: bulk sBPF quotes on a Vulkan GPU

A quote runs one call (a program, its accounts, its instruction data) with up to 16 bytes of its input replaced, and returns a 64-byte receipt. The library runs thousands of them per batch on a Vulkan 1.3 GPU, including the CPIs they make into other programs. It is C17, exports only the functions in [`trjitt_gpu_quote.h`](../gpu/aco_jit/trjitt_gpu_quote.h), and never exits, aborts or prints.

16,384 quotes per batch on a Radeon RX 6750 XT, every receipt of every batch checked, 0 mismatches. The swaps carry 16,384 different amounts, each checked against a LiteSVM result for that amount:

| Call | Host-to-host ms | Rate | Device ms | At `f37353a` | At `e51ebda` |
|---|---:|---:|---:|---|---|
| PumpSwap swap, 7 CPIs | 9.23 | 1.78 M/s | 8.67 | 10.1 ms, 1.63 M/s | 20.0 ms, 820 k/s |
| Pump.fun bonding-curve buy, 2 CPIs | 5.02 | 3.26 M/s | 4.64 | 5.81 ms, 2.82 M/s | 10.8 ms, 1.52 M/s |
| Whirlpool swap, 2 CPIs, PDA signer | 7.17 | 2.29 M/s | 6.67 | 9.02 ms, 1.82 M/s | 15.8 ms, 1.04 M/s |
| Whirlpool swap with a Token-2022 transfer fee, 3 CPIs | 8.15 | 2.01 M/s | 7.61 | 10.1 ms, 1.62 M/s | 20.0 ms, 817 k/s |
| `cpi_router`, 2 CPIs | 0.82 | 19.9 M/s | 0.50 | 1.42 ms | 2.73 ms |
| `dammHkt7jm` | 5.14 | 3.19 M/s | 4.72 | 5.69 ms | 7.87 ms |
| `raydium_cpmm`, PDA search | 4.27 | 3.84 M/s | 3.72 | 4.85 ms | 6.37 ms |
| Token-2022 `TransferChecked` with fee | 0.81 | 20.3 M/s | 0.42 | 1.50 ms | 2.33 ms |
| SPL Token `TransferChecked` | 0.49 | 33.2 M/s | 0.09 | 0.93 ms | 1.78 ms |

Host-to-host times depend on how busy the host is, device times hardly. The load average was 8 to 18 on 24 threads during this pass, 25 to 28 at `f37353a` and 185 at `e51ebda`; the time outside the device was 0.4 to 0.6 ms per batch of swaps, 0.8 to 1.2 and 1.2 to 1.9. On a host as busy as the last, Whirlpool would not make 2.2 M/s.

65,536 different amounts in one submission, same checks: PumpSwap 1.51 M/s, Pump.fun 2.93 M/s, Whirlpool 2.27 M/s and with a fee 1.96 M/s (these two in two dispatches).

## Long submissions

A submission larger than one batch keeps two command buffers in flight: while the device runs one batch, the host delivers the receipts of the one before and stages the one after. They share the lane memory, so the device still runs them in turn. A batch that leaves lanes open, asks for a callee layout or posts a program address stops the stream and is run again on the one-at-a-time path; a quote has no side effects, so that is exact.

65,536 quotes per submission in batches of 16,384, host to host, 0 mismatches:

| Call | One batch | Long submission |
|---|---:|---:|
| `cpi_router`, 2 CPIs | 19.9 M/s | 23.7 M/s |
| `raydium_cpmm`, PDA search | 3.84 M/s | 4.11 M/s |
| `dammHkt7jm`, 64 captured calls | 3.19 M/s | 3.59 M/s |
| Pump.fun buy, distinct amounts | 3.26 M/s | 3.32 M/s |
| Whirlpool swap, distinct amounts | 2.29 M/s | 2.33 M/s |
| Whirlpool with fee, distinct amounts | 2.01 M/s | 2.08 M/s |
| PumpSwap swap, distinct amounts | 1.78 M/s | 1.82 M/s |

At `fe884ce`, not repeated since:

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

**Reset.** Every store into a lane's stack or heap marks a chunk in a mask kept with the lane (512 bits for the stack, 32 for the heap). The next batch zeroes exactly the marked chunks, 128 bytes each for a stack of up to 64 KiB. Compiled code knows the offset of every `r10`-relative store and marks the chunks a superblock's stores hit with one constant.

| | Stack and heap per lane | Cleared per lane | Reset and lane build, 16,384 lanes | Zero-fill and lane build before |
|---|---:|---:|---:|---:|
| SPL Token | 45,056 B | 256 B | 0.12 ms | 0.73 to 0.78 ms (12,288 B) |
| Token-2022 with fee | 65,536 B | 5,632 B | 0.32 ms | 3.65 ms |
| `raydium_cpmm` | 131,072 B | 20,992 B | 1.95 ms | 7.54 ms |
| `dammHkt7jm` | 98,304 B | 18,944 B | 1.87 ms | 8.37 ms |
| Whirlpool, 2 CPIs | 98,304 B per level | 22,016 B | 1.98 ms | |
| PumpSwap, 7 CPIs | 98,304 B per level | 28,160 B | 2.05 ms | |

Marking is not free. In the full-arena harness, which never resets on the device, one alternated run of old and new builds put compiled token kernels 11 to 12% slower at 4,096 lanes, SPL Token at 16,384 lanes at 0.064 ms against 0.044, `raydium_cpmm` 4% slower and the interpreter 4 to 12% slower. The quote path gets that back many times over.

**Compiled stages.** `trjitt_gpu_quote_compile` runs sample quotes on a recording interpreter, follows the recorded execution, and cuts the code it visits into pipelines of at most 2,048 instructions. Code that several pipelines need is put in each. Each slot a pipeline can be entered at carries that pipeline's number in its pre-decoded instruction, which the interpreter loads anyway, so checking for a way back into compiled code costs it no extra load. Quotes are placed on lanes in order of program, instruction tag and template, so that groups share a path; receipts come back in the caller's order. Spread the sample over the amounts you will quote: a path that only larger amounts take then lands in the same stages.

What a stage looks like follows from what costs time in it:

* A superblock runs on through a branch into the successor the profile saw more often, and leaves for the other by a side exit. In a real stage entering a block costs about 94 ns of latency, as much as two dozen additions.
* A block, and a function, is found by halving the sequence of blocks instead of testing one after the other. Functions have up to 160 blocks.
* The recording also notes which memory region each load and store used. Nearly all only ever use one, and get a check of a few instructions for that region alone. Another address is a miss, which the interpreter serves.
* The compiler's 128-bit multiplication and Rust's `memcmp`, `memcpy` and `memset` functions are recognized by their instructions and done without entering them. They are 355 of the 736 calls of a Whirlpool swap. Registers, stack slots and units come out as the call would leave them.
* A stage keeps no reset mask in registers. It ORs its marks into the lane's header with an atomic that nothing waits for. Carrying the eight registers of the mask through every block, and choosing one at every mark, had cost up to 2.4 % of a batch, and twice as many registers for a finer mask 6 to 12 %.
* The last input segment and the innermost call record stay in registers, so most returns load nothing.
* Registers decide how many waves a SIMD holds, and 16,384 lanes are 6.4 waves on each of this GPU's. An early version of this change used 160 registers per lane instead of 128, held six waves, and three stages took 1.5 times as long. So whatever one program or one context fixes is a constant in a stage, and `r10` is computed from the call depth.

**Rounds.** Offering a round to a stage that has nothing to do costs about 4 us, and a call visits one stage per round. Once a batch has run with every stage in every round, the next ones record only what recent batches used. A lane that wants a stage its round leaves out waits for another command buffer, and the library then records everything again for a while. A round lasts as long as its slowest stage, so a lane group that falls one stage behind the others would make every later round pay for two; the scheduler lets the other groups sit out one round when at least 15 of 16 wait for the same stage.

**Program addresses.** A PumpSwap swap derives 15 program addresses, and each bump tried costs a SHA-256 and a square-root test in GF(2^255 - 19): 2.95 ms per try for 16,384 lanes, 71 of the 94 ms a batch took. The address is a pure function of the program id and the seeds, so the crypto service posts every derivation it completes, and the host keeps it in a table in the SharedArena under its exact key (kind, seed lengths, program id, seed bytes). The syscall engine of every stage looks the key up in place. A hit makes every check and charge of the exact path first (1,500 units per bump down to the stored one, both output pointers resolved) and only then writes; a miss, a budget that runs out inside the search, or an output it cannot resolve as one span goes to the crypto service as before. The CPI service takes signer addresses from the same table. The table holds 2,048 addresses; later ones keep taking the exact path.

**Memory syscalls.** On this device a load waits for the stores issued before it, whatever buffer they are in. A loop that loads a word and stores it therefore costs a memory round trip per word, about 60 ns for a lane group, and a byte loop two or three per byte: a 32-byte `sol_memcmp_` took 7.5 us and a 32-byte `sol_memcpy_` 2.3 us, where eight additions take 0.07. Copies and compares now move eight words per turn with every load ahead of every store, at any alignment of the source (keys inside packed account data are rarely on a word). Compiled stages first try `fastMem()`, which resolves each operand once as a whole span and goes on to the continuation without leaving the hot loop: 0.9 us for the copy, 1.1 us for the compare. `quote_bench --suites L` measures these shapes one at a time.

**One round, one owner.** The stages of a round are not ordered among each other. A lane's status, next stage and the round that wrote them share one header word, and no stage takes a lane written in the current round. Before commit `c009a8e` the three were separate, and a stage could pick up a lane whose registers were still on their way: with 4,096 different amounts of one Meteora swap, 4 to 18 receipts per batch were wrong or needlessly declined. Batches of equal or nearly equal calls hid it.

**Later instructions of the transaction.** `then` in a template lists the top-level calls that follow. When a call returns 0 the next one starts in the lane above, on the units that are left, at stack height 1. The root lane keeps every account the later calls need. The last call may close accounts of its own program: no lamports, no data, owned by System, lamports conserved. That covers the `CloseAccount` that unwraps SOL after a swap.

**Exact accesses.** Compiled code reads and writes through windows it resolves once per base pointer. Some accesses no window serves, above all stores to accounts whose data lives in overlay lines. The recording interpreter asks the window resolvers about each access it makes; one they refuse ends its superblock and goes through a single exact resolver in the same shader. Slots that execution reaches from another stage begin superblocks as well. `dammHkt7jm`, which appends to a 516 KB ring buffer, went from 5.5 interpreter visits per lane to none and from 32 rounds to 17. Making stages larger did not help it: 23, 11 and 6 stages took 3.64, 3.56 and 4.27 ms at 2,048 lanes.

**CPIs.** A callee runs in the lane one call level above its caller's and is an ordinary lane to every stage. Its input layout depends only on the caller's layout, the callee, the data length and the account metas. The host builds each distinct layout once, on first sight, with the list of words to move. After that the device matches the call against the layouts it has, checks it, and copies. Both `sol_invoke_signed_c` and `sol_invoke_signed_rust` are supported, with up to four PDA signers and the CPI's exact unit cost. The service checks privileges, that each `AccountInfo` points at the serialized account, that owners and lengths are unchanged, and that lamports balance. System transfers are handled in place, and so are plain token transfers (next paragraph); other native programs are `NEEDS_CPU`. The meta and `AccountInfo` arrays are resolved once each and read in batches, accounts are found by a key prefix kept in the account table, and a layout by a hash of its signature: a call into a 26-account caller took 0.25 to 0.4 ms of latency before that and takes about 0.1 ms now. Arrays that are not one span of guest memory are `NEEDS_CPU`.

Checking the caller's account headers at every CPI only looks at accounts whose header a store may have reached since the last check; each lane keeps a mask of them.

**Token transfers in place.** Most CPIs of these swaps are one token transfer. The CPI service does it without running the callee when all of this holds:

* The callee is one of two programs by the SHA-256 of its ELF and by its address: the SPL Token and Token-2022 builds that were on mainnet in slot 482,653,434.
* The instruction is `TransferChecked`, or `Transfer` for SPL Token, on a template's own accounts; source and destination differ, both are writable and belong to the program; the authority signs, is not a multisig, and is the owner of the source or the mint's permanent delegate.
* The mint is read-only, and none of its extensions has a say in this transfer other than the fee. A pausable mint is not paused; a transfer hook entry names no program. A transfer never looks at a close authority, a confidential-transfer mint entry, the default account state, interest, scaled amounts, metadata, groups and the pointers to them. Any other extension, and any future one, runs the program.
* The token accounts have no extension besides the immutable-owner and pausable marks, the withheld fee, and a hook flag that is not set.
* In the lane, both accounts are initialized, not frozen, of this mint; the source has the owner it had in the template and no delegate; the balances suffice.

Anything else runs the program, which then succeeds or fails as it does. The units are not written down in the library. The first calls through a CPI layout run the program, and the service compares each with what the short cut would have done: every word the callee may have written, and the units. The host turns the short cut on for a layout and class of amount only if all of them agreed, and off for good after one disagreement. What the units depend on was measured with 32,768 amounts of every magnitude below 2^48 against seven fee schedules (`--suites k`; three more schedules on a mint with every idle extension cost the same within a class): the fee's division takes a different path when its dividend is no longer than 10,000 in bits, so those amounts, 0, a fee exactly at its maximum, and amounts from 2^48 on always run the program. `options.no_inline_transfers` turns this and the next short cut off.

Mainnet mints of issuers with compliance duties carry most of these extensions switched off. The mint of the Whirlpool capture has a permanent delegate, a pause switch, a hook entry without a program, a confidential-transfer entry, a default state, scaled amounts and metadata.

**Event calls in place.** Anchor's `emit_cpi!` calls the program itself with no writable account; the event is the instruction data, and the handler checks a signer and returns. When a layout looks like that, the host runs the call once in a small interpreter of its own with every byte marked that can differ between lanes: the data behind the 8-byte tag, lamports, account data from the caller. If no branch, address, length or call target depends on a marked byte, nothing is written outside its own stack, heap and a spare header word, and it returns 0, then every such call does the same and costs the same. The device has to find the same units before the service charges them without running the call. Program addresses the handler derives come from the table above, so this starts a batch after they are known.

Compiling records with both short cuts off, so that a call that cannot take one still runs compiled code.

**Several lane buffers.** A storage buffer holds at most 4 GiB, which is 16,384 lanes of a two-level DeFi call. With `lane_bytes` above that, `max_lanes` are spread over up to four buffers of the same layout, run in one command buffer: the scheduler and every stage are dispatched once per buffer inside each round, so the rounds of all buffers overlap on the device. A batch is one submission (96 rounds per command buffer).

## Interpreter against compiled

Device time for 16,384 lanes, reset and lane build included, stages of up to 2,048 instructions:

| | Stages | Rounds | Interpreter ms | Compiled ms | |
|---|---:|---:|---:|---:|---:|
| PumpSwap | 10 | 31 | 51.8 | 8.67 | 5.98x |
| Pump.fun buy | 7 | 13 | 27.2 | 4.64 | 5.85x |
| Whirlpool | 10 | 19 | 40.4 | 6.67 | 6.05x |
| Whirlpool with fee | 11 | 22 | 48.8 | 7.61 | 6.42x |
| `dammHkt7jm`, 64 captured calls | 6 | 5 | 14.3 | 4.72 | 3.04x |
| `raydium_cpmm` | 4 | 4 | 19.3 | 3.72 | 5.20x |
| `cpi_router` | 3 | 7 | 3.36 | 0.50 | 6.77x |
| Token-2022 with fee | 1 | 1 | 3.77 | 0.42 | 9.05x |
| SPL Token | 1 | 1 | 0.250 | 0.093 | 2.69x |

Stage size was tried on Whirlpool: 8.0 ms with 1,024 instructions, 7.9 with 1,536, 7.3 with 2,048, 7.9 with 3,072 and 8.1 with 4,096.

At commit `52e48fc` PumpSwap took 131.8 ms interpreted and 96.4 ms compiled, in 130 rounds and five submissions.

`dammHkt7jm` was the case that motivated the split. With one compiled function its lanes left at slots 88,377 and 91,622 and finished in the interpreter: 23.4 ms of execution for 16,384 lanes, 8.6 billion compute units per second. Execution alone took 7.6 ms after it, or 26 billion. All 1,526 calls captured in the slot take 6.2 ms as one batch, reset included, against 16.6 ms of execution before.



## Where the time goes

`options.round_timing` puts a device timestamp after every scheduler round, and `trjitt_gpu_quote_round` returns each round's time and the groups every stage ran in it (`quote_bench --rounds 1`). `--cu-sweep N` cuts the same batch off at growing compute budgets, which shows where time accrues along a call; `--trace FILE` writes the recorded execution for an instruction count. PumpSwap, 16,384 lanes, device ms:

| | `52e48fc` | `e51ebda` | now |
|---|---:|---:|---:|
| Program-address derivation (crypto service) | 71.1 | 0.05 | 0.02 |
| Compiled stages | 14.8 in 82 rounds | 10.8 in 29 | 6.0 in 22 |
| CPI service | 5.7 | 4.2 | 0.89 |
| Interpreter visits, empty rounds | 0.8 | 0.04 | none |
| Reset and lane build | 3.2 | 3.1 | 1.9 |
| Whole batch | 96.4 | 18.3 | 8.8 |

What each change was worth to PumpSwap, device ms, measured as it was added:

| | Before | After |
|---|---:|---:|
| Exact stack marks (`fe884ce`), 2,048-instruction stages | 18.3 | 17.1 |
| Token transfers in place, headers checked by mask, register diet | 17.1 | 14.0 |
| Blocks and functions found by halving | 14.0 | 12.8 |
| Rounds planned from recent batches | 12.8 | 12.0 |
| Superblocks that run on through branches | 12.0 | 11.2 |
| Accesses of one known region | 11.2 | 10.0 |
| `emit_cpi!` in place | 9.9 | 9.4 |

Whirlpool gained another 1.0 ms and Whirlpool with a fee 2.0 from the scheduler waiting for a group that fell behind. And after `f37353a`, device ms:

| | Whirlpool | PumpSwap |
|---|---:|---:|
| Before | 8.12 | 9.24 |
| Token-2022 extensions without a say admitted | 7.28 | 9.38 |
| 128-bit multiplication not entered, headers not checked after a patch of the data | 7.17 | 9.33 |
| Memory functions not entered | 7.10 | 9.20 |
| Reset marks out of the registers | 6.93 | 9.07 |
| 128-byte chunks | 6.81 | 8.89 |

**What did not help.** These were built, measured and left out:

* Inlining calls to small functions: PumpSwap 11.2 to 11.4 ms.
* Issuing the loads of a superblock together, ahead of stores that provably cannot touch them. A model of a single lane group had promised 15 to 20 %. With at most 6, 12 or 24 such loads per superblock, Whirlpool stayed within 0.4 % and PumpSwap went from 9.38 ms to 9.35, 9.79 and 10.25. With the registers that the reset marks freed, 12 made Whirlpool 1 % faster and PumpSwap 1 % slower.
* Clearing the lanes of the next batch beside the running one, in a second set of lane buffers. The start of a batch got 1.4 ms shorter, and the rounds longer by as much.

**What is left.** The last two say the same: at 16,384 lanes the device's memory is busy, and what helps is doing less, in instructions, in registers carried and in bytes touched. Clearing is the largest single item: 25.6 KiB per PumpSwap lane, 1.9 ms.

## NVIDIA GeForce RTX 3080

At commit `3324127`, 16,384 quotes per batch with distinct amounts, medians of 9 batches after a warm-up, every receipt checked, 0 mismatches:

| Call | Host-to-host ms | Rate | Device ms, compiled | At `f37353a` | At `b86b2a4` |
|---|---:|---:|---:|---|---|
| PumpSwap swap, 7 CPIs | 10.9 | 1.50 M/s | 8.7 | 12.9 ms, 1.27 M/s | 23.2 ms, 705 k/s |
| Pump.fun bonding curve | 6.8 | 2.41 M/s | 4.7 | 7.8 ms, 2.10 M/s | 14.5 ms, 1.13 M/s |
| Whirlpool swap | 8.8 | 1.87 M/s | 6.7 | 11.0 ms, 1.49 M/s | 18.3 ms, 897 k/s |
| Whirlpool with fee | 9.2 | 1.77 M/s | 7.2 | 12.1 ms, 1.36 M/s | 23.4 ms, 702 k/s |

This desktop's GPU does not always run at full clock: some passes take up to 2.3 times as long, every stage by the same factor. The numbers are from passes at full clock; builds were compared by alternating them. The suites `a b w x c h i j k m o` and `D` pass at this commit.

Not measured again since `b86b2a4`:

| Call | Host-to-host ms | Rate | Device ms, interpreter | Device ms, compiled |
|---|---:|---:|---:|---:|
| `dammHkt7jm`, 64 captured calls | 10.6 | 1.55 M/s | 25.5 (unsteady: 12 to 33 across sessions) | 7.3 |
| `raydium_cpmm`, PDA search | 7.6 | 2.17 M/s | 13.4 | 4.9 |
| Token-2022 `TransferChecked` with fee | 3.6 | 4.61 M/s | 3.2 | 1.48 |
| SPL Token `TransferChecked` | 2.9 | 5.71 M/s | 0.85 | 0.78 |

Ampere, native `Warp32`, driver 610.88 (Vulkan 1.4) on Windows 11, i7-10700KF, a desktop in use with 2% to 25% background load. All suites pass, among them every byte the 1,526 captured `dammHkt7jm` calls could write. The receipts of all 108,224 quotes that [Gear 3](provider-simulation-engine.md#gear-3-the-gpu) submits for the mainnet DeFi fixtures are those of the Radeon: all 64 bytes, and for the 9,080 calls both devices decline, that they do.

Small calls gain least here: for the token rows most of the host-to-host time is outside the device, and building the lanes is most of what is inside it. A first compile is slower than on Mesa, 72 to 153 s per DeFi program with seven compiling at once; from the pipeline cache it takes 4 to 17 s.

Two defects showed on this GPU first or only: push constants set for the wrong shader stage, which Mesa ignores and this driver does not (every receipt read zero), and temporary shader files that sometimes could not be opened right after they were written (the source goes through a pipe now). The Khronos validation layer names the first one on any vendor's driver.

## Checks

* `dammHkt7jm`: all 1,526 CPI-free calls captured in slot 482,653,434, on both tiers. Status, units and `r0` match, and so do all 946,043,700 bytes the calls could write. `raydium_cpmm`: the same for its 8 captured calls.
* Whirlpool: 16,384 and 65,536 different amounts against LiteSVM run on each amount (status, units, `r0`, four balances per quote), and every byte of all 17 accounts on 128 lanes spread over the batch. The fee version is a counterfactual: the captured mint and accounts with a transfer-fee extension added.
* PumpSwap and Pump.fun: a captured buy with 16,384 and with 65,536 different amounts, against LiteSVM run on each amount with the captured Clock and Rent (`gpu/elf_megakernel/cpu`, which also has to reproduce the capture's own post-state before it writes anything). Status, units, `r0` and four balances on every lane; owner, lamports, length and data of every account (26 and 17) on 128 lanes spread evenly over the batch that was timed. Interpreted and compiled.
* Program-address memo: every suite above runs its first batch without the table and later ones with it, and has to give the same receipts; `--cu-sweep` cuts budgets inside the searches, where a hit must decline.
* Transfers in place (`--suites i`, `j`): 36 calls of the router, each with one thing changed (source owned by another program, source or destination of another mint, an authority that is not the owner or did not sign, wrong decimals, frozen or uninitialized accounts, a delegate, a read-only destination, native accounts, a multisig authority, an ELF with one more byte, the known ELF under another address, a paused mint, a hook with and without a program, an account marked as inside a hook, the permanent delegate as signer, a wrong signer beside a permanent delegate, all idle extensions at once, an extension not on the list), with 96 amounts that include every edge of the balance and the fee. Each runs with the short cut and without it; all 64 bytes of every receipt and every account byte are the same, and the number of visits to the CPI service shows which calls were short.
* The functions stages do not enter (`--suites m`, `o`): 4,096 pairs of factors with every combination of carries, and 8,192 runs of compare, copy and fill with lengths that end in a fault, overlaps, operands over the word the compare clears, and budgets that run out. The program folds every register, the results and the callee's stack slots into `r0`; all receipts are the interpreter's.
* Gear 3's 704 recorded submissions of the mainnet DeFi fixtures, 108,224 quotes: every byte of every receipt as recorded, interpreted and compiled (`quote_replay` with COMPILE 0 and 2).
* The Khronos validation layer, core and synchronization checks, on a compiled Whirlpool batch: no message, where a control run with best-practice checks reports 13. (The layer's manifest names its library without a path; without `LD_LIBRARY_PATH` the loader leaves it out silently.)
* Token sweeps and the router are checked against the transfer and fee arithmetic, and compiled runs must use exactly the units of interpreted ones.
* Reset: 196,608 stores at random stack and heap addresses over 48 batches each found zero first. After every suite the reset ran once more and no lane held a non-zero stack or heap word.
* Later top-level calls: what the second inherits from the first, failure of either, and five ways of closing an account of which only the right one is accepted.
* Refusals: a payer that did not sign, a receiver the caller cannot write, an `AccountInfo` with a moved pointer, an overdrawn System transfer, callee failure, no call level left, callee program missing, a created lamport, stores beyond the lane's capacity against stores beyond the guest's, call depth checked before a bad `callx` target, and `callx` to an unaligned address.

## Limits

* **A first compile is slow.** With nothing cached, the driver takes 40 to 160 s for the stages of one to four DeFi programs side by side, depending on what else the host does, and up to 100 s for one stage of 2,048 instructions. With the pipeline cache file the same builds take 1 to 3 s. Quotes run interpreted until a compile finishes, but the call itself blocks. `options.stage_insns` = 512 builds faster and runs slower.
* Driver build time grew roughly with the 1.75th power of stage size.
* The short cuts for transfers and events switch on after the first batches of a layout, and `trjitt_gpu_quote_new_slot` forgets them with the layouts.
* The first batch of a template derives its program addresses the long way; the table has them from the second batch on, or from `trjitt_gpu_quote_compile`, which harvests them too.
* `fastMem()` declines destinations off a word boundary and ranges above 4 KiB; those take the syscall engine.
* PumpSwap and Pump.fun need 48 KiB of lane stack (12 frames) and the full 32 KiB heap; with less they are `NEEDS_CPU`. 65,536 lanes of them take 10.9 GiB.
* Writable accounts above 16 KiB live in overlay lines: stores to them go one at a time through the exact resolver, and passing one to a CPI is `NEEDS_CPU`.
* A CPI that changes an account's length or owner (creating or closing one) is `NEEDS_CPU`. Closing works in the last top-level instruction only.
* All programs tested are sBPF v0. Two GPUs were measured, one AMD and one NVIDIA.
* GLSL includes are looked up in the working directory before `shader_dir`. Do not run from a directory that holds other copies of the shader files.

## Measurement

Radeon RX 6750 XT, Mesa RADV 24.2.8, pipelines from the cache file, nothing else on the GPU (80 MiB of its memory in use by others). The first table holds medians of 25 batches for the four swaps and of 15 for the rest, after a warm-up. Device times are GPU timestamps around the whole batch.

```bash
cd gpu/aco_jit
BUILD_ONLY=1 ./build_and_bench.sh
./build/quote_bench --corpus ... --records ... --fixtures ... --router ... --pipeline-cache build/pipelines.bin --suites w
```

Suites: `h` limits, `t` SPL Token, `f` Token-2022, `d`/`D` dammHkt7jm (timed / every byte), `p`/`P` raydium_cpmm, `c` router, `i`/`j` changed transfers with and without the short cut, `k` what a transfer costs, `m`/`o` functions done without entering them, `w` Whirlpool, `x` Whirlpool with fee, `a` PumpSwap, `b` Pump.fun, `L` single instruction shapes. `--stream 65536` adds a long submission. `--lanes 65536 --stack-bytes 49152 --lane-gib 11` for the large Pump batches; the Whirlpool ones need the default stack. The swap fixtures come from `gpu/elf_megakernel/capture.py`.
