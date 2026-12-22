# Split execution of transactions that contend on one pool

When every transaction of a batch swaps on the same pool, executing them is one long critical section: each reads the reserves the one before it wrote. `sim/pool_fission.h` records, for each transaction, how its outcome depends on the shared accounts' bytes, and then replays only that dependence in order. On 65,536 real PumpSwap buys and sells sent by 16 wallets to one mainnet pool it executes **105,995 swaps per second on three cores, 4.78× the in-order execution, and 64,609 per second on one core, 2.96× the in-order execution on that same core**. Every transaction's status, failing instruction, custom error code, compute units and fee, and every byte of every account, equal the in-order execution. The part that has to run in order takes **1.1 µs per swap instead of 45 µs**.

That result is for transactions that share their accounts. For 16,384 swaps from 16,384 different users the in-order part is 0.49 µs per swap instead of 62.7 µs and the results are again identical, but the batch as a whole takes **4.5 times as long as executing it in order** on three cores, because recording one transaction's dependence costs thirteen times its native execution. [What it costs](#what-it-costs) has all the numbers.

Nothing in it names a program. The swap arithmetic, the fee tiers and the token transfers in the numbers above were recovered from the deployed ELFs by running them.

## How it works

**Phase 1, parallel.** Each transaction runs once, on the batch's initial state, in the simulation engine, with one change: every call frame that can see a shared account is run by a taint-tracking sBPF interpreter instead of native code (`trjitt_sim_worker_set_exec_hooks`; accounts, syscalls, CPI and account rules stay the engine's). An account is shared when some transaction may write it and at least two name it. Every data byte and the lamports of a shared account are symbolic; everything else is concrete. Beside every register and every byte of stack, heap, instruction data and account data the interpreter keeps a shadow saying where the value comes from: nowhere, a byte of a recorded expression, or a byte of a shared account as it was before the transaction. 92% of the instructions of a PumpSwap swap have no shadow on their operands and run as they would anywhere.

The rest are recorded:

- An instruction on a shadowed value adds an expression node.
- A branch on one adds a **guard**: the path holds only while the comparison comes out the same.
- A use the interpreter does not follow symbolically (an address, a length, the input of a hash or of a program-address derivation, the metadata of a CPI) adds the guard "this value is what it was here" and continues with the constant.
- A forward branch that skips at most four register-only instructions is recorded as a **choice** between two values, not as a guard, and the instructions it skipped as a compute-unit term. Rust's 128-bit multiply on sBPF branches on every carry; recorded as guards, those made 13% of plain sells leave their path.
- A callee that branches on shared values at least three times, makes no syscall, reads only its arguments, its own frames and read-only data and writes at most four words of its caller's is recorded as **one operation** and re-run on the actual arguments when the tape is evaluated. 128-bit division is such a callee: a loop whose every iteration branches on the operands.
- A load from the program's read-only data at an address computed from a shared value is a **table lookup**, guarded only to stay inside the data. Anchor prints both sides of a failed comparison, and the decimal formatter indexes a digit table.
- What the engine checks of lamports at every CPI and at exit is recorded when a balance is symbolic: an account the program does not own may not lose lamports, and the frame's lamports sum to what they did, as an exact 128-bit sum.
- The System program's transfer and account creation are modelled for symbolic balances and amounts. Any other builtin instruction on a symbolic operand, a store whose legality would depend on a shared byte, a shared account resized, reassigned or closed, and a message that loads accounts through a lookup table all leave the transaction without a recorded path: it is executed in full in Phase 2.

The result is a **path**: guards, the values stored to shared accounts and to the transaction's own accounts as expressions, and the concrete rest (status, compute units, fee, the post images of its own accounts).

**Classes.** Transactions that name the same accounts in the same instructions and differ at most in instruction-data bytes are one class. One member is run, with the bytes that differ symbolic too; they become parameters of its tapes and its paths serve every member. A class of two or more has no account of its own, since each account is named at least twice. A wallet's 2,048 swaps on a pool are two classes (its buys and its sells).

**Fold, parallel.** A shared byte that no recorded path stores a new value to has one value for the whole batch, so reads of it are constants and guards on it are decided. In a batch of PumpSwap sells 80 of the 1,208 shared bytes are ever written, and a sell's tape reads 10 words. What remains is the residual tape. Tapes that differ only in constants are one **shape**, and the constants that differ are parameters. A transaction is then a `TrjittPoolDigest`: 16 bytes naming a shape, plus its parameters (one 8-byte word for a sell: the amount).

**More paths.** A transaction's first path is recorded on the batch's initial state. A trial reduction then shows which transactions have no path that holds on the state they will actually see, and those are run again on that state (one per class, a few per round). That is how a swap that fails its minimum output is a recorded path and not a fallback.

**Phase 2, one thread.** The digests are evaluated in order on the shared bytes. If a path's guards hold, its stores are applied. If none of a transaction's paths holds, that transaction is executed in full on the current state (`trjitt_sim_transaction_with_state`), and if that changes a byte the fold took as constant, or the form of a shared account, the rest of the batch is executed in full.

**Phase 3, parallel.** Each transaction's own accounts take their recorded post image with the bytes that depend on shared state filled in, and its compute units are recomputed: the recorded number, corrected by what the re-run callees and the choice branches cost on the actual values. A transaction whose callees would run past its compute budget is sent back to Phase 2 for full execution.

## What it was checked against

`tests/pool_fission_conformance.c` builds one world from two captured mainnet transactions on the same PumpSwap pool (a `sell` and a `buy_exact_quote_in`, each with its account creation, wrapping and closing instructions: 5 and 8 top-level instructions, 26 and 28 accounts, up to 7 CPIs into Token, Token-2022, the fee program and the System program). Users get accounts at the addresses the programs derive. The reference executes the batch in order with the plain engine, carrying every written account forward; for the first 256 transactions it also derives a new snapshot per transaction and checks that both ways of carrying state agree.

| Batch | Transactions | Succeed | Fail minimum output | Other failures | Accounts compared | Differences |
|---|---:|---:|---:|---:|---:|---:|
| A user per transaction | 16,384 | 13,004 | 3,167 | 213 (cannot pay) | 57,396 (4.0 MB of data) | 0 |
| 64 wallets | 16,384 | 13,021 | 3,363 | 0 | 284 | 0 |
| 16 wallets | 65,536 | 52,562 | 12,974 | 0 | 92 | 0 |
| 16 wallets, fee payer runs dry | 65,536 | 40,103 | 9,897 | 15,536 (fee payer empty) | 92 | 0 |
| A user per transaction, one path each | 1,024 | | | | 3,599 | 0 |

"Differences" counts transactions whose error kind, instruction index, custom code, compute units or fee differ, plus accounts whose existence, owner, lamports, length or any data byte differ. The last row records one path per transaction, so 214 transactions miss it and are executed in full: the fallback is exercised and exact. Runs without the native-division table (every division re-run in the virtual machine) give the same zeros.

The test can fail. An interpreter fast path that dropped shadows for one class of loads turned 842 of 2,500 transactions and 2,464 accounts into differences; a stale reference binary reading a renumbered opcode stopped at the first transaction.

`gpu/pool_fission/fission_ref.c` is a second implementation of the tape semantics with no part of the engine linked in. It reduces a recorded batch (`FISSION_DUMP`) and agrees with the engine on every path taken, every shared word read and every final shared byte.

Not reproduced for a transaction that takes a recorded path: its log lines, return data and inner-instruction records.

### Other programs

`pool_fission_conformance --replay` takes any captured transaction and executes three copies of it in a row on its own snapshot, so that the second and third see what the first left, with every account it may write shared. The 239 fixtures of the [five-venue benchmark](mainnet-defi-5venue.md), all compared like the batches above:

| Venue | Fixtures | Identical to in order | Copies on a recorded path | Copies executed in full | Operations per tape |
|---|---:|---:|---:|---:|---:|
| Pump.fun bonding curve | 6 | 6 | 15 of 18 | 3 | 179 |
| PumpSwap AMM (18 pools, five instruction variants) | 30 | 30 | 86 of 90 | 4 | 278 |
| Meteora DAMM v2 and DLMM | 7 | 7 | 9 of 21 | 12 | 732 |
| Raydium CLMM and Orca Whirlpool | 5 | 5 | 15 of 15 | 0 | 459 |
| Prop AMM (`dammHkt7jm…`) | 191 | 191 | 0 of 573 | 573 | |

Every fixture gives the in-order result. How much of it runs on recorded paths differs. The Prop AMM gets none: one transaction is eight calls that work on a 516 kB shared account through some six hundred memory syscalls, and its tape has more constants than a shape may hold (2,048), so every copy is executed in full. Six Meteora and Pump.fun fixtures resize or close a shared account, which a tape cannot express. This is three copies of one transaction per fixture, not a contended batch: it shows the slicer follows these programs soundly, not how fast a batch on them would be.

## What it costs

Three isolated Zen 5 cores of a Ryzen AI 9 HX PRO 370 pinned at 4.000 GHz; other cores of the machine were busy. "In order" is the same engine executing the batch on one of those cores with native code. Each row is one run that printed zero differences.

| Batch | Threads | In order | Phase 1 (slice + fold) | Phase 2 | Phase 3 | End to end | Swaps/s | vs in order |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 16,384, a user each | 3 | 1,027.0 ms | 4,435.9 + 127.7 ms | 8.06 ms | 24.9 ms | 4,598.8 ms | 3,563 | 0.22× |
| 16,384, 64 wallets | 3 | 757.5 ms | 301.7 + 43.2 ms | 19.05 ms | 38.1 ms | 421.1 ms | 38,906 | 1.80× |
| 65,536, 16 wallets | 3 | 2,957.0 ms | 247.0 + 74.2 ms | 73.56 ms | 155.1 ms | 618.3 ms | 105,995 | 4.78× |
| 65,536, 16 wallets | 1 | 3,006.6 ms | 365.0 + 75.4 ms | 74.58 ms | 429.9 ms | 1,014.4 ms | 64,609 | 2.96× |

What has to run in order:

| Batch | In order, per swap | Phase 2, per swap | Operations per tape | Paths tried that did not hold | Executed in full |
|---|---:|---:|---:|---:|---:|
| 16,384, a user each | 62.7 µs | 0.49 µs | 285.5 | 3,167 | 0 |
| 16,384, 64 wallets | 46.2 µs | 1.16 µs | 494.3 | 8,923 | 2 |
| 65,536, 16 wallets | 45.1 µs | 1.12 µs | 495.2 | 31,572 | 69 |

**Where the time goes.** With a user per transaction every transaction is its own class and is sliced on its own: 812 µs per transaction per thread against 62.7 µs to execute it natively. Slicing is interpretation (about 45,000 guest instructions per run of a transaction, in the frames that see shared accounts) and its bookkeeping; the 8% of instructions on shared values cost more than the other 92%. Three cores cannot make up a factor of thirteen. The phase is embarrassingly parallel, so at this rate about fourteen cores would match the in-order execution and more would pass it; that has not been measured here. Nothing sound makes this phase cheaper than executing each transaction's private part once, which is the native 60 µs: with one core per 60 µs of work, one pool could carry what the cores can execute, instead of what one core can.

With wallets the 65,536 transactions are 32 classes; 2,505 call frames are sliced instead of some 600,000. Phase 1 is then mostly the trial reductions between rounds of path recording, and Phase 3 is the largest phase: it re-runs each transaction's six division calls in the virtual machine to count their instructions, because compute units have to come out exact (6.6 µs of one core per transaction).

**How far this is from what was hoped.** The note this work started from estimated 15 to 25 ns per swap in order and 5 to 15 million swaps per second on one pool. Measured: 490 to 1,120 ns per swap in order, which bounds one pool at 0.9 to 2.0 million swaps per second for the in-order part alone, and 3,563 to 105,995 swaps per second end to end on three cores. The tape of a real PumpSwap sell is 285 to 495 operations, not a dozen: a 128-bit multiply through 32-bit limbs, six 128-bit divisions, 22 fee-tier comparisons, three fee computations with rounding, and the lamports of five wrapped-SOL accounts beside their token amounts. Those are what the deployed program does.

## Phase 2 on a GPU

`gpu/pool_fission/` runs Phase 2 as a Vulkan compute pipeline: a stage over all digests that checks and stages them, the in-order reducer with one workgroup (one 32-lane wave) per pool and the pool's bytes in on-chip shared memory, and a stage over all transactions that writes the result records. The three dispatches are one command buffer and one `vkQueueSubmit` per batch. It reduces the recorded 16,384-transaction batch of the table above and gets every path taken, every shared word read and every final shared byte the engine got. [Its README](../gpu/pool_fission/README.md) has the layout of the recorded problem, every step measured and what the driver taught.

On an RX 6750 XT that other jobs were using, against `fission_ref` on one core (i9-12900) of the same machine:

| Pools in one submission | Transactions | Reduce stage | Host to host | Transactions/s, reduce stage | Transactions/s, host to host |
|---:|---:|---:|---:|---:|---:|
| 1 | 16,384 | 55.85 ms | 61.88 ms | 293 k | 265 k |
| 8 | 131,072 | 51.97 ms | 62.95 ms | 2.52 M | 2.08 M |
| 32 | 524,288 | 52.20 ms | 106.18 ms | 10.0 M | 4.94 M |
| 64 | 1,048,576 | 53.77 ms | 149.62 ms | 19.5 M | 7.01 M |
| 128 | 2,097,152 | 105.86 ms | 285.92 ms | 19.8 M | 7.33 M |
| one CPU core | 16,384 | 18.4 to 27.7 ms | | 0.62 to 0.88 M | |

**One pool is slower on the GPU than on one CPU core, by a factor of 2 to 3.** A pool is one sequential stream of some 290 operations per digest, and a wave is a slow sequential machine: 165 ns per operation interpreting the tape, 3.4 µs per transaction after the host generates straight-line GLSL for the 16 most used shapes and compiles it at start-up (7 s the first time). The other 31 lanes of the wave help only with the 128-bit divisions: lane j holds j times the divisor and `subgroupBallot` yields five quotient bits per round, which made generated code 1.6 to 3.1 times faster than one bit per round. The GPU pays across pools: the reduce stage takes the same 52 ms for 1 to 64 pools, so from about three pools it is ahead of a core, and at 64 it does the work of 22 to 31 of them.

These are rates for Phase 2 alone, on digests the CPU has already extracted, of batches in which no transaction needs full execution (the reducer stops at one that does and says where; continuing after the host has executed it is not implemented). Phases 1 and 3 run on the CPU and cost more than Phase 2 on either device, so none of these is an end-to-end number.

## Calls evaluated natively

A summarized callee is re-run in a small interpreter each time its tape is evaluated: a few hundred instructions for a division. A table can name a callee by the SHA-256 of its program's ELF and its entry point as 128-bit division with remainder (the ABI of Rust's `u128_div_rem` on sBPF), and Phase 2 then divides natively: 0.49 µs per swap, against 5 to 9 µs with every division re-run (the latter measured on busy cores). The claim is tested before use: `trjitt_fission_certify_callee` runs the function and native arithmetic on edge cases and on pseudo-random operands of every pair of bit widths.

| Program | Entry | Claim | Vectors | Disagreements |
|---|---:|---|---:|---:|
| PumpSwap AMM (`pAMMBay6oce…`, ELF SHA-256 `f805e0e4…`) | 144528 | 128-bit unsigned division with remainder | 1,000,000 | 0 |

That is evidence from testing, not a proof that the function divides; a zero divisor is treated as a path that does not hold. Native evaluation gives the values only. The compute units the callee takes still come from re-running it, in Phase 3, so they do not depend on the claim.

## Soundness, in one paragraph

A recorded path is the transaction's execution with the shared bytes left as unknowns. Every place where an unknown could have changed what happened (a branch, a faulting division, an address, a length, what a syscall or the engine did with it) is either followed as an expression or pinned by a guard, or the transaction gets no path. So for any shared bytes on which the guards hold, executing the transaction takes the same instructions, makes the same syscalls and CPIs with the same engine verdicts, and leaves what the path's expressions say. The fold replaces only reads of bytes nothing writes, and a full execution that writes one stops the use of the fold. In Lean, `Trjitt/Decompile/PoolFission.lean` proves the batch theorem (`split_fission_batch_sound`: pre, reduce and post with fallback equal sequential execution whenever each transaction's reduce step is right) and `Trjitt/Decompile/PoolFissionSlice.lean` proves, for the extractor defined there over `Sbpf.runFuel`, that a digest whose guards hold reproduces the run (`concolic_fission_extract_sound`). That this C slicer is that extractor is not mechanized, and what it adds (CPI, choices for short branches, summarized calls, table lookups, the lamport sums, classes) rests on the argument above and on the conformance test.

## Running it

```
cc -std=gnu17 -O3 -march=native -pthread -Iinclude -Isim \
   tests/pool_fission_conformance.c sim/pool_fission.c sim/pool_fission_slice.c sim/trjitt_sim_engine.c \
   -L.lake/build/lib -lleansvm_jit -lm -o pool_fission_conformance
./pool_fission_conformance ELF_DIR SELL.bin BUY.bin 16384
```

`ELF_DIR` holds the programs by address; `SELL.bin` and `BUY.bin` are two transaction fixtures on one pool written by `gpu/elf_megakernel/capture.py --transaction`. `./pool_fission_conformance --replay ELF_DIR 3 FIXTURE.bin...` is the check of the table above. Environment: `FISSION_THREADS`, `FISSION_CPUS` (pin), `FISSION_PATHS` (recorded paths per transaction or class), `FISSION_INTRINSICS=1` (test and use native division), `FISSION_WALLETS=K`, `FISSION_SHAPES=1` (print the tapes), `FISSION_DUMP=file` (write the reduce problem). `TRJITT_FISSION_DEBUG=1` says why a sliced frame halted, why a transaction has no path and which callees became one operation.

## What is not done

- The GPU runs Phase 2 only, and only for batches whose every transaction has a recorded path that holds.
- A user per transaction is slower than in order on few cores. Making keys symbolic as well (so that transactions from different users are one class) is the change that would remove the per-transaction slice; program-address derivations and the engine's matching of CPI accounts by key are what it has to model.
- Phase 3 re-runs division calls to count instructions. A callee whose instruction count is a known function of its operands would not need that.
- A transaction that loads accounts through a lookup table, a fee payer that is shared and cannot pay, and builtin instructions other than System transfer and account creation on symbolic operands have no recorded path.
- The engine does not check rent exemption at the end of a transaction; neither does this.
