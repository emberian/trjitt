# Split execution of transactions that contend on one pool

When every transaction of a batch swaps on the same pool, executing them is one long critical section: each reads the reserves the one before it wrote. `sim/pool_fission.h` records, for each kind of transaction, how its outcome depends on the shared accounts' bytes, checks in parallel which transactions the record fits, and replays only the dependence in order.

On 65,536 real PumpSwap buys and sells on one mainnet pool, **each from a user of its own, it executes 859,616 swaps per second on 16 virtual CPUs of a shared server, 74 times the in-order execution on one of them**, and 326,243 per second on one. Every transaction's status, failing instruction, custom error code, compute units and fee, and every byte of every account, equal the in-order execution. The part that has to run in order takes about 60 ns per swap instead of 85 µs. [What it costs](#what-it-costs) has all the numbers.

Nothing in it names a program. The swap arithmetic, the fee tiers and the token transfers in the numbers below were recovered from the deployed ELFs by running them.

## How it works

**Grouping, parallel.** An account is *shared* when some transaction may write it and at least two name it, *own* when only one transaction names it. A **family** is a set of transactions of one structure: the same instructions over positions that hold, in every member, the same program or read-only account, a shared account of the same form, or an own account of the same form (owner, data length, flags). A **class** is a part of a family that names the same shared accounts. 65,536 swaps from as many users are two families (buys and sells) of one class each; sent by 16 wallets they are two families of 16 classes.

**Recording.** One member of a family is executed in the simulation engine with one change: call frames are run by a taint-tracking sBPF interpreter instead of native code (`trjitt_sim_worker_set_exec_hooks`; accounts, syscalls, CPI and account rules stay the engine's). Symbolic are every byte and the lamports of the shared accounts, and whatever differs between the members: addresses, and the words of own accounts' lamports, data and instruction data that are not the same in all of them. Everything else is concrete. Beside every register and every byte of stack, heap, instruction data and account data the interpreter keeps a shadow saying where the value comes from. 90% of the instructions of a PumpSwap swap have no shadow on their operands and run as they would anywhere. The rest are recorded:

- An instruction on a shadowed value adds an expression node, and a branch on one adds a **guard**: the path holds only while the comparison comes out the same.
- A use the interpreter does not follow symbolically (an address, a length, the input of a hash) adds the guard "this value is what it was here" and continues with the constant.
- A program-address derivation whose seeds hold a symbolic byte is recorded as a **query**: seeds and program as bytes with their sources, and the account whose address the result has to be. The bump is a value of its own.
- Where the engine compares addresses (the accounts and the program of a CPI, a signer against derived signers) the outcome is guarded, unless it follows from the addresses of one transaction being different from each other, which the grouping checks. `sol_memcmp_` on addresses is an expression.
- A forward branch that skips at most four register-only instructions is a **choice** between two values, and the instructions it skipped a compute-unit term. Rust's 128-bit multiply on sBPF branches on every carry.
- A callee that branches on symbolic values at least three times, makes no syscall and touches only its arguments, its own frames and read-only data is **one operation**, re-run on the actual arguments. 128-bit division is such a callee.
- A load from read-only data at a symbolic address is a **table lookup**. What the engine checks of lamports at every CPI and at exit is recorded as inequalities and exact 128-bit sums. The System program's transfer and account creation are modelled.

A builtin instruction outside that model, a store whose legality would depend on a symbolic byte, and a shared account resized, reassigned or closed leave no path; such transactions are executed in full in Phase 2.

**Folding, per class.** A shared byte that no recorded path stores a new value to has one value for the whole batch, so reads of it are constants and guards on it are decided. What is left of a path is a **shape**, cut into three tapes by what they need:

| Tape | Reads | Decides or computes | Runs |
|---|---|---|---|
| pre | the transaction's own words | may this transaction take the path; the reduce tape's parameters | Phase 1, parallel |
| reduce | parameters and shared bytes | does the path hold now; the stores to shared bytes | Phase 2, in order |
| post | own words and the shared words Phase 2 read | the transaction's own bytes, its compute units | Phase 3, parallel |

**Checking members, parallel.** A transaction may take a path only if every guard on its own bytes holds and every query of the path is answered as the path needs. The pre tapes of all paths of a class are merged into one, which computes shared expressions once and leaves the set of paths ruled out. Queries are answered in bulk: when the address is known, hashing finds the bump that gives it, and what remains are claims "this hash is a curve point" and "this one is not". Those are settled for thousands of hashes at a time by the Legendre symbols of 64 random products; a wrong claim passes with probability 2^-64, and a wrong one is identified and its search repeated exactly (`sim/pool_fission_pda.c`).

**More paths.** The batch is walked in order on a copy of the shared bytes. Transactions that no path holds for are told apart by the guards at which their paths fail, one of each kind is recorded on the bytes it saw, several side by side, and the walk goes on. A path is recorded only when, at the rate seen, about eight transactions that would take it are still to come. That is how a swap that fails its minimum output, or one in the next fee tier, is a recorded path and not a full execution.

**Phase 2, one thread.** If a path's guards hold on the current shared bytes, its stores are applied. If none of a transaction's paths holds, it is executed in full (`trjitt_sim_transaction_with_state`). When that changes a byte that folds took as constant, or the form of a shared account, transactions that name the account are executed in full from there on; the others are not affected.

**Phase 3, parallel.** Own accounts take the recorded image with the member's own bytes and the computed ones filled in. Compute units are the recorded number corrected by what the callees, the choices and the bump searches cost on the actual values. A transaction that would run past its budget is sent back to Phase 2 for full execution.

**Native code.** On x86-64 all tapes are compiled (`sim/pool_fission_jit.c`): nine registers allocated by next use, comparisons folded into the guards that follow them, the hardware divider for 128-bit division by 64-bit divisors. Callees are compiled from their sBPF with an instruction count per basic block; memory is reached only at addresses a dataflow pass has shown to be constants naming initialized bytes, and a callee it cannot show that for stays interpreted. The interpreter of the same tapes serves other machines and, with `native = 2`, runs beside the native code and compares.

## What it was checked against

`tests/pool_fission_conformance.c` builds one world from two captured mainnet transactions on the same PumpSwap pool (a `sell` and a `buy_exact_quote_in`, each with its account creation, wrapping and closing instructions: 5 and 8 top-level instructions, 26 and 28 accounts, up to 7 CPIs into Token, Token-2022, the fee program and the System program). Users get accounts at the addresses the programs derive. The reference executes the batch in order with the plain engine, carrying every written account forward; for the first 256 transactions it also derives a new snapshot per transaction and checks that both ways of carrying state agree.

| Batch | Transactions | Succeed | Fail minimum output | Other failures | Executed in full | Accounts compared | Differences |
|---|---:|---:|---:|---:|---:|---:|---:|
| A user per transaction | 65,536 | 51,876 | 12,699 | 961 | 23 | 229,398 (15.7 MB of data) | 0 |
| A user per transaction | 16,384 | 13,004 | 3,167 | 213 | 22 | 57,396 | 0 |
| A user per transaction, who pays the fee | 16,384 | 12,216 | 2,974 | 1,194 | 1,188 | 73,779 | 0 |
| A user per transaction, half of them attackers | 16,384 | 8,018 | 2,078 | 6,288 | 3,762 | 55,697 | 0 |
| 64 wallets | 16,384 | 13,021 | 3,363 | 0 | 4 | 284 | 0 |
| 16 wallets | 65,536 | 52,562 | 12,974 | 0 | 0 | 92 | 0 |
| 16 wallets, fee payer runs dry | 65,536 | 40,103 | 16,040 | 9,393 | 15,536 | 92 | 0 |
| A user per transaction, one path per family | 1,024 | 794 | 214 | 16 | 294 | 3,599 | 0 |

"Differences" counts transactions whose error kind, instruction index, custom code, compute units or fee differ, plus accounts whose existence, owner, lamports, length or any data byte differ. Runs without the native-division table, with every tape interpreted, and with native code and interpreter side by side give the same zeros.

**Attackers** name the wrong account or an account with the wrong contents: a token account of another owner or mint, an address that is not the derived one, the address of a lower bump, the pool's own vault as the user's account, a neighbour's account, a frozen one, one a byte short, one owned by the System program, the user itself as token account, a random bit flipped in the account or in the instruction, a user with next to no lamports, an amount of any magnitude. In the batch above 8,267 transactions do one of these; 4,902 of them still run on a recorded path, most often that of their own failure, and every outcome is the in-order one.

**Synthetic programs.** `tests/pool_fission_synthetic.c` asks what real swaps rarely do: a CPI on the account whose address the user's account data names, with and without a signer privilege; which of two addresses is lower; where a derived address that is nobody's account falls against a word every transaction rewrites; a hash of an address, which no path can follow. 26,624 transactions, 0 differences.

**The tests can fail.** Ten builds with one thing broken each (a division result, a comparison in the code generator, the address solver accepting any address or skipping its claims, a dropped guard, all guards dropped, bump costs or own bytes left out, a miscounted basic block, unguarded address comparisons) are each noticed by at least one run; the last only by the synthetic programs, which is why they exist. A table that wrongly claims a callee divides is noticed at run time: Phase 3 compares every native evaluation with the callee's own code, and the batch is reduced again without the table.

`gpu/pool_fission/fission_ref.c` is a second implementation of the reduce tape's semantics with no part of the engine linked in. On a recorded batch of 16,384 transactions from 16 wallets (`FISSION_DUMP`) it agrees with the engine on every path taken, every shared word read and every final shared byte.

Not reproduced for a transaction that takes a recorded path: its log lines, return data and inner-instruction records.

### Other programs

`pool_fission_conformance --replay` takes any captured transaction and executes three copies of it in a row on its own snapshot, so that the second and third see what the first left, with every account it may write shared. The 239 fixtures of the [five-venue benchmark](mainnet-defi-5venue.md), all compared like the batches above:

| Venue | Fixtures | Identical to in order | Copies on a recorded path | Copies executed in full | Operations per reduce tape |
|---|---:|---:|---:|---:|---:|
| Pump.fun bonding curve | 6 | 6 | 15 of 18 | 3 | 159 |
| PumpSwap AMM (18 pools, five instruction variants) | 30 | 30 | 87 of 90 | 3 | 229 |
| Meteora DAMM v2 and DLMM | 7 | 7 | 12 of 21 | 9 | 636 |
| Raydium CLMM and Orca Whirlpool | 5 | 5 | 15 of 15 | 0 | 422 |
| Prop AMM (`dammHkt7jm…`) | 191 | 191 | 573 of 573 | 0 | 529 |

One transaction of the Prop AMM is eight calls that work on a 516 kB shared account through some six hundred memory syscalls. Its tape has 573 stores; it had no paths while a tape could hold no more than 64. These are three copies of a transaction, though. In a batch of different ones nearly every one takes a path of its own, because each writes to the next slot of a ring buffer: see [Paths that are kept](#paths-that-are-kept). Six Meteora and Pump.fun fixtures resize or close a shared account, which a tape cannot express. This is three copies of one transaction per fixture, not a contended batch: it shows the slicer follows these programs soundly, not how fast a batch on them would be.

## What it costs

Each row is the second batch on an engine that is kept between batches (`trjitt_fission_rebind`), with 256 MB written in between to drive the first batch's data out of the caches. "In order" is the same engine executing the batch on one core with native code. Every run printed zero differences.


Threads on 16 virtual CPUs of a shared EPYC Genoa server, otherwise nearly idle:

| Batch | Threads | In order | Phase 1 | Phase 2 | Phase 3 | End to end | Swaps/s | vs in order |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 65,536, a user each | 1 | 5,534 ms | 174.9 ms | 4.85 ms | 21.2 ms | 200.9 ms | 326,243 | 27.6× |
| | 3 | 5,587 ms | 82.9 ms | 4.79 ms | 10.5 ms | 98.2 ms | 667,515 | 56.9× |
| | 8 | 5,778 ms | 76.9 ms | 4.88 ms | 7.6 ms | 89.3 ms | 733,611 | 64.7× |
| | 16 | 5,645 ms | 65.1 ms | 5.95 ms | 5.2 ms | 76.2 ms | 859,616 | 74.0× |
| 16,384, a user each | 1 | 1,411 ms | 59.2 ms | 2.17 ms | 5.2 ms | 66.6 ms | 245,994 | 21.2× |
| | 3 | 1,402 ms | 46.0 ms | 2.39 ms | 3.1 ms | 51.5 ms | 318,167 | 27.2× |
| | 8 | 1,413 ms | 32.1 ms | 2.16 ms | 1.5 ms | 35.8 ms | 457,413 | 39.4× |
| | 16 | 1,467 ms | 33.0 ms | 2.19 ms | 1.1 ms | 36.3 ms | 450,852 | 40.4× |
| 65,536, 16 wallets | 1 | 4,267 ms | 90.8 ms | 4.87 ms | 21.6 ms | 117.3 ms | 558,630 | 36.4× |
| | 3 | 4,163 ms | 75.0 ms | 6.51 ms | 11.6 ms | 93.2 ms | 703,114 | 44.7× |
| | 8 | 4,342 ms | 59.6 ms | 6.44 ms | 5.7 ms | 71.8 ms | 912,981 | 60.5× |
| | 16 | 4,135 ms | 71.4 ms | 5.60 ms | 3.5 ms | 80.6 ms | 813,381 | 51.3× |

**What has to run in order** is about 50 to 60 ns per swap on a recorded path with a user each, 75 to 110 ns with 16 wallets and 160 ns with 64 (more shapes, more code): some 233 to 248 operations with four divisions. For this part alone one pool could carry 6 to 20 million swaps per second. Interpreting the same tapes takes 0.5 µs.

**Where the rest goes.** One core of the server spends per transaction 0.85 µs on grouping (reading the accounts), 0.8 µs on two address derivations, 0.6 µs on the merged pre tape and 0.3 µs on Phase 3. Those parts are parallel, though memory-bound, so they stop scaling before the threads run out. Recording is not: a batch of 65,536 needs 24 recordings of 0.8 ms in 6 rounds that wait for each other, plus the walk itself, 20 to 30 ms together. That is why 16 threads are not much faster than 8, and why a batch of 16,384 reaches lower rates than one of 65,536.

**Attackers cost what they cost in order.** A transaction that names an account twice, or of which there are too few to record, is executed in full, at the in-order price of 60 to 90 µs, in the part that is serial. The attack batch above (16,384 transactions, half of them attackers) runs 2.5 times as fast as in order on 8 threads of the server; with one attacker in ten it is 6.9 times.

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

These numbers are from before the CPU ran the tapes as native code; the CPU row is `fission_ref`, an interpreter. **The engine itself now reduces such a batch in about 1 ms on one core, so one core keeps pace with the GPU's reduce stage at 64 pools and is some fifty times faster on one.** Against the interpreter:

**One pool is slower on the GPU than on one CPU core, by a factor of 2 to 3.** A pool is one sequential stream of some 290 operations per digest, and a wave is a slow sequential machine: 165 ns per operation interpreting the tape, 3.4 µs per transaction after the host generates straight-line GLSL for the 16 most used shapes and compiles it at start-up (7 s the first time). The other 31 lanes of the wave help only with the 128-bit divisions: lane j holds j times the divisor and `subgroupBallot` yields five quotient bits per round, which made generated code 1.6 to 3.1 times faster than one bit per round. The GPU pays across pools: the reduce stage takes the same 52 ms for 1 to 64 pools, so from about three pools it is ahead of a core, and at 64 it does the work of 22 to 31 of them.

These are rates for Phase 2 alone, on digests the CPU has already extracted, of batches in which no transaction needs full execution (the reducer stops at one that does and says where; continuing after the host has executed it is not implemented). Phases 1 and 3 run on the CPU and cost more than Phase 2 on either device, so none of these is an end-to-end number.

## Calls evaluated natively

A table can name a callee by the SHA-256 of its program's ELF and its entry point as 128-bit division with remainder (the ABI of Rust's `u128_div_rem` on sBPF); Phase 2 then divides natively. The claim is tested before use: `trjitt_fission_certify_callee` runs the function and native arithmetic on edge cases and on pseudo-random operands of every pair of bit widths.

| Program | Entry | Claim | Vectors | Disagreements |
|---|---:|---|---:|---:|
| PumpSwap AMM (`pAMMBay6oce…`, ELF SHA-256 `f805e0e4…`) | 144528 | 128-bit unsigned division with remainder | 1,000,000 | 0 |

That is evidence from testing, not a proof that the function divides. It does not have to be relied on: Phase 3 runs the callee's own code, compiled to x86-64, for every call of every transaction, because compute units need its instruction count, and compares the results with what native division gives on the same operands. A disagreement withdraws the table and reduces the batch again. A zero divisor is a path that does not hold.

## Inside a validator

A validator has a runtime of its own, and only that runtime's outcomes count. For such a caller (`TrjittFissionOptions`):

- **`execute`** replaces the simulation engine wherever a transaction is executed in full. The caller gets the shared accounts as they are at that point of the batch and returns the outcome and the accounts afterwards.
- **`certify`** also runs transactions that took a recorded path through `execute`, on the state they met, and compares outcome, compute units, fee and every byte of every account they may write. `TRJITT_FISSION_CERTIFY_PATHS` does so for the first transaction on each path, `TRJITT_FISSION_CERTIFY_ALL` for all. A path that is contradicted is dropped and the batch reduced again. One confirmed transaction does not prove a path: it catches a rule the simulation engine lacks, not a mistake that shows on other operands only.
- **`keep_rent_exempt`** adds a guard for every balance a path computes, that it stays at or above the rent-exempt minimum. The simulation engine itself does not check rent at the end of a transaction.
- **`external_threads`** runs the engine on the caller's threads (`trjitt_fission_open`, `_serve`, `_close`), and `trjitt_fission_set_full` names transactions that are to be executed in full.
- `trjitt_sim_snapshot_add_accounts` enters many accounts at once and can borrow their data.

The engine is part of `libleansvm_jit`. `trjitt_fission_abi` lets a caller that loads the library at run time check that it means the same structures.

Its first such caller found four mistakes: the fee of a failed transaction was not taken when all fee payers had the same balance (`FISSION_OWN_PAYER=2`); a path that runs out of compute units was charged its recorded number corrected by the length of short branches, where the charge is the whole limit; the simulation engine did not charge the rest of the limit for a fault of the program (SIMD-0182); and the contents of a shared account that had been resized could be read after they were freed. `FISSION_OWN_PAYER=2` covers the first, the caller's own tests the others.

## Paths that are kept

A batch folds its paths against the bytes that nothing in it writes. That makes the tapes short, and ends their use with the batch. Where a block has few transactions of a kind but every block has them, as with a market maker's quote updates on mainnet, recording costs more than it saves. `TrjittPathStore` keeps paths instead.

**Everything is an input.** A kept path takes nothing for granted that can differ between two transactions of one *structure*: account data and lamports, addresses, instruction data and the clock are read when it runs. A structure is the header, the instructions with the lengths of their data, the programs by content, and at every other position the owner, length and flags of the account. So one path, with its native code, serves every market and every wallet of that form in any later block.

**One form for many messages.** Two wallets write the same swap differently: another compute unit limit, a price or none, the ComputeBudget instructions in another order, and the accounts sorted by addresses that differ from user to user. None of that changes what the programs do once the host has worked out the limits and taken the fee. So a transaction is first put into a normal form: no ComputeBudget instructions, no accounts that nothing else names, and the rest in the order in which the instructions name them. The outcome is given for the message as it came, with 150 units for each ComputeBudget instruction that ran. Accounts from lookup tables are accounts like any other once `trjitt_sim_tx_resolve` has put them in their places; a batch does that itself.

**Compute units.** The limit is not part of the structure. The last guard of a tape compares the units the path takes with the limit in the tape's memory, so a path recorded once holds for every limit it fits in, and a transaction that is one unit short is executed in full and fails as it should. `certifyFissionTape_budget` (`FissionTapeSound.lean`) is the theorem: a certified tape does what the programs do with any budget that is at least the units it gives.

**Windows.** The Prop AMM writes each quote into the next slot of a ring of 1,024 entries of 504 bytes. A path recorded with fixed addresses would hold once in 1,024 times. The slicer therefore lets an address in account data stay an expression. The bytes reached through one such expression (but for a constant) are a window, which lies where it was recorded plus what the expression differs by. Three kinds of guards make that sound:

- the window stays inside the account and off every byte the path reaches at a fixed address,
- two windows of one account do not overlap if one of them is written,
- windows that did share a byte move together.

An address that is anything else is pinned to its value, as before.

**Recorded beside, used after.** One thread can record while another runs transactions. A new path is not used before `trjitt_path_publish`, so that the caller can first compare it with an execution of its own.

| | 191 captured Prop AMM transactions, eight times each in a row |
|---|---:|
| Paths recorded | 2 |
| Runs on them | 1,526 of 1,528 |
| Differences from execution in full | 0 |
| One run, accounts in cache | 1.6 us, for 98,102 compute units |
| Its tape | 3,656 operations, of 89,964 instructions executed |

`tests/path_store_conformance.c` runs captured transactions again and again, each on what the last left, with bytes of accounts, instruction data, balances, the clock and addresses changed at random before some of the runs, and executes every run in full as well. Over four seeds and all five venues: no difference, also in the runs with changes that still succeed. In a validator's block executor 24,183 mainnet transactions on kept paths were executed in full as well, without a difference. Each of the following makes that test or the validator's own fail: a seventh of the guards dropped, windows allowed to overlap, to leave the account or to move apart, the clock taken as constant, compute units not corrected for short branches, programs not compared, seeds not compared, limits not compared.

**Certified in Lean.** The recorder is C and not proved. What it records is checked: after it has a tape, `trjitt_path_record` hands it to `trjitt_certify_fission_tape` with the ELF files of the programs and the *shape* of the transaction: its accounts (address where it is fixed, owner, length, rights), its instructions, and which of their bytes vary. The checker runs the whole transaction symbolically on the tape's own values. It lays out each program's input itself, follows the calls programs make to each other to any depth, the System program's transfers and account creations inside them, return data, address derivation, sysvars and logs, and accepts the tape only if its guards decide every branch, address and division, and its stores, result and units are the transaction's. `certifyFissionTape_sound` (`Trjitt/Decompile/FissionTapeSound.lean`): on every state of the accounts on which the tape's guards hold, the instructions run on the reference machine (`FissionTx.lean`; each program on `Sbpf.runFuel`) to their ends, use the tape's units, and leave the tape's lamports, and the tape's data for every account that has lamports, with owner and length as they were; or one of them returns the recorded error. `certified_agree`: two certified paths of one shape that both hold on a state agree on it, so the order in which a store tries its paths does not matter. `FissionTapeWitness.lean` shows that the built-in system calls meet the theorem's hypotheses (`honest_builtin`), and has three broken tapes that are refused whatever hints come with them; `tests/FissionWitness.lean` runs the check on both kinds.

Only a path that was proved is kept; `TrjittPathStats.n_unproved` counts the others. A program function that the tape re-runs is followed once for all its inputs, with the ways through it joined where they meet (`calleeOk`), and a transaction that fails inside an inner call has a certificate like any other. Outside the theorem: that a transaction which takes the path has its shape, which the store compares; what the runtime checks around programs (fee, rent, balances, who may write to an account); and the native code of a tape. `tests/fission_cert_mutations.c` changes real certificates in one place: every changed store, constant and unit count is refused; a dropped guard is refused unless the theorem holds without it. A message of bytes that vary is followed where the path's guards keep it ASCII: `sol_log_` stops a program at bytes that are not UTF-8, and the recorder guards against that.

What the theorem leaves out: that the layout and entry state handed over are the transaction's, what the runtime checks around the programs (fees, rent, balances, write permissions), and the native code a tape is compiled to.

**A store for several processes.** `trjitt_path_store_new_shared` puts a store of kept paths, and their code, in memory that several processes map at the same addresses: one records, the others run, without a system call. Code that has to be good in all of them may not name what lies elsewhere in each: it calls through a small table that every process fills in for itself, and read-only data of programs is copied into the shared memory first. Nor is there an interpreter to fall back on, so a path whose callees have no native code is not kept, and one that needs the interpreter for some arguments does not hold for them. With `PATHS_SHARED=1` the same test runs on such a store and then looks through all constants in the code for addresses of its own process.

**Derived addresses.** Most swaps on Pump.fun, PumpSwap and Meteora derive addresses from the mints and wallets they name, and compare them with the accounts they were given. The tape derives them too: a derivation is an operation whose operands are the words of the seeds and whose results are the address, the bump and the compute units the search took, which differ from wallet to wallet. What the program makes of the address is then guards like any others. The answers are kept in a table that all threads read without a lock, since a derivation depends on nothing but its seeds. In the checker the program's derivation has to be the tape's: same seeds, as expressions, same program (`derived_spec`, `FissionTapePda.lean`), and the signers of an inner call are found the same way.

| captured transactions, each sent by six users: new wallets, addresses derived again, other limits, shuffled messages, half of them version 0 | paths before | runs of the other users on a path before | paths now | on a path now |
|---|---:|---:|---:|---:|
| Prop AMM (60) | 305 | 0 of 300 | 5 | 300 of 300 |
| PumpSwap (30) | 180 | 0 of 150 | 37 | 143 of 150 |
| Meteora (7) | 24 | 0 of 35 | 4 | 20 of 35 |
| Whirlpool and Raydium CLMM (5) | 6 | 0 of 25 | 6 | 0 of 25 |

(`PATHS_USERS=6`; the Prop AMM fixtures ran in five stores.) No run differs from execution in full. Of Meteora's transactions three close or create an account; the CLMM paths that are missing are ones the checker does not accept. An address of a lower bump takes a path only where the program does not mind it, or fails the way it fails; a limit one unit below what the transaction takes never does.

**Limits and fees.** A version 1 message has its compute unit limit, heap size and fee in the header, where the engine does not look. A host can give the limits with the transaction and take the fee itself (`TRJITT_SIM_HOST_LIMITS`, `TRJITT_SIM_HOST_FEE`). Then two transactions that differ only in what they pay, or in how much they allow, are on the same paths.

**Loading a program.** Recording interprets. With the mode `TRJITT_SIM_MODE_INTERPRET` a program is decoded and not compiled: 0.2 to 6 ms for the programs of the five venues, instead of 2 to 55 ms with the fastest compiler.

Not recorded: a transaction that creates, resizes or closes an account, and what a batch cannot record either.

## Soundness, in one paragraph

A recorded path is the execution of one family member with the shared bytes, the addresses and the varying words of own accounts left as unknowns. Every place where an unknown could have changed what happened (a branch, a faulting division, an address, a length, a comparison of addresses, what a syscall or the engine did with it) is either followed as an expression, recorded as a derivation to be repeated, or pinned by a guard, or there is no path. What is concrete is equal in every member, because the grouping compares it. So for any member and any shared bytes on which guards and derivations hold, executing the transaction takes the same instructions, makes the same syscalls and CPIs with the same engine verdicts, and leaves what the path's expressions say. The fold replaces only reads of bytes nothing writes, and a full execution that changes one stops the use of the folds that relied on it. Two steps are probabilistic: hashes are taken to be free of collisions, as everywhere on chain, and a batch of curve-point claims passes with a wrong one with probability 2^-64. In Lean, `Trjitt/Decompile/PoolFission.lean` proves the batch theorem (`split_fission_batch_sound`: pre, reduce and post with fallback equal sequential execution whenever each transaction's reduce step is right) and `Trjitt/Decompile/PoolFissionSlice.lean` proves, for the extractor defined there over `Sbpf.runFuel`, that a digest whose guards hold reproduces the run (`concolic_fission_extract_sound`). Tapes of kept paths without inner calls are certified one by one, as described above. That this C slicer is that extractor in general is not mechanized, and neither are the code generator and what the slicer adds (CPI, choices for short branches, summarized calls, table lookups, the lamport sums, families, address queries and the windows of kept paths): those rest on the argument above and on the tests.

## Concentrated liquidity

Between two initialized ticks a Whirlpool or a Raydium CLMM pool has one liquidity, and an exact-input swap reads and writes a few words of it. `sim/pool_fission_clmm.h` reduces a run of such swaps: it moves the Q64.64 price once per swap, books the fee, the fee growth and the vaults, and returns at the first swap that reaches a tick, which the caller executes in full before calling again. A swap that fails its minimum or whose price limit the price has passed leaves the pool as it is; one that stops at its limit before the tick is a partial fill.

[`Trjitt/PoolFissionClmm.lean`](../Trjitt/PoolFissionClmm.lean) proves the reducer equal to the walk that divides at every step for the amount that reaches the next tick: `boundaryA` and `boundaryB` show that the moved price decides the same thing. `clmm_split_batch_sound` puts it into the three phases on a bank, `step_conserves` and `runSwaps_conserves` say that no tokens appear or vanish, over any mix of fills, failures and crossings, and `tick_guard_needed` and `rounding_drift` show what happens without the comparison with the tick and when amounts are added up first.

`tests/pool_fission_clmm.c` compares the C code with a walk that has its own 512-bit arithmetic: 10,000 runs of 24 swaps, 53% filled, 6% through a tick, prices from 2^40 to 2^90, no difference; each of ten builds with one thing broken is noticed. `tests/ClmmVectors.lean` recomputes runs with the definitions the theorems are about. A swap takes about 30 ns on one core of an i9-12900 (`--bench`; the machine was busy).

The engine above does not call it. Its arithmetic comes from the program that ran, this one's from the venue's source, so it is for callers who know that a program computes this. Exact-output swaps, the fee growth a tick records when crossed, reward growth and mint transfer fees are not in it.

```
cc -std=gnu17 -O3 tests/pool_fission_clmm.c -lm -o pool_fission_clmm && ./pool_fission_clmm
./pool_fission_clmm --emit runs.txt 1000 24 5 && lake env lean --run tests/ClmmVectors.lean runs.txt
```

## Running it

```
cc -std=gnu17 -O3 -march=native -pthread -Iinclude -Isim \
   tests/pool_fission_conformance.c sim/pool_fission.c sim/pool_fission_slice.c sim/pool_fission_jit.c \
   sim/pool_fission_pda.c sim/pool_fission_cert.c sim/trjitt_sim_engine.c \
   -L.lake/build/lib -lleansvm_jit -lm -o pool_fission_conformance
FISSION_INTRINSICS=1 FISSION_THREADS=8 ./pool_fission_conformance ELF_DIR SELL.bin BUY.bin 65536
```

`ELF_DIR` holds the programs by address; `SELL.bin` and `BUY.bin` are two transaction fixtures on one pool written by `gpu/elf_megakernel/capture.py --transaction`. `./pool_fission_conformance --replay ELF_DIR 3 FIXTURE.bin...` is the check of the table above, and `tests/pool_fission_synthetic.c`, built with the same sources in its place, needs no fixtures. The environment variables are listed at the top of each test; `FISSION_ADVERSARIAL=50` makes half the users attackers, `FISSION_WARM=1` measures the second batch of an engine, `FISSION_NATIVE=2` compares native code with the interpreter, `FISSION_SHAPES=1` prints the tapes. `tests/path_store_conformance.c`, built with the same sources, takes `ELF_DIR ROUNDS FIXTURE.bin...`; `PATHS_SPIN=100000` measures the last path. `TRJITT_FISSION_DEBUG=64` says how the batch was walked and what was recorded.

## What is not done

- With a user per transaction the batch as a whole stays below a million swaps per second on the machines measured; the serial recording rounds and memory-bound grouping are what is in the way. Paths recorded for one batch are not reused in the next. A path store does that, but its tapes are longer: nothing in them is folded away.
- The GPU runs Phase 2 only, and only for batches whose every transaction has a recorded path that holds. Its shaders do not know the byte-order comparison the slicer now has (`TRJITT_FX_CMP8`), which has not occurred in a reduce tape so far.
- An own account hashed by anything but a program-address derivation (`sol_sha256` of an address, say) pins the path to one user; the engine gives such a family up after three tries and executes it in full.
- A batch puts no message into a normal form, as a path store does: two transactions with their ComputeBudget instructions in different places are of two families.
- A fee payer that cannot pay and builtin instructions other than System transfer and account creation on symbolic operands have no recorded path.
- The code generator is x86-64 only.
- The simulation engine does not check rent exemption at the end of a transaction; neither does this unless `keep_rent_exempt` is set.
