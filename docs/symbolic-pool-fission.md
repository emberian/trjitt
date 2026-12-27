# Split execution and dynamic trace synthesis

A swap executes tens of thousands of instructions, and nearly all of them are the same from one swap to the next. This page describes two ways in which `trjitt` uses that. Both record how a transaction ran, as a function of what may differ next time.

- **Split execution** is for one batch of transactions that write the same account. What a transaction needs of the contended account is worked out in parallel, and only that is replayed in order.
- **Dynamic trace synthesis** is for transactions that return block after block, a few at a time. The recording becomes straight code, a *synthesized trace*, which later transactions of other users run on. A trace is used only if a checker written and proved in Lean accepts it. **Merged trace graphs** extend this to programs whose traces rarely repeat.

The C interface is [`sim/pool_fission.h`](../sim/pool_fission.h). Its names for the second method (`TrjittPathStore`, `trjitt_path_*`, `TRJITT_PATH_*`) say path; what they store is synthesized traces.

On 65,536 PumpSwap buys and sells on one mainnet pool, each from a user of its own, split execution runs 859,616 swaps per second on 16 virtual CPUs of a shared server, 74 times the execution in order on one of them, and 326,243 per second on one. Every transaction's status, failing instruction, custom error code, compute units and fee, and every byte of every account, equal those of execution in order. The part that has to run in order takes about 60 ns per swap instead of 85 µs. [What it costs](#what-it-costs) has the numbers. A synthesized trace runs a market maker's quote update of 98,102 compute units in 1.6 µs.

No program is named in either method. The swap arithmetic, the fee tiers and the token transfers in the numbers below were recovered from the deployed ELF files by running them.

| | Proved in Lean | Tested |
| :--- | :--- | :--- |
| Split execution | The three-phase method, for whole transactions with the calls between their programs, made from certified traces (`certified_cpi_batch_fission_sound`) | The C engine, against execution in order |
| Synthesized traces | Every single trace, before it may run (`certifyFissionTape_sound`), and its machine code on x86-64 and ARM64 (`x64_paths_run`, `arm64_paths_run`) | The recorder, the comparison of forms, setting up a run of the code and storing its results |
| A chain of transactions on private copies, committed once | That it is the chain in order (`window_serial`), down to the x86-64 processor for traces that derive no addresses (`window_x64`) | The C that takes the fee, compares shapes and copies accounts |
| Code of a trace, for a program without inner calls | The code, for every trace (`kept_sound`) and as machine code (`image_x64`, `image_arm64`) | Gathering its inputs and writing its results |
| Merged trace graphs | Every graph and all code that is synthesized, without a check when it is made, and taking a run back (`kept_kind_sound`) | Setting up a run and reading its result (`ffi/kind_run.h`) |

- [Recording](#recording)
- [Split execution of a batch](#split-execution-of-a-batch), [checks](#what-it-was-checked-against), [cost](#what-it-costs), [on a GPU](#phase-2-on-a-gpu), [in a validator](#inside-a-validator)
- [Synthesized traces](#synthesized-traces), [other users](#a-trace-holds-for-other-users), [the certificate](#the-certificate), [their code](#from-a-trace-to-proved-code), [chains](#many-transactions-one-commit)
- [Merged trace graphs](#merged-trace-graphs)
- [Why it is sound](#why-it-is-sound)
- [Concentrated liquidity](#concentrated-liquidity)
- [Running it](#running-it), [What is not done](#what-is-not-done)

## Recording

An interpreter of the simulation engine runs one transaction from its first instruction to its last, with the calls between its programs. (CPI and account rules stay the engine's.) What may differ next time is symbolic: every byte and the lamports of shared accounts, and whatever differs between the transactions that are to use the recording, such as addresses, amounts and words of their own accounts. Everything else is concrete.

Beside every register and every byte of stack, heap, instruction data and account data the interpreter keeps a shadow that says where the value comes from. 90% of the instructions of a PumpSwap swap have no shadow on their operands and run as they would anywhere. The rest are recorded:

- An instruction on a shadowed value adds an expression node, and a branch on one adds a **guard**: the recording holds only while the comparison comes out the same.
- A use the interpreter does not follow symbolically (an address, a length, the input of a hash) adds the guard "this value is what it was here" and continues with the constant.
- A program-address derivation whose seeds hold a symbolic byte is recorded as a derivation of its own: seeds and program as bytes with their sources, and the account whose address the result has to be. The bump is a value of its own.
- Where the engine compares addresses (the accounts and the program of a CPI, a signer against derived signers) the outcome is guarded, unless it follows from the addresses of one transaction being different from each other. `sol_memcmp_` on addresses is an expression.
- A forward branch that skips at most four register-only instructions is a **choice** between two values, and the instructions it skipped a compute-unit term. Rust's 128-bit multiply on sBPF branches on every carry.
- A callee that branches on symbolic values at least three times, makes no syscall and touches only its arguments, its own frames and read-only data is **one operation**, re-run on the actual arguments. 128-bit division is such a callee.
- A load from read-only data at a symbolic address is a **table lookup**. What the engine checks of lamports at every CPI and at exit is recorded as inequalities and exact 128-bit sums. The System program's transfer and account creation are modelled.

A builtin instruction outside that model, a store whose legality would depend on a symbolic byte, and an account that is resized, reassigned or closed cannot be recorded. Such transactions are executed in full.

The result is a **tape**: a list of operations on values, with guards, stores and a formula for the compute units.

## Split execution of a batch

**Grouping, parallel.** An account is *shared* when some transaction may write it and at least two name it, *own* when only one transaction names it. A **family** is a set of transactions of one structure: the same instructions over positions that hold, in every member, the same program or read-only account, a shared account of the same form, or an own account of the same form (owner, data length, flags). A **class** is a part of a family that names the same shared accounts. 65,536 swaps from as many users are two families (buys and sells) of one class each; sent by 16 wallets they are two families of 16 classes.

**Folding, per class.** A shared byte that no recording of the batch stores a new value to has one value for the whole batch, so reads of it are constants and guards on it are decided. What is left is a **shape**, cut into three tapes by what they need:

| Tape | Reads | Decides or computes | Runs |
|---|---|---|---|
| pre | the transaction's own words | may this transaction use the recording; the reduce tape's parameters | Phase 1, parallel |
| reduce | parameters and shared bytes | does the recording hold now; the stores to shared bytes | Phase 2, in order |
| post | own words and the shared words Phase 2 read | the transaction's own bytes, its compute units | Phase 3, parallel |

**Checking members, parallel.** A transaction may use a recording only if every guard on its own bytes holds and every derivation is answered as the recording needs. The pre tapes of all recordings of a class are merged into one, which computes shared expressions once and leaves the set of recordings ruled out. Derivations are answered in bulk: when the address is known, hashing finds the bump that gives it, and what remains are claims "this hash is a curve point" and "this one is not". Those are settled for thousands of hashes at a time by the Legendre symbols of 64 random products; a wrong claim passes with probability 2^-64, and a wrong one is identified and its search repeated exactly (`sim/pool_fission_pda.c`).

**More recordings.** The batch is walked in order on a copy of the shared bytes. Transactions that no recording holds for are told apart by the guards that fail, one of each kind is recorded on the bytes it saw, several side by side, and the walk goes on. A transaction is recorded only when, at the rate seen, about eight others like it are still to come. That is how a swap that fails its minimum output, or one in the next fee tier, gets a recording and not a full execution. A round of recording as a whole has to be worth it too: at least 64 transactions like those it is for must still be to come.

A class of fewer than eight members gets only the three recordings of its family that have held most often. Folding a recording for a class takes a fraction of a millisecond's work, however few the members are, and executing one transaction takes less than folding twenty. Two transactions that name an account of one of them are such a class each.

**Failures that need no Phase 2, parallel.** What no recording holds for has to be executed, and mostly it fails. So the engine executes it here already, on all threads, with the bytes that recorded paths change taken out of the programs' memory (`trjitt_sim_transaction_blind`). A run that ends in an error and never missed one of these bytes ends like that at its turn, and all that Phase 2 does is take the fee. The same goes for a payer that cannot pay the fee. If a full execution in Phase 2 changes any other byte of a shared account, the results of transactions that name it are thrown away. This only helps with programs that look at a transaction's own accounts first. PumpSwap reads all of its accounts, the pool's vaults among them, before it checks any. So the engine tries 32 transactions and goes on only if enough of them come out decided. A message that names an account twice is refused without running anything, as in Agave (`AccountLoadedTwice`).

**Phase 2, one thread.** If the guards of a recording hold on the current shared bytes, its stores are applied. If none holds, and Phase 1 has not decided it, the transaction is executed in full (`trjitt_sim_transaction_with_state`). When that changes a byte that folds took as constant, or the form of a shared account, transactions that name the account are executed in full from there on; the others are not affected.

**Phase 3, parallel.** Own accounts take the recorded image with the member's own bytes and the computed ones filled in. Compute units are the recorded number corrected by what the callees, the choices and the bump searches cost on the actual values. A transaction that would run past its budget is sent back to Phase 2 for full execution.

**Native code.** On x86-64 the tapes of a batch are compiled by a generator written in C (`sim/pool_fission_jit.c`), which is tested and not proved; [synthesized traces](#from-a-trace-to-proved-code) do not use it. It has nine registers allocated by next use, comparisons folded into the guards that follow them, the hardware divider for 128-bit division by 64-bit divisors. Callees are compiled from their sBPF with an instruction count per basic block; memory is reached only at addresses a dataflow pass has shown to be constants naming initialized bytes, and a callee it cannot show that for stays interpreted. The interpreter of the same tapes serves other machines and, with `native = 2`, runs beside the native code and compares.

## What it was checked against

`tests/pool_fission_conformance.c` builds one world from two captured mainnet transactions on the same PumpSwap pool (a `sell` and a `buy_exact_quote_in`, each with its account creation, wrapping and closing instructions: 5 and 8 top-level instructions, 26 and 28 accounts, up to 7 CPIs into Token, Token-2022, the fee program and the System program). Users get accounts at the addresses the programs derive. The reference executes the batch in order with the plain engine, carrying every written account forward; for the first 256 transactions it also derives a new snapshot per transaction and checks that both ways of carrying state agree.

| Batch | Transactions | Succeed | Fail minimum output | Other failures | Executed in full | Accounts compared | Differences |
|---|---:|---:|---:|---:|---:|---:|---:|
| A user per transaction | 65,536 | 51,876 | 12,699 | 961 | 23 | 229,398 (15.7 MB of data) | 0 |
| A user per transaction | 16,384 | 13,004 | 3,167 | 213 | 22 | 57,396 | 0 |
| A user per transaction, who pays the fee | 16,384 | 12,216 | 2,974 | 1,194 | 23 | 73,779 | 0 |
| A user per transaction, half of them attackers | 16,384 | 9,165 | 2,132 | 5,087 | 1,039 | 55,250 | 0 |
| 64 wallets | 16,384 | 13,021 | 3,363 | 0 | 4 | 284 | 0 |
| 16 wallets | 65,536 | 52,562 | 12,974 | 0 | 0 | 92 | 0 |
| 16 wallets, fee payer runs dry | 65,536 | 40,103 | 16,040 | 9,393 | 15,536 | 92 | 0 |
| A user per transaction, one recording per family | 1,024 | 794 | 214 | 16 | 294 | 3,599 | 0 |

"Differences" counts transactions whose error kind, instruction index, custom code, compute units or fee differ, plus accounts whose existence, owner, lamports, length or any data byte differ. Runs without the native-division table, with every tape interpreted, and with native code and interpreter side by side give the same zeros.

**Attackers** name the wrong account or an account with the wrong contents: a token account of another owner or mint, an address that is not the derived one, the address of a lower bump, the pool's own vault as the user's account, a neighbour's account, a frozen one, one a byte short, one owned by the System program, the user itself as token account, a random bit flipped in the account or in the instruction, a user with next to no lamports, an amount of any magnitude, a message that names an address twice. In the batch above 8,325 transactions do one of these; 6,844 of them still run on a recording, most often that of their own failure, and every outcome is the in-order one.

**Synthetic programs.** `tests/pool_fission_synthetic.c` asks what real swaps rarely do: a failure decided in Phase 1 that a later write to the shared account changes; a CPI on the account whose address the user's account data names, with and without a signer privilege; which of two addresses is lower; where a derived address that is nobody's account falls against a word every transaction rewrites; a hash of an address, which no recording can follow. 26,624 transactions, 0 differences.

**The tests can fail.** Ten builds with one thing broken each (a division result, a comparison in the code generator, the address solver accepting any address or skipping its claims, a dropped guard, all guards dropped, bump costs or own bytes left out, a miscounted basic block, unguarded address comparisons) are each noticed by at least one run; the last only by the synthetic programs, which is why they exist. So are six more, which break what Phase 1 decides: no bytes hidden, a run that missed one believed, a fee not taken from a shared payer or from the transaction's own, a later write not noticed, recordings admitted without their check. A table that wrongly claims a callee divides is noticed at run time: Phase 3 compares every native evaluation with the callee's own code, and the batch is reduced again without the table.

`gpu/pool_fission/fission_ref.c` is a second implementation of the reduce tape's semantics with no part of the engine linked in. On a recorded batch of 16,384 transactions from 16 wallets (`FISSION_DUMP`) it agrees with the engine on every recording used, every shared word read and every final shared byte.

Not reproduced for a transaction that runs on a recording: its log lines, return data and inner-instruction records.

### Other programs

`pool_fission_conformance --replay` takes any captured transaction and executes three copies of it in a row on its own snapshot, so that the second and third see what the first left, with every account it may write shared. The 239 fixtures of the [five-venue benchmark](mainnet-defi-5venue.md), all compared like the batches above:

| Venue | Fixtures | Identical to in order | Copies on a recording | Copies executed in full | Operations per reduce tape |
|---|---:|---:|---:|---:|---:|
| Pump.fun bonding curve | 6 | 6 | 15 of 18 | 3 | 159 |
| PumpSwap AMM (18 pools, five instruction variants) | 30 | 30 | 87 of 90 | 3 | 229 |
| Meteora DAMM v2 and DLMM | 7 | 7 | 12 of 21 | 9 | 636 |
| Raydium CLMM and Orca Whirlpool | 5 | 5 | 15 of 15 | 0 | 422 |
| Prop AMM (`dammHkt7jm…`) | 191 | 191 | 573 of 573 | 0 | 529 |

One transaction of the Prop AMM is eight calls that work on a 516 kB shared account through some six hundred memory syscalls. Its tape has 573 stores; it had no recording while a tape could hold no more than 64. In a batch of different ones nearly every one needs a recording of its own, because each writes to the next slot of a ring buffer; [synthesized traces](#synthesized-traces) solve that. Six Meteora and Pump.fun fixtures resize or close a shared account, which a tape cannot express. This is three copies of one transaction per fixture, not a contended batch: it shows that the recorder follows these programs, not how fast a batch on them would be.

## What it costs

Each row is the second batch on an engine that is kept between batches (`trjitt_fission_rebind`), with 256 MB written in between to drive the first batch's data out of the caches. "In order" is the same engine executing the batch on one core with native code. Every run printed zero differences. Threads on 16 virtual CPUs of a shared EPYC Genoa server, otherwise nearly idle:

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

**What has to run in order** is about 50 to 60 ns per swap on a recording with a user each, 75 to 110 ns with 16 wallets and 160 ns with 64 (more shapes, more code): some 233 to 248 operations with four divisions. For this part alone one pool could carry 6 to 20 million swaps per second. Interpreting the same tapes takes 0.5 µs.

**Where the rest goes.** One core of the server spends per transaction 0.85 µs on grouping (reading the accounts), 0.8 µs on two address derivations, 0.6 µs on the merged pre tape and 0.3 µs on Phase 3. Those parts are parallel, though memory-bound, so they stop scaling before the threads run out. Recording is not: a batch of 65,536 needs 24 recordings of 0.8 ms in 6 rounds that wait for each other, plus the walk itself, 20 to 30 ms together. That is why 16 threads are not much faster than 8, and why a batch of 16,384 reaches lower rates than one of 65,536.

**Attackers cost more than they pay for in work, but less than they did.** The same batches of 16,384 on the engine before and after commit `42cb29c`, medians of five runs on three isolated cores at 4 GHz (Ryzen AI 9 HX PRO 370), one thread each:

| Attackers | In order | Before | | After | | Phase 1 | Phase 2 | Executed in full |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| none | 894 ms | 39.7 ms | 22.7× | 38.7 ms | 23.1× | 33.4 → 32.6 ms | 4.0 → 4.0 ms | 34 → 34 |
| one in ten | 879 ms | 91.5 ms | 9.6× | 80.0 ms | 11.0× | 68.4 → 63.0 ms | 20.1 → 14.0 ms | 509 → 250 |
| half | 781 ms | 343.7 ms | 2.3× | 174.8 ms | 4.5× | 274.5 → 118.0 ms | 65.4 → 53.8 ms | 1,711 → 1,039 |
| half, each paying its own fee | 723 ms | 394.0 ms | 1.9× | 255.6 ms | 2.8× | 109.2 → 122.7 ms | 267.5 → 126.9 ms | 6,240 → 2,106 |

Most of what half a batch of attackers cost was not the serial phase but folding: every recording for each of some 1,900 classes with one member. What is left is recording (39 ms), folding (69 ms) and the serial execution of what no recording holds for (50 ms). These fail in more ways than it pays to record: random amounts, random bytes in the instruction or the account. They cannot be decided ahead, because PumpSwap has copied the vaults' balances by then.

## Phase 2 on a GPU

`gpu/pool_fission/` runs Phase 2 as a Vulkan compute pipeline: a stage over all digests that checks and stages them, the in-order reducer with one workgroup (one 32-lane wave) per pool and the pool's bytes in on-chip shared memory, and a stage over all transactions that writes the result records. The three dispatches are one command buffer and one `vkQueueSubmit` per batch. It reduces the recorded 16,384-transaction batch of the table above and gets every recording used, every shared word read and every final shared byte the engine got. [Its README](../gpu/pool_fission/README.md) has the layout of the recorded problem, every step measured and what the driver taught.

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

Programs divide 128-bit numbers with a function that Rust links into them, `u128_div_rem`, some 640 instructions of bit counting, estimates and corrections. With `native_division` set, a batch divides natively where a program calls it, and so does a store of synthesized traces for the tapes it runs with unproved memos. Traces that run as proved code carry the callee's own function. Which functions divide is neither a list nor a guess: the checker proves it from the program's code, the first time a batch records a call of the function (`trjitt_certify_intrinsic`), whatever program that is.

**The proof** (`Trjitt/Decompile/Udiv128*.lean`). The checker runs the function on symbolic operands along every way its branches can go. Values are kept in a normal form in which the machine's idioms have names: the count of leading zeros by smearing and adding bits, a carry found by comparing, a shift or a product across two words. It finds the loop, and works out which registers and stack slots hold the rest of the dividend, the quotient so far and the leading zeros. Then every return has to be one of the ways this algorithm can end, whose arithmetic is proved once. So the PCs, the registers, the stack slots and the order of the instructions do not matter. What a 1 means is `intrinsicAt_sound`: from every state at the function's entry, with a divisor that is not zero and room on the stack, the reference semantics return quotient and remainder after exactly `Spec.steps` instructions, and no byte changes but the result and the function's own stack frames.

**Compute units.** The count of instructions is a function of the operands. The checker adds it up while it walks: most branches of these functions only decide whether one more instruction runs and then join, so the count comes out as a constant, a sum of terms that each depend on a condition, some ten real forks, and a loop of at most three passes (`Cost` in `Udiv128Exec.lean`, 260 to 270 distinct subexpressions). `trjitt_certify_intrinsic_cost` hands it out as words, which are checked to decode to what was proved (`codeOf_sound`); `sim/pool_fission_exact.c` evaluates them and writes x86-64 code for them.

**What a tape means by a call** is a re-run of the callee by itself, which is stricter than the program's run: it stops at a byte that nobody stored. `replay_intrinsic` (`Udiv128Code.lean`) says that for a certified division this re-run ends, with quotient, remainder and the decoded count. So replacing it by the machine's division changes nothing that `certifyFissionTape_sound` speaks about. The proof is one for both machines (`World` in `Udiv128Sim.lean`): the reference semantics (`Udiv128Vm.lean`) and the re-run (`Udiv128Replay.lean`). The C code that evaluates the count is tested, not proved. For a divisor of zero, `scanZero_sound` applies only to division entries that also pass `walkAll` and `certZero` and are listed by `scanZero p (scan p)`. For those entries, the program stops with a division by zero, except that 0 / 0 returns 1, remainder 0.

`trjitt_host_scan_intrinsics` does this for every function a program calls and also finds the 128-bit shifts, products, quotients and remainders. In programs deployed on mainnet (hashes in `corpus/mainnet.sha256`; the other four as deployed on 23 December 2026):

| Program | Quotient and remainder at PC | Quotient or remainder alone | Product |
|---|---:|---|---:|
| PumpSwap | 144528 | 144519 | 145199 |
| Pump.fun | 224885 | 224876 | 225556 |
| Orca Whirlpool | 172973 | 172964 | 173766 |
| Raydium AMM v4 | 32620 | 32611 | 33702 |
| Raydium CLMM | 172298 | 172289 | 173557 |
| Raydium CPMM | 83839 | 83830 | 84921 |
| Meteora DLMM | 250318 | 250309, 251554 | 251563 |
| Meteora DAMM v2 (sBPF v3) | 151423 | 152348 | 151348 |
| Jupiter v6 (sBPF v3) | 263082 | 264188 | 262639 |
| SPL Token-2022 | 63787 | 63778 | 66264 |

SPL Token has the product (12751) and no division. The ten divisions are four different compilations of the same source. Of 280 mutants of them with one instruction changed, compared with an interpreter on some 500 operand pairs each, the checker accepted none that gives another result, and 14 that give the same. `tests/run_lean.sh tests/IntrinsicScan.lean ELF...` prints the table.

The theorems are about sBPF v0 and v3; a program of v1 or v2 is refused. Accounts may be mapped as regions of their own; the result has to lie in the stack, the heap or the input region, as it does wherever a compiler puts it. One function takes about 0.3 to 0.6 s to prove, once in the life of the process, and loading the program 0.1 s more. A scan of a whole program takes 1 to 9 s. On a PumpSwap batch of 2,048 swaps Phase 2 takes 157 to 188 ns per transaction with native division and 359 to 430 ns without, three runs of each in turn on one thread of a Ryzen AI 9 HX PRO 370 that was busy with other work (load 75).

Phase 3 takes the compute units from the proof as well, so a batch re-runs no certified division. `tests/exact_division_conformance.c` compares three ways to make the call, the callee's code interpreted, the same code compiled, and the machine's division with the proved count: 450,000 divisions in each of eleven builds of the ten programs, no difference. User-mode cycles per call on a Ryzen AI 9 HX PRO 370 that was busy with other work, over the eleven builds:

| Operands | Instructions of the program | Its code, compiled | The machine's division, with the count |
|---|---:|---:|---:|
| An amount by 10,000 | 105 to 181 | 42 to 63 | 17 to 21 |
| A product of two amounts by an amount | 359 to 434 | 148 to 204 | 70 to 109 |

For a whole transaction that is little: on 4,096 PumpSwap swaps, seven runs of each in turn on an isolated core at 4 GHz, Phase 3 takes 0.66 ms instead of 0.76 (medians; the ranges, 0.63 to 0.78 and 0.66 to 0.78, overlap). A divisor of zero goes to the callee's own code. `TRJITT_FISSION_OWN_CODE` in the environment makes the engine run every callee's own code.

## Inside a validator

A validator has a runtime of its own, and only that runtime's outcomes count. For such a caller (`TrjittFissionOptions`):

- **`execute`** replaces the simulation engine wherever a transaction is executed in full. The caller gets the shared accounts as they are at that point of the batch and returns the outcome and the accounts afterwards.
- **`certify`** also runs transactions that were on a recording through `execute`, on the state they met, and compares outcome, compute units, fee and every byte of every account they may write. `TRJITT_FISSION_CERTIFY_PATHS` does so for the first transaction on each recording, `TRJITT_FISSION_CERTIFY_ALL` for all. A recording that is contradicted is dropped and the batch reduced again. One confirmed transaction does not prove a recording: it catches a rule the simulation engine lacks, not a mistake that shows on other operands only.
- **`keep_rent_exempt`** adds a guard for every balance a recording computes, that it stays at or above the rent-exempt minimum. The simulation engine itself does not check rent at the end of a transaction.
- **`external_threads`** runs the engine on the caller's threads (`trjitt_fission_open`, `_serve`, `_close`), and `trjitt_fission_set_full` names transactions that are to be executed in full.
- `trjitt_sim_snapshot_add_accounts` enters many accounts at once and can borrow their data.

The engine is part of `libleansvm_jit`. `trjitt_fission_abi` lets a caller that loads the library at run time check that it means the same structures.

Its first such caller found four mistakes: the fee of a failed transaction was not taken when all fee payers had the same balance (`FISSION_OWN_PAYER=2`); a recording that runs out of compute units was charged its recorded number corrected by the length of short branches, where the charge is the whole limit; the simulation engine did not charge the rest of the limit for a fault of the program (SIMD-0182); and the contents of a shared account that had been resized could be read after they were freed. `FISSION_OWN_PAYER=2` covers the first, the caller's own tests the others.

## Synthesized traces

A batch folds its recordings against the bytes that nothing in it writes. That makes the tapes short, and ends their use with the batch. Where a block has few transactions of a kind but every block has them, as with a market maker's quote updates on mainnet, recording costs more than it saves. A `TrjittPathStore` therefore stores traces for good.

**Everything is an input.** A synthesized trace takes nothing for granted that can differ between two transactions of one *structure*: account data and lamports, addresses, instruction data and the clock are read when it runs. A structure is the header, the instructions with the lengths of their data, the programs by content, and at every other position the owner, length and flags of the account. So one trace, with its native code, serves every market and every wallet of that form in any later block.

**Windows.** The Prop AMM writes each quote into the next slot of a ring of 1,024 entries of 504 bytes. A trace recorded with fixed addresses would hold once in 1,024 times. The recorder therefore lets an address in account data stay an expression. The bytes reached through one such expression (but for a constant) are a window, which lies where it was recorded plus what the expression differs by. Three kinds of guards make that sound:

- the window stays inside the account and off every byte the trace reaches at a fixed address,
- two windows of one account do not overlap if one of them is written,
- windows that did share a byte move together.

An address that is anything else is pinned to its value, as before.

**Recorded beside, used after.** One thread can record while others run transactions. A new trace is not used before `trjitt_path_publish`, so that the caller can first compare it with an execution of its own. Running takes no lock, and nothing that a running thread holds is moved or freed.

| | 191 captured Prop AMM transactions, eight times each in a row |
|---|---:|
| Traces recorded | 2 |
| Runs on them | 1,526 of 1,528 |
| Differences from execution in full | 0 |
| One run, accounts in cache | 1.6 us, for 98,102 compute units |
| Its tape | 3,656 operations, of 89,964 instructions executed |

`tests/path_store_conformance.c` runs captured transactions again and again, each on what the last left, with bytes of accounts, instruction data, balances, the clock and addresses changed at random before some of the runs, and executes every run in full as well. Over four seeds and all five venues: no difference, also in the runs with changes that still succeed. In a validator's block executor 24,183 mainnet transactions on synthesized traces were executed in full as well, without a difference. Each of the following makes that test or the validator's own fail: a seventh of the guards dropped, windows allowed to overlap, to leave the account or to move apart, the clock taken as constant, compute units not corrected for short branches, programs not compared, seeds not compared, limits not compared.

**One tree for several traces.** A swap succeeds, or fails for slippage, or finds another fee; each is a trace of its own, and they do the same up to the comparison that tells them apart. When a trace is recorded, it is joined with the published ones of its structure (up to eight) into a tree: every value once, a fork at each guard on which two of them differ, and an end for each trace. A guard that one trace has and another has not waits until the two have parted. The tree is made of tapes that were certified, and it is held against them again before it is compiled (`fx_tree_check`): on the way to each end stand all the operations of that trace's tape on the same operands, and no other store. `evalTree_leaf` (`FissionTree.lean`) says why that is enough: what a tree gives, the tape of its leaf gives. For four traces of a PumpSwap sell the tree has 7,474 operations and the tapes together 14,773. On 400 swaps from 400 wallets, 122 of which succeed, a run is 6 to 15% faster than trying the traces one after the other. What it saves is the second try, so it is most where outcomes alternate.

**Many threads.** Running a trace takes no lock. A structure and a trace are complete before a reader can find them, nothing a reader may hold is moved, freed or written again, and counters are kept apart by thread. `FISSION_KEPT` in `tests/pool_fission_conformance.c` runs traces on several threads while others are recorded, published and dropped.

**A store for several processes.** `trjitt_path_store_new_shared` puts a store of traces, and their code, in memory that several processes map at the same addresses: one records, the others run, without a system call. Code that has to be good in all of them may not name what lies elsewhere in each: it calls through a small table that every process fills in for itself, and read-only data of programs is copied into the shared memory first. Nor is there an interpreter to fall back on, so a trace whose callees have no native code is not stored, and one that needs the interpreter for some arguments does not hold for them. With `PATHS_SHARED=1` the same test runs on such a store and then looks through all constants in the code for addresses of its own process.

**Loading a program.** Recording interprets. With the mode `TRJITT_SIM_MODE_INTERPRET` a program is decoded and not compiled: 0.2 to 6 ms for the programs of the five venues, instead of 2 to 55 ms with the fastest compiler.

### A trace holds for other users

Two wallets write the same swap differently, and since commit `a3b3b99` none of the differences below matters to a trace.

**Derived addresses.** Most swaps on Pump.fun, PumpSwap and Meteora derive addresses from the mints and wallets they name, and compare them with the accounts they were given. The trace derives them too. A derivation is an operation (`CallSpec.derive`) whose operands are the words of the seeds and whose results are the address, the bump and the compute units the search took, which differ from wallet to wallet. What the program makes of the address is then guards like any others. The answers are remembered in a table that all threads read without a lock, since a derivation depends on nothing but its seeds. (A PumpSwap swap derives some 14 addresses, and one that is not in the table costs several microseconds.) In the checker the program's derivation has to be the trace's, with the same program and the same seeds as expressions (`derived_spec`, `FissionTapePda.lean`), and the signers of an inner call are found the same way.

**Compute units.** The limit is not part of the structure. The last guard of a trace compares the units it takes with the limit in its memory (`limitGuarded_sound`), so a trace recorded once holds for every limit it fits in, and a transaction that is one unit short is executed in full and fails as it should. `certifyFissionTape_budget` is the theorem behind that: a certified tape does what the programs do with any budget that is at least the units it gives.

**One form for many messages.** Another compute unit limit, a price or none, the ComputeBudget instructions in another order, and accounts sorted by addresses that differ from user to user: none of that changes what the programs do once the host has worked out the limits and taken the fee. So a transaction is first put into a normal form: no ComputeBudget instructions, no accounts that nothing else names, and the rest in the order in which the instructions name them. The outcome is given for the message as it came, with 150 units for each ComputeBudget instruction that ran.

**Durable nonces.** A transaction with a durable nonce begins with the System program's `AdvanceNonceAccount`. The host has to look at the nonce anyway to know whether the transaction is valid, and what the instruction leaves is known before anything runs. So the host does it, says so (`TRJITT_SIM_HOST_NONCE`), and the instruction is left out like those of ComputeBudget: a trace is the same for a message with a nonce and one without.

**Lookup tables.** The accounts that a version 0 message takes from address lookup tables are accounts like any other once `trjitt_sim_tx_resolve` has put them in their places; a batch does that itself.

**Limits and fees.** A version 1 message has its compute unit limit, heap size and fee in the header, where the engine does not look. A host can give the limits with the transaction and take the fee itself (`TRJITT_SIM_HOST_LIMITS`, `TRJITT_SIM_HOST_FEE`). Then two transactions that differ only in what they pay, or in how much they allow, use the same traces. The normal form needs both rules.

The test sends each captured transaction for six users, five of them new: with new wallets, addresses derived again, other limits and shuffled messages, half of them version 0 (`PATHS_USERS=6`; the Prop AMM fixtures ran in five stores).

| captured transactions, each sent by six users: new wallets, addresses derived again, other limits, shuffled messages, half of them version 0 | traces before | runs of the other users on a trace before | traces now | on a trace now |
|---|---:|---:|---:|---:|
| Prop AMM (60) | 305 | 0 of 300 | 5 | 300 of 300 |
| PumpSwap (30) | 180 | 0 of 150 | 37 | 143 of 150 |
| Meteora (7) | 24 | 0 of 35 | 4 | 20 of 35 |
| Whirlpool and Raydium CLMM (5) | 6 | 0 of 25 | 9 | 15 of 25 |

Together 478 of 510 runs, where before it was none, and no run differs from execution in full. Of Meteora's transactions three close or create an account. Of the concentrated-liquidity swaps, one has a trace that the checker does not accept, and one fails, in a trace that is another for every user. An address of a lower bump is on a trace only where the program does not mind it, or fails the way it fails; a limit one unit below what the transaction takes never is.

Not recorded: a transaction that creates, resizes or closes an account, and what a batch cannot record either.

### Traces of single calls

Most transactions that trade are not like any other as a whole: a router's route over three markets, with whatever stands before and after it, is new every time. Its parts are not. So a trace can also be of one instruction, a transaction's own or one that a program calls, together with everything it calls in turn. `TRJITT_SIM_HOST_CALL(h)` among a message's rules says that it is one, entered at stack height `h`; it is recorded, certified, published and looked up like a transaction, and `trjitt_path_run_call` runs it. A swap that a router calls then runs on its trace whatever the rest of the route is.

Three things are different from a transaction:

- **The height.** `sol_get_stack_height` gives a program its depth, and programs act on it: the CPI guard of Token-2022 refuses some transfers only when another program asks for them. The height is part of the structure and of the certificate, and the checker follows the system call, so a trace made at one height is never used at another.
- **Return data.** The caller can read what a call returned. The tape stores it like the bytes of an account, and the checker compares it: length, content, and which program set it.
- **The number of calls.** A transaction may have 64 instructions, inner ones included. A trace knows how many calls it makes, and does not hold where there is no room for them.

A lookup copies nothing. `TrjittPathAccount` says where an account's lamports are and where its data is, and a trace reads both there. What it stores it leaves in a log of its own, and that goes to the accounts after the last guard, from where on nothing can fail. A host whose accounts are shared until somebody writes to them, or that notes which bytes change, gives `TrjittPathCall.write` and is handed every run of stored bytes. A swap changes little: on the four venues below, 730 traces that held stored 169 kB in accounts of 115 MB. The checker sees the tape and not the log, which belongs to the code a tape is compiled to and is tested like that code.

`certifySubtrace_sound` ([`FissionInvoke.lean`](../Trjitt/Decompile/FissionInvoke.lean)) is the theorem: where the guards of a certified tape of one instruction hold, the program, entered at that height with any budget that covers the tape's units, ends with the tape's accounts, units and return data, or with the recorded error. Outside of it are the runtime's own rules for a call, which the host checks as it does for every other: what rights a caller may pass on, that no program below is on the stack already, how deep calls go, and the balances after it.

`tests/call_path_conformance.c` takes captured transactions apart into the calls they make, at the height and with the units each has there, and executes every call in full as well. On 54 transactions of four venues with 442 calls to programs that somebody signs for, 236 ran on a trace that another call or transaction had left, all outcomes, units, return data and accounts were equal, and the calls at height 1, one after the other, took the units the transactions took. Every lookup is made once more on accounts in read-only pages with an unreadable page on either side, so a store or a read out of place is a fault, and a trace that does not hold must not write anything. Not recorded were 82 calls that create or close an account, and one whose branch the checker cannot decide.

### Guards that need not run again

Most guards of a trace ask the same of the same words in every run: that an account is a mint, whose vault it is, that a pool names these addresses. With a memo (`trjitt_path_run_memo`, [`pool_fission_memo.c`](../sim/pool_fission_memo.c)) the engine keeps those words from the last run that held. While the words of an account are unchanged, the guards that depend on them are skipped as one block, and addresses derived from them are not derived again. What the trace itself writes, the clock and the limit of compute units are never in the memo, and an account whose guards cost no more than the comparison is left out.

The words themselves are compared, so the caller promises nothing, and it does not matter which fork an account is from. A caller that has names for the states of its accounts can pass stamps instead (`TrjittPathStamp`). They are trusted, and gain little.

[`GuardMemo.lean`](../Trjitt/Decompile/GuardMemo.lean) proves that a run which leaves out what an earlier run found gives what the whole run gives (`memoRun_eq`), so a certified trace still does what the programs do (`guardSplit_memo_sound`). That the generated blocks leave out just that is not proved; the generator is C. Blocks are written for x86-64 only.

Nanoseconds per transaction, lookup included, on one isolated Zen 5 core at 4 GHz (23 December 2026, the best of many short stretches, traces not certified in this run):

| Case | without | with a memo | with stamps |
|---|---:|---:|---:|
| PumpSwap, repeated, 3 transactions | 491 to 631 | 372 to 496 | 362 to 496 |
| Meteora, repeated, 1 transaction | 573 | 448 | 442 |
| Concentrated liquidity, repeated, 3 transactions | 483 to 592 | 382 to 426 | 379 to 422 |
| Prop AMM, repeated, 8 transactions | 1,325 to 1,374 | 1,173 to 1,219 | 1,234 to 1,278 |
| PumpSwap, two users in turn, 3 short traces | 511 to 624 | 502 to 618 | |
| PumpSwap, two users in turn, 4 long traces | 1,962 to 2,141 | 1,151 to 1,227 | |
| Prop AMM, two users in turn, 8 transactions | 1,326 to 1,385 | 1,159 to 1,210 | |

A transaction that no trace holds for finds that out later with a memo, in the worst case measured 1.2 microseconds later; executing it in full takes hundreds. A trace takes about twice the memory for code.

**A store uses memos only when it is told to** (`trjitt_path_store_unproved_memos`, before anything is recorded), because these blocks are the one piece of code for traces that is not proved. In any other store a memo that is passed makes no difference, and the C generator is not run. The numbers above are of code that the C generator wrote for both columns.

### The certificate

The recorder is C and not proved. What it records is checked. Once it has a tape, `trjitt_path_record` hands it to `trjitt_certify_fission_tape`, with the ELF files of the programs and the *shape* of the transaction: its accounts (address where it is fixed, owner, length, rights), its instructions, and which of their bytes vary. The checker runs the whole transaction symbolically on the tape's own values. It lays out each program's input itself, follows the calls programs make to each other to any depth, the System program's transfers and account creations inside them, return data, address derivation, sysvars and logs. It accepts only if the tape's guards decide every branch, address and division, and its stores, result and units are the transaction's. The recorder's hints are not trusted.

- `certifyFissionTape_sound` ([`FissionTapeSound.lean`](../Trjitt/Decompile/FissionTapeSound.lean)): on every state of the accounts on which the tape's guards hold, the instructions run on the reference machine (`FissionTx.lean`; each program on `Sbpf.runFuel`) to their ends, use the tape's units, and leave the tape's lamports, and the tape's data for every account that has lamports, with owner and length as they were; or one of them returns the recorded error. The premises are that system calls keep their contracts and that the accounts have different addresses.
- `certifyWords_sound` says the same of the words that the C code passes, with whatever limit lies in the tape's memory.
- `certified_agree`: two certified traces of one shape that both hold on a state agree on it. So the order in which a store tries them does not matter.
- [`FissionTapeWitness.lean`](../Trjitt/Decompile/FissionTapeWitness.lean) shows that the built-in system calls meet the premises (`honest_builtin`), and has three broken tapes that are refused whatever hints come with them; `tests/FissionWitness.lean` runs the check on both kinds.

Only a trace that was proved is stored; `TrjittPathStats.n_unproved` counts the others. A program function that the tape re-runs is followed once for all its inputs, with the ways through it joined where they meet (`calleeOk`), and a transaction that fails inside an inner call has a certificate like any other. A message of bytes that vary is followed where the guards keep it ASCII: `sol_log_` stops a program at bytes that are not UTF-8, and the recorder guards against that.

**What a re-run gives.** The result in `r0`, up to four words it stores for its caller, and what it leaves in `r1` to `r5` where the caller reads that: compiled code returns 16 bytes, such as a 128-bit integer, in two registers (`CallSpec.rets`). An argument register that the function never reads may hold anything (`CallSpec.unread`), as `r2` to `r5` do after any call. What a function leaves in its own frame is not known afterwards. It may be copied, as compilers do with the padding of a structure, and what is computed from it is not known either; a recording that uses it for an address, a branch or an account is given up. Where no copy of a function can be written for the trace's code, because there are too many ways through it, the transaction is recorded again with that function followed step by step.

`tests/fission_cert_mutations.c` changes real certificates in one place: every changed store, constant and unit count is refused; a dropped guard is refused unless the theorem holds without it.

The error a certificate names is checked as well: a trace that reports an error for a transaction that ends well is refused, and so is the opposite.

Outside the theorem: that a transaction on a trace has its shape, which the store compares; what the runtime checks around programs (fee, rent, balances, who may write to an account); and the C that sets up a run of a trace's code and stores what it computed (`sim/pool_fission_proved.c`).

### Accounts that need no order

Two transactions that pay into one account both lock it for writing, so a scheduler runs one after the other. That is needed only if the balance matters to one of them. `trjitt_certify_account_roles` answers this for a certified trace. For each account it gives a role: the trace *keeps* it, only *moves* its lamports, its token amount or both, or nothing is known (*exclusive*).

A balance moves when the trace may add to it, subtract from it, store it back and compare it where more of it cannot change the outcome, and does nothing else that depends on it (`shiftPass`, [`ShiftTape.lean`](../Trjitt/Decompile/ShiftTape.lean)). The check follows the balance through the trace, once. It knows no program and no address.

A balance with more in it can be compared, or be part of the sum of all lamports, only if it does not wrap. That is known of the balance as it was found and of whatever equals it, of the balance the trace leaves, of what is at most that, and of what is left when a trace takes no more than there is. The trace's own guards say what is at most what (`leqs_sound`): `lamports - 5000` after a check that the account can pay, or `lamports - x` where `x <= lamports` is guarded.

- `certified_shift` ([`ShiftCert.lean`](../Trjitt/Decompile/ShiftCert.lean)): on every state on which the trace holds, the programs, with all of their inner calls, do the same with `d` more in the balance, take the same compute units and leave `d` more in it. The balance has to be at least the number that comes with the role, and may not wrap with `d` more, neither before nor after.
- `accountRole_sound`: no other byte of the account changes, and of a kept account none.

The number is there because programs ask whether an account has the lamports that free it of rent, and take more compute units if not. For PumpSwap's fee accounts it is 2,039,280.

Of 49 traces recorded from captured mainnet transactions 48 were certified; the other, a Raydium CLMM swap, is refused by the checker of traces, at a branch it cannot follow, so it has no roles whatever its balances do. On PumpSwap swaps the protocol's and the pool creator's fee accounts move, and on all ten successful ones the lamports of the user's token account as well. On Whirlpool, Raydium CLMM and most Meteora swaps the pool's token vaults and the user's token accounts move as well, while the pool itself stays exclusive. A transaction that fails keeps all of its accounts. `tests/account_roles_conformance.c` runs each transaction in full, and again with more in one balance after the other: 456 runs on 38 transactions with more in a balance that moves, up to as much as fits, and no difference. With more in a balance without a role 178 of 1,932 runs came out differently.

What this does not say:

- **It is about a trace, not about a program.** A transaction that no certified trace holds for has no roles. So a scheduler that lets transactions pass each other has to find out while it executes them whether they were on such a trace, and must be able to run them again if not.
- The runtime's own look at a balance for rent is outside the theorem.
- Nothing uses the roles yet.

**Whole batches.** `certified_shift_abelian_batch_sound` ([`ShiftBatchBridge.lean`](../Trjitt/Decompile/ShiftBatchBridge.lean)) says what the roles are good for. Take any set of balances, lamports and token amounts of any accounts, and any set of accounts that are only kept. Transactions that conflict on nothing else may run beside each other, each on the same starting balances (`base`), if each runs on a certified trace that only moves these balances. The bank is then the one of execution in order, with the sum of what each has moved, and so are all outcomes. The balances must stay at least `base` and within 64 bits in the order of the batch, and no such account may end without lamports. The fee is inside the theorem, so transactions of one payer are covered.

One thing the roles do not say by themselves: an account that a trace *keeps* may still be read by it. If other transactions of the batch move its balance, this one has to pass the same check for it (`MovesOnly.moves`).

### Results that wait

A host may run a transaction before its turn, on accounts that others can still change. At its turn the result is good if the accounts are what the run found. To compare whole accounts asks too much: a pool that somebody traded with is another account, although this transaction read other words of it, and one payer's balance is lower by a fee after each of his transactions.

A trace says exactly what it read. `trjitt_path_run_receipt` runs a synthesized trace, changes nothing, and writes a *receipt*: what it read, and what it would store. At the transaction's turn `trjitt_path_take` compares the receipt with the accounts as they are, and stores. Accounts whose version the host knows to be the same need not be compared.

- **Reads.** Words that the trace loads have to be the same. So have accounts that it reads at computed places, as wholes.
- **Words that move.** A word that the trace only adds to, takes from, compares and stores may have more or less in it: lamports, a token amount, any counter of a program. `footprint` ([`PathTake.lean`](../Trjitt/Decompile/PathTake.lean)) finds these words. How much more or less is known once the trace has run: every value that depends on the word has to stay in range and on its side of what it is compared with. The receipt has the least and the most for each word. A check that was answered with no gives a most, one that was answered with yes gives a least. Where the trace stores a value that moves, as much more or less is stored.

`take_sound` ([`PathTakeSound.lean`](../Trjitt/Decompile/PathTakeSound.lean)): if the accounts agree in this sense, the trace holds on them as well, takes the same compute units, and leaves just what the receipt stores. `certified_take` says it of the programs. How such results, and those of runs without a trace, make up a block in order is on a page of its own: [running before the turn](running-before-the-turn.md).

The roles above are said of a trace once and for all, for balances that grow. A receipt is about one run and works in both directions.

Outside the theorem: the C that computes the room again from the accounts and the log, compares and stores ([`pool_fission_take.c`](../sim/pool_fission_take.c)). A word whose room depends on what a callee returned, and that cannot be found from what the trace stored, is read like any other. The host sees to the clock and the limit of compute units, which have to be the same, and to fee, rent and status cache at the turn. `tests/path_take_conformance.c` changes the accounts under a receipt and compares what is taken with execution in full; as a control it takes some unseen, which has to go wrong.

### From a trace to proved code

A trace that is certified is compiled by the library's own compiler, like any program, and what runs is proved to do what the trace says. That holds for traces of whole transactions, with all the calls between their programs, for traces of single calls, and for several traces of one form joined into one; on x86-64 and on ARM64.

1. **Written as sBPF.** [`TapeLower.lean`](../Trjitt/Decompile/TapeLower.lean) writes the traces as one sBPF program on ten registers and one stack frame. The words of the accounts that the guards read lie in the frame when it starts. Facts that several traces need are tested once, and where two want the opposite of each other the program forks. A function that a trace runs again, such as a 128-bit division, is copied into the program with its loops, and counts its instructions there ([`TapeCopy.lean`](../Trjitt/Decompile/TapeCopy.lean)). Derived addresses are asked of the standard system calls.
2. **Checked.** None of this is trusted. `codeOk` ([`TapeCode.lean`](../Trjitt/Decompile/TapeCode.lean)) follows the program that the verifier makes of the text, with notes the writer left, and accepts it only if every way through it is a trace that was asked for. For a successful halt with nonzero `r0 = n + 1`, [`code_run`](../Trjitt/Decompile/TapeCompiled.lean) identifies trace `n` and its ordered stores, units and requested return words in the frame. `code_sound` gives the resulting memory and units. [`compiled_returns` and `kept_returns`](../Trjitt/Decompile/TapeKept.lean) connect those words to returned bytes for a kept path with `r0 = 1` and a zero certificate code, under their program and fuel conditions.
3. **Compiled.** The program goes through the optimizer and `compileFor`. `x64_paths_run` ([`TapeRun.lean`](../Trjitt/Decompile/TapeRun.lean)) and `arm64_paths_run` ([`TapeMachine.lean`](../Trjitt/Decompile/TapeMachine.lean)) say what a call of the image does, wherever the host has put it, and `path_does_what_programs_do` puts the certificate in front: then the programs of the transaction, on the reference machine, come to the same accounts and units, or to the recorded error. `native_x64` and `native_arm64` say that the bytes the library makes are these images.

The code writes nothing but its own stack. It ends with 0 when no trace holds, and then no account has changed. When one holds, [`pool_fission_proved.c`](../sim/pool_fission_proved.c) takes the results from the frame and stores them, or hands them to the host; `trjitt_path_run_write` runs an in-place, pointer-free pre-guard prologue directly against read-only account views and invokes the host's write callback lazily only after every guard holds, and `TRJITT_SIM_HOST_NONCE` lets transactions whose leading `AdvanceNonceAccount` instruction was already applied by the host share normalized synthesized traces with ordinary transactions. That C is what is left to trust here: that it puts the inputs where the program expects them, maps each account at its place with its length, answers the two system calls, and stores the results in the order given.

**What has no code is not kept.** `TrjittPathStats.n_no_code` counts such traces, and the transaction is executed in full. There are two reasons. A function that is run again is followed anew for every chain of calls that leads to it, so one that calls others in many places, several levels deep, becomes too large; the tick arithmetic of a concentrated-liquidity program is like that. And a copy gives up where it was not followed, for instance where a function formats a message for a panic; if that happens on the very transaction the trace was recorded from, the trace is refused. Of 129 traces from 27 captured transactions of four venues, 6 have no code, all of them of concentrated-liquidity swaps.

Nanoseconds for one transaction, lookup included, on one isolated Zen 5 core at 4 GHz (24 December 2026, 30,000 runs each on the state the last one left), and what the C generator needed for the same traces before:

| Trace | Operations | Proved code | C generator | Ratio | In full |
|---|---:|---:|---:|---:|---:|
| Concentrated liquidity, 1 | 2,234 and 3,802 | 596 | 394 to 402 | 1.5 | 190,000 |
| Concentrated liquidity, 2 | 1,730 | 1,129 | 499 to 582 | 2.1 | 219,000 |
| Meteora | 1,381 and 1,728 | 1,310 | 507 to 508 | 2.6 | 272,000 |
| PumpSwap, 1 | 6,752 | 5,146 | 1,540 to 1,582 | 3.3 | 410,000 |
| Prop AMM | 3,249 | 4,444 | 1,187 to 1,211 | 3.7 | 309,000 |
| PumpSwap, 2 | 7,548 | 5,949 | 1,108 to 1,186 | 5.2 | 430,000 |

"In full" is the transaction executed by the simulation engine, the mean of a few runs. The proof costs speed here, against the C generator. A good third of what is left goes into finding addresses: the functions that a trace runs again work on the stack addresses they had in the transaction, which lie outside of the frame that the compiler reaches directly. Without the optimizer the same code took up to three times as long. Recording such a transaction, with the certificate and the code, took 0.1 to 0.7 seconds on that core.

`trjitt_keep_run` does the same for one run of one program from its ELF file, with a recorder written in Lean that drives the checker's own step function. `kept_sound` ([`TapeKept.lean`](../Trjitt/Decompile/TapeKept.lean)) is its theorem, for any budget above the trace's own and at any depth of calls, and `kept_returns` adds the return data.

### Many transactions, one commit

A host that runs a chain of dependent transactions need not write anything back between them. It copies an account when the first transaction of the chain names it, runs one after the other on the copies, each on a trace if one holds and in full if not, and commits the copies once. [`PathWindow.lean`](../Trjitt/Decompile/PathWindow.lean) proves that this is the chain in order:

- `Member.onPath_reference`: where the guards of a certified trace hold, the transaction's instructions on the reference machine come to the same accounts, units and error.
- `window_serial`: a chain on copies, committed once, leaves the accounts, units and errors that every transaction leaves when it is run in full and committed before the next, and it stops where that would. Any mixture of traces and full runs is covered.

It is one theorem about all chains of certified traces, so there is nothing to check when a chain is put together. What the host has to do is written down in `Member.Ok` and `Tx.Ok`: compare the shape, with the accounts as the last transaction left them, take the fee first and keep it whatever happens, and give the trace the clock and the limit the transaction has. **An account without lamports is gone.** The next transaction must find it without owner and data. With `keep_rent_exempt` no trace holds that would leave one, and the host has nothing to do.

[`SkewWindow.lean`](../Trjitt/Decompile/SkewWindow.lean) takes this down to the processor, for traces whose code is proved. Here two layers meet that never stop at the same places. A chain can say what it did only between two transactions. The compiled code can be read only where its proof has it: at a block's door, in front of a slot inside a block, where the units of the rest of the block are taken already, or behind a call. `window_x64` says that there is an execution of the whole chain such that

- wherever the processor is stopped in it, a bounded number of further instructions brings it to a place of the second kind, and from there it is known which transactions are done and what the copies are worth, without writing anything back or running the processor to the end of the transaction;
- at the end the copies are worth what the transactions leave in order.

The bound belongs to that execution: the longest way between two such places in it. No one figure for all chains is proved. The proof composes the two layers by [`SkewSpan.lean`](../Trjitt/SkewSpan.lean), after François-René Rideau's *Towers*: a layer has places to start and places to look, which may differ; and a state of the composite is a state of both with a future that the two have in common, so that either may be ahead. `Branch.no_simulation` in the same file is a warning that goes with it: going ahead silently past an input that has not been read yet is wrong, even if nobody can see it.

`window_x64` is about code that asks the runtime for no addresses, since its machines know no system calls, and about images made without the optimizer. A trace that derives addresses has `x64_paths_run` for each transaction, and `window_serial` for the chain.

`tests/run_lean.sh tests/PathWindow.lean` runs a chain in both ways and compares, and shows that one which forgets its copies is found out.

## Merged trace graphs

A single trace is good for programs that take few ways. Programs with loops take a new one nearly every time, and trees of traces do not help, because the ways part and meet again. A merged trace graph ([`Trjitt/Decompile/Kind*.lean`](../Trjitt/Decompile/KindGraph.lean)) holds all that was seen of one *kind* of call, a program with the first bytes of its instruction data, and joins where traces meet.

A graph consists of nodes. Each has parameters and a tree of operations on values and on guest memory. A branch has both sides where both were seen; a side nobody saw is a miss, and then the graph says nothing. A tree ends in a jump to a node with arguments, a system call, the program's end or a miss.

- **Functions are shared.** A function that several places call is nodes like any others. Where it returns to is a parameter, and the graph asks for it before it returns. A branch of the graph need not be one of the program's: it may only tell apart what follows. That also gives the target of a `callx` and the range of an address.
- **Stores that nobody reads are left out.** Stack and heap start zero, so a load of a word that nothing has written needs no operation. A load of part of a known word is a shift and a mask. An operation that cannot fail and whose result nobody reads may be left out too.
- **System calls** end a tree. The graph shows the handler only what it looks at (`CallSpec`). That the handler reads and writes no more than that is a promise (`Obeys`), and `builtin_obeys` proves it for the built-in handler: memory calls, logs, sysvars, SHA-256, program addresses and return data.
- **Short copies, fills and comparisons need no call.** `sol_memcpy_`, `sol_memmove_`, `sol_memset_` and `sol_memcmp_` of a known length are done word by word ([`direct`](../Trjitt/Decompile/KindWords.lean)): words that are known are not loaded, and stores that nobody reads are left out. A comparison gives zero where all words are the same values. Where the runs always differed first at the same byte, that byte is a word of its own, and the graph takes the difference of the two bytes and divides by it: if the bytes are the same after all, the division stops the code, which is a miss. `direct_sound` says that these operations are the call, and `builtin_direct` that the built-in handler keeps the promise it rests on.

**Made right, not checked.** [`weave`](../Trjitt/Decompile/KindWeave.lean) follows the program from what is known at a node, instruction by instruction, and writes the tree as it goes. Which operation to write, which sides to follow and where nodes begin is advice from outside, and nobody trusts it: advice that does not fit makes that way a miss, and only that way. So every graph it can write follows the program (`knit_follows`), and where the graph gives an answer the program, started as the runtime starts it, ends well with the same value, units and return data and the same bytes in every region but stack and heap (`Follows.sound`). Leaving out values that nobody reads keeps that, whatever is left out (`trim_answers`).

**The code.** A graph runs as an sBPF program of its own, on the memory the original would have, and is compiled like any other program. [`scribe`](../Trjitt/Decompile/KindScribe.lean) writes it in the same manner: an allocator says which instruction comes next, and with every instruction `scribe` knows what registers, stack words and journal hold. [`assemble`](../Trjitt/Decompile/KindPlace.lean) puts it into bytes, and the program that the verifier makes of them is the one that was written (`script_lies`): nothing is compared. `synthesized_sound`: if a run of the code ends with 1, the original program ends well from the same start, with the value, units, return data and accounts that the code left. Neither the graph nor its code is followed a second time, and neither is ever refused as a whole.

**Taking a run back, or handing over mid-execution.** The code may give up at any point, after it has changed accounts. So before it changes eight bytes of an account for the first time it writes them to a journal on its stack. `synthesized_sound` also says that the journal is good however the run ends, by a miss, a fault or for lack of units. `undo_sound`: one fixed sBPF program of eleven instructions then puts every account back as it was. The host can run the original program from the start.

On multi-branch DeFi programs with a long shared validation prefix followed by cold branches, rolling back and restarting from `pc = 0` discards verified work. [`KindHandover.lean`](../Trjitt/Decompile/KindHandover.lean) extends merged trace graphs with verified mid-execution handover leaves (`HTree.handover pc regs units`): at a clean cut-point (empty call stack, empty stale-store list, all 11 guest registers and remaining compute units tracked), `FollowsH.sound` proves exact architectural state agreement (`MatchesHandover`), `handover_packed_resume_sound` composes directly with `SlotSpecialize.resumeBase` so execution resumes monotonically in the compiled base image at `hs.pc` (`OutcomeObsEq` at every fuel), `handover_journal_commit_sound` commits the staged prefix in place with zero rollback, and `weaveH` / `knitH` / `knitH_follows` construct handover graphs with zero post-hoc re-checking. [`SkewSpan.lean`](../Trjitt/SkewSpan.lean) formalizes monotonic partial-implementation stitching (`Skew.stitchSkew`, `Skew.stitchToBase`, `stitchSkew_effect_conservation_sound`) and instantiates it on `KindHandover` (`KindHandoverStitch.kindHandover_stitch_sound`). `tests/kind_handover_bench.c` and `tests/complected_defi_slot.c` exercise native x86-64 handover against the interpreter.

**A loop in the middle.** A swap checks its accounts, walks ticks or bins, and settles; only the walk goes round differently often. A graph may begin behind it: `Lims.entry` names the place, registers and words that the graph counts on there, and all else is a variable (`Midway.rel`). The builder, the code writer and their theorems are the same as for a whole run. [`KindLoopSandwich.lean`](../Trjitt/Decompile/KindLoopSandwich.lean) puts the pieces together as `pre ▷ (loop ▷ (post ▷ base))`, three uses of `Skew.stitchSkew`: what comes out is what the program does (`loopSandwich_runFuel_sound`), and whenever the program ends, something comes out (`loopSandwich_exact`). `trjitt_behind_build` and `trjitt_behind_exec` ([`trjitt_kind_behind.h`](../include/trjitt_kind_behind.h)) find the loop whose rounds differ ([`findLoopSandwichCut`](../Trjitt/Decompile/KindBehind.lean)), run the program's own image to the place behind it, and then the synthesized code; after a miss the program goes on from there. What comes before the loop is the program's own image too: the code writer has no way yet to hand over in the middle of a graph.

What it is worth (x86-64, 2026-12-25): on a made-up swap it costs time while the settlement is shorter than some 1,000 instructions, is 1.6 times as fast at 2,500 and 2.65 times at 9,900. On recorded mainnet runs it is worth nothing yet. Of 44 kinds with enough runs 4 could be cut, with 4 to 314 instructions behind the loop, and were slower; 17 have no loop; and 21, Meteora's DLMM and Orca's Whirlpool among them, have it in a function that is called, where a run can not be cut: a graph that begins there would have to know what the callers saved.

[`KindWitness.lean`](../Trjitt/Decompile/KindWitness.lean) shows on small graphs what following the program means. `certifyKind` decides it for a graph that somebody else made. It accepts one of a program with a loop, by evaluation in the kernel, and refuses others: one with wrong units, one with the sides of a branch exchanged, one that adds a word twice, one that leaves out an account's store, and one that does not check an address.

**Making them.** [`KindTrace`](../Trjitt/Decompile/KindTrace.lean) runs a program on the reference machine and notes which ways it took, [`KindBuild`](../Trjitt/Decompile/KindBuild.lean) gives the advice for the graph, and [`KindLower`](../Trjitt/Decompile/KindLower.lean) the advice for its code: registers, spill words, journal and system calls. Nothing in the three is trusted. [`synthesize`](../Trjitt/Decompile/KindSynth.lean) puts it together, and its result carries the theorem. `trjitt_kind_build` and `trjitt_kind_exec` ([`trjitt_kind.h`](../include/trjitt_kind.h)) are the C interface.

**What a miss clears.** The code runs on the program's stack and heap, and after a miss both must be zero again. Clearing all of it would cost more than the miss, so the host clears what can have been written, and that is computed and proved in Lean. [`dirtyOf`](../Trjitt/Decompile/KindDirty.lean) reads the lines of the stack that stores through `r10` reach off the code when it is made; every other store is checked against a length that the host lowers; and [`callEffect`](../Trjitt/Decompile/KindEffect.lean) says in one word what a system call writes, whether it leaves something outside of the guest's memory, and whether it calls another program. `callEffect_writes` proves that the word says what `runtimeSpec` says, and `builtin_obeys` that the runtime's calls keep to it. `kept_kind_clean` puts it together: however a run under these limits ends, a byte of the stack or the heap in none of these places is still zero. Trusted here are that machine code stops at the lengths, and the C code that clears.

On recorded mainnet runs, with three runs to learn from, 28 of 37 kinds got code that hit on runs it had not seen: 69 of the 90 kept back, and none was wrong. Five large kinds were over the builder's budget; the other misses took a way that the three runs had not shown, or the code gave up. Making the graph and its code took 2.9 ms in the middle case, 29 ms or less for nine in ten and 161 ms for the largest, on a busy laptop; recording the runs comes on top. What a hit is worth depends on the program (x86-64, machine instructions counted by the processor, 2026-12-24, commit `4f41368`): over the 56 runs of 37 recorded kinds that hit, the code takes 507,879 where the programs' own images take 617,632. The kind of the largest program takes 17,204 for 43,032. A kind of 15 instructions takes 556 where its program of 39 takes 476, because every run pays some 500 instructions to enter and leave the image and the runtime; and one address derivation is three quarters of another kind and of its program alike. Where a system call writes much to an account the code is slower, because it saves every word first. No host runs graphs by default; `trjitt_host_enable_kinds` makes `trjitt_host_exec` learn them, time them against the program's own image, and use only those that are at least 3% faster.

**Facts.** A graph can be made for runs that all start with some of their memory the same (`Lims.facts`): the bytes of accounts that did not change since, or the program's read-only data, which is a fact for every kind. `KSt.first` gives any word of a fact that nothing wrote to its value, in the same way as a word of the stack or the heap that nothing wrote to is zero; branches, addresses and copies that follow from facts are then settled when the graph is made, wherever they come in the program. Job version 3 of `trjitt_kind_build` takes them. The kind keeps those that some run read, and `trjitt_kind_exec` compares them with memory before it runs anything; `facts_held` proves that this is what the theorem asks for (`Starts.facts`). A host that knows that no account of the facts has changed since can leave the comparison out. Recorded swaps of Raydium CPMM, CLMM, Meteora, Whirlpool and Pump.fun run like that in 0.47 to 0.93 of the time of the program's own image, or 0.46 to 0.82 without the comparison (`tests/kind_facts_replay.c`, 24 December 2026, x86-64, on a busy machine); only the CPMM graph was tried on calls that it was not made from.

**Stores that are owed.** The graph leaves out stores to the stack and the heap. Where a system call reads such a word, the graph stores it just before (`Tracks.pay`): the program's memory holds the value there already, so this makes the two agree.

**Calls into other programs.** Such a call depends on what describes it, on the input and on the accounts, and changes no more than the pieces of memory that the host names, all of the input if it names none; that is the host's promise (`Obeys inner (innerSpec W)`). `invokeRd` says word by word what the runtime reads for `sol_invoke_signed_c` and `sol_invoke_signed_rust`: the instruction, its account list and data, the account records and the signers' seeds. The code keeps no journal then: the host copies the input before the run and puts it back after a miss. While the call is made the code's own words of the stack are zero ([`KindVeil.lean`](../Trjitt/Decompile/KindVeil.lean)), so the called program finds the memory it would find under the original. What it did outside of the caller's memory the host has to take back after a miss. The replay of recorded mainnet runs calls the real programs, with their own images: 131 of 147 runs hit in 39 kinds, with 2,559 inner calls, and none was wrong (`e27449b`). The kinds that make many calls still took longer than their programs' own images. For others the code finds no room for its own words on the stack, because `r10` reaches only 32 KiB.

**In a validator: not worth it yet.** On 2026-12-24 we let programs make kinds inside emberdancer, on 192 consecutive mainnet blocks (47,120 transactions, two passes, the kinds of commit `4f41368` with learning as of `bb2164f`). It was an experiment with changes that are not in the repository: one kind for a layout of accounts (sizes and flags) and not only for an instruction, learned from calls spread over the blocks. Every bank hash and every transaction's result was right. Of 126 kinds that were timed against their program, 16 calls each, 20 were faster, nearly all of them small. Using only those saves 52 ms of some 8,000 ms inside programs, 0.6%, and what learning and building cost is not counted. Why:

- *Most trials were misses*, and nearly all of these came before any call into another program. Three or fewer runs do not show what the next hundred do.
- *A graph for one pool is hardly ever used again.* Calls whose program, layout and pool were seen three times before take 31% of the time inside programs, over 107,000 combinations in 77 seconds of chain. With four cores making graphs all the time, 9% of the time would fall to one. For a program's instruction alone it is 42%.
- *Facts that all pools share give nothing*: 7,171 operations instead of 7,179 for one kind of Pump AMM call, learned from six pools and run on thirty others.
- *Large kinds with calls into other programs* are about as fast as their programs when they hit. The graph's own code is 15 to 25% cheaper there; crossing into system calls takes that back.

A program that works on one pool all day is another matter: there the pool's data are facts for hours, and the recorded swaps above ran in 0.46 to 0.82 of their program's time.

## Partial evaluation for a slot

A third method starts from the program instead of its runs: `SlotSpecialize` removes what the data of one slot rules out. It has its own page, [per-slot partial evaluation](per-slot-partial-evaluation.md).

## Why it is sound

A recording is the execution of one transaction with the shared bytes, the addresses and the varying words left as unknowns. Every place where an unknown could have changed what happened (a branch, a faulting division, an address, a length, a comparison of addresses, what a syscall or the engine did with it) is either followed as an expression, recorded as a derivation to be repeated, or pinned by a guard, or there is no recording. What is concrete is equal in every member of a family, because the grouping compares it. So for any member and any shared bytes on which guards and derivations hold, executing the transaction takes the same instructions, makes the same syscalls and CPIs with the same engine verdicts, and leaves what the expressions say. The fold replaces only reads of bytes nothing writes, and a full execution that changes one stops the use of the folds that relied on it. Two steps are probabilistic: hashes are taken to be free of collisions, as everywhere on chain, and a batch of curve-point claims passes with a wrong one with probability 2^-64.

For split execution, Lean proves the method for whole transactions, on the bank:

- `split_fission_batch_sound` ([`PoolFission.lean`](../Trjitt/Decompile/PoolFission.lean)): pre, reduce and post with fallback equal sequential execution whenever each transaction's three parts are right.
- `cut_sound` ([`FissionCut.lean`](../Trjitt/Decompile/FissionCut.lean)): a trace's tape, with a label for each operation that says in which phase it runs. If the labels pass a check (`cutOk`), the three passes together are the tape. The first and the last pass see the transaction's own accounts only, the second the shared ones only.
- `certified_cpi_batch_fission_sound` ([`CpiBatchFission.lean`](../Trjitt/Decompile/CpiBatchFission.lean)): so transactions of several instructions, whose programs call each other, the System program and the Token programs, may be executed in three phases, each on certified traces that were cut, for success or for failure. Bank and outcomes are those of execution in order. A transaction for which no trace holds is executed in full, in Phase 2. The fee is part of it, and the payer may be shared. The theorem holds for every runtime that does what the reference machine does, where that has an answer (`Runs`).
- `certified_cpi_batch_decided_sound`: a failure that nothing shared has a part in is decided in Phase 1, and Phase 2 may skip it as long as the shared accounts keep their owners and lengths.

The hypotheses are met by real traces. Of 39 certificates recorded from mainnet transactions of four venues, every one has a cut that passes the check when all accounts but the signers' are shared. With only the accounts shared that the trace writes, all but one do: that swap reads a byte of another account at a place that depends on the pool. In a cut PumpSwap trace of 6,776 operations 1,133 are left for Phase 2. (The engine folds what is constant in the batch, and is left with some 240.) `tests/CpiBatchFission.lean` runs both sides of the theorem on batches of a small program.

Not proved is that the C engine computes this fission: its recorder, code generator, and what it adds for a batch (families, folding, the bulk answers to derivations, the runs with bytes hidden). Those rest on the argument above and on the tests. What the runtime checks around programs is outside, as for a [single trace](#the-certificate), and so is which instruction failed.

An older theorem starts from programs and not from recordings. `concolic_fission_extract_sound` ([`PoolFissionSlice.lean`](../Trjitt/Decompile/PoolFissionSlice.lean)): for the extractor defined there over `Sbpf.runFuel`, a digest whose guards hold reproduces the run. It is for transactions of one instruction without inner calls.

For synthesized traces the recorder does not matter, because each trace is certified.

## Concentrated liquidity

Between two initialized ticks a Whirlpool or a Raydium CLMM pool has one liquidity, and an exact-input swap reads and writes a few words of it. `sim/pool_fission_clmm.h` reduces a run of such swaps: it moves the Q64.64 price once per swap, books the fee, the fee growth and the vaults, and returns at the first swap that reaches a tick, which the caller executes in full before calling again. A swap that fails its minimum or whose price limit the price has passed leaves the pool as it is; one that stops at its limit before the tick is a partial fill.

[`Trjitt/PoolFissionClmm.lean`](../Trjitt/PoolFissionClmm.lean) proves the reducer equal to the walk that divides at every step for the amount that reaches the next tick: `boundaryA` and `boundaryB` show that the moved price decides the same thing, and `kernel_narrow` that a bound nearer than the tick changes nothing but where it stops. `clmm_split_batch_sound` puts it into the three phases on a bank, `step_conserves` and `runSwaps_conserves` say that no tokens appear or vanish, over any mix of fills, failures and crossings, and `tick_guard_needed` and `rounding_drift` show what happens without the comparison with the tick and when amounts are added up first.

`tests/pool_fission_clmm.c` compares the C code with a walk that has its own 512-bit arithmetic: 10,000 runs of 24 swaps, 53% filled, 6% through a tick, prices from 2^40 to 2^90, no difference; each of ten builds with one thing broken is noticed. `tests/ClmmVectors.lean` recomputes runs with the definitions the theorems are about. A swap takes about 30 ns on one core of an i9-12900 (`--bench`; the machine was busy).

`sim/pool_fission_clmm_batch.h` puts it to work on real accounts. `trjitt_fission_clmm_run(snapshot, transactions, n, options)` reads the pool, its fee settings, the initialized ticks around the price from the tick arrays each transaction names (fixed, dynamic and absent ones, and Raydium's bitmap with its extension), the vaults and the users' token accounts, and reduces every run of swaps it can. It writes all a swap writes: price, tick, fee growth, the protocol's and the fund's fees, vaults, token accounts, the lamports of wrapped SOL, Whirlpool's reward growth and its time, and Raydium's price observation. A transaction it has no model for is executed in full in its turn, and the reduction goes on from there. The list:

- a swap that reaches a tick or the end of its tick arrays, or a tick where limit orders wait; a pool without liquidity
- exact output, two-hop swaps, every other instruction of the two programs
- a pool with an adaptive (Whirlpool) or dynamic (Raydium) fee, one that takes its fee from one side only, one with an action switched off, one where a Raydium reward accrues
- Token-2022 mints with a transfer fee, a hook, a pause in force or an extension not in the list (metadata, permanent delegate, scaled display, confidential transfers and the like only carry data), accounts that are frozen, need a memo or whose signer is a delegate
- a swap the reducer says fails, except for its minimum output
- a program image, of the venue or of the token program, whose SHA-256 is not one the tests ran on

The reducer does not know compute units. So there are two ways to run a batch:

- **Confirmed**, the default. The reducer runs ahead and says what state each transaction will meet. The transactions then execute in full, side by side on several threads, and are accepted in order, each if every account it names was what the one before it left. What comes out, compute units included, is what the executions gave; a wrong prediction costs time only. Transactions with other instructions around the swap take part.
- **`state_only`** does not execute what it reduces. It gives outcome, fee and every byte, and `units_known = 0`: no figure for the units. Other instructions than ComputeBudget and System transfers send a transaction to full execution, and so does a compute-unit limit below `min_units` (200,000 by default), since the limit decides whether a swap succeeds. No reduced swap of the tests took more than 68,186 units; that is an observation and not a bound.

`trjitt_fission_new` does not call it, because that engine promises the units of every transaction; the confirmed mode does by itself what a hook there would.

`tests/clmm_batch_conformance.c` runs each batch both ways and one transaction after another, and compares outcomes, fees, units where given, and every byte of every account:

| Transactions | | `state_only` | confirmed | differences |
|---|---|---|---|---|
| captured: all 377 of 192 consecutive mainnet blocks that call one of the two programs at top level, on the accounts before the first block (342 with a swap: 141 Whirlpool, 201 Raydium) | by block | 0 reduced | 142 side by side, 125 predicted, 27 of them wrongly | 0 |
| | as one batch | 0 reduced | 182 side by side, 124 predicted, 16 wrongly | 0 |
| derived: 120,832 swaps of new users on the 27 Whirlpool and 29 Raydium pools of those blocks (four seeds) | | 30,350 reduced | 62,151 side by side, 49,032 predicted, 1,769 wrongly | 0 |

So `state_only` reduces nothing of the captured flow: 296 of the 377 have a guard program or another instruction beside the swap, and the seven that qualify ask for less than 200,000 units (with `min_units = 1`, five are reduced, rightly). 154 of the 377 succeed on these accounts, because what the rest of the blocks did in between is missing. Of the 56 pools, 22 are never reduced: an adaptive or dynamic fee, a fee from one side only, or a mint with a transfer fee. In the derived batches one in eight swaps is made wrong on purpose and one in seven has a tight limit. Of the 115 batches of a seed, 56 are on a pool as captured, 58 on one that was changed to pay rewards or to stand next to a limit order or the end of a tick array, and one takes all pools in turns. The test also changes one byte of what each batch leaves, and notices every time; with other image hashes nothing is reduced. Of 25 versions of the module with one thing broken, 24 differ; the one that does not (Whirlpool's shift to the next tick array near the end of one) only stops earlier.

Time per swap for 2,048 users on one pool, on a shared 16-core EPYC under load, best of six, a guide only:

| | Whirlpool, 32,213 units | Raydium, 48,375 units |
|---|---|---|
| executed in order | 34 us | 36 us |
| `state_only`, one thread | 0.65 us | 0.8 us |
| confirmed, 2 / 4 / 8 threads | 23 / 16 / 12 us | 24 / 16 / 15 us |

**What is proved and what is tested.** The theorems are about the arithmetic of `kernel`. That the programs on chain compute it, where they keep what, and the whole of `pool_fission_clmm_batch.c` is tested on those images and not proved. The test was worth it: the first version of the kernel had one cut of the fee where Raydium takes two (protocol and fund, each rounded down), now `share` in the Lean file; and a Whirlpool reward whose growth overflows 128 bits before the division counts as nothing.

```
cc -std=gnu17 -O3 tests/pool_fission_clmm.c -lm -o pool_fission_clmm && ./pool_fission_clmm
./pool_fission_clmm --emit runs.txt 1000 24 5 && lake env lean --run tests/ClmmVectors.lean runs.txt
python3 scripts/block-replay/clmm_world.py BLOCKCTX_DIR clmm.wld      # the captured transactions, their accounts and programs
cc -std=gnu17 -O3 -pthread -Iinclude -Isim -Itests tests/clmm_batch_conformance.c sim/pool_fission_clmm_batch.c sim/pool_fission_clmm.c \
   sim/pool_fission_pda.c sim/trjitt_sim_engine.c -L.lake/build/lib -lleansvm_jit -lm -o clmm_batch_conformance && ./clmm_batch_conformance clmm.wld 256
```

## Running it

```
cc -std=gnu17 -O3 -march=native -pthread -Iinclude -Isim \
   tests/pool_fission_conformance.c sim/pool_fission.c sim/pool_fission_slice.c sim/pool_fission_jit.c sim/pool_fission_proved.c sim/pool_fission_take.c \
   sim/pool_fission_pda.c sim/pool_fission_cert.c sim/trjitt_sim_engine.c \
   -L.lake/build/lib -lleansvm_jit -lm -o pool_fission_conformance
FISSION_INTRINSICS=1 FISSION_THREADS=8 ./pool_fission_conformance ELF_DIR SELL.bin BUY.bin 65536
```

`ELF_DIR` holds the programs by address; `SELL.bin` and `BUY.bin` are two transaction fixtures on one pool written by `gpu/elf_megakernel/capture.py --transaction`. `./pool_fission_conformance --replay ELF_DIR 3 FIXTURE.bin...` is the check of the table above, and `tests/pool_fission_synthetic.c`, built with the same sources in its place, needs no fixtures. The environment variables are listed at the top of each test; `FISSION_ADVERSARIAL=50` makes half the users attackers, `FISSION_WARM=1` measures the second batch of an engine, `FISSION_NATIVE=2` compares native code with the interpreter, `FISSION_SHAPES=1` prints the tapes. `tests/path_store_conformance.c`, built with the same sources, takes `ELF_DIR ROUNDS FIXTURE.bin...` and tests the store of synthesized traces; `PATHS_SPIN=100000` measures the last one. `TRJITT_FISSION_DEBUG=64` says how the batch was walked and what was recorded.

## What is not done

- With a user per transaction the batch as a whole stays below a million swaps per second on the machines measured; the serial recording rounds and memory-bound grouping are what is in the way. What was recorded for one batch is not reused in the next. A store of synthesized traces does that, but its tapes are longer: nothing in them is folded away.
- The GPU runs Phase 2 only, and only for batches whose every transaction has a recording that holds. Its shaders do not know the byte-order comparison the recorder now has (`TRJITT_FX_CMP8`), which has not occurred in a reduce tape so far.
- An own account hashed by anything but a program-address derivation (`sol_sha256` of an address, say) pins the recording to one user; the engine gives such a family up after three tries and executes it in full.
- A batch puts no message into a normal form, as a store of traces does: two transactions with their ComputeBudget instructions in different places are of two families.
- A fee payer that cannot pay and builtin instructions other than System transfer and account creation on symbolic operands have no recording.
- A function with many calls inside of calls has no proved copy, so a trace that runs it again is not kept.
- The blocks that a memo leaves out, and the tapes of batches, come from a code generator in C, for x86-64 only.
- The simulation engine does not check rent exemption at the end of a transaction; neither does this unless `keep_rent_exempt` is set.
- No validator runs merged trace graphs. A host turns them on with `trjitt_host_enable_kinds`; what they gain there is not measured.
