# Algebraic fast lane

Sealevel never runs two transactions concurrently if both mark the same account writable. This document covers a batch semantics over the reference sBPF interpreter, a proof of when such transactions can still run as independent lanes, what the pinned Jupiter v6 image does with its shared accounts, and a benchmark of the resulting executor.

**Result.** `fast_lane_sound` proves that a batch split into lanes produces the sequential bank and the sequential per-transaction outcomes when four conditions hold. Two of the conditions are checked by the executor itself: lock sets of different lanes overlap only on the shared accounts, and each lane execution leaves the zero-net accounts byte-identical. The third is a program property (the delta law on an accumulator account) and the fourth is a scan over the observed deltas. The Jupiter image does not enforce zero-net on its shared token accounts: the destination side is zero-net as an arithmetic identity, and the source side only when every swap leg consumes its whole request.

**Benchmark.** 4,096 `shared_accounts_route` swaps over 64 pools, run by trjitt through the unmodified Jupiter v6, Whirlpool and SPL Token images, ended in a bank byte-identical to the serial schedule in every run. Account locks make the batch one chain. With the two program token accounts and the fee account exempted it is 64 chains. On three isolated cores the fast lane takes 145 ms against 361 ms serial, 2.49 times faster with 3 workers. Most of the gain since the first version (225 against 551 ms, 2.45 times, in the same series) is a host patch for Agave that speeds up both schedules. On eight cores shared with other jobs it was 3.3 to 3.5 times faster with 8 workers. No measurement was taken on an idle 8-core machine.

## Batch semantics

[`Trjitt/Decompile/AlgebraicFastLane.lean`](../Trjitt/Decompile/AlgebraicFastLane.lean) defines the bank as a map from 32-byte keys to accounts (`lamports`, `data`, `owner`, `executable`) and one transaction step, `execTx`:

1. If the fee payer holds less than the fee, the transaction is rejected and the bank is unchanged.
2. The fee is debited.
3. Each instruction serializes the accounts it names with the repository's Agave input serializer (`serializeSolanaInput`, duplicates and 10,240 bytes of growth included), runs `Sbpf.runFuel` from the program entry, and requires a clean exit with `r0 = 0`.
4. Accounts are read back from the input region. An account that is not write-locked must be unchanged, only the owning program may change data or owner or debit lamports, and lamports must balance across the instruction.
5. Any error rolls the bank back to the state after the fee debit and reports the failing instruction index and error.

The compute budget is threaded through the instructions of a transaction. `seqBatchExec` folds `execTx` over a list and returns the final bank with one outcome per transaction.

The program table is fixed for the batch. Syscalls, including cross-program invocation, are a `SyscallHandler` parameter of each program, so a callee can affect the bank only through the caller's serialized accounts. The model omits signature and blockhash checks, rent, address lookup tables, the per-transaction data-size limits and program deployment within a batch.

`svm env` packages what the proofs use about `execTx`: its outcome depends only on the accounts the transaction read-locks, and it changes only accounts it write-locks (`execTx_local`, `execTx_frame`).

## The executor and its theorem

`fastLaneExec` takes a schedule of `(lane, transaction)` pairs in block order. Each lane has a private bank. Before every transaction the shared accounts in that bank are reset to one snapshot: the batch-start bank with the accumulator at a chosen base value. After the transaction only its outcome and its accumulator delta are kept. At the end the deltas are folded once, and the result is assembled from the lanes. `laneRun_lane` shows that a lane's bank depends on that lane's transactions alone.

`fast_lane_sound` states `seqExec bank0 txs = fastLaneExec bank0 sched` under these hypotheses:

| Hypothesis | Meaning | Who establishes it |
|---|---|---|
| `LaneDisjoint` | A write lock in one lane meets a read lock in another only on a shared account | Static, from the lock sets |
| `ZeroNetAt` | The lane execution returns each zero-net account to the bytes it started with | The executor, by comparing bytes after each transaction |
| `LawAt` | The lane execution changes the accumulator accounts in the accumulator only, and from any other accumulator value at which its delta applies the same execution results, shifted by that delta | A proof about the program |
| `PrefixOk` | Each delta applies at the accumulator value reached before it | The executor, by one scan |

The zero-net condition is about the lane execution that actually happened, so the executor needs no knowledge of the program to check it. A program-level contract ("every successful execution restores the vault") implies it, because a failed transaction rolls back (`zero_net_of_success_contract`).

Transactions on the same lane keep their order. Nothing here reorders two swaps against one pool.

### Named instances

* **`shared_vault_zero_net_parallel_sound`** is the theorem with zero-net accounts only. `shared_vault_zero_net_fully_parallel` is the one-lane-per-transaction form: if no transaction writes, outside the vault set, an account a later one reads, and each restores the vault when run alone from the starting bank, then the sequential run equals every transaction run alone from the starting bank.
* **`abelian_delta_collector_parallel_sound`** is the theorem with one `u64` field of one account as the accumulator and signed integer deltas. `prefixOk_u64_iff` turns the scan into the statement that every prefix sum stays in `[0, 2^64)`, and `abelian_delta_collector_final` gives the final value as the start plus the sum.
* **`wrapping_collector_parallel_sound`** is the same theorem for a field updated by addition modulo `2^64`. Every delta applies at every value, so there is no prefix condition.
* **`shared_fee_payer_parallel_sound`** discharges the delta law without any program contract. Transactions that share a fee payer and nothing else, with no instruction naming the payer (a relayer that only pays), run in lanes whenever the payer holds the sum of the fees. The fee debit is the delta.
* **`subaccount_lens_parallel_sound`** covers two transactions that write-lock one account but touch disjoint bytes of it. `LensLocal` says a transaction reads the account through one byte set and writes it in another. If the first writes none of the bytes the second reads, the sequential result is the byte-wise merge of both executions from the starting bank. `subaccount_lens_commute` adds that the two orders agree when the conditions hold both ways.
* **`cpmm_floor_noncommutative_witness`** marks the boundary. On reserves `(2, 2)`, swapping 1 then 2 leaves `Y = 2`, and swapping 2 then 1 leaves `Y = 1`. On `(1000, 1000)`, two swaps of 1 pay 0 in total and one swap of 2 pays 1. `cpmm_seq_within_one_of_pooled` bounds the effect: two swaps in sequence pay the pooled amount or one unit less. A pool reserve is therefore neither zero-net nor a delta accumulator, and swaps against one pool stay on one lane.

### What supports each hypothesis

The delta law is proved here for the fee payer only. `execTx_unnamed` gives a second unconditional case for zero-net: an account that is write-locked but named by no instruction is unchanged. `LensLocal.of_unread` is the corresponding case for lenses.

For token programs the law is a statement about `execTx`, while bytecode theorems are statements about the VM's input buffer. [`RoundTrip`](../Trjitt/Decompile/RoundTrip.lean) connects them: `serialize_readAccount` says that every account of an instruction that names none twice comes out of the buffer as it went in. With it, [`transfer_exec` and `checked_exec`](decompile.md#transfers-without-the-vm) state SPL Token transfers by the owner as steps of the bank: the answer does not depend on the balance of the destination, which gains the amount modulo `2^64`. The delta law for whole transactions with such transfers, and Token-2022, are not derived yet. The benchmark below is the evidence for the token case.

A concrete interpreter run was not checked in the kernel. Evaluating the serializer on one account with its 10,240-byte growth region exhausted the kernel's memory.

## What is inside `jupiter_v6.so`

The pinned image is sBPF v3 with 264,934 instruction slots. These facts were read from its bytes; names in italics come from the public interface description and were not checked.

* **Dispatch.** The dispatcher at slot 80141 compares the 8-byte discriminator one byte at a time, starting with a binary search on the first byte. No discriminator of a shared-route instruction appears as a 64-bit constant. `shared_accounts_route` (`c1209b3341d69c81`) runs the handler at slot 0, `route` the handler at slot 1640, and the `_v2` forms the handlers at slots 840 and 2255.
* **Accounts.** The entry code stores one pointer per account into the serialized input instead of building account structures. In `shared_accounts_route`, accounts 4 and 5 are the *program source* and *program destination* token accounts owned by a program authority, and account 9 is the optional platform fee account. Authorities with `id < 16` come from a 16-entry table in read-only data.
* **Platform fee.** `fee = floor(amount * bps / 10000)` in 128-bit arithmetic, with three modes: none, on the output when the fee account's mint is the destination mint, otherwise on the input.
* **Route-plan split.** A leg that keeps the cumulative rate below 10000 takes `floor(amount * percent * 100 / 10000)`. The leg that brings it to exactly 10000 takes the remainder. A plan that exceeds 10000 fails with error 6010.
* **Measured output.** Each per-venue wrapper reads both token balances before and after the swap call, requires that the venue took at most the request from the source and nothing from the destination, and uses the balance differences as the amounts.
* **No zero-net check.** No code compares a shared account's final balance with its initial balance. The destination account receives the measured output and pays out the fee plus the output less the fee, so it returns to its starting balance whenever the transaction succeeds. The source account receives the deposit and each leg may take less than it requested, so its balance can only stay or grow.
* **Starting balances.** A shared balance enters a branch only through the `pre_src >= in_amount` test after the deposit and the token program's overflow check on a credit.

The two captured Jupiter transactions of slot 482,653,434 (indices 296 and 302) are not shared routes. Each is `set_token_ledger` followed by `route_with_token_ledger` between the user's own token accounts, through Raydium CLMM and Whirlpool `swap_v2`, with no program authority and no platform fee. The slot holds 14 Jupiter invocations and none is a shared route.

## Jupiter proofs

[`Trjitt/Decompile/JupiterSlices.lean`](../Trjitt/Decompile/JupiterSlices.lean) lifts four pieces of the image. Each theorem holds for any program containing the listed slots and any syscall handler, and `certify` checks the slots against an ELF.

| Slots | Theorem | Statement |
|---|---|---|
| 262639..262681 | `Mul.run`, `Mul.wide` | The 128-bit multiply returns the low and high words. With 64-bit operands the product is exact |
| 7191..7201 | `Swap.guard_run` | The block reaches the error exit with code 6002, or continues with `Swap.Measured` |
| 7246..7248 | `Swap.delta_run` | The two subtractions yield the measured input and output without wrapping |
| 550..552, 731..734 | `Fee.sub_run` | The block fails when the output is below the fee, or stores `out - fee` with `(out - fee) + fee = out` |

The guard and delta blocks are parametric in position and stack offsets, and `certify` covers the 73 wrapper instances that share that instruction shape. The other 131 wrappers allocate registers differently and are not covered. The division by 10000, the code between the two swap blocks and the handlers as a whole are not lifted.

[`Trjitt/Decompile/JupiterFastLane.lean`](../Trjitt/Decompile/JupiterFastLane.lean) builds on those facts:

* `platformFee_le`, `platformFee_conserves`, `platformFee_mono_amount`, `platformFee_mono_bps` and `platformFee_split` (fees of two outputs sum to the fee of the combined output or one unit less).
* `splitLegs_sum`: a plan whose percentages reach exactly 100 distributes the whole amount.
* `route`, a ledger of the two shared balances through one transaction. `route_dst_zero_net` proves the destination balance returns to its start. `route_src_zero_net_iff` proves the source balance never ends lower and returns to its start exactly when every leg consumes its request. `route_shift` proves that the same legs and fee succeed from any larger starting balances that stay in `u64`, moving both by the same amounts.
* `jupiter_shared_route_fast_lane` instantiates `fast_lane_sound` with the two program token accounts as zero-net accounts and the token amount of the fee account as the accumulator.
* `jupiter_shared_route_native_fee_fast_lane` is the same statement for a fee account of the native mint, where a fee moves the account's lamports together with its amount. The accumulator is the pair, with the amount taken modulo `2^64` and the lamports guarded. This is the shape of the fee account in the benchmark.
* `tokenAmount` is the amount field as a lens on any account with at least 72 bytes of data; `write64_read64` proves that storing the word a buffer holds changes no byte.

The ledger is a transcription of the handler at the cited slots, not a lift of it. `leg_of_measured` connects one leg to the lifted swap blocks.

When a venue fills partially, the source account is not zero-net. It is then a second accumulator with non-negative deltas. The executor's byte comparison detects this case and falls back to serial execution; a two-accumulator instance of the theorem is not stated.

## Benchmark

[`scripts/algebraic-fastlane`](../scripts/algebraic-fastlane) runs both schedules on the same transactions from the same starting bank. Full tables, raw logs and the harness limits are in its [results](../scripts/algebraic-fastlane/results.md) and [README](../scripts/algebraic-fastlane/README.md).

**Setup.** LiteSVM 0.18.3 (Agave 4.3.2 runtime, real syscalls and cross-program calls) with trjitt as the sBPF backend through the 0.23 adapter. All four programs were compiled by trjitt with no fallback to the stock JIT or the interpreter. The captured slot has no shared routes, so the harness constructs them: 64 pools are copies of the captured USDC/SOL Whirlpool under fresh configuration keys with pool, tick-array and oracle addresses re-derived, each transaction has its own user, Jupiter authority 0's USDC and wrapped-SOL accounts are the shared pair, and one wrapped-SOL account collects an 85 bps output fee. Every 97th transaction fails its slippage check.

**Schedule.** Transactions on one pool form a chain and keep their order. Workers run chains on private copies of the bank. Before each transaction the two shared accounts and the fee account are reset to their batch-start bytes. Afterwards the worker compares the shared accounts with the snapshot and extracts the fee delta. A final pass checks the prefix sums in block order. A transaction that fails either check is run on the real bank, the speculative work behind it is discarded, and a new round starts after it.

**Timing.** Median of 5 runs after one discarded pass, each from a fresh copy of the bank. The serial time covers execution only. The fast-lane time adds chain construction, handing out the work, validation, the prefix pass and the commit.

The current harness, 4,096 transactions, three isolated Zen 5 cores, every run byte-identical to the serial schedule ([how it got there and what is left](../scripts/algebraic-fastlane/results.md#why-it-is-not-linear)):

| Build | Serial ms | 1 worker | 2 workers | 3 workers | Speedup at 3 |
|---|---:|---:|---:|---:|---:|
| First version | 551.3 | 574.9 | 347.0 | 224.8 | 2.45× |
| with the [host patch](../adapters/agave-4.3-program-runtime.patch) | 365.3 | 397.4 | 216.1 | 159.3 | 2.29× |
| and the current harness | 361.1 | 376.5 | 204.7 | 144.8 | 2.49× |

The tables from here to the end of the section are older: the first version with an earlier library. They compare machines and batch sizes, and were not repeated.

| Machine | Transactions | Serial ms | Workers | Fast lane ms | Speedup | Accounts differing | Outcomes differing |
|---|---:|---:|---:|---:|---:|---:|---:|
| 3 isolated Zen 5 cores | 4,096 | 634.5 | 3 | 274.4 | 2.31× | 0 / 13,023 | 0 / 4,096 |
| 3 isolated Zen 5 cores | 1,024 | 148.2 | 3 | 68.1 | 2.18× | 0 / 3,807 | 0 / 1,024 |
| 8 P-cores, loaded | 4,096 | 1,438.6 | 8 | 357.1 | 4.03× | 0 / 13,023 | 0 / 4,096 |
| 8 P-cores, loaded | 1,024 | 338.9 | 8 | 106.9 | 3.17× | 0 / 3,807 | 0 / 1,024 |
| 8 Zen 5c cores, loaded | 4,096 | 868.5 | 8 | 307.9 | 2.82× | 0 / 13,023 | 0 / 4,096 |

Only the 3-core rows are free of interference: the serial run's CPU time equals its wall time there. On those cores three independent serial processes reach 2.70 times one, and the fast lane reaches 88% of that. The loaded rows were taken at 1-minute load averages of 14 to 28 with build jobs on the same CPUs, where the serial baseline itself ran about twice as slowly as on a quieter machine. At 8 workers the fast lane reached 63% to 65% of eight independent processes, measured minutes apart under changing load. Whether that gap is interference or a cost inside the process is unresolved. With 16 workers on 8 cores' SMT threads throughput fell.

Plan, validation and commit together cost about 13 ms of the 274 ms. With the stock Agave JIT in the same harness the serial schedule took 964.9 ms and 3 workers gave 2.44×.

**Controls** (1,024 transactions, 8 workers):

| Control | Result |
|---|---|
| One pool's chain split across two workers | The comparison reports 19 accounts and 15 outcomes differing |
| A direct transfer into the shared USDC account at transaction 512 | Refused at 512 and run serially, 512 speculative executions discarded, banks identical |
| Fee account amount near `2^64` | No transaction fails in the serial schedule: the deployed SPL Token program credits without an overflow check and the amount wraps. The prefix check refuses transaction 780, which runs serially. Banks identical |
| Fee account lamports near `2^64` | 244 transactions fail with `UnbalancedInstruction` in both schedules, banks identical |

The third control shows that for this token program the fee amount is a delta modulo `2^64` with no guard. `wrapping_collector_parallel_sound` is the instance of the theorem for that algebra; it has no prefix condition. The harness applies the range check to the amount as well, which is conservative here. The fourth control is the lamport half of the same account: the runtime's balance check is the guard.

**Limits.** These are harness transactions per second: no signature verification, blockhash check, block packing or bank hash, and each worker holds a private copy of the bank. Every swap is a single-leg USDC to wrapped-SOL route with an output-side fee through copies of one pool. Fee-on-input, Token-2022 legs, multi-hop routes and partial fills were not run. The delta law for the fee account is assumed by the harness and supported by the byte-identical results, not checked at run time.

## Reproducing

```
lake build Trjitt.Decompile.JupiterFastLane trjitt-check-env
lake env .lake/build/bin/trjitt-check-env Trjitt.Decompile.JupiterFastLane
python3 scripts/check_no_sins.py
```

```
bash scripts/algebraic-fastlane/build.sh
ELF_DIR=<directory of <address>.so> TRJITT_RUNTIME_DIR=<runtime bundle> CPUS=0,1,2,3,4,5,6,7 WORKERS=1,2,4,8 \
  bash scripts/algebraic-fastlane/run.sh <output directory>
```
