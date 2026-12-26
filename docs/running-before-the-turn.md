# Running before the turn

Most of a block is one long chain of transactions that wait for each other because they lock the same accounts, and most links of the chain carry nothing: the earlier transaction failed, or it changed nothing that the later one reads. A host with idle processors can run a transaction before its turn, on the accounts as it finds them, keep the result, and take it at the turn if it still holds. This page says what is proved about that, and what is left to the host.

## The schedule

[`EarlyRun.lean`](../Trjitt/Decompile/EarlyRun.lean). A run is a tree of questions to the accounts (`Look`): what is in this place, is there at least so much in this balance, add this to that balance. What a run *saw* is the list of its questions with the answers.

- `Look.run_stands`: where the accounts of the turn give the same answers, the run comes to the same.
- `block_serial`: a block in which every transaction, in order, runs at its turn or has a result taken that stands, gives what its transactions give one after the other. Nothing is asked of the accounts that an early run saw. They may be a mixture that was never the state of anything, so a host may copy them one by one while others write.
- `stands_iff`: what has to be kept and compared is the places that were read, and for every balance a floor and a ceiling.
- `path_take`: the same for a run on a synthesized trace, by its [receipt](symbolic-pool-fission.md#results-that-wait).

What was refused or charged for the block as a whole, such as a message that came before in it, is asked at the turn (`gate`).

Three ways to do it that look right and are not, each with its counterexample:

| | |
| :--- | :--- |
| `floor_fails` | A result is kept with the least balance at which it holds, and taken when there is at least that much. A run that failed for lack of money must not be taken once there is enough. Every question answered no gives a ceiling. |
| `image_loses` | Accounts are compared by what the run read, and the image of the whole account is written. What others changed elsewhere in the account is lost. |
| `diff_loses` | Only what differs from before the run is written. A store of the value that was already there makes no difference, and still has to replace what is there now. |

A host that marks what a run reads therefore marks what it stores to as well, writes the marked places and no others (`marked_commit`), and keeps their bytes from before the run, for the run writes to its copy.

## What a run reads

[`RunReads.lean`](../Trjitt/RunReads.lean). `run_reads` is about `Sbpf.runFuel`, the reference semantics. If two states are alike but for bytes in memory, and have the same byte at every place that the first run loads from, the runs end alike: the same registers, compute units and exit, the same bytes where the first run stored, and every other byte as it was. Any larger set of places will do, so a host may mark pieces.

System calls stand behind a promise, `SysLike`: given the same bytes at the places that a call reads, it does the same. For the built-in calls it is proved ([`CallReads.lean`](../Trjitt/CallReads.lean), `builtin_like`), with this list of what each reads. It is the list that a host has to mark:

| Call | Reads |
| :--- | :--- |
| `sol_memcpy_`, `sol_memmove_` | The source. A copy is a read, also of bytes that nobody looks at later. |
| `sol_memcmp_` | Both operands, whole |
| `sol_log_`, `sol_set_return_data` | The text or data |
| `sol_log_data` | The list of slices |
| `sol_sha256` | The list of slices and all that they point to |
| `sol_create_program_address`, `sol_try_find_program_address` | The list of seeds, the seeds, the program's address |
| `sol_get_sysvar` | The sysvar's address |
| `sol_memset_`, `sol_get_return_data`, `sol_get_clock_sysvar`, `sol_get_rent_sysvar`, `sol_panic_`, the other logging calls | Nothing |

For a call into another program ([`InnerReads.lean`](../Trjitt/InnerReads.lean), `run_reads_inner`), at any depth: what the runtime reads of the caller to start the program and to finish the call, and every byte that the called program reads, at the place in the caller that it came from. A byte that is only copied for the called program is not read. What a runtime owes for that is `RuntimeLike`. The runtimes of the two runs may hold different accounts, and so may what they know of an invocation.

Every handler keeps the promise if its calls count as reading everything (`coarse_like`, `coarse_runtime`). `Passing.like` is a small runtime that keeps it with marks as fine as the called program's reads.

The Solana runtime of [`CpiSolana.lean`](../Trjitt/CpiSolana.lean) keeps it as well ([`CpiSolanaReads.lean`](../Trjitt/CpiSolanaReads.lean), `cpiSolana_runtimeLike`), for `sol_invoke_signed_rust` and `sol_invoke_signed_c`. The list that a host has to mark for such a call, in the caller:

| | |
| :--- | :--- |
| To start it | The instruction, its list of accounts with the addresses, the account records (from Rust also the cells behind them, which hold pointers and lengths), the seeds, the instruction's data, and the lengths of the accounts. For a call of the System program also the lamports and owners that its instruction looks at. |
| While it runs | Each byte of an account that the called program reads, or one that it calls. |
| To finish it | The lengths of the accounts |
| As stored | What the called program stored to, all that lies behind the new end of an account up to its room, and the lengths in the account records |

An account's data is not read by handing it on. The accounts of the two runs may differ in every byte that was not read.

### From bytes to chunks of accounts

[`ChunkReadsSound.lean`](../Trjitt/Decompile/ChunkReadsSound.lean) takes the bytes of a run to the masks that a host compares. `SpotAccountMap` says what each byte of a program's memory is: data of an account, its lamports, owner, length or executable flag, or the run's own. It covers accounts that are mapped by themselves and the flat input (`serialized`). `HostOwes` is what the host has to keep.

- `chunk_tier_vm_run_sound`: if every account passes `accountTier`, every byte that the early run read is the same, so the run at the turn ends with the same exit, registers and units and the same bytes where it stored. This holds with calls into other programs at any depth, for a runtime that keeps `RuntimeLike`. `cpiSolana_chunk_commit_sound` is the same with the merge, for the Solana runtime, and `two_programs` ([`CpiSolanaReadsWitness.lean`](../Trjitt/CpiSolanaReadsWitness.lean)) an example: an account of 4 KiB goes to a program that reads chunk 0, another transaction has changed chunk 48, and both stores are in the result.
- `chunk_merge_select_commit_sound`: if every byte that the run stored to is marked in `written_chunks` and `chunkMergeOk` says yes, the chunks that `chunkSelect` picks leave each byte of the data as the run at the turn would.
- `blind_same_value_store_must_mark_written`, `Wrong.diff_loses`: marks for differences only are not enough. This is `diff_loses` from above, for chunks and with a program that runs.

A program that sees the lamports leaves them no room: least and most are then what it saw.

## What the host owes

[`EarlyHost.lean`](../Trjitt/Decompile/EarlyHost.lean) has it as two structures, one for a host that compares versions of whole accounts (`VersionTurn`) and one for a host that compares marked places (`MarkTurn`). `course_serial`: a host that keeps them gives the block's result. The fields are what no theorem here can show of C code:

- **Names.** The same name of a version means the same account, in all of its bytes. That there is no account is a name as well. A name does not come back while a result has it.
- **Inputs.** All that a run reads is an account that it names, or fixed for the block. The accounts named are more than those of the message: the program data of every program is one.
- **The run** ends, and changes only its own memory, on accounts that never were together as well.
- **Marks.** Every place that is read or stored to is marked, in native code, in the interpreter, in system calls, and in the runtime around the program. What the runtime reads and does not mark counts as the whole account.
- **The turn.** From the comparison to the commit nobody else changes the accounts. The status cache and the block's limits are asked then, and not when the transaction ran early.

## The decision in C

[`include/trjitt_early.h`](../include/trjitt_early.h) has the decision for hosts whose threads can have no Lean runtime: which accounts have another name (`trjitt_early_changed`, and `trjitt_early_changed_ov` with uncommitted overlay content witnesses), the room of the fee payer's balance (`trjitt_early_least`, `trjitt_early_most`), whether the result holds (`trjitt_early_payer`), the balance to store (`trjitt_early_balance`), and the 4-tier per-account validation and selective chunk commit entry points (`trjitt_early_account_tier`):

- **Tier 0** (`trjitt_early_ver_ok`): `O(1)` committed version equality or uncommitted overlay witness (`seen_ver == UINT64_MAX - 1`).
- **Tier 1** (`trjitt_early_unread_data_ok`): unread `account.data` write-lock severing when header metadata matches and `lamports` stays within `[lam_lo, lam_hi]`.
- **Tier 2** (`trjitt_early_room_ok`, `trjitt_early_least_end`, `trjitt_early_most_end`, `trjitt_early_balance`): a room `[least, most]` and the shift `cur + (post - seen)`, without overflow or underflow, for `lamports` or for any `u64` in `account.data` at any byte offset (36 for the supply of a mint, 64 for the amount of a token account). For a word in the data the rest of the account has to be what the run saw: `trjitt_early_window_mask` leaves out the words with a room, `trjitt_early_differ_rest` compares the others.
- **Tier 3** (`trjitt_early_chunks_ok`, `trjitt_early_chunk_merge_ok`, `trjitt_early_chunk_select`): 64-bit `(read_chunks & dirty_chunks_since) == 0` read/dirty disjointness and selective whole-chunk commit.

Which words have a room follows from what a path did. [`DeltaLensExtract.lean`](../Trjitt/Decompile/DeltaLensExtract.lean) takes the footprint of a certified tape and gives for every account the rooms, by byte offset, and the pieces that hold anything else that was read or stored. `extractDeltaLens_sound`: if every account passes with what there is now, the transaction comes now to what the host puts together. No host reads these summaries from a tape yet. The host in emberdancer notes the rooms of its native token instructions itself.

It allocates nothing and calls nothing. [`EarlyKernel.lean`](../Trjitt/Decompile/EarlyKernel.lean) has the functions on machine words, and [`EarlyKernelSound.lean`](../Trjitt/Decompile/EarlyKernelSound.lean) proves what they decide: `all_take` / `first_take`, `all_take_ov` / `first_take_ov`, and `accountTier_take_sound` say that a result which they let a host take is what running the transaction now gives.

[`CKernel.lean`](../Trjitt/Decompile/CKernel.lean) defines a typed first-order C99 kernel language (`CFn`, `CFn.eval`), proves that the `CFn` specifications for `EarlyKernel` and `TokenKernel` evaluate identically to the proved Lean functions (`differFn_sound`, `changedFn_sound`, `differOvFn_sound`, `changedOvFn_sound`, `verOkFn_sound`, `roomOkFn_sound`, `unreadDataOkFn_sound`, `chunksOkFn_sound`, `chunkMergeOkFn_sound`, `accountTierFn_sound`, `transferFn_sound`, `transferCheckedFn_sound`), and emits the standalone `static inline` headers deterministically (`CHeader.emit`) via `scripts/kernel_c.py` without scraping `lean -c` output. Still trusted for the standalone header: `CHeader.emit`'s C99 pretty-printer, that a `uint64_t const *` table in C has the words that `word` reads in Lean, and the C compiler. `tests/early_kernel.c` compares the emitted header directly with the definitions of `EarlyRun.lean` on random runs, overlay tables, and 4-tier chunk/balance cases, and counts how often rules without one of the bounds would be wrong.

The way to have that step proved is there for functions without a loop: `#trjitt_reflect_def` makes a program of such a function with a proof that the two agree, `compileLcnfToSbpf_sound` takes it to sBPF, and the theorems on images to machine code. What it lacks for this kernel is a loop in the reflector, for the table of names, and a host that calls such an image as a function.

## What is not proved

- That transactions with a lock in common have their turns in the order of the block is assumed, as is that a turn is one step.
- That a host marks what the lists above say. They are lists for its C code, and no theorem reads that code.
- What the runtime does around the programs, as a `Look`. The bytes of one program's memory are taken to accounts and chunks above. That the layout which the host builds is the one its `SpotAccountMap` describes, and that fees, rent and the checks after an instruction are a `Look` too, is what the field `inputs` and the marks of `MarkTurn` ask of the host. For whole versions nothing of this is needed.
