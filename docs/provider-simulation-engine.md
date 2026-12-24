# Provider simulation engine

`sim/trjitt_sim_engine.c` (`include/trjitt_sim_engine.h`) runs `simulateTransaction`, ordered
bundle simulation and batched counterfactual quotes against one immutable slot snapshot, with
programs executed by the `trjitt` JIT. This page says how it works, what was checked, what it
measures on one machine next to stock LiteSVM, and where it falls short.

## How it works

- **Snapshot** (`TrjittSimSnapshot`): accounts, sysvars, address lookup tables, the blockhash
  queue and compiled programs for one slot. Built once, sealed, then read by any number of
  workers.
  - *Programs* come from a store (`TrjittSimProgramStore`) keyed by the SHA-256 of the ELF and
    the JIT mode, and are shared by reference. Two threads that ask for the same new program
    compile it once. What the engine has learned about a program lives with it, so it carries
    over to the next slot.
  - *The next slot* is `trjitt_sim_snapshot_derive_delta(parent, changed, count)`: the parent's
    table of account pointers with the changed accounts replaced. Unchanged accounts, programs
    and lookup tables are shared, not copied. Parents and children are freed in any order.
- **One parser.** Every gear executes a transaction that `sim_parse_tx` has validated: header,
  lookup tables, account indices, instruction lengths, ComputeBudget values. A batch of quotes
  is parsed once.
- **Worker** (`TrjittSimWorker`), one per thread. It never writes the snapshot. Writes go to a
  per-worker overlay of 64-byte lines tagged with a `sim_epoch`; the next simulation starts with
  `sim_epoch++` and a few counter resets (1.0 ns measured).
  - An account of up to 32 KiB is *staged*: its bytes are copied into the call frame's
    contiguous input image, the program runs on that, and afterwards the image is compared with
    the account's current bytes and only the lines that changed become overlay lines. Native code
    reaches a staged account through its inline input-window guard.
  - A larger account is *mapped* onto the snapshot copy-on-write. A store to a clean line traps
    to the host, which copies that one line and patches the frame's region table in place.
  - A bundle runs its transactions in one epoch, so each sees the lines of the ones before it; a
    failing transaction is undone from an undo log.
- **Guest memory is zero where a program has not written in the current run.** The stack's
  writable window starts small and a store past it re-runs the frame with a wider one (learned
  per program); the heap starts read-only and becomes writable the first time a program stores
  to it. The 10,240-byte growth window behind every staged account starts closed: loads read it
  through the flat input window, but it is copy-on-write in the region table that stores past
  the first window are looked up in, so the first store to one calls the host, which opens it
  (learned per program and account position). A window that was closed is known to be zero and
  is not looked at again. Before each run the engine clears everything the previous run at
  that call depth could have written. For the stack that is the window and, past it, every guest
  frame entered: native code stores to the running function's own frame through `r10` without
  asking for the window. How deep a run called shows on the native stack it ran on (Linux x86-64,
  quick and full tiers; elsewhere the whole stack is swept).
- **Memory syscalls inline.** With no region table, native code serves `sol_memcpy_`,
  `sol_memset_` and `sol_memcmp_` up to 128 bytes itself. That needs one flat, writable input:
  every growth window open and swept before each run, and no account mapped. For each program the
  engine weighs the calls a run made against that price, and for a program worth it stages
  accounts up to 128 KiB. In a streak of the same call (a batch of quotes) a staged account that
  a run left unchanged is not copied again.
- **Engine** (`TrjittSimEngine`): a worker pool. Helpers spin briefly before parking, per-thread
  counters sit on their own cache lines, and a batch only wakes a helper when its share of the
  work is worth more than the wake (judged from the per-item cost of earlier batches).
  `trjitt_sim_quote_batch` evaluates many variations of one transaction:
  - *Gear 2*: native `trjitt` code on the pool. The default.
  - *Gear 1*: eight simulations of one program in lockstep, on the native 8-lane AVX-512 image
    when the program has one (compiled on first use), otherwise on an 8-lane/4-lane interpreter
    (`TRJITT_SIM_GEAR_1_LOCKSTEP` asks for the interpreter). `TRJITT_SIM_GEAR_AUTO` picks Gear 1
    only after it has measured cheaper than Gear 2 on that engine, which does not happen today.
  - *Gear 3*: a Vulkan GPU, through [libtrjitt_gpu_quote](gpu-quote-library.md). See
    [below](#gear-3-the-gpu).
  - *Hybrid* (`TRJITT_SIM_GEAR_HYBRID`): Gears 2 and 3 on one batch at once.

### Gear 3: the GPU

`trjitt_sim_engine_enable_gpu` opens the quote library at run time. Nothing links Vulkan: on a
machine without the library, a Vulkan loader or a usable device it returns -1,
`trjitt_sim_engine_gpu_info` says what is missing, and the engine works as before.

A batch varies one instruction of one transaction:

1. The instructions before it are the same in every quote. A CPU worker runs them once, and the
   accounts they leave become a GPU template. Templates are kept until the snapshot changes.
2. The varied instruction runs on the GPU for every quote, with its CPIs, and so do the program
   instructions after it. Closing a wrapped-SOL account after a swap is the usual one.
3. ComputeBudget instructions cost 150 units each. System transfers at the end, such as tips, out
   of one account succeed exactly when that account's final balance covers them.

**Every quote gets the answer Gear 2 would give.** A receipt counts only when it proves the
outcome: the call returned 0, or its own error code. Faults, callee errors, account rules, limits
and unknown syscalls send that quote to the worker pool, as does any transaction of another shape.
`TrjittSimBatchStats.gpu_quotes` says how many the GPU answered. `TRJITT_SIM_GEAR_AUTO` uses the
GPU from 2,048 quotes, and stops for a call when more than a quarter of its quotes come back.

`trjitt_sim_engine_compile_gpu` builds pipelines for what sample quotes execute. It blocks for as
long as the driver compiles; until it is called the GPU interprets, with the same results.

### Both at once

With `TRJITT_SIM_GEAR_HYBRID` the calling thread feeds the GPU from the front of a batch while the
other workers run Gear 2 from its back, until they meet. The GPU's slices follow the cost per quote
each side showed before, in whole device batches while there are that many. What the GPU declines
goes to the worker pool afterwards. Without a GPU, or with one worker, it is Gear 2.
`TRJITT_SIM_GEAR_AUTO` does not choose it, since it takes every core.

It adds little to a fast GPU. 65,536 quotes, 16 threads, thousands of quotes per second; the CPU
was shared with other work (load average 120 on 24 threads), so an idle one would add more:

| Transaction | Gear 2 | Gear 3 | Hybrid |
|---|---:|---:|---:|
| Raydium CLMM swap, distinct amounts | 203 | 1,301 | 1,320 |
| Meteora DAMM v2 swap, distinct amounts | 100 | 922 | 952 |
| Meteora DLMM swap, distinct amounts, no minimum output | 93 | 323 | 364 |

Every quote of every batch equalled Gear 2's, and ThreadSanitizer reports nothing on a batch the
GPU and seven helpers shared.

## What was checked

`tests/sim_engine_conformance.c` (every check is an `assert` that stays active in release
builds):

| Check | What would make it fail |
|---|---|
| 10,000 consecutive Token-2022 fee transfers on one worker, post-balances recomputed from the snapshot each time | any overlay line or lamport change surviving an epoch |
| Planted secrets: one simulation writes a marker three call frames deep on the stack, at four heap offsets (including the top of a 256 KiB heap, with a default-heap run in between) and into an account's realloc padding; the next simulation reads those addresses | stack, heap or input bytes surviving a simulation. The engine as found failed this (`read 0xdeadbeefcafef00d`), and a build of the current engine without the padding check fails it too |
| Ed25519 `sigVerify` (RFC 8032 vector, one flipped bit), `sigVerify` with `replaceRecentBlockhash`, out-of-range lookup-table index, custom program error | wrong `err` classification |
| 5-transaction bundle in which each transfer spends what the previous one delivered; same bundle with transaction 4 overdrawn | bundle state not chained, or a failed transaction not undone |
| 8 captured mainnet transactions (slot 482,653,434: Whirlpool, Whirlpool with Token-2022 fee, Jupiter routes, Raydium CLMM, others with up to 11 CPIs): compute units against the capture, and every account's owner, lamports, length and bytes against the captured post-state | any execution difference from mainnet |
| Gear 1 on the native 8-lane image and on the interpreter against Gear 2, 16 quotes each on two Whirlpool fixtures | the 8-lane backends disagreeing with the JIT |
| `tests/sim_account_rules.c`: 48 scenarios of ownership, lamports, account creation and growth across instructions and CPIs, the System program's `WithSeed` and nonce instructions, and what a program's return value is called, each against its stated outcome and against stock LiteSVM (`err`, units, owner, lamports, length, data hash) | any difference. The engine before these rules were fixed fails 15 of the first 21, and called every `ProgramError` a custom error 0 |
| `tests/sim_engine_limits.c`: heap requests, lengths, indices and patches that do not fit, on all three CPU gears; a bundle past the overlay's capacity; 4,000 batches whose thread count changes each time; scans of every growth window after stores of six kinds, in four account layouts; large staged accounts across illegal stores, faults and new slots | a gear believing a field, a quote computed twice or late, a byte surviving a run |
| `tests/sim_deep_frames.c`: programs that call up to 63 deep and write each frame only through `r10`, ending well, out of compute units or past the depth limit; direct and indirect calls, v0 and v3, quick and full; then a run, of the same or another program, that reads those frames | bytes of a deep frame surviving a run. The engine before the fix failed 428 of 432 probes |
| `scripts/defi-5venue-bench/sim_venues.c`: all 262 venue fixtures of slot 482,653,434, against the units and every account the chain left ([mainnet-defi-5venue.md](mainnet-defi-5venue.md)) | any difference. Seven of them failed until the engine had the syscalls they use |
| `scripts/defi-5venue-bench/gpu_venues.c`: Gear 3 against Gear 2 on the same fixtures, whole result per quote: 115,456 quotes with repeated, varied and failing inputs, and payers too poor for the tip that follows | a receipt taken for proof when it is not. Six planted defects (in the prefix, the units and balance rules, and the shaders' handling of later calls) each produce mismatches here or in the library's limit suite |
| `tests/sim_program_store.c`: 400 derivations over chains and forks against a model; tips derived while four threads simulate | a derived snapshot that differs from a rebuild, a use after free |
| **RPC observables against stock LiteSVM** (below) | any difference in `err`, `unitsConsumed`, a log line, `returnData`, or an inner instruction |

The limits test and the store test also pass under AddressSanitizer with UBSan and under
ThreadSanitizer (with helper threads delayed between noticing a job and acting on it); the
sanitizers instrument the engine and the tests, not the JIT library or its generated code. Six
deliberate defects in the engine's image bookkeeping each make the limits test fail.

### Account rules

As in Agave 4.3 (`solana-transaction-context`, `serialization.rs`, `cpi.rs`):

- an instruction may grow an account by at most 10,240 bytes over its length when that
  instruction's frame was entered; the next instruction starts from the new length
  (`InvalidRealloc` past it, in a caller also when its callee did the growing);
- the System program creates accounts of up to 10 MiB at top level;
- the lengths of all accounts together may grow by at most 20 MiB per transaction, shrinking
  counted against it (`MaxAccountsDataAllocationsExceeded`);
- an account's owner, lamports and length are kept by comparison with their current value in the
  overlay, so a change back to an earlier value is a change like any other.

### Observables against LiteSVM

`sim/litesvm_bench.rs` with `ORACLE_OUT_DIR` writes what LiteSVM 0.18 (Agave 4.3 runtime) observes
for each fixture: `err`, `unitsConsumed`, every log line, `returnData`, and each inner instruction
with its stack height, program, accounts and data. The conformance test runs the same
transaction and compares field by field (`LITESVM_ORACLE_DIR`). Fixtures without a ComputeBudget
instruction of their own are run twice with an explicit `SetComputeUnitLimit`: `base` (1,400,000)
and `cu_cap` (half the units the transaction needs, so it fails part-way).

Result, 14 cases: `err` 14/14, `unitsConsumed` 14/14, logs 14/14 (3 to 62 lines), `returnData`
14/14, `innerInstructions` 14/14.

The oracle side has to be given the slot's own sysvars for that. `litesvm_bench.rs` loads the
Rent and EpochSchedule captured with the slot (Rent: 2,575 lamports per byte-year, threshold
1.0). With LiteSVM's own Rent, one inner instruction of `tx40` differed: the program funds a
165-byte account to rent exemption through a System `CreateAccount` CPI, 754,475 lamports
(293 bytes at the captured rate) on mainnet and here, 1,488,440 in LiteSVM.

Making this comparison real found three engine defects, all fixed:

- the VM's instruction meter running out was reported as `ComputationalBudgetExceeded`; Agave
  reports `ProgramFailedToComplete` (log `exceeded CUs meter at BPF instruction`) and keeps
  `ComputationalBudgetExceeded` (log `Computational budget exceeded`) for a syscall that runs out;
- `Program return:` was logged before `consumed N of M compute units` and only for the program
  that set the data; Agave logs it after, for every program that finishes while return data is
  non-empty;
- failure logs printed an internal error number instead of the error's text.

Only the two budget texts and the custom-error text are confirmed by the oracle; the other
failure texts follow Agave's `InstructionError` display strings but no fixture exercises them.

Not compared against LiteSVM: bundles (LiteSVM has no bundle simulation), `sigVerify`, lookup
tables, and requested post-simulation `accounts[]` (compared against the mainnet capture instead).

## Measurements

One machine: Ryzen AI 9 HX PRO 370, Linux 7.0. Single-thread rows ran on one isolated Zen 5 core
pinned at 4.0 GHz (`nohz_full`, sibling idle); best and median of each repetition set differ by
under 2%. Three-thread rows ran on the three isolated Zen 5 cores, one pinned thread each. The
rest of the machine was busy with builds throughout (load 20 to 32), so there is no quiet
eight-thread measurement; the one eight-thread reading taken is marked as contended.

Both sides are release builds. The engine and its bench were compiled with clang 22
(`zig cc -O3`, x86-64 baseline) and linked against a `libleansvm_jit` built from this tree; the
programs were JIT-compiled with `LEAN_SVM_MODE_FULL`. Built with gcc 15.2 `-O3` instead, a
slightly earlier revision of the engine measured 8% to 10% slower than its clang build on the
same core (token quote 2.22 us against 1.99 us, rotation 15,311 /s against 16,926 /s). LiteSVM is 0.18.3 with the Agave 4.3.2
runtime and its own JIT (solana-sbpf 0.23.0), mainnet features, signature and blockhash checks
off. Both run the same transactions over the same accounts and return logs, inner instructions
and return data.

### One thread

| Workload | Compute units | LiteSVM | Engine | Ratio |
|---|---:|---:|---:|---:|
| Token-2022 `TransferChecked` with fee, per quote (batch of 16,384) | 3,539 | 13.19 us | 2.01 us | 6.6x |
| Whirlpool swap, per quote | 45,838 | 142.6 us | 22.5 us | 6.3x |
| Whirlpool swap with Token-2022 fee, per quote | 56,563 | 181.6 us | 29.5 us | 6.2x |
| `tx40` (11 CPIs), p50 | 119,031 | 440.2 us | 54.2 us | 8.1x |
| `tx49`, p50 | 98,154 | 315.1 us | 66.5 us | 4.7x |
| `tx285`, p50 | 47,787 | 158.3 us | 26.7 us | 5.9x |
| `tx356`, p50 | 40,342 | 105.3 us | 15.7 us | 6.7x |
| `route296`, p50 | 55,293 | 176.5 us | 34.5 us | 5.1x |
| `route302`, p50 | 37,262 | 156.9 us | 29.4 us | 5.3x |
| The six transactions above in rotation | | 3,076 /s | 18,346 /s | 6.0x |
| 5-transaction Whirlpool bundle, p50 | | 721.9 us | 117.8 us | 6.1x |
| 1 MiB account, one 8-byte update | 5 | 30.3 us | 0.25 us | 122x |
| 4 MiB account, one 8-byte update | 5 | 78.5 us | 0.25 us | 317x |
| 1 MiB account, 33 scattered updates | 682 | 30.5 us | 4.0 us | 7.6x |
| 4 MiB account, 33 scattered updates | 682 | 80.1 us | 3.9 us | 20.6x |

LiteSVM has no bundle call; its bundle row executes the five transactions on a copy of the VM.
Five independent simulations on the unchanged VM take 720.7 us, so the copy is not what the row
measures. For the large-account rows both sides run the same two programs (byte-identical code)
and end in the same post-state (equal sum over every 8-byte word of the account: 23,131 /
92,251 for the single update, 26,043 / 95,163 for the scattered one).

### Three threads, one per isolated core

| Workload | LiteSVM | Engine | Ratio | Engine vs its one-thread rate |
|---|---:|---:|---:|---:|
| Token-2022 fee quotes (16,384) | 190,256 /s | 1,366,296 /s | 7.2x | 2.75x |
| Transaction rotation | 8,162 /s | 47,745 /s | 5.8x | 2.60x |
| 5-transaction bundles | 3,303 /s | 22,253 /s | 6.7x | 2.62x |
| Whirlpool quotes (16,384) | 13,673 /s | 112,550 /s | 8.2x | 2.53x |
| Whirlpool with fee quotes (16,384) | 14,857 /s | 88,407 /s | 6.0x | 2.61x |
| 1 MiB account, 33 scattered updates (512) | 88,457 /s | 718,157 /s | 8.1x | 2.90x |
| 4 MiB account, 33 scattered updates (512) | 15,015 /s | 739,054 /s | 49x | 2.87x |

### Eight threads on busy shared cores (not a quiet measurement)

Eight pinned threads on the efficiency-class Zen 5c cores while builds ran on the same cores
(load 24): Token-2022 fee quotes 1,276,768 /s against 133,178 /s; transaction rotation 19,184 /s
against 4,633 /s; bundles 14,861 /s against 1,751 /s. Repetitions of one batch size differed by
up to 1.6x.

### A new slot

`sim_program_store --bench corpus/mainnet/spl_token_2022.so`, one isolated core, gcc 15.2. Each
step applies 2,000 changed accounts (165 to 613 bytes, 1% of them new to the snapshot), sets the
clock and blockhash, seals, rebinds the engine and runs one quote; 101 steps.

| Snapshot | Building it whole | Tip to first quote, p50 | p99 | max |
|---|---:|---:|---:|---:|
| 100 programs (Token-2022, distinct ELFs), 100,000 accounts | 5,218 ms | 0.56 ms | 0.86 ms | 0.96 ms |
| 1 program, 1,000,000 accounts | 335 ms | 2.3 ms | 5.1 ms | 5.2 ms |

Building whole is what every slot cost before: the first row is almost all compilation. The
derived cost is the changed bytes plus 12 bytes of table per account in the snapshot, which is
what the second row shows; freeing the parent takes another 0.4 ms and 1.4 ms.

### Closed growth windows and inline memory calls

The engine before and after this change, both built with gcc 15.2 `-O3` against one library, run
at the same time on two isolated cores (so these are not comparable with the clang table above).

| | Before | After |
|---|---:|---:|
| Token-2022 fee quote | 2.10 to 2.16 us | 1.96 to 2.05 us |
| Whirlpool quote | 23.4 us | 21.5 us |
| Whirlpool quote with Token-2022 fee | 29.1 us | 28.0 us |
| `tx40` p50 | 58.3 us | 55.5 us |
| Transaction rotation | 16,272 to 17,464 /s | 19,428 to 19,862 /s |

A Whirlpool swap makes about 210 memory calls of up to 128 bytes; what kept them out of line was
one 74,800-byte program account. The token quote gains less than the 0.4 us once attributed to
checking padding: sweeping a window that is in cache costs about 60 ns, and stores past the
first window now take the region search.

### The 8-lane gears

Per quote, one thread:

| Workload | Gear 2 (JIT) | Gear 1, native 8-lane image | Gear 1, interpreter |
|---|---:|---:|---:|
| Token-2022 fee | 2.01 us | 2.73 us | 8.86 us |
| Whirlpool swap | 22.5 us | 107.3 us | 106.9 us |
| Whirlpool swap with Token-2022 fee | 29.5 us | 120.1 us | 117.1 us |

The interpreter spends about 77 cycles per lockstep step (19 ns for eight lanes of one
instruction): dispatch, per-lane bookkeeping, and every load and store done lane by lane through
a region lookup. Eight lanes amortise that to about 9.6 cycles per simulated instruction; the
JIT runs the same instruction in about 1.1. No interpreter of this shape reaches the JIT, which
is why Gear 1 is no longer selected by batch size. The native 8-lane image is within 1.4x of the
JIT on the straight-line Token-2022 transfer and no faster than the interpreter on the
CPI-heavy swaps; all three produce identical quotes.

### Bulk quotes on a GPU

Rates of Gear 3 on mainnet transactions of five DeFi venues, on an AMD Radeon RX 6750 XT and an
NVIDIA GeForce RTX 3080, are in [mainnet-defi-5venue.md](mainnet-defi-5venue.md#quotes-on-a-gpu);
those of the library by itself in [gpu-quote-library.md](gpu-quote-library.md). What to expect next
to the CPU gears:

- **Batches decide.** One batch is one submission of some milliseconds whatever its size, so a
  handful of quotes under a latency bound belongs on Gear 2.
- **The constant prefix is free.** A transaction whose first instructions derive addresses, create
  accounts or make other swaps runs them once per batch on the GPU gear and once per quote on the
  CPU gears.
- **Paths that differ cost time.** 32 quotes share every instruction fetch, so a batch whose quotes
  take different branches runs slower than one whose quotes agree.
- **A snapshot change costs a template per transaction**, not a compile: programs and pipelines
  stay.

## What changed in the engine, and what each change bought

Single-thread figures on the same core. "Before" is the engine as it stood, built with gcc 15.2
`-O3`; "after" is the clang build of the tables above (see the note there on gcc).

| | Before | After |
|---|---:|---:|
| Token-2022 fee quote | 4.63 us | 2.01 us |
| Whirlpool quote | 76.2 us | 22.5 us |
| Transaction rotation | 2,588 /s | 18,346 /s |
| Rotation p50 / p95 | 221 us / 1,224 us | 50 us / 79 us |
| 5-transaction bundle | 349 us | 118 us |

Before, the rotation was slower than LiteSVM (2,588 /s against 3,076 /s).

1. **Region-table rebuild scanned every account, 64 bytes at a time, on every copy-on-write
   fault.** 38.5% of all cycles in the benchmark. Dirty lines are now kept in a sorted
   per-account chain; a rebuild walks only dirty lines, and a single fault patches the table in
   place. (The in-place patch alone took 33 scattered writes to a 1 MiB account from 12.6 us to
   5.6 us per simulation, both measured on a busy core.)
2. **Every account access went through the JIT's out-of-line region search.** With accounts
   presented as many small regions, a binary search over the region table was the hottest code
   in the process: 32% of cycles on a token quote. Staging small accounts into one contiguous
   input image moved those accesses onto the inline guard: JIT time per token quote 2.29 us to
   1.01 us.
3. **Stack and heap carried bytes from one simulation into the next** (only the first 4 KiB of
   stack was cleared; heap clearing trusted the default allocator's bump pointer). Fixed as
   described above; cost about 0.4 us per token quote, the largest remaining engine cost.
4. **Program-address derivation**: the curve check raised to `2^252 - 3` with 250 unnecessary
   multiplications and no dedicated squaring (10.9% of cycles on the transaction rotation). Now
   the standard 251-squaring, 11-multiplication chain, and the answer per 32-byte hash is
   remembered per worker.
5. **Pool**: four per-thread counters shared one cache line and were written per simulation;
   the work cursor shared a line with read-mostly fields; every batch woke every helper through
   a mutex and condition variable. Three-thread scaling is now 2.5x to 2.9x.
6. **Automatic gear selection sent batches of up to 64 quotes to the interpreter**, which is
   4x slower than the JIT.
7. Smaller: O(1) program lookup; one caller-table rebuild per CPI return instead of one per
   writable account; workers no longer zero 5 MiB at creation; a never-read copy of every
   program's ELF removed (it is back, read once, for the lazy 8-lane compile); bounded overlay
   tables (the metadata table could spin forever once 256 accounts were touched in one epoch).
8. By inspection, without a dedicated test: before a CPI the caller's lamport, length and owner
   changes are written through, so the callee sees them.

## Where it loses, and limits

- **It is 5x to 8x LiteSVM per core on real transactions, not more.** With the engine's own
  overhead reduced, a simulation's time is mostly `trjitt` native code and the syscalls it makes.
- **Mapped accounts are slow to touch.** Each first store to a line of an account over 32 KiB
  costs a host trap (about 100 ns), and every access to such an account goes through the region
  search. 33 scattered updates cost 4 us for 682 compute units.
- **An account over 128 KiB rules out inline memory calls** for the whole frame, since native
  code serves them only when there is no region table.
- **Bounds.** 128 accounts per transaction and 255 per instruction, as on chain; instruction data up to 1,536
  bytes (1,024 for a CPI, where Agave takes 10 KiB), 4,096 dirty lines (256 KiB of distinct
  writes) and 768 touched accounts per epoch, 512 mapped regions per call frame. An overlay bound
  yields `TRJITT_SIM_ERR_OVERLAY_CAPACITY` (the simulation is rolled back; route it elsewhere), and longer instruction
  data `TRJITT_SIM_ERR_ENGINE`. Neither is a transaction outcome.
- **What it lacks ends in `TRJITT_SIM_ERR_ENGINE`** and never in an instruction error, so a request that fails there may well
  succeed on chain: ask a simulator that has it. These are
  - system calls: `sol_secp256k1_recover`, `sol_poseidon`, `sol_alt_bn128_group_op`, `sol_alt_bn128_compression`,
    `sol_big_mod_exp`, `sol_curve_group_op`, `sol_curve_decompress`, `sol_curve_pairing_map`,
    `sol_remaining_compute_units`, `sol_get_epoch_rewards_sysvar`,
    `sol_get_epoch_stake`, `sol_get_fees_sysvar`, `sol_get_processed_sibling_instruction`, the Ristretto forms of
    `sol_curve_validate_point` and `sol_curve_multiscalar_mul`, any that Solana adds, and `sol_get_sysvar` for the
    epoch rewards, slot hashes and stake history;
  - builtin programs and precompiles other than System and ComputeBudget, and every program that the snapshot was not given;
  - System instructions 5, 6, 7 and 12 (withdraw from, initialize, authorize and upgrade a nonce account) and 13.

  `tests/sim_engine_limits.c` asks for one of each kind on every gear.
- **Semantics that differ from Agave:** a write to a read-only staged account is reported when the
  frame is checked (next CPI or return), not at the store; v0 stack frames are contiguous (no
  guard gaps), so stack addresses differ from Agave's; dynamic-frame programs (sBPF v1, v2) have
  their whole 256 KiB stack cleared per call.
- **Deriving a snapshot is linear in its accounts**, at 12 bytes each. Past a few million
  accounts that is the cost of a new slot. A new pubkey also copies the parent's index once.
- **Shrinking an account writes zeros over what it gives up**, 64 bytes per overlay line, so
  closing one larger than 256 KiB exceeds the overlay.
- **`trjitt_sim_snapshot_add_program` hashes the ELF** even when the store has the program. Hold
  the program (`trjitt_sim_program_store_get`) and add it by reference to avoid that.
- **`sol_get_last_restart_slot` reads the sysvar's account** and returns 0 when the snapshot does
  not hold it.
- **A GPU batch is one transaction.** Different transactions in one batch are not mixed on the GPU.
  Under Gear 3 the CPU pool waits while the GPU runs; the hybrid gear uses both.
- `lean_svm_jit_run_elf` (the drop-in entry point of `include/lean_svm_jit.h`, not used by this
  engine) hashes the whole ELF, compares it with the cached program's and takes a process-wide
  read lock on every call, by contract.
  Hosts that execute repeatedly should compile once and call `trjitt_host_exec`, whose path is
  one atomic load and an indirect call.

## Reproducing

```sh
LIB=.lake/build/lib   # libleansvm_jit built from this tree
cc -std=c17 -O3 -pthread -Iinclude ffi/trjitt_simd_batch.c sim/trjitt_sim_engine.c \
   tests/sim_engine_conformance.c -L$LIB -lleansvm_jit -Wl,-rpath,$LIB -o sim_engine_conformance
cc -std=c17 -O3 -pthread -Iinclude ffi/trjitt_simd_batch.c sim/trjitt_sim_engine.c \
   sim/bench_provider_sim.c -L$LIB -lleansvm_jit -Wl,-rpath,$LIB -o bench_provider_sim

# sim/litesvm_bench.rs builds as the `litesvm-bench` binary of the package in
# scripts/solcap-block-bench (same dependencies, `path = ".../sim/litesvm_bench.rs"`).
export LIVE_FIXTURE_DIR=<captured fixtures> LIVE_ELF_DIR=<program ELFs by address>

ORACLE_OUT_DIR=oracle ./litesvm-bench 1                       # LiteSVM observables
LITESVM_ORACLE_DIR=oracle timeout 45s ./sim_engine_conformance

# tests/sim_{account_rules,engine_limits,program_store,deep_frames}.c build like the conformance test.
mkdir -p scn && ./sim_account_rules --emit scn                 # scenarios
STATE_ORACLE_DIR=scn ./litesvm-bench                           # LiteSVM's outcome for each
./sim_account_rules --oracle scn
./sim_engine_limits && ./sim_program_store && ./sim_deep_frames
./sim_program_store --bench corpus/mainnet/spl_token_2022.so   # new-slot latency

./bench_provider_sim 1                                         # one thread
BENCH_PIN_CPUS=1,2,3 ./bench_provider_sim 3                    # one pinned thread per listed CPU
RAYON_NUM_THREADS=1 ./litesvm-bench 1
BENCH_PIN_CPUS=1,2,3 RAYON_NUM_THREADS=3 ./litesvm-bench 3
```

`BENCH_ONLY=token,clob,mix,bundle,whirl` restricts either bench to some sections;
`BENCH_NO_SIMD=1` skips Gear 1 in `bench_provider_sim`. Both benches use the working directory's
`corpus/mainnet/spl_token_2022.so`.
