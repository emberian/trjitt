# Static contract analysis

`Trjitt/Analysis/` is a static analysis of sBPF programs with a machine-checked soundness
theorem over the reference interpreter `Sbpf.runFuel`. Given a program and an *entry shape*
(which input bytes are fixed and which vary per call) it either refuses, or returns a summary
that holds for every call of that shape:

* a compute-unit bound under which the program's own instructions never fault and never run
  out of compute;
* the set of input bytes any path can write, hence which accounts are never written and the
  byte interval written in each account;
* the set of input bytes any path can read, hence which balances the execution cannot observe.

**Status.** The analysis, its proofs, a C-ABI entry point, a command-line driver and a scheduler
benchmark exist and run on the 106 programs invoked in mainnet slot 482,653,434. On the slot's 2,960 recorded calls it certifies 436 (15%), including 344 of the 483 SPL Token calls; every certified summary was checked against the recorded execution of the calls it covers, with no mismatch. A scheduler benchmark that uses the summary to turn a falsely write-locked mint into a read lock runs 65,536 transfers 2.22× faster on three cores with identical final accounts.
Guard-specialized native code generation from a summary is **not implemented**; see
[What is not done](#what-is-not-done).

## The guarantee

An entry shape is a template entry state plus byte markers:

```lean
structure EntryShape where
  tmpl  : VmState
  marks : Marks      -- one marker per register and per stack, heap and input byte

def EntryShape.Holds (sh : EntryShape) (s : VmState) : Prop := ARel sh.init s
```

`Holds` says: same pc, an empty call stack, the same region base addresses, lengths and write
permissions, no external regions, identical `.rodata`, and registers and stack, heap and input
bytes equal to the template wherever unmarked. Compute units are free.

`analyze prog sh budget fuel : Except Refusal Summary` returns the compute bound `maxCu` and two
byte maps over the input region, `reads` and `writes`. The theorems, all in
`Trjitt/Analysis/Contract.lean` and depending on `propext`, `Classical.choice` and `Quot.sound`
only:

```lean
theorem hoisted_precond_no_fault … (hsys : SysContract prog sys)
    (h : analyze prog sh budget fuel = .ok res) (hs : sh.Holds s)
    (hcu : (res.maxCu : Int) ≤ s.cu.toInt) (hn : res.maxCu ≤ n) :
    ∃ c s', runFuel prog sys n s = .halt c s' ∧
      (c = .ok ∨ isSyscallAt prog s'.pc = true) ∧ (c = .ok → s'.cu.toInt ≤ s.cu.toInt - 1)

theorem never_writes_preserves_account … (hnw : neverWrites res a = true) … :
    ∃ c s', runFuel prog sys n s = .halt c s' ∧ … ∧
      (c = .ok → owner, lamports, data length and data bytes of account `a` in s' equal those in s)

theorem unobserved_u64_invariant … (hun : unread8 res o = true) (v : UInt64) … :
    ∃ c s' d', runFuel prog sys n s = .halt c s' ∧
      runFuel prog sys n (withInput s (writeBytesLE s.mem.input.data o .b8 v)) =
        .halt c (withInput s' d') ∧ (c = .ok → …)

theorem write_span_bounds_account … (hspan : writeSpanOk res a lo hi = true) … :
    … (c = .ok → data bytes of `a` outside [lo, hi) in s' equal those in s)
```

In words:

* **No fault, bounded compute.** With `maxCu` units the run halts with `ExitCode.ok`, or it
  halts inside one of the host calls the analysis models and reports that call's pc. It never
  halts with an access violation, a division fault, a call-depth or call-target fault or
  compute exhaustion raised by an instruction of the program.
* **Never-written accounts.** If no explored path writes an account's owner, lamports, data
  length or data, a successful run leaves them byte-identical. A write lock on that account
  can be treated as a read lock, whatever the transaction declared.
* **Unobserved fields.** If no path reads an 8-byte field (an account's lamports, or data
  bytes `[64, 72)`, the SPL Token amount), then replacing the field by any value yields a run
  with the same exit code and a final state that differs from the original's only in input
  bytes: same registers and return value, compute units, pc, call stack, stack and heap. At
  every input byte the two final images agree, or both still hold their entry value.
  `unobserved_lamports_invariant` and `unobserved_spl_amount_invariant` are the two instances.
* **Write span.** Data bytes of an account outside a checked interval are unchanged.

`Trjitt/Analysis/EntryPrecond.lean` states the same over the repository's input serializer.
`callShape base pid accts ix known` is the shape of one serialized call with the first `known`
instruction bytes (the discriminator) fixed, and

```lean
theorem callShape_holds … (hs : SameShape A B) (hix : ixA.size = ixB.size)
    (hpre : ∀ k, k < known → ixA.get! k = ixB.get! k) :
    (callShape base pid A ixA known).Holds
      { withInput base (serializeSolanaInput pid B ixB).1 with cu := cu }
```

so one analysis covers every call with the same number of accounts, duplicate structure,
per-account data length and flags, instruction length and discriminator
(`analyze_serialized_run`). `never_writes_serialized_account` concludes that the final buffer
holds, at the account's slot, the lamports and data the account was serialized with. This rests
on `Trjitt/Analysis/SerializeLayout.lean`, a byte-exact characterization of
`serializeSolanaInputWithSlack` including duplicate accounts (`serialize_get!`,
`serialize_congr_get!`).

### Assumptions

* **The syscall handler.** `SysContract prog sys` constrains only the modeled host calls:
  `abort` and `sol_panic_` never return; a modeled call never halts with `ExitCode.ok`; a
  logging call that returns has set `r0 := 0`, charged at most its declared cost and changed
  nothing else, and its outcome does not depend on input bytes outside the bytes at `r1` it
  reads; and on `sol_memcpy_`, `sol_memmove_`, `sol_memset_` and `sol_memcmp_` the handler
  agrees with the repository's reference handler. A path that reaches any other syscall is
  refused, so nothing is assumed about one. The contract is inhabited:
  `solanaBuiltin_sysContract` proves it for `solanaBuiltinSyscallHandler`, and
  `analyze_run_builtin` / `unread_input_invariant_builtin` restate the main theorems for that
  handler with no assumption left. For a summary with `hostCalls = 0`,
  `pure_no_syscall_run` needs no assumption on the handler at all.
* **Flat memory.** The theorems are about a state without external regions, the model
  `serializeSolanaInput` produces. A host that maps each account's data as its own region must
  check separately that the footprint stays inside mapped (and writable) bytes; the driver
  reports that per shape, and for every shape certified in the census the count of read or
  written bytes outside the recorded mapping is zero.
* **Stack and heap** are part of the shape: the census uses zeroed regions of the recorded
  sizes.

## How it works

An abstract state is a concrete template `VmState` with a marker on every register, stack, heap
and input byte, and on the callee-saved registers of every saved frame. It denotes all states
that agree with the template wherever nothing is marked (`ARel`). The memory half of that
relation is the one the per-slot partial evaluator uses (`SlotSpec.MemRel`); the two share its
lemmas.

`astep` executes one instruction on an abstract state. A value computed from unmarked operands
is unmarked. The step is refused when a memory address, a call target or a fault condition
depends on a marked value, and at an unmodeled syscall. A conditional branch on a marked value
*forks*: both successors are explored. `astep_sound` proves that every denoted state takes the
predicted step in `Sbpf.stepInsn` and lands in a state denoted by the successor (one of the two
at a fork).

`explore` follows every path to a top-level `exit`, or to a host call that never returns,
recording the most expensive path's compute cost and every located input access, those of
modeled host calls included. The memory calls are stepped with the per-slot evaluator's
proved models (`SlotSpec.memModel_sound`): a copy moves bytes and markers, a fill clears
markers, and a comparison has a known result when known bytes settle it before the first unknown
one, an unknown result otherwise. Loops
are unrolled as far as their bounds are fixed by the shape, which is what makes an account loop
over a fixed number of accounts, or a bump allocator, exact; there is no widening.

Paths that meet again can be merged (`JoinExplore`, shared with the per-slot evaluator). The
merged state is `SlotSpec.joinState`: a register, saved register or byte that is marked in either
state or differs between them is marked. Its spent-compute counter is the larger of the two, so
`max_cu` stays a bound over all paths; the counter itself is not part of the state relation.
A merge can turn a known address into an unknown one, so `analyze` tries four policies and keeps
the first answer (`policyLadder`): every path on its own (2,000 steps); merging only paths that
differ in nothing a later instruction can use, such as dead registers and stack above the frame
(5,000); merging others once 32 wait at one place (10,000); and once 4 do (30,000). A step
refused with no path merged ends the search.

The proofs:

* `explore_trace` (from `JoinExplore.explore_good`, for any order of paths and any merge policy): a denoted state runs along a *certified
  trace*, each step charging at least one compute unit and writing input bytes only through its
  located store.
* `Trace.run`: a certified trace is a halting `runFuel` run with the unwritten bytes preserved.
* `Trace.ni` (non-interference): a second state that differs only in unread input bytes runs in
  lockstep. This part is about `stepInsn` alone: instructions that touch no memory commute with
  replacing input bytes, a load reads the same value because its bytes agree, a store writes
  the same value at the same place in both runs.

The summary a host consumes (`trjitt_contract_summary_t`) is computed by evaluating the
checkers the theorems take as hypotheses (`neverWrites`, `unobservedLamports`,
`unobservedSplAmount`, `writeSpanOk`) on the result; a write span is reported only after
`writeSpanOk` accepted it.

## Census: 106 mainnet programs, 2,960 recorded calls

The capture holds 106 invoked programs and 2,960 calls. A *shape* fixes everything the input
serializer fixes (account count, duplicate structure, flags, data lengths, instruction length,
the realloc padding, the trailing account-pointer table, the program id) plus the first
instruction byte as discriminator; keys, owners, lamports, account data and the rest of the
instruction vary. The 2,960 calls have 447 distinct shapes. Fixing eight discriminator bytes
instead gives 815 shapes; with the logging calls alone modeled it certified the same calls as
one byte did.

| | Shapes | Calls | Programs |
|---|---:|---:|---:|
| Analyzed | 447 | 2,960 | 106 |
| Certified | 54 | 436 (14.7%) | 12 (7 on every recorded shape) |
| certified with no host call on any path | 25 | 67 | |
| with at least one never-written account | 48 | 362 | 10 |
| with at least one account whose lamports are unobserved | 48 | 362 | 10 |
| with unobserved data bytes `[64, 72)` on some account | 26 | 286 | |

Every certified shape has a compute bound (median `max_cu` over shapes 218, largest 1,332) and a write
footprint. For the 25 shapes without host calls `pure_no_syscall_run` applies: the
guarantees hold under any syscall handler.

| Program | Calls certified | Shapes certified | Discriminators certified | Calls with a never-written account | Calls with unobserved lamports | Largest `max_cu` |
|---|---:|---:|---:|---:|---:|---:|
| `TokenkegQfeZ…` (SPL Token) | 344 / 483 | 23 / 26 | 5 / 8 | 282 | 282 | 344 |
| `HADRoNbLovyq…` | 21 / 21 | 2 / 2 | 2 / 2 | 21 | 21 | 273 |
| `JUP6LkbZbjS1…` | 15 / 26 | 5 / 16 | 1 | 15 | 15 | 667 |
| `HBVw6bZtcCae…` | 15 / 19 | 2 / 6 | 2 / 3 | 15 | 15 | 136 |
| `dijkbkCAKfFT…` | 11 / 11 | 11 / 11 | 11 / 11 | 11 | 11 | 24 |
| `DZNTS5ujuiyx…` | 6 / 6 | 2 / 2 | 2 / 2 | 6 | 6 | 155 |
| `FLASHX8DrLbg…` | 6 / 15 | 1 / 9 | 1 / 4 | 0 | 0 | 25 |
| `mnoopTCrg4p8…` | 6 / 6 | 2 / 2 | 2 / 2 | 0 | 0 | 36 |
| `W1LDCARDa67S…` | 5 / 5 | 1 / 1 | 1 / 1 | 5 | 5 | 22 |
| `9H6tua7jkLhd…` | 2 / 2 | 2 / 2 | 2 / 2 | 2 | 2 | 58 |
| `BiSoNHVpsVZW…` | 3 / 7 | 2 / 4 | 2 / 4 | 3 | 3 | 1,332 |
| `ora9cnKGkXTp…` | 2 / 2 | 1 / 1 | 1 / 1 | 2 | 2 | 43 |

For SPL Token `TransferChecked` (181 calls on two shapes) the summary reports the mint and the
authority as never written, and their lamports as unobserved. The lamports of the two token
accounts are reported as observed: with `is_native` unknown, the wrapped-SOL path that moves
lamports is reachable. The shape recorded most often in this slot is in fact a wrapped-SOL
transfer.

**Why the other 2,524 calls are refused.** The first instruction the analysis cannot follow, before
paths were merged and now:

| First refusal | Shapes before | Calls before | Shapes now | Calls now |
|---|---:|---:|---:|---:|
| memory address (or a memory call's pointer or length) depends on per-call data | 178 | 1,159 | 275 | 2,098 |
| step budget | 11 | 787 | 3 | 5 |
| division whose fault depends on per-call data | 88 | 156 | 5 | 6 |
| `sol_get_sysvar`, `sol_get_clock_sysvar`, `sol_get_rent_sysvar` | 50 | 213 | 46 | 209 |
| `sol_try_find_program_address`, `sol_create_program_address` | 40 | 113 | 35 | 107 |
| `sol_set_return_data` | 2 | 55 | 2 | 55 |
| access outside every region, or a store the region rejects | 16 | 34 | 13 | 21 |
| `sol_sha256`, `sol_log_data`, `sol_get_stack_height` | 7 | 15 | 5 | 13 |
| `sol_invoke_signed_rust`, `sol_invoke_signed_c` | 6 | 7 | 9 | 10 |
| call depth | 1 | 1 | 0 | 0 |

Merging removed the step budget as an obstacle, and recognizing a division by a known non-zero
divisor removed most division refusals. Nearly all of those calls then stop at an address
computed from per-call data, so the certified count moves only from 420 to 436. The addresses
are mostly small bounded offsets (a digit-pair table indexed by `x % 100` in the number
formatting of an error path, an extension walk bounded by the account length), which a domain
of intervals on unknown values would accept.

Host calls set a second ceiling. Of the 2,960 recorded calls only 706 execute no host call
outside the modeled set, so no improvement in precision alone can certify more than those; 1,735
others execute only the sysvar getters in addition. One program, `dammHkt7jm…`, accounts for 1,526
of these and 61% of the slot's compute.

**Cost.** Loading and verifying an ELF takes a median 6.0 ms (largest 93 ms, 1.73 s for all
106). Analysis time depends
on the load of the box more than on the merging: measured one after the other on the same busy
build host, all 447 shapes took 32.5 s before merging existed and 31.5 s with it (medians 11.2 ms
and 14.6 ms, largest 3.2 s and 6.5 s). On a quiet machine the earlier version took 6.6 s in total
with a median of 2.3 ms; the current one has not been timed there. The summary
itself is a 624-byte record; reading a mask from it takes under a nanosecond.

**Checked against the recorded executions.** `validate.py` in the census tooling replays no
code; it compares each certified summary with what the validator recorded for every call the
shape covers. Of the 436 covered calls, 429 ran with a budget of at least `max_cu`, and all
429 exited normally. On all 436, no call consumed more than `max_cu` (the smallest slack is 0,
the median 151, the largest 926), none made a syscall outside the modeled set, and no byte
changed outside the write footprint. Seven calls had a budget below the bound, which the no-fault
claim does not cover: six still completed and one, with 60 compute units against a bound of 273,
ran out of compute. For every certified shape the footprint also stays
inside the bytes the validator had mapped, and inside the writable ones for writes.

## Scheduler benchmark

`sim/bench_static_summary.c` analyzes the SPL Token image once through
`trjitt_host_analyze_elf` for a recorded `TransferChecked` shape, then uses the summary for two
scheduling decisions and compares each result byte for byte with serial execution in declared
order. The token accounts are made ordinary ones (`is_native = None`) and the shape pins those
four bytes, so the guard checks them too. Numbers are from three isolated Zen 5 cores at a
pinned 4.0 GHz, best of seven interleaved rounds, 65,536 transactions, native execution through
`trjitt_host_exec_program`.

| | Recorded shape | Shape with `is_native = None` pinned |
|---|---:|---:|
| `max_cu` | 263 | 263 |
| never-written accounts | mint, authority | mint, authority |
| lamports unobserved | mint, authority | all four accounts |
| input bytes read / written | 357 / 41 | 341 / 25 |
| data bytes written, source / destination | | `[64, 129)` / `[64, 72)` |
| analysis through the C ABI (ELF load included) | 1.8 ms | 1.6 ms |

**A. Lock downgrade.** 65,536 transfers between disjoint token accounts name one mint, and
every transaction declares the mint writable. Declared locks make the batch one chain. The
mint's bit in `never_writes_mask` turns its write lock into a read lock, and the batch becomes
65,536 independent transactions.

| Threads | Declared locks | Summary locks | Speedup |
|---:|---:|---:|---:|
| 1 | 10.13 ms (155 ns/tx) | 9.95 ms (152 ns/tx) | 1.02× |
| 2 | 10.70 ms (163 ns/tx) | 6.33 ms (97 ns/tx) | 1.69× |
| 3 | 10.45 ms (160 ns/tx) | 4.71 ms (72 ns/tx) | 2.22× |

Final accounts are identical in every run. Two controls: downgrading the *source* account,
which the summary does not offer, on 256 transfers out of one source produces a different
final state; and a transaction with a different instruction length is not covered by the guard
and keeps its declared lock on the mint.

**B. Sub-account lanes.** 65,536 transfers pay into one token account while 65,536 native
lamport credits target the same account. Every transaction write-locks it, so declared locks
give one chain of 131,072. The summary says the program does not read the destination's
lamports and writes only data bytes `[64, 72)`, so the transfers and the credits run as two
lanes on separate copies and are merged field-wise. The merged accounts equal the serial
result. There is no speedup to report (0.98× to 1.09×): the credit lane is a few additions, so
the transfer lane alone sets the time. The gain would appear when both lanes carry real work.

Reading a mask out of the cached summary took 0.38 ns.

## C ABI

```c
int64_t trjitt_host_analyze_elf(const uint8_t *elf, uint64_t elf_len,
                                const TrjittNativeCtx *template_ctx,
                                const uint8_t *unknown_input_mask,
                                const trjitt_account_slot_t *accounts, uint32_t n_accounts,
                                uint64_t max_steps, trjitt_contract_summary_t *out);
```

`template_ctx` is a context prepared as for `trjitt_host_exec` on a representative call;
`unknown_input_mask` has one byte per input byte, non-zero where the byte varies per call. The
624-byte result holds `certified`, `max_cu`, `never_writes_mask`, `unobserved_lamports_mask`,
`unobserved_spl_amount_mask` (bit *i* for account *i*, first 64 accounts), the per-account
write span, footprint sizes and, when refused, the reason and pc. It is plain data: a host
caches it per shape and consults it with a load and a shift.

The shape is the host's choice. The census uses "everything the serializer fixes plus the
discriminator"; the benchmark additionally fixes `is_native = None` on the token accounts,
which removes the wrapped-SOL path and with it every lamports access. The guard that decides
whether a call is covered by a cached summary must check exactly the bytes the shape fixes.

## What is not done

* **Specialized native code.** The summary is not yet consumed by the x86-64 or ARM64 emitter.
  No guarded fast entry exists that drops window probes or per-block compute checks, and no
  timing claim is made for one. Doing it soundly means new emitter modes whose proof
  obligations (`max_cu` covers every path; every access of the certified region is located at
  a fixed offset) are the statements proved here, wired into an emitter whose correctness
  proofs were being extended at the same time. For the calls certified today the headroom is small in
  any case: the SPL Token calls of this slot execute about 100 instructions and cost about
  1.4 µs each in the replay harness, most of it per-call overhead outside the generated code.
* **Other syscalls.** Modeled: `abort`, `sol_panic_`, `sol_log_`, `sol_log_64_`,
  `sol_log_compute_units_`, `sol_log_pubkey`, `sol_memcpy_`, `sol_memmove_`, `sol_memset_`,
  `sol_memcmp_` (with a non-zero length). Sysvar reads, program-address derivation, hashing,
  return data and `sol_log_data` are not. Cross-program invocation is not modeled, so a program
  that pays a fee collector through CPI is not certified; the unobserved-balance theorem
  applies to programs whose own bytecode never reads the field.
* **Delta certificates.** Recognizing `amount += delta` as a commutative update is not
  attempted. In SPL Token the destination amount is read by the overflow check, so it is
  correctly reported as observed.
* **Multi-region proof.** The agreement between the flat model and a host's per-account
  regions is checked per shape by the driver, not proved.
* **ABI differences.** The recorded mainnet inputs carry a trailing table of account pointers
  that `serializeSolanaInput` does not produce. The census analyzes the recorded bytes; the
  serializer theorems are about the repository's model.
* **Unknown addresses.** A value is either fixed by the shape or unknown: there is no interval or
  symbolic-offset domain, so a bounded data-dependent index is refused. This now accounts for
  2,098 of the 2,524 refused calls.
* **Merging loses correlations.** A flag and the pointer it guards become unknown separately when
  two paths merge, so an address known on each path can be refused after the merge.

## Reproduce

```sh
lake build trjitt-analyze libleansvm_jit
# one line per shape: status, max_cu, footprint sizes, per-account masks, refusal reason
.lake/build/bin/trjitt-analyze program.so [--budget N] [--fuel N] call.shape ...

cc -std=c11 -O2 -Wall -Wextra -pthread -Iinclude sim/bench_static_summary.c \
   -L.lake/build/lib -Wl,-rpath,$PWD/.lake/build/lib -lleansvm_jit -o bench_static_summary
./bench_static_summary spl_token.so transfer_checked.shape 4096 8
```

A shape file is one recorded entry state: registers, stack and heap sizes, the input bytes, the
marker bytes, the host's mapped and writable bytes, and the account table. The layout is
documented at the top of `Trjitt/Analysis/Cli.lean`.
