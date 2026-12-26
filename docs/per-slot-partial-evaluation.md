# Per-slot partial evaluation

During one Solana slot most of what a program reads at entry does not change from call to
call: the entry registers, the zeroed stack and heap, `.rodata`, the slot's sysvars, and every
input byte that is not per-call data (account count, keys, owners, flags, mint and pool
headers, the instruction discriminator). `Trjitt.Ir.SlotSpecialize` partially evaluates a
program on that frozen part and returns a *residual* program that is exchangeable for the
original on every call that matches it. The exchange is a machine-checked theorem over the
`PackedIr` semantics. The same certificate bounds the system calls a matching call can make and
the programs it can invoke. It starts from the program;
[dynamic trace synthesis](symbolic-pool-fission.md) starts from its runs.

Status, on calls a validator executed in slot 482,653,434:

- Token-2022 transfers without an active hook, and most other recorded Token-2022 instructions, keep
  about 2% of the reachable slots and are proved to invoke nothing.
- A Token-2022 transfer with an active transfer hook keeps 34%, and the hook program is proved to be
  the only program the call can invoke.
- Raydium CPMM swaps keep 27%, with every invoked program resolved to SPL Token or Token-2022.
- Most Whirlpool, DLMM, Pump and Pump AMM trades keep 10 to 38%. The set of programs they can invoke
  stays open, except for three Pump sells.
- Raydium CLMM and Meteora DAMM v2 swaps certify but prune nothing.

"What limits it today" gives the reasons.

## The guarantee

A slot environment is a concrete *template* state plus *marks* on the registers and bytes
that vary per call:

```lean
structure SlotEnv where
  template : VmState
  marks    : Marks       -- one marker per register and per stack, heap and input byte
  maxSteps : Nat := 4096
  maxForks : Nat := 0
  rewriteBranches : Bool := false

def SlotEnv.Matches (env : SlotEnv) (st : VmState) : Prop :=
  PrefixRel env.marks st env.template
```

`Matches`: same pc and call stack as the template, same region bases, lengths and write
permissions (including any direct-mapped `extRegions` via `Marks.ext` and
`SlotEnv.matches_ofExtRegions`), identical `.rodata`, and registers and stack, heap, input and
external-subregion bytes equal to the template wherever unmarked. Compute units are free.

```lean
theorem specializeProg_sound (M : SysModel) (env : SlotEnv) (P : PackedIrProg)
    (sys : SyscallHandler) (hM : M.Sound sys) (hsys : SyscallPcWf sys) (st : VmState)
    (hm : env.Matches st) (hland : (specialize M env P).Lands P sys st) (fuel : Nat) :
    OutcomeObsEq (packedSemantics.runFuel (specializeProg M env P) sys fuel st)
      (packedSemantics.runFuel P sys fuel st)

theorem specializeResume_sound (M : SysModel) (env : SlotEnv) (P : PackedIrProg)
    (hclean : env.marks.Clean) (hok : (specializeResume M env P).ok = true)
    (sys : SyscallHandler) (hM : M.Sound sys) (hsys : SyscallPcWf sys) (st : VmState)
    (hm : env.Matches st)
    (hcu : ((specializeResume M env P).steps : Int) ≤ st.cu.toInt)
    (hland : (specializeResume M env P).spec.Lands (resumeBase P (specializeResume M env P).state.pc)
      sys (resumeState st (specializeResume M env P).state (specializeResume M env P).steps))
    (n : Nat) :
    OutcomeObsEq
      (packedSemantics.runFuel (specializeResume M env P).spec.prog sys n
        (resumeState st (specializeResume M env P).state (specializeResume M env P).steps))
      (packedSemantics.runFuel P sys ((specializeResume M env P).steps + n) st)

theorem envelope_confined (M : SysModel) (env : SlotEnv) (P : PackedIrProg)
    (hcert : (specialize M env P).certified = true) (sys sys' : SyscallHandler) (hM : M.Sound sys)
    (hsys : SyscallPcWf sys) (st : VmState) (hm : env.Matches st)
    (hland : (specialize M env P).Lands P sys st)
    (hsame : ∀ h s, (specialize M env P).use.Allows P.cfg h s → sys' h s = sys h s) (fuel : Nat) :
    OutcomeObsEq (packedSemantics.runFuel P sys' fuel st) (packedSemantics.runFuel P sys fuel st)

theorem envelope_leaf (M : SysModel) (env : SlotEnv) (P : PackedIrProg)
    (hcert : (specialize M env P).certified = true) (hleaf : (specialize M env P).use.cpiFree = true)
    (sys sys' : SyscallHandler) (hM : M.Sound sys) (hsys : SyscallPcWf sys) (st : VmState)
    (hm : env.Matches st) (hland : (specialize M env P).Lands P sys st)
    (hsame : ∀ h, isCpiHash h = false → sys' h = sys h) (fuel : Nat) :
    OutcomeObsEq (packedSemantics.runFuel P sys' fuel st) (packedSemantics.runFuel P sys fuel st)
```

`OutcomeObsEq` at every fuel means the same halt code, halt pc, remaining compute units, call
stack and memory, and the same `r0` on success, including wherever the fuel or the compute
budget runs out. The theorems depend on `propext`, `Classical.choice` and `Quot.sound` only.

- `specializeProg_sound`: the residual equals the original on matching calls.
- `specializeResume_sound`: a host may skip the first `steps` instructions of a matching call
  and enter the residual at a later pc from a stored snapshot. The budget premise is one comparison
  (`cu ≥ steps`); a call with a smaller budget runs the ordinary program, so that running out inside
  the skipped part is reported at its instruction.
- `envelope_confined`: a fact about the *original* program on one envelope. `use` lists the hashes
  of the system calls a matching call can make and, unless `use.openCpi`, the program ids it can
  invoke. Two handlers that agree on those calls give the same outcome; nothing else is assumed about
  the second one.
- `envelope_leaf`: the case in which no invocation is listed. The outcome does not depend on what an
  invocation would do, so a scheduler may treat the call as a leaf.
- `recertify_sound` carries the exchange and the bound to a new environment for which `recertify`
  accepted the existing residual.

### Starting behind the prefix

`specializeResume` can skip only instructions that make no call and read no unknown byte. Rust programs pass that point within the first few
hundred instructions, or within three. `specializeBehind` ([`SlotSpecBehind.lean`](../Trjitt/Ir/SlotSpecBehind.lean)) skips everything up to the first operation that depends on a
per-call value, wherever it is: inside nested or indirect calls, and behind writes to the input and system calls.

```lean
theorem specializeBehind_sound (h : specializeBehind c allow M env P = some r)
    (hM : M.Sound sys) (hX : Exact c allow sys) (hsys : SyscallPcWf sys) (hm : env.Matches st)
    (hcu : (r.needs : Int) ≤ st.cu.toInt) (hd : cu.toInt = st.cu.toInt - r.debit)
    (hland : r.spec.callxFree = true ∨ ∀ s, (∀ f, packedSemantics.runFuel (openBase P) sys (r.steps + f) st =
        packedSemantics.runFuel (openBase P) sys f s) →
      CallsLand { P with entryPc := r.state.pc } r.spec.prog.leaders sys s) (f : Nat) :
    OutcomeObsEq (packedSemantics.runFuel r.spec.prog sys (r.extra + f) (reentryState st r.state cu))
      (packedSemantics.runFuel P sys (r.steps + f) st)
```

- **Unknown bytes on the way.** Up to that operation a program only moves its per-call data. `Prov` keeps for each byte of registers, stack, heap, input and saved
  registers which input byte it is a copy of (`Copy.step`, `skipRun_run`).
- **System calls on the way.** `sysSkip_sound`: the memory calls, `sol_log_` of ASCII text, the clock, rent, epoch schedule and last restart slot getters and both address
  derivations go the same way for every matching call and cost the same. The premise `Exact` says that the host's calls do what the reference handler does, for its
  price. It is stronger than `HostSyscalls`, which leaves the price open.
- **Getting back in.** A host cannot put a call inside nested calls. The residual therefore begins with instructions of its own, in slots it does not reach otherwise: they load the call's own bytes to where
  the prefix would have copied them, set the saved registers and make the calls anew, from the slots of the original calls. This code is not trusted: it is run on the snapshot with the same `skipRun`, and
  `agree` compares the two states (`agree_sound`).
- **The budget.** The skipped part costs `needs` units and the entry code gives some back, so the host debits `debit = needs - (units of the entry code)`. A call with fewer than `needs` units runs the original
  program.
- **The log** is not part of the state the theorems are about. `skippedCalls` collects the skipped messages and the host writes them.

If the code finds no place, because the original call sites stay reachable or nothing was pruned, earlier places are tried, and then `specializeResume`.

### Phases behind the first per-call decision

`specializeBehind` leaves everything after the first per-call decision as it was. On the recorded swaps 72 to 83% of all instructions are the same for every call of the envelope; most of them come after it.
`specializePhases` ([`SlotSpecPhaseBehind.lean`](../Trjitt/Ir/SlotSpecPhaseBehind.lean)) takes these too; hosts ask for it with `TRJITT_SLOT_SPEC_PHASES`, whose comment in `trjitt_host.h` says what a host has
to do.

- **Phases.** Where a stretch begins that goes the same way for every call, the residual jumps to a stub: it writes the memory and registers the stretch leaves behind, copies the per-call bytes, and
  charges the units of the stretch with no-ops of one unit, which compile to nothing (the backends are not right for one of several units in a block that cannot be paid for). No phase leaves out a
  message of the program. The check runs both from the same abstract state and compares (`glue_sound`).
- **Copies.** What is known differs from one call of a function to the next. The residual is the original program with copies of functions behind it, one for each call on the way of the template; what no
  call reaches is blank.
  A map `φ` takes each slot of a copy to where it came from.
- **Bail-outs.** Before the program has invoked another one, a path that leads nowhere may end in the system call `SYS_BAIL`. The host then undoes the writes of the call and runs the original program. So a
  single path that cannot be followed no longer keeps the whole program, which is why Raydium CLMM and Meteora DAMM v2 gain here and gained nothing before.

`checkPhased_sound` is about what the check accepts, for every budget that covers the skipped prefix: the residual ends as the original does, or gives up; if one of the two runs out of compute units, so does
the other (or the residual gives up), but not at the same instruction, not with the same memory, and perhaps with another error: the original may stop inside a system call it cannot pay for (`Spent`), and the host then runs it instead. `phases_sound` adds that a run that gives up is the same under every handler that differs in invocations
only: it has made none. `slotHandler_phaseHost` shows that the reference handler meets what the theorems ask of a host. The same as before is not proved: that a host's context matches the environment, and where
kept indirect calls land.

Instructions the `PackedIr` semantics execute on the first recorded call, no-ops not counted, for one wallet, and in the last columns for any trader (`mkenv.py --any-user`): the same call, with the bytes that
belong to the signers unknown. System calls are answered from the recording, and every recorded call ends as in the original program.

| Call | Original | `specializeBehind` | Phases | System calls | Address derivations | Any trader | Derivations |
|---|---:|---:|---:|---:|---:|---:|---:|
| Pump `buy_exact_quote_in_v3` | 29,403 | 16,824 | 14,683 | 200 → 92 | 13 → 1 | 15,463 | 13 → 3 |
| Pump AMM, 92,992 units | 40,634 | 33,942 | 22,281 | 319 → 178 | 10 → 2 | 22,601 | 10 → 3 |
| Raydium CPMM `swap_base_input` | 17,031 | 6,598 | 4,895 | 80 → 23 | 1 → 0 | 10,573 | 1 → 1 |
| Raydium CLMM | 37,714 | 37,714 | 28,640 | 108 → 66 | 3 → 2 | 32,652 | 3 → 3 |
| Meteora DAMM v2 | 10,892 | 10,892 | 8,272 | 25 → 16 | 0 | 8,293 | 0 |
| Whirlpool `swap_v2` | 21,456 | 19,754 | 17,169 | 161 → 96 | 2 → 1 | 17,201 | 2 → 1 |
| Meteora DLMM `swap2` | 35,247 | 29,818 | 29,391 | 88 → 66 | 0 | 26,750 | 0 |
| Associated token account, creation | 7,100 | 5,592 | 4,836 | 10 → 8 | 1 → 0 | 4,985 | 1 → 1 |

The `specializeBehind` column is the original less the skipped steps plus the entry code, for one wallet; CLMM and DAMM v2 find no room for entry code there. Derivations that are no longer made are not in the
timings below, where the recording answers them for nothing.

ARM64 machine code, `tests/slot_spec_conformance.c --recorded` on a busy M-series Mac, µs inside the program, best of 400 in turn with the unspecialized program; read each pair as a ratio. Every call and every
budget tried from `min_units` on agrees with the unspecialized program, and no recorded call was given up.

| Call | One wallet, original → `SKIP_SYSCALLS` | original → phases | Any trader, original → phases |
|---|---:|---:|---:|
| Pump `buy_exact_quote_in_v3` | 9.38 → 5.96 | 8.92 → 5.46 | 8.46 → 5.50 |
| Pump AMM | 12.38 → 11.54 | 12.67 → 10.38 | 12.79 → 10.38 |
| Raydium CPMM | 9.42 → 4.04 | 9.71 → 4.13 | 9.83 → 5.17 |
| Raydium CLMM | no gain | 9.75 → 8.33 | 9.75 → 9.21 |
| Meteora DAMM v2 | no gain | 4.17 → 2.21 | 3.92 → 2.08 |
| Meteora DLMM | 10.67 → 9.63 (any trader) | 11.17 → 10.04 | 10.50 → 7.92 |
| Whirlpool | 6.88 → 6.54 (any trader) | 6.92 → 6.63 | 6.79 → 7.33 |
| Associated token account, creation | 1.83 → 1.50 | 1.96 → 1.29 | 1.92 → 1.33 |

On x86-64 the same calls and budgets agree as well. µs inside the program on an isolated Zen 5 core at 4.0 GHz, 2026-12-24, best of 400 in turn with the unspecialized program, whose time in the run with
phases stands first:

| Call | Original | One wallet, `SKIP_SYSCALLS` | One wallet, phases | Any trader, `SKIP_SYSCALLS` | Any trader, phases |
|---|---:|---:|---:|---:|---:|
| Pump `buy_exact_quote_in_v3` | 15.96 | 10.61 | 9.82 | 11.08 | 10.29 |
| Pump AMM | 21.84 | 19.95 | 19.93 | 20.31 | 19.01 |
| Raydium CPMM | 10.07 | 4.42 | 4.47 | 5.15 | 5.32 |
| Raydium CLMM | 14.67 | 14.89 | 13.35 | 13.89 | 13.85 |
| Meteora DAMM v2 | 5.76 | 5.38 | 4.11 | 5.29 | 4.11 |
| Meteora DLMM | 16.84 | 14.92 | 15.57 | 15.51 | 14.51 |
| Whirlpool | 9.76 | 9.51 | 10.17 | 9.48 | 9.20 |
| Associated token account, creation | 2.60 | 2.27 | 1.81 | 2.09 | 1.97 |

So phases are worth asking for on DAMM v2, CLMM for one wallet, Pump and account creation. Elsewhere they are within a few percent of the prefix alone, for one wallet on DLMM and Whirlpool on the wrong side of it: a host
should time both. Whirlpool with its two flags frozen (below) takes 7.67 with the prefix alone and 7.81 with phases.

A host can freeze the one-byte flags of the instruction data and keep an envelope for each value. Whirlpool's `swap_v2` branches on two of them early: with both frozen the residual starts behind 6,822 units
instead of 1,892 and executes 16,383 instructions instead of 17,201, for any trader.

What holds it back. Memory has to end up exactly as the original leaves it, dead stack included, so a stub writes about a fifth as many instructions as its stretch had. Stretches between two branches on per-call
data are often shorter than 32 steps, and those are left alone. DLMM ends at step 13,237, at a store through an unknown index: if every such store could be followed, DLMM would come to about 19,900
instructions and DAMM v2 to 5,900, and Pump, Whirlpool and CLMM would hardly change (tried without proof). Images grow by the copies. Planning takes 1 to 60 s an envelope on a loaded laptop, far too long for one
slot, so a residual has to serve a pool for longer.

### Indirect calls

```lean
def SpecResult.Lands (res : SpecResult) (P : PackedIrProg) (sys : SyscallHandler) (st : VmState) : Prop :=
  res.callxFree = true ∨ CallsLand P res.prog.leaders sys st

def CallsLand (P : PackedIrProg) (L : BitSet) (sys : SyscallHandler) (st : VmState) : Prop :=
  ∀ n vm, packedSemantics.runFuel (withLandings P L) sys n st = .halt .outOfCompute vm →
    vm.pc < P.numSlots → ∀ r, P.getSlot vm.pc = .callReg r → ¬ vm.getReg r < P.cfg.textVaddr →
      callxTarget P (vm.getReg r) < P.numSlots →
        L.test (callxTarget P (vm.getReg r)) = true ∧ callxTarget P (vm.getReg r) ≠ P.entryPc
```

When no indirect call is reachable after the prefix (`callxFree`) matching the environment is the only
premise. Otherwise every function whose address the program holds is kept and is a landing point, and
the premise is `CallsLand`: whenever the run stands at an indirect call to a slot of the program, that
slot is a landing point of the residual and not its entry.

What is not proved: that a host context satisfies `Matches`, that a host's system calls meet
`HostSyscalls` (below), and `CallsLand`. They are the host's obligations, stated in
`include/trjitt_host.h`. Nothing is proved about the GPU pipeline, which consumes the residual as
untrusted input and is checked by output parity.

## How it works

1. **Prefix evaluation with marks.** `SlotSpec.cstepOp` executes the template one operation at
   a time while propagating marks. It refuses to step at a store through a marked address, a branch on
   a marked value (which forks, below), and a system call the model does not answer.
   `cstepOp_sound` is the non-interference theorem: whenever an actual call continues, it stays
   related to the stepped template.
2. **Operations that may stop the actual call.** A division by a marked divisor and a load through a
   marked address (`mayStop`) are stepped with a marked result. If the actual call faults there, it
   faults identically in the original and the residual, because the slot is unchanged.
3. **Indirect calls.** An indirect call through an unmarked register is followed. Its target becomes a
   landing point of the residual, so the call stays in the packed slots; which slots are landing points
   does not change what a run computes (`DirectEntries.run_eq`). A target that is marked ends the path.
   If an indirect call stays reachable, `addressTaken` collects the functions named by a constant of
   the text or by an 8-aligned word of the read-only data, and all of them are kept.
4. **System call models.** A `SysModel` gives the effect of a call on the template and the marks.
   `builtinModel c` covers the memory calls, logging, the clock, rent, epoch schedule and last restart
   slot getters, `sol_get_sysvar`, `sol_sha256`, `sol_create_program_address`,
   `sol_try_find_program_address`, `sol_get_stack_height` and return data. A sysvar comes from the
   slot's table; one that is not in the table ends the path. A hash or an address derivation is
   computed ahead of time when every byte it reads is unmarked, so the derived address and bump are
   known values; otherwise the bytes it may write become marked. `sol_memcmp_` has a known result when
   unmarked bytes settle it before the first marked one. A copy from an unknown source marks its
   destination.
5. **Calls that stop the program.** `abort` and `sol_panic_` never return, so a path ends there and
   nothing after them is kept.
6. **Invocations.** `hostModel c W` steps through a cross-program invocation: the input bytes `W`
   marks become marked, `r0` is 0, and nothing else changes. The program id is read where the runtime
   reads it (`cpiCallee`); if it is unmarked it joins the list of callees.
7. **Forking and merging.** At a conditional branch on per-call data both arms are explored from the
   same template state with only the pc changed. Paths are followed depth first while few are pending;
   from eight on they are ordered by program position (`JoinExplore`) and paths waiting at one point
   are merged. `joinState` marks everything that is marked in either state or differs between them. The
   order and the choice of pairs are heuristics; `JoinExplore.run_good'` holds for any.
8. **Loops.** A loop that a branch on per-call data leaves has no bound the evaluator knows. The state
   at its head is recorded (`Heads`), widened by the states that come around, and a path ends when it
   arrives in a state a recorded one `covers`. Loops with a known exit test are unrolled. In the
   certificate this is `Pre.back`: the residual follows the base from every recorded head, so a run may
   pass through the heads any number of times.
9. **Kept set and residual.** The kept set is what is reachable from the ends of the paths (pc plus
   return addresses). The residual has the layout of the input; slots on the prefix paths and in the
   kept set are unchanged, every other slot is `exit`. Branches are not rewritten
   (`rewriteBranches` turns that on).
10. **Certificate.** The analysis is untrusted. `certifyStatic`, `SysUse.covers` and `certPrefix` check
    its output, and the theorems are about what they accept; a rejected candidate returns the input
    program.
11. **Snapshot resume.** While the template has touched no per-call value, every matching call
    is in exactly the template's state apart from its own input and budget.
    `snapshotResume_sound` turns that into "skip those steps". The skipped part is the
    prefix without system calls and indirect calls that ends at call depth 0.

Every unchanged slot costs what it cost; nothing is re-attributed, so compute-unit accounting
and every out-of-compute boundary are identical by construction of the lockstep proof.

### 128-bit helpers in one step

The compiler's 128-bit division branches on every quotient bit of per-call data. The certifier of `Trjitt/Decompile/Udiv128Cert.lean` knows
what such a function does, and for a multiplication or a shift too. At a call of one the explorer and the certificate go on behind the call in one step
(`SlotSpecCall.sumUp`): the results are computed, or marked where an argument is, and the function's own stack frames and `r0` to `r5` are marked. The function stays in the kept set
and runs as before.

* `packed` makes the packed program a machine of that certifier (`Udiv128.World`): what is certified then says that the program goes through kept slots to its return.
  `Pre.call` is the case of the certificate, `Through` the part of the run inside the function.
* The certificate of a division says nothing of a divisor of zero. Where the divisor is marked, the function is followed as well, for a divisor that is known to be zero. That way is
  short: it ends in a division by zero (`Pre.trap`), or comes back to a state that the one behind the call covers.
* Certificates are made when a call is met, once for `specialize`: about 0.15 s for a division, 0.2 ms for the others.

Recorded swaps, 200,000 steps and 8,192 forks at most, explored and certified. The work is instructions retired on an M-series Mac, the certificates of the functions included, against
following the functions:

| Envelope | Steps | Forks | Work |
|---|---:|---:|---:|
| Pump `6EF8rr-03` | 78,363 -> 64,831 | 812 -> 146 | 0.68 |
| Raydium CPMM `CPMMoo-02`, `-01` | 106,507 -> 75,935, 75,904 -> 61,838 | 1,681 -> 628, 863 -> 422 | 0.78, 0.93 |
| Meteora DLMM `LBUZKh-03` | 64,864 -> 52,074 | 423 -> 145 | 0.88 |
| Pump AMM `pAMMBa-24`, `-12` | 59,952 -> 49,981, 99,381 -> 94,232 | 283 -> 42, 349 -> 76 | 0.99, 1.03 |
| Pump `6EF8rr-04`, `-06` | all | 1,562 -> 789, 3,188 -> 1,000 | 0.82, 0.92 |
| Meteora DAMM v2 `cpamdp-07` | 133,089 -> 138,817 | all | 1.03 |
| Whirlpool `whirLb-10`, DLMM `LBUZKh-04`, Raydium CLMM `CAMMCz-04` | all | 7,236 -> 6,766, 4,448 -> 5,543, 7,386 -> 7,212 | 1.17, 1.19, 1.33 |

Over the twelve the work is the same (872 and 876 billion instructions), and what is pruned hardly changes: at most 1.4% fewer slots are kept, none in ten of them. Who wins is who fits into the limits. Where the
steps run out ("all"), they are spent farther into the program, where a step costs more, and nothing is gained for it: a host that sees this should give such envelopes fewer steps.

## What a host asserts about its system calls

`hostModel_sound` proves the model sound for every handler that meets this contract:

```lean
structure HostSyscalls (c : SyscallCfg) (allow : UInt32 → Bool) (W : ByteArray) (sys : SyscallHandler) :
    Prop where
  std : ∀ h s s', allow h = true → isCpiHash h = false → sys h s = .cont s' →
    ∃ cu rd rp r, slotHandler c h { s with cu := cu, returnData := rd, returnProgramId := rp } = .cont r ∧
      r.pc = s'.pc ∧ r.frames = s'.frames ∧ r.regs = s'.regs ∧ r.mem = s'.mem
  cpi : ∀ h s s', allow h = true → isCpiHash h = true → sys h s = .cont s' →
    CpiFrame c.vm W h s s'
  halt : ∀ h s s', allow h = true → stopsRun h = true → sys h s ≠ .cont s'
```

`allow` selects the calls the host vouches for. A call that returns has the effect of the reference
handler on registers and memory; its cost and its stopping conditions are free, because a call that
stops the program stops it identically in the original and the residual. `slotHandler c` is
`solanaBuiltinSyscallHandler c` with the epoch schedule and last restart slot getters added.
`CpiFrame` says that an invocation that returns leaves pc, call stack and `.rodata` alone, sets `r0` to 0,
changes input bytes only where `W` is set, and changes nothing else in guest memory except the data
lengths in the account records the program passed. The exception is what Agave does when an invocation
resizes an account: it writes the new length into the caller's `AccountInfo`, which for a Rust program
lies in the heap. An earlier version of the contract left it out, and the replay of two recorded calls
exposed it; the replay now checks every recorded invocation against `CpiFrame`. The model also requires 32-byte
digests (`Crypto.Sized`), which holds for the built-in hash. `slotHandler_hostSyscalls` shows that the
reference handler meets the contract; every invocation stops the program there.

## Host C ABI

```c
int64_t trjitt_host_specialize_slot(const uint8_t *code, uint64_t code_len,
        uint64_t entry_pc, uint32_t sbpf_ver, const TrjittHostConfig *cfg,
        const TrjittNativeCtx *template_ctx, const uint8_t *unknown_input_mask,
        const TrjittSlotSpecConfig *spec, TrjittSlotResumeInfo *info, TrjittSlotFacts *facts,
        uint8_t *stack_snapshot, uint8_t *heap_snapshot, TrjittHostProgram **out);
```

`TrjittSlotSpecConfig` carries the flags, the step and fork limits (0 selects 200,000 and 16,384), the
slot's sysvars as id and account data, and `cpi_write_mask`, the input bytes an invocation may change
(NULL: an invocation ends the prefix).

| Flag | The host asserts |
|---|---|
| `TRJITT_SLOT_SPEC_STD_MEM_SYSCALLS` | the memory and plain logging calls have the standard effect |
| `TRJITT_SLOT_SPEC_STD_SYSCALLS` | so does every call `builtinModel` covers, with the sysvars given |
| `TRJITT_SLOT_SPEC_CALLS_LAND` | `CallsLand`; a residual that keeps an indirect call may then be used |
| `TRJITT_SLOT_SPEC_SKIP_SYSCALLS` | `Exact`: the calls `sysSkip` covers also cost what Agave charges. The residual starts behind the prefix (`specializeBehind`) |

`TrjittSlotResumeInfo` holds `ok`, `skipped_steps`, `resume_pc`, the snapshot registers, `cpi_free` and
`syscall_free`. `TrjittSlotFacts` lists the callees (`callees_known`, up to 32) and the system call
hashes (`syscalls_known`, up to 64), and says whether the residual relies on
`TRJITT_SLOT_SPEC_CALLS_LAND` (`kept_indirect_calls`). When `ok` is 0 the unspecialized program is
returned and the facts are zero.

`trjitt_host_specialize_resume` and `trjitt_host_specialize_for_slot` are kept. They have no way to pass
sysvars, an invocation mask or `CALLS_LAND`, so they return the unspecialized program when an indirect
call stays reachable.

Results of the new entry point in generated x86-64 code (`tests/slot_spec_conformance.c`):

- The synthetic Token-2022 `TransferFeeConfig` envelope, which the older entry points refuse, returns
  `ok = 1` with no invocation left: 1,550,422 bytes of code become 65,745. Eight calls and all 3,542
  compute budgets from 0 to one past the full cost agree with the unspecialized program.
- 71 recorded envelopes from all nine programs agree on every call and on up to about 1,500 budgets each,
  with system calls served from the recording. ARM64 code was not run.
- Code size of recorded calls, unspecialized to residual: Raydium CPMM swap 2.32 to 0.94 MB, Whirlpool
  `swap_v2` 5.17 to 2.39 MB, DLMM `swap2` 6.23 to 2.91 MB, Pump `buy_exact_quote_in_v3` 6.72 to 2.04 MB,
  Token-2022 with an active hook 1.55 to 0.83 MB. Raydium CLMM and DAMM v2 keep their size.

A residual that keeps an indirect call fills pruned slots with no-ops, not with `exit`: the backends drop
unreachable blocks only when no indirect call remains, and one `exit` block per slot made such residuals
larger than the original program.

## Measurements

### Recorded mainnet calls

The calls are those of nine programs in slot 482,653,434. Calls of one program with the same first
eight instruction bytes, accounts, flags and layout form one envelope. An input byte is unknown if it is
a lamports field, an instruction byte after the discriminator, or differs between two calls or was
changed by one; the data lengths at entry are part of the layout and are frozen. Everything else, pool and token account data included, is frozen. Invocations may write
the owner, lamports, data length, data and growth area of every writable account.

There are 325 envelopes with 405 calls, and every one passes: the residual is certified, the original
program replayed in the `PackedIr` semantics ends with the recorded status, compute units, `r0` and
input, every invocation stays inside `CpiFrame`, and the residual gives the same outcome as the original.
Invocations and return-data reads are answered from the recording, every other system call by
`slotHandler`. Two Whirlpool liquidity envelopes take minutes to specialize.

"Reachable" is what is reachable from the entry, plus every address-taken function when an indirect call
is reachable. "Kept" is the median over the envelopes, or their range. "Callees" counts the envelopes in which every
invoked program is known, those that invoke nothing included. "Time" is the range for one
specialization in the compiled Lean driver on a loaded laptop, limits 200,000 steps and 16,384 forks.

| Program, instruction | Envelopes / calls | Compute units | Reachable | Kept | Pruned | Invokes nothing | Callees known | Time |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Token-2022 `TransferChecked`, no active hook | 95 / 96 | 1,411–4,224 | 64,164 | 1,392 | 97.6–98.1% | 95 | 95 | 28–43 ms |
| Token-2022 `TransferChecked`, active hook | 1 / 1 | 28,165 | 64,164 | 21,699 | 66.2% | 0 | 1 | 120 ms |
| Token-2022 tags 3, 6, 7, 18, 21, 22 | 30 / 43 | 734–3,626 | 64,164 | 751–1,344 | 97.9–98.8% | 30 | 30 | 27–57 ms |
| Token-2022 tag 9 (`CloseAccount`) | 15 / 15 | 1,466–1,898 | 64,164 | 1,093 | 98.2–98.3% | 15 | 15 | 30–70 ms |
| Associated token account, account exists | 26 / 30 | 4,338–10,357 | 11,212 | 1,132 | 89.7–90.6% | 26 | 26 | 7–13 ms |
| Associated token account, creation | 61 / 63 | 13,405–22,413 | 11,212 | 8,487–8,578 | 23.5–24.3% | 0 | 0 | 0.4–2.3 s |
| Raydium CPMM `swap_base_input` | 2 / 9 | 22,886–25,155 | 80,568 | 21,563 | 73.2–73.3% | 0 | 2 | 3.4–5.7 s |
| Raydium CLMM, 4 instructions | 10 / 10 | 37,223–55,402 | 165,264 | 165,264 | 0% | 0 | 0 | 2.4–13.0 s |
| Whirlpool `swap`, `swap_v2` | 8 / 10 | 15,265–50,307 | 168,395 | 50,453–62,757 | 62.7–70.0% | 0 | 0 | 6.5–24.3 s |
| Whirlpool `collect_fees_v2` | 1 / 1 | 18,952 | 168,395 | 50,602 | 70.0% | 0 | 0 | 13.4 s |
| Meteora DLMM `swap2` | 2 / 2 | 41,771–45,884 | 238,640 | 85,432 | 64.2% | 0 | 0 | 2.0–6.4 s |
| Meteora DAMM v2 `swap`, `swap2` | 11 / 11 | 16,300–17,737 | 156,321 | 156,321 | 0% | 0 | 0 | 0.5–8.8 s |
| Pump `sell_v3` | 3 / 3 | 45,535–50,318 | 217,728 | 22,259 | 89.8% | 0 | 3 | 4.4–5.9 s |
| Pump `sell_v2`, `buy_exact_quote_in_v3` | 3 / 3 | 47,473–74,007 | 217,728 | 33,089–36,298 | 83.3–84.8% | 0 | 0 | 6.0–11.9 s |
| Pump AMM, buy and sell instructions | 43 / 43 | 33,115–98,738 | 139,782 | 22,114–38,613 | 72.4–84.2% | 0 | 0 | 0.4–15.6 s |
| Pump AMM `close_user_volume_accumulator` | 1 / 1 | 10,387 | 139,782 | 51,702 | 63.0% | 0 | 0 | 7.9 s |
| Anchor event self-invocation, 4 programs | 11 / 62 | 81–2,197 | 139,782–238,640 | 81–716 | 99.6–99.9% | 11 | 11 | 32–75 ms |

Reading it.

- The hook envelope shows the address derivation at work: the extra-account-meta address is computed
  during specialization, the comparison with the account key is settled, and the hook program is the only
  callee.
- In one CPMM envelope the callees are SPL Token and Token-2022, in the other SPL Token alone. In the `sell_v3` envelopes they are the
  system program, one of the two token programs, and Pump itself.
- An open callee set does not mean the callee is unknown on the executed path. It means an invocation
  stays in the kept set, reached from some path that ended early.
- The zero rows are certified and correct, but the residual is the whole program.
- 303 of the 325 envelopes hold a single recorded call. Parity between calls that differ in amounts
  rests on 22 envelopes with 102 calls.
- **An envelope here is for one wallet.** Its key holds the address of every account, the trader's included,
  so a second trader on the same pool needs an envelope and a residual of their own. In this slot 405 calls
  fell into 325 envelopes, 1.25 calls each. Every speed and share on this page is for the same wallet doing the
  same trade again, unless it says otherwise. What is left for any trader is next.

### What does not depend on who trades

`mkenv.py --any-user` also marks what belongs to the signers: their addresses, those of their token accounts,
of accounts that name them and of accounts the call creates, wherever these stand in the input, and what those
accounts hold. That is 3 to 7 addresses of a swap. The pool, its vaults, mints, configuration and the slot's
sysvars stay frozen. One recorded call of each program was followed step by step under both masks. "Frozen" is the
share of its executed instructions, without those of inner calls, that work on frozen values alone:

| Call | Instructions | Frozen, one wallet | Frozen, any wallet | Address derivations frozen | First per-call operation at |
|---|---:|---:|---:|---:|---:|
| Pump `buy_exact_quote_in_v3` | 29,201 | 83% | 82% | 13 → 10 of 13 | 10,152 → 10,152 |
| Pump AMM swap | 40,313 | 84% | 83% | 9 → 8 of 10 | 6,788 → 6,788 |
| Meteora DLMM `swap2` | 35,157 | 83% | 77% | none made | 5,547 → 5,547 |
| Meteora DAMM v2 swap | 10,865 | 80% | 80% | none made | 1,223 → 1,200 |
| Raydium CPMM `swap_base_input` | 16,949 | 93% | 81% | 1 → 1 of 1 | 10,386 → 6,611 |
| Raydium CLMM swap | 37,604 | 72% | 66% | 3 → 3 of 3 | 3,697 → 3,697 |
| Associated token account, creation | 7,088 | 88% | 86% | 1 → 0 of 1 | 1,566 → 1,450 |

So most of a swap is about the pool and not about the trader. Two limits go with that. The pool's own balances are
frozen too, and each swap changes them, so these are shares for a pool between two of its transactions. And a
frozen instruction is not one that a residual leaves out: it can only start behind the common prefix, whose end is the
last column, and for Raydium CPMM that prefix is a third shorter when the trader is unknown. No residual was
built or timed for an unknown trader.

### Starting behind the prefix, in generated code

For one wallet each, as above.

`tests/slot_spec_conformance.c --recorded`, x86-64, with `TRJITT_SLOT_SPEC_SKIP_SYSCALLS`: 75 envelopes of the nine programs. All 155 calls agree with the unspecialized program, and so do all 70,520 budgets tried from
`min_units` on. "Units skipped" is `min_units`. "Time" is inside the program only, best of 400 runs in turn with the unspecialized program, on a machine busy with other work: read it as
a ratio. System calls are answered from the recording, so what the skipped ones would cost a host is not in it.

| Call | Units | Units skipped | System calls skipped | Time, original → residual |
|---|---:|---:|---:|---:|
| Raydium CPMM `swap_base_input` | 22,886 | 15,771 | 53 | 18.6 → 7.2 µs |
| Raydium CPMM `swap_base_input` | 25,155 | 15,456 | 50 | 11.0 → 5.0 µs |
| Pump `buy_exact_quote_in_v3` | 74,007 | 16,605 | 66 | 28.6 → 17.9 µs |
| Meteora DLMM `swap2` | 45,884 | 5,837 | 20 | 29.9 → 26.0 µs |
| Pump AMM swaps (4) | 51,087–74,989 | 15,241–19,430 | 73–88 | 15.7–33.2 → 10.7–22.8 µs |
| Whirlpool, 9 envelopes | 16,915–50,307 | 187–2,857 | 0–2 | median 4% less |
| Associated token account, creation | 14,913 | 4,650 | 2 | 3.3 → 2.6 µs |
| Associated token account, account exists | 4,338 | 4,337 | 8 | 2,435 → 60 ns |
| Token-2022 `TransferChecked` | 3,064 | 844 | 4 | 1,743 → 1,213 ns |
| Anchor event self-invocation, Pump | 2,197 | 2,196 | 3 | 350 → 50 ns |
| Raydium CLMM, Meteora DAMM v2 | 16,414–55,402 | 3–270 | 0 | unchanged |

The entry code is 101 instructions for the first row, 188 for the Pump buy and 22 for the existing token account. A host also copies the snapshot: 190 64-byte lines that are not zero for the Pump buy, 111 for the first
row, over stack and heap it has zeroed anyway. The nearer the first per-call decision is to the start of a program, the less there is to gain: Whirlpool asks after a flag in the
instruction data at instruction 1,782 of a swap that takes 34,609 units. A host that freezes such a flag, with one envelope for each value, moves the start behind it.

### Earlier corpus table

Measured on the earlier version, which stopped at indirect calls, at sysvars not given and at address
derivations. The six Anchor rows use a synthetic one-account input that the programs reject.

| Program / envelope | Generic slots | Pass 1 | + syscall model | + forking | Paths end at | Indirect call kept | CPI call sites |
|---|---:|---:|---:|---:|---|---|---:|
| SPL Token `Transfer` | 11,928 | 413 | 413 | 146 (98.8% pruned) | 3× program exit | no | 0 → 0 |
| SPL Token `TransferChecked` | 11,928 | 449 | 449 | 149 (98.8%) | 2× program exit | no | 0 → 0 |
| Token-2022 `TransferChecked`, plain mint | 62,070 | 62,070 | 32,541 | 1,047 (98.3%) | 4× program exit | no | 1 → 0 |
| Token-2022 `TransferChecked`, `TransferFeeConfig` mint | 62,070 | 62,070 | 32,549 | 1,958 (96.8%) | 6× program exit | no | 1 → 0 |
| Token-2022 `TransferChecked`, `TransferHook` mint | 62,070 | 62,070 | 32,549 | 6,240 (89.9%) | 3× exit, 1× `sol_try_find_program_address` | yes | 1 → 1 |
| Orca Whirlpool (synthetic 1-account input) | 144,151 | 143,705 | | 2,055 (98.6%) | indirect call | yes | 2 → 0 |
| Raydium CPMM (synthetic) | 77,789 | 77,789 | | 2,071 (97.3%) | indirect call | yes | 1 → 0 |
| Pump.fun (synthetic) | 214,299 | 214,299 | | 5,253 (97.5%) | indirect call | yes | 1 → 0 |
| Meteora DLMM (synthetic) | 217,169 | 217,169 | | 15,416 (92.9%) | indirect call | yes | 1 → 0 |
| Lean Proof Market (synthetic) | 3,454 | 3,452 | | 56 (98.4%) | program exit | no | 5 → 0 |
| Jupiter v6 (synthetic) | 246,185 | 48 | | 48 | program exit | no | 284 → 0 |


### Native code (x86-64) and latency, earlier version

Measured before indirect calls, loop closure, invocations and the slot's sysvars were modelled.
These numbers have not been repeated.

| Envelope | Native bytes: original → residual → resume | Compile ms | `specialize` | `recertify` per slot | Snapshot skips |
|---|---|---|---:|---:|---|
| SPL Token `Transfer` | 376,546 → 12,363 → 11,020 | 21.8 → 5.4 | 1.0 ms | 13 µs | 32 of 76 CU |
| SPL Token `TransferChecked` | 376,546 → 12,293 → 10,576 | 21.4 → 5.2 | 1.1 ms | | 45 of 105 CU |
| Token-2022 plain mint | 1,607,992 → 41,855 → 41,804 | 120 → 34 | 9.6 ms | 356 µs | 3 of 1,790 CU |
| Lean Proof Market | 88,704 → 7,706 → 5,847 | 12.8 → 3.5 | 0.6 ms | 21 µs | 36 of 197 CU |
| Jupiter v6 (failing instruction) | 6,032,868 → 6,899 → 2,242 | 464 → 132 | 42.6 ms | 8 µs | 47 of 48 CU |

Per-call time through the public C ABI (`tests/slot_spec_conformance.c`, best of 5 × 20,000,
four programs interleaved, identical buffer restore for all, three runs on a loaded host):

| Envelope | Unspecialized | Residual, ordinary entry | Snapshot resume |
|---|---:|---:|---:|
| SPL Token `TransferChecked` (105 CU) | 56.2 / 59.3 / 115.4 ns | 0.99 / 1.00 / 0.99 of it | 0.79 / 0.80 / 0.80 of it (1.24–1.27× faster) |
| Token-2022 plain mint (1,790 CU) | 762 / 1,402 / 685 ns | not produced without the syscall flag | 0.84 / 0.90 / 0.91 of it (1.10–1.19× faster) |
| Token-2022 fee mint (3,540 CU) | 1,097 / 1,106 / 1,098 ns | unspecialized (`ok = 0`) | unspecialized (`ok = 0`) |

The pass-1 slowdown is gone: the prune-only residual is within 1% of the unspecialized
program, which supports the diagnosis that rewriting branches into jumps was the cause. The
Token-2022 gain comes from the smaller code (1.6 MB → 42 KB), since only 3 steps are skipped
there; the host was noisy enough (rounds differing by more than 20%) that the 1.10–1.19×
figure should be re-measured on a quiet machine before it is quoted.

Checks behind every row, all passing: outcome parity between the original and the residual,
and between the original and the resumed residual, in the `PackedIr` semantics on every call
of the envelope; parity at compute budgets from 0 to one past the full cost (resume from
`skipped_steps` up, the ordinary program below); identical exit code, compute units, `r0`,
halt pc, input, stack and heap in native code on eight calls per envelope; and one control per
envelope that flips a frozen instruction-data byte and confirms the original and the residual
then differ.

### GPU (Mesa RADV ACO, RX 6750 XT), earlier version

Measured with residuals of the earlier version; not repeated.

The residual reaches the GPU transpiler (`gpu/aco_jit`) as two files written by
`trjitt-slot-spec --dump`: `.trjspec` (a hot-pc bitmap: prefix paths plus kept set; no text
patches any more) and `.trjresume` (resume pc, skipped steps, the eleven registers, the stack
and heap images, and the bitmap of what the resumed residual can execute), which is what an
`aco_continuation_t` needs to start lanes past the frozen prefix. `aco_runner --spec-elf <so>
--spec-inputs <dir> --trjspec <file>` compares against the unpatched program; pruned slots are
never touched, and if one is reached the runner's cold path executes it from the text.

Measured in pass 1 on the SPL Token residuals of that pass (413 / 449 hot slots, with branch
patches), 4,096 and 16,384 lanes, exact output parity on every lane:

| Envelope | Configuration | Hot insns | Superblocks | Shader code bytes | Pipeline create | Throughput vs profile |
|---|---|---:|---:|---:|---:|---:|
| `Transfer` | static reachability | 2,048 (cap) | 793 | 516,184 | 15.3 s | not timed |
| | two-call profile (what the runner uses) | 76 | 6 | 17,508 | 172 ms | 1.00 |
| | pass-1 residual | 413 | 190 | 94,268 | 1,424 ms | 0.66 / 0.72 |
| `TransferChecked` | static reachability | 2,048 (cap) | 793 | 516,184 | 34.2 s | not timed |
| | two-call profile | 105 | 5 | 20,872 | 218 ms | 1.00 |
| | pass-1 residual | 449 | 202 | 101,884 | 873 ms | 0.66 / 0.65 |

Pass-2 residuals carry no patches and are a third of that size. "Resume" starts every lane at
`resumePc` as a continuation (snapshot registers, `cu` already debited). "Resume, constants" is
the same shader with the snapshot registers compiled in, so no per-lane continuation record is
loaded. Ratios are throughput against the profile shader, at 4,096 / 16,384 lanes: median of 5
rounds, configurations alternating on one allocation.

| Envelope | Configuration | Hot insns | Superblocks | Shader code bytes | VGPRs | Pipeline create | Slim | With in-shader cold interpreter |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| SPL Token `Transfer` | two-call profile | 76 | 6 | 17,632 | 64 | 75 ms | 1.00 | 1.00 |
| | residual | 146 | 30 | 40,040 | 80 | 147 ms | 0.87 / 0.90 | 0.87 / 0.89 |
| | resume | 114 | 24 | 33,512 | 80 | 113 ms | 1.05 / 0.84 | 1.04 / 0.80 |
| | resume, constants | 114 | 24 | 33,852 | 80 | 117 ms | 1.11 / 1.04 | 1.11 / 1.06 |
| SPL Token `TransferChecked` | two-call profile | 105 | 5 | 20,976 | 64 | 94 ms | 1.00 | 1.00 |
| | residual | 149 | 27 | 40,192 | 80 | 150 ms | 0.90 / 0.89 | 0.88 / 0.87 |
| | resume | 104 | 23 | 32,872 | 80 | 112 ms | 1.10 / 0.93 | 1.10 / 0.88 |
| | resume, constants | 104 | 23 | 33,128 | 80 | 112 ms | 1.14 / 1.14 | 1.16 / 1.15 |
| Token-2022 plain mint | two-call profile | 987 | 163 | 130,312 | 80 | 2.4 s | 1.00 | 1.00 |
| | residual | 1,047 | 199 | 144,472 | 80 | 3.0 s | 0.92 / 0.90 | 0.94 / 0.93 |
| | resume (skips 3 CU) | 1,044 | 199 | 144,388 | 80 | 2.7 s | 0.92 / 0.90 | 0.91 / 0.88 |
| | resume, constants | 1,044 | 199 | 144,712 | 80 | 1.7 s | 0.93 / 0.93 | 0.94 / 0.92 |

Shader columns are from the slim build. No configuration spills VGPRs. In every row 0 of 4,096
lanes differ from the host reference or from the baseline in status, remaining compute units,
`r0`, return length or account bytes.

What it says.

- The residual entered at the ordinary entry is still slower than the profile shader
  (0.87–0.94), much closer than pass 1 (0.62–0.77).
- Resume as a continuation wins at 4,096 lanes on SPL Token and loses at 16,384. Compiling the
  snapshot in wins at both sizes there, by 4–16%. That is far less than the 42–43% of compute
  units it skips: the remaining shader is larger than the profile's and needs more VGPRs, which
  drops the wave limit from 16 to 12 per SIMD.
- On Token-2022 nothing beats the profile shader: 3 of 1,790 units are skipped, so there is no
  prefix to win back.
- The baseline is favourable to itself: the profile is taken from the same calls that are
  timed, so it never leaves its hot set.

Caveats. The Token-2022 rows give the residual address-alignment hints from the same two-call
profile; with conservative hints the residual and resume fall to 0.69–0.80 in the slim build.
On Token-2022 the scratch memory (stack, frames, heap) left behind by the residual and resume
shaders differs from the baseline's in every lane, while all outputs agree; the cause was not
investigated. The Token-2022 static-reachability compile was not run, and the
conservative-hint run with the cold interpreter was stopped before its 16,384-lane half. The
resume configurations are in the runner's working copy and not yet in the committed
`aco_runner.c`; "constants" is spliced into the emitted GLSL by the runner and is an
experiment, not a transpiler option.

## What limits it today

1. **A store through an unknown address ends the path.** A value is either known or unknown. Many of
   these addresses are small bounded offsets, for example a digit written into a buffer while a number is
   formatted for a log. A domain of intervals on unknown values would accept them. Copies whose
   destination or length is unknown (`717cc4a3` in the driver's output) end paths for the same reason.
2. **The step budget.** With 200,000 steps many of the larger swaps still have paths that end only
   because the budget is used up.
3. **Calls taken in one step are few.** The compiler's 128-bit helpers are ([below](#128-bit-helpers-in-one-step)); any
   other function is followed again at every call.
4. **Specialization takes seconds on swaps**, 0.3 to 24 s per envelope here, and two envelopes did not
   finish in 80 s. That fits a residual reused across slots through `recertify`, which replays the whole
   prefix, better than one built per slot. The cost of `recertify` on swaps has not been measured.
5. **`CallsLand` is an assertion of the host.** It is not checked at run time. It holds for programs that
   do not compute function addresses.
6. **Direct-mapped `extRegions` need the `_ext` entry point.** The older `trjitt_host_specialize_slot`
   and `trjitt_host_specialize_for_slot` entry points expect a flat input buffer
   (`ext_regions_count == 0`). Hosts that map account data directly use
   `trjitt_host_specialize_slot_ext` (`SlotSpecMem` / `SlotEnv.matches_ofExtRegions` /
   `specializeProg_ext_sound` / `snapshotResume_sound`), which specializes and snapshot-resumes
   directly over `ext_regions_ptr[0 .. ext_regions_count)` with per-subregion `unknown_ext_masks`,
   preserving unmapped 10 KiB growth-gap faults and per-subregion `TRJITT_EXT_REGION_WRITABLE` flags.
7. **Per-account facts come from another entry point.** `TrjittSlotFacts` has callees and system calls.
   Never-written accounts, unobserved balances and write spans are computed only by
   `trjitt_host_analyze_elf` ([static contract analysis](static-contract-analysis.md)).
8. **Few calls per envelope.** Most recorded envelopes have one call, so the parity checks on swaps cover
   few variations of amounts and pool states.
9. **The residual can start behind the prefix only where something is pruned.** Its entry code needs slots that nobody reaches, and the calls it makes anew need theirs. In Raydium CLMM and
   Meteora DAMM v2 every slot stays reachable, so these programs start at the beginning as before. The prefix also ends at the first computation on a per-call value; nothing is computed ahead for
   either arm of a branch on one.
10. **`specializeResume` covers only the prefix without system calls at call depth 0**, 3 steps on programs
    built with the standard Rust entrypoint. It remains for hosts whose system calls charge other prices than Agave's.
11. **Not modelled:** `sol_keccak256`, `sol_blake3`, `sol_secp256k1_recover`, the curve and big-integer
    calls, the epoch rewards and fees getters, `sol_get_processed_sibling_instruction` and
    `sol_alloc_free_`. A path ends there.

## Reproduce

```sh
lake build trjitt-slot-spec libleansvm_jit
# synthetic envelopes on the corpus
.lake/build/bin/trjitt-slot-spec --dir corpus/mainnet --iters 1000
.lake/build/bin/trjitt-slot-spec --only spl_token_2022.so --dump out/   # .trjspec / .trjresume
# recorded calls: RECORDS is a block in the block-replay format
python3 -I scripts/slot-spec-envelopes/mkenv.py RECORDS envelopes/      # --any-user: for every trader
.lake/build/bin/trjitt-slot-spec --recorded RECORDS/elf/<program>.so envelopes/<file>.env ...
# generated code, through the C ABI
cc -std=c11 -O2 -Wall -Wextra -Iinclude tests/slot_spec_conformance.c -L.lake/build/lib \
   -Wl,-rpath,$PWD/.lake/build/lib -lleansvm_jit -o slot_spec_conformance && ./slot_spec_conformance
./slot_spec_conformance --recorded RECORDS/elf/<program>.so envelopes/<file>.env ...
```

`trjitt-slot-spec --recorded` prints one line per envelope: certified or not, calls that reproduce the
recording, calls on which the residual agrees, reachable and kept slots, callees, and where the paths end.
The conformance test does the same in generated code and sweeps the compute budgets of the first call.

## Files

| File | Contents |
|---|---|
| `Trjitt/Ir/SlotSpecMem.lean` | `locate`, byte-level lemmas, `RegionRel` |
| `Trjitt/Ir/SlotSpecPrefix.lean` | `Marks`, `PrefixRel`, `SysModel`, `mayStop`, `cstepOp`, `cstepOp_sound` |
| `Trjitt/Ir/SlotSpecSys.lean` | `memModel`: memory and plain logging calls, `stopsRun` |
| `Trjitt/Ir/SlotSpecHost.lean` | `builtinModel`, `hostModel`, `slotHandler`, `HostSyscalls`, `CpiFrame`, `cpiCallee` |
| `Trjitt/Sha256Congr.lean` | SHA-256 depends on the bytes it is given only; digests have 32 bytes |
| `Trjitt/Ir/JoinExplore.lean` | ordered worklist with merges, `run_good'`, `explore_good'` |
| `Trjitt/Ir/SlotSpecJoin.lean` | `joinState`, `joinState_sound` |
| `Trjitt/Ir/SlotSpecCert.lean` | `Certified`, `CallTable`, `Heads`, `covers`, `certPrefix`, `Pre`, `certified_sim`, `certified_confined` |
| `Trjitt/Ir/SlotSpecWorld.lean` | `packed`: packed programs as a machine of the certifier of 128-bit helpers |
| `Trjitt/Ir/SlotSpecCall.lean` | `sumUp`, `sumUp_sound`, `Finder`, `callTable`: those helpers in one step |
| `Trjitt/Ir/SlotSpecFacts.lean` | `SysUse`: system calls and callees of an envelope |
| `Trjitt/Ir/SlotSpecResume.lean` | `cleanRun`, `resumeState`, `snapshotResume_sound` |
| `Trjitt/Ir/SlotSpecCopy.lean` | `Prov`, `Copy`: which input byte an unknown byte is a copy of; `Copy.step` |
| `Trjitt/Ir/SlotSpecSkip.lean` | `sysSkip_sound`: system calls that go the same way for every matching call |
| `Trjitt/Ir/SlotSpecReentry.lean` | `skipRun`, `agree`, `reentry_run` |
| `Trjitt/Ir/SlotSpecBehind.lean` | `specializeBehind`: where to start, the entry code, `specializeBehind_sound` |
| `Trjitt/Ir/SlotSpecPhase.lean` | `glue`, `Origin`, `slotFollows`, `certPhases`: the check of a residual with phases |
| `Trjitt/Ir/SlotSpecPoor.lean`, `SlotSpecPhaseRun.lean`, `SlotSpecPhaseSound.lean`, `SlotSpecPhaseMain.lean` | its soundness: `sysSkip_poor`, `glue_sound`, `certPhases_accepted`, `phases_sound` |
| `Trjitt/Ir/SlotSpecPhaseHost.lean` | `slotHandler_phaseHost`: a host that meets the premises |
| `Trjitt/Ir/SlotSpecPlan.lean`, `SlotSpecPhaseBehind.lean` | the search for phases (untrusted); `specializePhases`, `checkPhased_sound` |
| `Trjitt/Ir/SlotSpecialize.lean` | `addressTaken`, `specialize`, `specializeResume`, `recertify`, the theorems above |
| `Trjitt/SlotSpecEnvelope.lean` | recorded envelopes: file format, replay handler, report |
| `Trjitt/SlotSpecBench.lean`, `Trjitt/SlotSpecMain.lean` | corpus driver, `--recorded` |
| `scripts/slot-spec-envelopes/mkenv.py` | envelope files from a recorded block |
| `Trjitt/CAbiExports.lean`, `ffi/lean_svm_jit_cabi.c`, `include/trjitt_host.h` | C ABI |
| `tests/slot_spec_conformance.c` | C-ABI conformance and timing, three envelopes; `--recorded` |
| `gpu/aco_jit/aco_runner.c` | `--spec-elf` / `--trjspec` bench mode, `--trjresume` included |
