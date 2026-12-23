# Per-slot partial evaluation

During one Solana slot most of what a program reads at entry does not change from call to
call: the entry registers, the zeroed stack and heap, `.rodata`, the slot's sysvars, and every
input byte that is not per-call data (account count, keys, owners, flags, mint and pool
headers, the instruction discriminator). `Trjitt.Ir.SlotSpecialize` partially evaluates a
program on that frozen part and returns a *residual* program that is exchangeable for the
original on every call that matches it. The exchange is a machine-checked theorem over the
`PackedIr` semantics. It starts from the program; [dynamic trace synthesis](symbolic-pool-fission.md)
starts from its runs.

Status. Three things were added in the second pass and each moved a measured number:

| | Pass 1 | Pass 2 |
|---|---|---|
| Token-2022 `TransferChecked`, plain mint: reachable slots pruned | 0% | 98.3%, and the call is proved to make no CPI |
| Anchor programs (synthetic input): reachable slots pruned | 0–0.3% | 92.9–98.6% |
| SPL Token `TransferChecked`, native ns/call vs unspecialized | 1.15–1.30× slower | prune-only 0.99–1.00×; snapshot resume 1.24–1.27× faster |

A third pass merges prefix paths where they meet again. The Token-2022 `TransferFeeConfig`
envelope goes from 47.6% to 96.8% of its reachable slots pruned, every path reaches program exit,
no indirect call is kept and `cpiFree` holds.

What is still not solved is listed under "What limits it today"; the largest item is resolving the
callee of a transfer hook.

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
permissions, no external regions, identical `.rodata`, and registers and stack, heap and input
bytes equal to the template wherever unmarked. Compute units are free.

```lean
theorem specializeProg_sound (M : SysModel) (env : SlotEnv) (P : PackedIrProg)
    (sys : SyscallHandler) (hM : M.Sound sys) (hsys : SyscallPcWf sys) (st : VmState)
    (hm : env.Matches st) (honce : EntryOnce P sys st env.template.pc) (fuel : Nat) :
    OutcomeObsEq (packedSemantics.runFuel (specializeProg M env P) sys fuel st)
      (packedSemantics.runFuel P sys fuel st)

theorem specializeProg_sound_callxFree ...   -- same conclusion; `honce` replaced by
    (hfree : (specialize M env P).callxFree = true)

theorem specializeResume_sound (M : SysModel) (env : SlotEnv) (P : PackedIrProg)
    (hclean : env.marks.Clean) (hok : (specializeResume M env P).ok = true)
    (sys : SyscallHandler) (hM : M.Sound sys) (hsys : SyscallPcWf sys) (st : VmState)
    (hm : env.Matches st)
    (hcu : ((specializeResume M env P).steps : Int) ≤ st.cu.toInt) (n : Nat) :
    OutcomeObsEq
      (packedSemantics.runFuel (specializeResume M env P).spec.prog sys n
        (resumeState st (specializeResume M env P).state (specializeResume M env P).steps))
      (packedSemantics.runFuel P sys ((specializeResume M env P).steps + n) st)

theorem envelope_independent (M : SysModel) (env : SlotEnv) (P : PackedIrProg) (D : UInt32 → Bool)
    (hfree : (specialize M env P).callxFree = true)
    (hscan : factScan D (specializeProg M env P) = true)
    (hMD : ∀ hash t T, D hash = true → M hash t T = none)
    (sys sys' : SyscallHandler) (hM : M.Sound sys) (hsys : SyscallPcWf sys)
    (hsys' : SyscallPcWf sys') (hsame : ∀ h, D h = false → sys' h = sys h)
    (st : VmState) (hm : env.Matches st) (fuel : Nat) :
    OutcomeObsEq (packedSemantics.runFuel P sys' fuel st) (packedSemantics.runFuel P sys fuel st)
```

`OutcomeObsEq` at every fuel means the same halt code, halt pc, remaining compute units, call
stack and memory, and the same `r0` on success, including wherever the fuel or the compute
budget runs out. All four depend on `propext`, `Classical.choice` and `Quot.sound` only; the
environment audit over the closure of these modules reports 30,034 declarations, 0 P0, 0
warnings.

- `specializeProg_sound`: the residual equals the original on matching calls. If the residual
  keeps an indirect call it lands indirect calls only at the template pc, and the theorem
  assumes the run never returns there (`EntryOnce`); with no kept indirect call
  (`callxFree`) matching the environment is the only premise.
- `specializeResume_sound`: a host may skip the first `steps` instructions of a matching call
  entirely and enter the residual at a later pc from a stored snapshot. The budget premise is
  one comparison (`cu ≥ steps`); a call with a smaller budget runs the ordinary program so
  that running out inside the skipped part is reported at its instruction.
- `envelope_independent`: a fact about the *original* program on one envelope. With
  `D = isCpiHash` it says the outcome of every matching call is independent of what a
  cross-program invocation would do: under this envelope the program is a leaf.

What is not proved: that a host context satisfies `Matches` (the host's obligation, stated in
`include/trjitt_host.h`); that a host's syscall callback satisfies `M.Sound` (proved for
`solanaBuiltinSyscallHandler`, see below); and nothing about the GPU pipeline, which consumes
the residual as untrusted input and is checked by output parity.

## How it works

1. **Prefix evaluation with marks.** `SlotSpec.cstepOp` executes the template one operation at
   a time while propagating marks, and refuses to step when control flow, an access address
   or fault behaviour could depend on a marked value. `cstepOp_sound` is the non-interference
   theorem.
2. **Syscall models.** A `SysModel` gives the effect of a syscall on the template and the
   marks. `SysModel.Sound M sys` says: whenever the real handler continues from a state
   related to the template, its result is related to the model's. A model may ignore every
   condition under which the handler halts (budget, overlap, alignment), because a halting
   call halts identically in the original and the residual. `builtinModel c` covers
   `sol_memcpy_`, `sol_memmove_`, `sol_memset_`, `sol_memcmp_` (over unmarked bytes), the three
   logging syscalls, and `sol_get_clock_sysvar` / `sol_get_rent_sysvar` from the slot's sysvar
   table; `builtinModel_sound` proves it against `solanaBuiltinSyscallHandler c`. A copy
   carries the source marks to the destination, so per-call bytes can flow through `memcpy`
   without stopping the prefix. Adding an intrinsic means writing its model and its `Sound`
   proof; the certificate and the theorems above do not change.
3. **Forking at per-call branches, merging where paths meet.** The relation between a call and
   the template ignores marked values, so at a conditional branch on per-call data both arms can
   be explored from the same template state with only the pc changed. This lets the evaluator run
   past "is the amount zero" and similar checks to the frozen-data decisions behind them. Paths
   are followed depth first while few are pending. From eight on they are ordered by program
   position (`JoinExplore`: call sites, loop iterations, reverse postorder), so that all paths
   into a point arrive before one leaves it, and paths waiting at one point are merged:
   `joinState` marks everything that is marked in either state or differs between them, and
   `joinState_sound` says the result covers every call either state covered. The order and the
   choice of pairs are heuristics; `JoinExplore.run_good` holds for any. Saved call frames carry
   marks too, so a call with per-call callee-saved registers no longer ends a path, and a division
   by a known non-zero divisor no longer counts as a possible fault.
4. **Kept set and residual.** The kept set is what is reachable from the leaves of the tree
   (pc plus return addresses). The residual has the layout of the input; slots on the prefix
   paths and in the kept set are unchanged, every other slot is `exit`. Branches are not
   rewritten (rewriting broke compare-and-branch fusion; `rewriteBranches` turns it back on).
5. **Certificate.** The analysis is untrusted. `certifyStatic` and `certPrefix` check its output
   and the theorems are about what they accept; a rejected candidate returns the input
   program.
6. **Snapshot resume.** While the template has touched no per-call value, every matching call
   is in exactly the template's state apart from its own input and budget.
   `snapshotResume_sound` turns that into "skip those steps". The skipped part is the
   syscall-free prefix that ends at call depth 0.

Every unchanged slot costs what it cost; nothing is re-attributed, so compute-unit accounting
and every out-of-compute boundary are identical by construction of the lockstep proof.

## Host C ABI

```c
int64_t trjitt_host_specialize_for_slot(...);     /* residual entered at the ordinary entry */
int64_t trjitt_host_specialize_resume(const uint8_t *code, uint64_t code_len,
        uint64_t entry_pc, uint32_t sbpf_ver, const TrjittHostConfig *cfg,
        const TrjittNativeCtx *template_ctx, const uint8_t *unknown_input_mask,
        uint32_t max_prefix_steps, uint32_t flags, TrjittSlotResumeInfo *info,
        uint8_t *stack_snapshot, uint8_t *heap_snapshot, TrjittHostProgram **out);
```

`TrjittSlotResumeInfo` carries `ok`, `skipped_steps`, `resume_pc`, the snapshot registers and
the envelope facts `cpi_free` and `syscall_free`. `TRJITT_SLOT_SPEC_STD_MEM_SYSCALLS` asserts
that the host's memory and logging syscalls have the standard effect when they return, which
enables the syscall model. Native code is produced from a residual only when it keeps no
indirect call; otherwise the unspecialized program is returned and `ok` is 0. The C path has
no way to pass the slot's sysvar table yet, so the sysvar model is inactive there.

## Measurements

x86-64 build host (i9-12900, loaded), `trjitt-slot-spec --iters 1000`. "Generic"
is what is statically reachable from the entry. Slots are instruction slots. An input byte is
unknown if it differs between two calls of the envelope, if a call writes it, or if it is a
lamports field.

### Pruning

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

Reading it.

- The SPL Token and Token-2022 rows are real, successful transfers (76 to 3,269 compute
  units). On the plain-mint Token-2022 envelope the whole remaining program is evaluated:
  every path of the prefix ends at program exit, the single `sol_invoke_signed_rust` site
  (the transfer-hook CPI) is pruned, and `cpiFree = true`, so `envelope_independent` applies.
- On the `TransferHook` mint the CPI site stays live, which is the correct answer; the callee
  is not resolved (see limits).
- On the fee mint the prefix forks 88 times and merges 83 times in 4,893 template steps. With
  64 forks and no merging it gave 27,200 steps, 65 leaves and a 32,506-slot residual. This is the
  driver's result, with the slot's sysvars given. Through the C ABI this envelope still returns
  `ok = 0`: the fee path calls `sol_get_clock_sysvar`, and the C path has no sysvar table.
- The six Anchor rows use a synthetic one-account input that the programs reject. They show
  that the evaluator now runs through the entrypoint's `memcpy`/`memcmp` calls; they are not
  swap measurements. Four of them stop at an indirect call, so their residual is not
  compiled natively and the "CPI call sites → 0" figure is not a leaf proof for them.

### Native code (x86-64) and latency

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

### GPU (Mesa RADV ACO, RX 6750 XT)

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

1. **A merge can lose a value a later step needs.** Two paths that hold different known values
   leave an unknown one; if it is then used as an address, the path ends there.
2. **The `TransferHook` path stops at a PDA derivation**, short of the CPI, so the hook program id
   is not resolved and no `(callee, readonly mask)` fact is exported for an active hook. This
   needs a model of `sol_try_find_program_address` (item 5).
3. **Snapshot resume covers only the syscall-free prefix at call depth 0** (3 steps on
   programs built with the standard Rust entrypoint). Extending it through modelled syscalls
   needs their exact compute-unit cost in the skipped total, and a native entry with a
   non-empty call stack.
4. **Residuals that keep an indirect call are not compiled natively**, and the native backend
   still miscompiles a landing set that is only the entry pc (`lean_proof_market.so`
   reproducer, reported).
5. **No model yet for** `sol_sha256`, `sol_create_program_address`,
   `sol_try_find_program_address`, `sol_get_sysvar`, `sol_log_pubkey`, return data.
6. **Envelope facts exported today are `cpi_free` and `syscall_free`.** Static CPI targets,
   read-only account masks and unobserved-balance masks are not computed.
7. **The Anchor envelopes are synthetic.** Real swap inputs were not available to the driver.
8. **`specialize` is linear in program size** (10–40 ms on 60k–250k slots), and `recertify`
   replays the whole prefix: 47 ms on the fee mint against 6.9 ms before merging (loaded host), of
   which most is comparing states. Prefixes with few forks do not pay for it (62 µs and 38 µs on SPL
   Token `Transfer`, two runs on the same loaded host).

## Reproduce

```sh
lake build trjitt-slot-spec libleansvm_jit
.lake/build/bin/trjitt-slot-spec --dir corpus/mainnet --iters 1000
.lake/build/bin/trjitt-slot-spec --only spl_token_2022.so --dump out/   # .trjspec / .trjresume
cc -std=c11 -O2 -Wall -Wextra -Iinclude tests/slot_spec_conformance.c -L.lake/build/lib \
   -Wl,-rpath,$PWD/.lake/build/lib -lleansvm_jit -o slot_spec_conformance && ./slot_spec_conformance
```

## Files

| File | Contents |
|---|---|
| `Trjitt/Ir/SlotSpecMem.lean` | `locate`, byte-level lemmas, `RegionRel` |
| `Trjitt/Ir/SlotSpecPrefix.lean` | `Marks`, `PrefixRel`, `SysModel`, `cstepOp`, `cstepOp_sound` |
| `Trjitt/Ir/SlotSpecSys.lean` | `builtinModel` and `builtinModel_sound` |
| `Trjitt/Ir/JoinExplore.lean` | ordered worklist with merges, `run_good`, `explore_good` |
| `Trjitt/Ir/SlotSpecJoin.lean` | `joinState`, `joinState_sound` |
| `Trjitt/Ir/SlotSpecCert.lean` | `Certified`, `certPrefix`, `certified_sim`, `certified_sim_warm` |
| `Trjitt/Ir/SlotSpecFacts.lean` | `factScan`, `syscall_independent` |
| `Trjitt/Ir/SlotSpecResume.lean` | `cleanRun`, `resumeState`, `snapshotResume_sound` |
| `Trjitt/Ir/SlotSpecialize.lean` | `specialize`, `specializeResume`, `recertify`, the theorems above |
| `Trjitt/SlotSpecBench.lean`, `Trjitt/SlotSpecMain.lean` | corpus driver |
| `Trjitt/CAbiExports.lean`, `ffi/lean_svm_jit_cabi.c`, `include/trjitt_host.h` | C ABI |
| `tests/slot_spec_conformance.c` | C-ABI conformance and timing, three envelopes |
| `gpu/aco_jit/aco_runner.c` | `--spec-elf` / `--trjspec` bench mode, `--trjresume` included |
