# Per-slot partial evaluation

During one Solana slot most of what a program reads at entry does not change from call to
call: the entry registers, the zeroed stack and heap, `.rodata`, and every input byte that is
not per-call data (account count, keys, owners, flags, mint and pool headers, the instruction
discriminator). `Trjitt.Ir.SlotSpecialize` partially evaluates a program on that frozen part
and returns a *residual* program that is exchangeable for the original on every call that
matches it. The exchange is a machine-checked theorem over the `PackedIr` semantics, not a
tested optimization.

Status in one paragraph. The specializer, its soundness proof, a C-ABI entry point, a CLI
driver and a GPU input path exist and run on the mainnet corpus. On SPL Token the residual
keeps about 4% of the reachable slots and the native code shrinks from 376 KB to about 19 KB
with identical outputs and compute units, but the residual native code runs about 15% slower
per call than the unspecialized code. On Token-2022 and the Anchor programs the residual is
certified but prunes nothing, because the ahead-of-time evaluation stops at the first memory
syscall (`sol_memcpy_`, `sol_memcmp_`); modelling those is the next step and is not done.

## The guarantee

A slot environment is a concrete *template* state plus *marks* on the registers and bytes
that vary per call:

```lean
structure SlotEnv where
  template : VmState
  marks    : Marks      -- one marker per register and per stack, heap and input byte
  maxSteps : Nat := 4096

def SlotEnv.Matches (env : SlotEnv) (st : VmState) : Prop :=
  PrefixRel env.marks st env.template
```

`Matches` says: same pc and call stack as the template, same region base addresses, lengths
and write permissions, no external regions, identical `.rodata`, and registers and stack,
heap and input bytes equal to the template wherever unmarked. Compute units are free.

```lean
theorem specializeProg_sound (env : SlotEnv) (P : PackedIrProg) (sys : SyscallHandler)
    (hsys : SyscallPcWf sys) (st : VmState) (hm : env.Matches st)
    (honce : EntryOnce P sys st env.template.pc) (fuel : Nat) :
    OutcomeObsEq (packedSemantics.runFuel (specializeProg env P) sys fuel st)
      (packedSemantics.runFuel P sys fuel st)

theorem specializeProg_sound_callxFree (env : SlotEnv) (P : PackedIrProg) (sys : SyscallHandler)
    (hsys : SyscallPcWf sys) (st : VmState) (hm : env.Matches st)
    (hfree : (specialize env P).callxFree = true) (fuel : Nat) :
    OutcomeObsEq (packedSemantics.runFuel (specializeProg env P) sys fuel st)
      (packedSemantics.runFuel P sys fuel st)
```

`OutcomeObsEq` at every `fuel` means the same halt code, halt pc, remaining compute units,
call stack and memory, and the same `r0` on success, including at every point where the fuel
or the compute budget runs out. Both theorems depend on `propext`, `Classical.choice` and
`Quot.sound` only.

The two theorems differ in one premise.

- When no indirect call (`callx`) is reachable after the evaluated prefix
  (`callxFree = true`), matching the environment is the only premise. The residual keeps the
  landing set of the input program.
- Otherwise the residual lands indirect calls only at the template pc and executes every other
  indirect target from the unmodified raw text, and the theorem additionally assumes
  `EntryOnce`: the original run never stops at the template pc again after its first step.
  For the entry pc this says the entrypoint is entered once, by the host. It is not checkable
  in O(1) at entry; a host that uses this mode must make a `callx` into the entry leave the
  specialized code.

What is not proved: that a host context satisfies `Matches` (that is the host's obligation,
stated in `include/trjitt_host.h`), and nothing about the GPU pipeline, which consumes the
residual as untrusted input and is checked by output parity only.

## How it works

1. **Prefix evaluation.** `SlotSpec.cstepOp` executes the template one canonical sBPF
   operation at a time while propagating marks. It refuses to step when the operation's
   control flow, access address or fault behaviour could depend on a marked value, at a
   syscall, at an indirect call and at program exit. `cstepOp_sound` is the non-interference
   theorem: every state related to the template takes the same step in the real semantics and
   stays related. Loops are followed concretely, so the entrypoint's account loop does not
   lose the instruction-data pointer the way a one-state-per-pc analysis does.
2. **Kept set.** The slots reachable from the end of the prefix (current pc plus every return
   address on the call stack) under the static successor relation.
3. **Residual.** Same layout, slot for slot. A conditional branch that the prefix always
   resolved the same way, and that is not in the kept set, becomes `ja` to that target. A slot
   that is neither on the prefix path nor kept becomes a one-unit no-op. Kept slots are
   untouched.
4. **Certificate.** The analysis that proposes the residual is untrusted. `certifyStatic` and
   `certPrefix` check the candidate, and the theorems are about what they accept: every slot
   of the input is the lift of its raw instruction; the residual is empty exactly where the
   input is; the kept set is closed and unmodified; replaying the prefix, the residual slot at
   each visited pc is the original slot or a branch replaced by the jump the template takes;
   the prefix ends inside the kept set. If certification fails the specializer returns the
   input program and says so in `SpecResult.certified`.

### Compute units

Every rewritten slot is a single slot that debits exactly one unit and moves to the same pc as
the instruction it replaces. The proof is a lockstep simulation in which the two runs have
*identical* states after every step, so there is no block-level cost to re-attribute and every
out-of-compute boundary falls on the same instruction.

### Per-slot cost

`specialize` is linear in program size and runs once per call envelope. A new slot with the
same envelope does not need a new residual: `recertify` replays only the prefix against the
existing residual (`recertify_sound_callxFree`, `recertify_sound`), and the compiled code is
reused. If re-certification rejects, the envelope changed shape and the program is
specialized again.

## Host C ABI

```c
int64_t trjitt_host_specialize_for_slot(const uint8_t *code, uint64_t code_len,
                                        uint64_t entry_pc, uint32_t sbpf_ver,
                                        const TrjittHostConfig *cfg,
                                        const TrjittNativeCtx *template_ctx,
                                        const uint8_t *unknown_input_mask,
                                        uint32_t max_prefix_steps,
                                        TrjittSlotSpecInfo *info,
                                        TrjittHostProgram **out);
```

`template_ctx` is a context prepared as for `trjitt_host_exec` on a representative call;
`unknown_input_mask` marks the per-call input bytes. The result runs through the full verified
pipeline and the native emitter. Native code is produced from the residual only in the
`callxFree` mode; otherwise the unspecialized program is compiled and `info->certified` is 0.
The reason is a limitation of the native backend found during this work: a program whose
landing set is only the entry pc is compiled to wrong x86-64 code even though its `PackedIr`
semantics is unchanged (reproducer: `lean_proof_market.so`, any input; the variant returns
after 18 compute units instead of 197).

## Measurements

x86-64 build host (i9-12900), `trjitt-slot-spec --iters 2000`, full optimizer preset.
"Generic" is what is statically reachable from the entry in the unspecialized program. Slots
are instruction slots: a two-slot `lddw` counts once (SPL Token has 12,826 raw slots and
12,061 instructions). An
envelope is a set of calls with the same accounts and instruction shape; an input byte is
unknown if it differs between two calls, if a call writes it, or if it is a lamports field.

| Program / envelope | Prefix steps | Branches decided | Slots generic → residual | Blocks generic → residual | Native code bytes | Compile ms | Prefix ends at |
|---|---:|---:|---:|---:|---:|---:|---|
| SPL Token `Transfer` | 35 | 13 | 11,928 → 413 (96.5% pruned) | 3,268 → 184 | 376,036 → 19,238 | 21.6 → 7.0 | branch on per-call data |
| SPL Token `TransferChecked` | 46 | 16 | 11,928 → 449 (96.2%) | 3,268 → 197 | 376,036 → 20,242 | 20.9 → 7.1 | branch on per-call data |
| Token-2022 `TransferChecked` + `TransferFeeConfig` | 256 | 0 | 62,070 → 62,070 (0%) | 14,452 → 14,452 | not generated | | `sol_memcpy_` |
| Token-2022 `TransferChecked` | 256 | 0 | 62,070 → 62,070 (0%) | 14,452 → 14,452 | not generated | | `sol_memcpy_` |
| Orca Whirlpool, 1 account, swap discriminator | 267 | 20 | 144,151 → 143,705 (0.3%) | 25,193 → 25,099 | not generated | | `sol_memcmp_` |
| Raydium CPMM, same input shape | 359 | 0 | 77,789 → 77,789 (0%) | 14,423 → 14,423 | not generated | | `sol_memcpy_` |
| Meteora DLMM, same input shape | 359 | 0 | 217,169 → 217,169 (0%) | 37,981 → 37,981 | not generated | | `sol_memcpy_` |
| Pump.fun, same input shape | 364 | 0 | 214,299 → 214,299 (0%) | 33,565 → 33,565 | not generated | | `sol_memcmp_` |
| Lean Proof Market, same input shape | 36 | 1 | 3,454 → 3,452 (0.1%) | 878 → 877 | 88,194 → 88,146 | 6.7 → 6.6 | `sol_get_clock_sysvar` |
| Jupiter v6, same input shape | 47 | 9 | 246,185 → 48 | 36,092 → 15 | 6,032,358 → 5,906 | 434 → 153 | program exit |

How to read this table.

- The two SPL Token rows are real successful transfers (76 and 105 compute units) and are the
  result that shows the method working.
- The Token-2022 rows are real successful transfers (3,269 and 1,790 compute units) on which
  specialization currently achieves nothing: the prefix stops at the first `sol_memcpy_`, two
  calls deep, before any dispatch has been left behind.
- The remaining rows use a synthetic one-account input that every program rejects. They
  exercise the pipeline on large programs and show where the prefix stops; they are not swap
  measurements. The Jupiter row is the residual of an instruction that fails after 48 units,
  which is why it is tiny.
- "Not generated" means the residual keeps an indirect call, so only the `PackedIr` residual
  exists (see Host C ABI).

Latency, same host:

| | SPL Token | Token-2022 | Jupiter v6 (258,139 slots) |
|---|---:|---:|---:|
| `specialize`, once per envelope | 1.1 ms | 8.8–10.8 ms | 20.8 ms |
| `recertify`, once per slot | 3.0 µs | 31–44 µs | 6.2 µs |

Checks run for every row, all passing: outcome parity between original and residual in the
`PackedIr` semantics on every call of the envelope; parity at a spread of compute budgets from
0 to one past the full cost (16 to 472 budgets per envelope), which is the out-of-compute
boundary test; and, where native code exists, identical exit code, compute units, `r0`, input,
stack and heap between native residual and native original, and between native original and
the reference interpreter. One control per envelope flips a frozen instruction-data byte: on
SPL Token the original and the residual then differ, which confirms the residual really is
specialized on that byte; on the other programs they agree, which confirms that nothing was
specialized on it.

Native execution time got worse, not better. Through the public C ABI
(`tests/slot_spec_conformance.c`, SPL Token `TransferChecked`, 105 compute units, best of
5 × 20,000 interleaved, buffers restored before each call) the specialized program took 1.15
to 1.30 times as long as the unspecialized one in six runs on a loaded host (for example
61.2 → 77.0, 74.1 → 87.1 and 115.0 → 132.7 ns per call). The same harness measures two
identical Token-2022 programs within 0.94–1.07 of each other, so the SPL Token gap is not
noise. The cause is not established. Reducing the landing set before specializing did not
change it. The untested suspects are the optimizer's compare-and-branch fusion, which no
longer sees a branch where one was rewritten to `ja`, and block layout. What specialization
buys today on the CPU is code size (95% smaller) and compile time (about 3× faster), at a cost
in per-call time.

That test also covers every compute budget from 0 to one past the full cost (107 budgets for
SPL Token, 3,542 for Token-2022) with zero mismatches, and eight calls per envelope with
identical exit code, compute units, `r0`, halt pc, input, stack and heap.

### GPU (Mesa RADV ACO, RX 6750 XT)

The residual reaches the GPU transpiler (`gpu/aco_jit`) as a `.trjspec` file written by
`trjitt-slot-spec --dump`: a patch list (pc plus replacement 8-byte slot for every decided
branch) and a hot-pc bitmap (prefix path plus kept set). `aco_runner --spec-elf <so>
--spec-inputs <dir> --trjspec <file>` applies the patches to the relocated text, re-decodes the
Tier-0 table, passes the bitmap as `hot_pc_bitmap`, and compares against the unpatched program.
Pruned slots are never patched; if one is reached the runner's cold path executes it from the
text.

Two controls pass on the RX 6750 XT with 4,096 captured lanes: a spec with no patches and an
all-ones bitmap produces outputs identical to the baseline, and a spec whose bitmap contains
only the entry slot also produces identical outputs through the cold path (at 0.75× the
speed), so pruning cannot change results.

Real SPL Token residuals, 4,096 and 16,384 lanes, median of 5 rounds with the two
configurations alternating on one allocation. "Static" is the transpiler's own reachability
from the entry (no bitmap). "Profile" is what the runner compiles today: the slots a two-call
host profile executed. "Residual" is the patched text with the residual's bitmap.

| Envelope | Configuration | Hot insns | Superblocks | Shader code bytes | Pipeline create | VGPRs | Throughput vs profile |
|---|---|---:|---:|---:|---:|---:|---:|
| `Transfer` | static | 2,048 (cap) | 793 | 516,184 | 15.3 s | 80 | not timed |
| | profile | 76 | 6 | 17,508 | 172 ms | 64 | 1.00 |
| | residual | 413 | 190 | 94,268 | 1,424 ms | 80 | 0.66 / 0.72 |
| | residual bitmap, no patches | 413 | 185 | 92,220 | 1,251 ms | 80 | 0.67 / 0.78 |
| `TransferChecked` | static | 2,048 (cap) | 793 | 516,184 | 34.2 s | 80 | not timed |
| | profile | 105 | 5 | 20,872 | 218 ms | 64 | 1.00 |
| | residual | 449 | 202 | 101,884 | 873 ms | 80 | 0.66 / 0.65 |
| | residual bitmap, no patches | 449 | 192 | 98,628 | 1,327 ms | 80 | 0.68 / 0.66 |

Throughput is at 4,096 / 16,384 lanes, without the in-shader cold interpreter; with it the
ratios are 0.62–0.77. In absolute terms `Transfer` at 16,384 lanes runs at 514 M calls/s for
the profile shader and 368 M calls/s for the residual. Outputs are identical in every
configuration: 0 of 4,096 lanes differ from the host reference or from the baseline in status,
remaining compute units, `r0`, return length or account bytes.

What this says.

- Against static reachability the residual is a large improvement: a quarter of the
  superblocks, a fifth of the code, pipeline creation in about a second instead of 15–34 s,
  and no spilled registers (the static shader spills 10). The static shader's 2,048-instruction
  budget does not even cover the transfer path, so every lane finishes in the cold interpreter.
- Against the profile the runner already uses, the residual is worse: five times the code and
  0.62–0.77 of the throughput. The residual keeps everything that *can* run after the prefix,
  including error arms; a profile keeps only what *did* run. The residual's bitmap is a sound
  superset (a pruned slot is provably never reached on a matching call), the profile is a
  guess that falls back to the cold path when wrong.
- The `ja` patches themselves cost about 3% of code and 0–6% of throughput on this emitter,
  because a patched branch ends a superblock where the original did not.

So today the residual is the right GPU input when no profile exists or when falling out of the
hot shader is unacceptable, and it is not a throughput win over a good profile. Intersecting
the two (profile for the hot set, residual bitmap as the proof of which slots can never be
needed) is untested.

## What limits it today

0. **The residual native code is slower per call** on the one program where specialization
   bites (see Measurements). Finding the cause comes before any throughput claim.
1. **Syscalls end the prefix.** The theorem quantifies over an arbitrary syscall handler, so
   the evaluator cannot step through `sol_memcpy_`, `sol_memcmp_`, `sol_memset_` or logging.
   Programs built with the standard Rust entrypoint reach one of these within a few hundred
   instructions. Stepping through them needs a hypothesis that the handler agrees with a
   memory-syscall model on the template, and non-interference proofs for those models over
   marked byte ranges. This is the change that would move the Token-2022 and Anchor rows.
2. **The native backend needs the standard landing set.** Residuals that keep an indirect call
   are sound at the `PackedIr` level but are not compiled natively.
3. **No prefix elision.** The residual still executes the evaluated prefix (as straight-line
   code with decided branches). Starting a call directly at the end of the prefix from a
   stored snapshot is not implemented and not proved; the evaluator already produces the state
   that such a snapshot would hold.
4. **`specialize` is linear in program size** (about 80 ns per slot here). The certificate
   decodes every slot twice; comparing raw tags would roughly halve it.
5. **Envelopes for the DeFi programs are synthetic.** Real swap inputs for Whirlpool and
   Jupiter were not available to this driver.

## Reproduce

```sh
lake build trjitt-slot-spec libleansvm_jit
.lake/build/bin/trjitt-slot-spec --dir corpus/mainnet --iters 2000          # table above
.lake/build/bin/trjitt-slot-spec --only spl_token.so --dump out/            # + .trjspec for the GPU path
cc -std=c11 -O2 -Wall -Wextra -Iinclude tests/slot_spec_conformance.c -L.lake/build/lib \
   -Wl,-rpath,$PWD/.lake/build/lib -lleansvm_jit -o slot_spec_conformance && ./slot_spec_conformance
```

`trjitt slot-spec` is the same driver once the umbrella executable builds.

## Files

| File | Contents |
|---|---|
| `Trjitt/Ir/SlotSpecMem.lean` | `locate`, byte-level lemmas, `RegionRel` |
| `Trjitt/Ir/SlotSpecPrefix.lean` | `Marks`, `PrefixRel`, `cstepOp`, `cstepOp_sound`, in-place twins |
| `Trjitt/Ir/SlotSpecCert.lean` | `Certified`, `certPrefix`, `certified_sim`, `certified_sim_warm` |
| `Trjitt/Ir/SlotSpecialize.lean` | `SlotEnv`, `specialize`, `recertify`, soundness theorems |
| `Trjitt/SlotSpecBench.lean`, `Trjitt/SlotSpecMain.lean` | corpus driver |
| `Trjitt/CAbiExports.lean`, `ffi/lean_svm_jit_cabi.c`, `include/trjitt_host.h` | `trjitt_host_specialize_for_slot` |
| `tests/slot_spec_conformance.c` | C-ABI conformance and timing |
| `gpu/aco_jit/aco_runner.c` | `--spec-elf` / `--trjspec` bench mode |
