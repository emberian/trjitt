# Proof-producing sBPF decompilation

## Static lifting

Build the executable once and give it an ELF. The output is a Lean module.
No transaction buffer or branch hints are needed.

```sh
lake build trjitt-decompile
.lake/build/bin/trjitt-decompile --lift corpus/mainnet/spl_token.so \
  --entry 225 --max-blocks 16 --ns TokenDispatch --out /tmp/TokenDispatch.lean
lake env lean /tmp/TokenDispatch.lean
```

[AutoLift](../Trjitt/Decompile/AutoLift.lean) accepts sBPF v0 through v3.
PCs count eight-byte slots. The default entry is the ELF entry. An interior
start splits the containing block. Omit `--out` for stdout, `--ns` for
`Lifted`, or `--max-blocks` to emit the whole static closure. The coverage
line on stderr compares the breadth-first selection with that closure.
Instruction counts exclude LDDW high words. Slot counts include them and
use the full text size as denominator.

Static discovery follows both branch arms, direct callees and call return
sites. It stops acyclic segments at joins, cyclic components, calls, syscalls
and exits. Indirect callees have no guessed target. An unresolved landing,
a destination outside the selection or a depleted visit bound transfers the
actual VM to the caller's boundary predicate.

* `TokenDispatch.checkElf elf` constructs an `ImageCert elf` by loading and
  verifying with `AgaveConfig.forElf`, then comparing each emitted word and
  decoded instruction with the relocated program. Only selected code is
  pinned. Off-path bytes and data can differ.
* `block_225` computes a predicate from the entry state, a join continuation
  `K` and a halt postcondition `Φ`. `arms_226` exposes the two conditional
  obligations. `block_225_wp` proves a bounded `WPK`. `block_225_wpn`
  adds the instruction bound for the continuation.
* `segment_225_wp` composes the acyclic region. `entry_wp` executes the
  entry block and up to `visits` more blocks, with a proof obligation
  `∀ t, K t → WP c.prog sys Φ t` at the boundary. The caller can use
  `WP.cut`, `WP.call` or `WP.loop_wf` there. CFG edges schedule work.
  Soundness follows from the checked fetches and reference steps.

## Certified programs and caller proofs

[TransferPaths](../Trjitt/Decompile/TransferPaths.lean) proves
`Token.TransferCertificate.scenario` for every three-account tag-3 input
satisfying [`Token.Input`](../Trjitt/Decompile/TransferSpec.lean), with at
least 168 instructions and 268 CU. The result covers owner, delegate,
multisig-shaped authority, zero-amount and native-account paths. VM exit
is `.ok` even for a rejected instruction. Register zero carries the exact
program error. The eight errors are invalid account data, incorrect
program ID, missing signature, uninitialized account, insufficient funds,
mint mismatch, owner mismatch and frozen account. The zero-amount delegate
path can update the allowance before a program-owner rejection. The theorem
describes that write. Token conservation additionally uses `Fits`.

[V3](../Trjitt/Decompile/V3.lean) exports a closed certificate for a
56-instruction vault. `v3Vault_elf_runFuel_all` covers every buffer length
with at least 47 CU, including the first inaccessible load on truncated
input. `v3Vault_wp` gives the caller a decision tree over initial bytes at
sizes of 10,384 or more. The tree determines the exact result code, cost
and writes. For `lean_proof_market.so`, `certifyMarket` pins the entry and
selected continuations. `market_short_runFuel` proves the zero-account,
empty-instruction rejection. `market_clock_wp` follows the static Clock
syscall at PC 30 through the load of the timestamp into r7 at PC 34.

[HigherOrderCF](../Trjitt/Decompile/HigherOrderCF.lean) distinguishes exact
termination from a caller running out of instruction fuel. `run_wp` gives
the continuation an extended symbolic world with the accumulated path
conditions. `plan_sound_wp` handles linked symbolic segments.
[TlvAlgebra.kyc_extensions_wp](../Trjitt/Decompile/TlvAlgebra.lean) carries
a disjoint spatial frame through the certified permanent-delegate transfer.
It preserves the mint's exact default-state and delegate records and allows
the caller to fold them in either order.

## Reproduce

```sh
lake build Trjitt.Decompile.Witness Trjitt.Decompile.Tlv Trjitt.Decompile.Hook
lake exe trjitt-decompile --check
.lake/build/bin/trjitt-decompile --emit > TransferReplay.lean
lake env lean TransferReplay.lean
```

The first command needs no corpus. The explicit `--check` also invokes
`--lift` and runs `lake env lean` on generated files for all four versions.
It needs `lean_proof_market.so` alongside the token images. The default
regression checks both `spl_token.so` and `spl_token_2022.so` in `corpus/mainnet`
against [the manifest](../corpus/mainnet.sha256), regenerates
[Transfer.lean](../Trjitt/Decompile/Transfer.lean) and
[Checked.lean](../Trjitt/Decompile/Checked.lean) byte for byte, and runs
the reference comparisons. `--emit-checked` prints the second module. ELF acceptance and file identity are executable
checks. Lean checks the proofs given the loader and verifier equations.
The legacy theorem applies to any verified image with the same entry and
required relocated words. Off-path bytes may differ.

## Legacy Transfer

In `Trjitt.Decompile.SplToken`, `certify elf` checks `parseElf`, v0, entry
225, `verifyProgram` and the 76 executed words. [Fetch](../Trjitt/Decompile/Fetch.lean)
proves nonzero opcodes cannot be skipped LDDW high slots. The elaborator
checks the decoder at each original PC. It composes exact reference edges,
dropping the branch condition when both successors are identical.

```lean
theorem Certificate.scenario {elf b : ByteArray} (c : Certificate elf)
    (h : transferGuard b)
    (sys : SyscallHandler) (cu : Int64) (fuel : Nat) (budget : 76 ≤ cu.toInt) :
    let vm := scenarioVm c.image c.prog b cu
    runFuel c.prog sys (fuel + 76) vm =
      .halt .ok ((transfer b 0x200001000).vm vm (cu - 76))
```

[OwnerInput.guard](../Trjitt/Decompile/Owner.lean) suffices for the guard.
The binary requires two 165-byte token accounts. The owner data length is
symbolic, with 355 taking a separate dispatch. [Layout.after_eq](../Trjitt/Decompile/Layout.lean)
connects the mask-and-add addressing to the cursor calculation shared by
both serializer passes. The argument starts one byte after the derived tag.
`OwnerInput.balances` gives the two generated writes at the derived offsets.
[Witness](../Trjitt/Decompile/Witness.lean) proves closed guard instances
for owner lengths 0 and 9 and both polarities of a zero-displacement jump.

The exit is PC 3798 with r0 zero, independent of the syscall handler.
`Certificate.effects` proves debit, credit, equal sum and the disjoint
[view](../Trjitt/Decompile/Memory.lean) frame. Natural-number credit
requires `Fits` because the machine adds modulo 2⁶⁴. The three accounts
exclude the mint. `transfer_supply` only frames an eight-byte word at a
disjoint mint + 36. The strict verifier defaults to gaps off.
`Certificate.runWithConfig` includes gapped stacks, with stack base plus
twice the physical size below or equal to the input base.

## Legacy TransferChecked

Mainnet transfers through the pinned SPL Token program use TransferChecked
(tag 12): source, mint, destination and owner, then the amount and the
mint's decimals. `#decompile transferChecked` lifts the owner path in 105
instructions from four segments: 225 to 303 (account checks and
dispatch), 5204 to 5216 (owner key, then the jump past the 355-byte
multisig dispatch), 5443 to 5454 (signer, positive amount, both balance
stores and the is-native check) and the exit at 3798.

The path reads the mint's key, decimals (data + 44) and initialized flag
(data + 45), and compares the key with the mint of both token accounts and
the decimals with the last instruction byte. It never writes the mint. It
writes the two balance words and one stack slot: at 279 it stores the
source balance to `sp - 2080` and reloads it at 5446. Eight-byte stack
accesses at a fixed displacement from `sp` are spills in the
[generator](../Trjitt/Decompile/Generate.lean): `StackPath` threads the
list of spills, a reload must read the latest spill to its slot, and the
result is a `StackReturns` that holds for every frame whose stack holds
the slots in its first frame and ends in that frame with the spills
applied (`pokes`).

```lean
theorem CheckedCertificate.scenario (c : CheckedCertificate elf)
    (h : transferCheckedGuard b)
    (sys : SyscallHandler) (cu : Int64) (fuel : Nat) (budget : 105 ≤ cu.toInt)
    (r2 : UInt64 := 0) :
    let vm := scenarioVm c.image c.prog b cu r2
    runFuel c.prog sys (fuel + 105) vm =
      .halt .ok ((transferChecked b 0x200001000 r2).vm
        (pokes vm 0x200001000 (transferCheckedSpills b 0x200001000 r2)) (cu - 105))
```

[CheckedInput.guard](../Trjitt/Decompile/CheckedInput.lean) suffices for
the guard. It requires four first references with lengths 165, 82, 165
and any owner length but 355, tag 12, an initialized source, destination
and mint, equal mint keys, the decimals byte equal to the mint's, the
owner key, a signer, no delegate tag, no is-native tag, a positive amount
and the funds. `CheckedInput.balances` gives the two writes at the derived
offsets, `transferChecked_untouched` the byte frame and
`transferChecked_conserves` the balance equations. `CheckedWitness.guards`
proves closed instances for owner lengths 0 and 9. A self-transfer
serializes the destination as a duplicate reference and leaves this path.

## Branches and loops

`Trjitt.Decompile.decompile elf` returns a dependent `Image elf`.
[Residual](../Trjitt/Decompile/Residual.lean) specializes the reference
instruction body before execution. [Components](../Trjitt/Decompile/Components.lean)
composes block suffixes and runs Tarjan's algorithm on the verifier's
intraprocedural CFG. Each cyclic SCC gets its own closure over
`Segment.iterate`. Joins select shared continuations. Calls may enter
helper blocks until the call depth returns. Instruction fuel, recursion
visits and signed CU are distinct.

```lean
theorem iterate_sound (inside : VmState → Bool) (body : Segment p) (sys : SyscallHandler)
    (stop : Stop) (n fuel : Nat) (s : VmState) :
    (iterate inside body.run sys stop n fuel s).resume p sys = runFuel p sys fuel s
```

Induction on visits proves this continuation equation even for early exits.
It does not guarantee progress. A segment may return unused fuel and a VM.
[Checkpoints](../Trjitt/Decompile/Checkpoints.lean) require actual arrival
at each requested PC and a final halt. The pinned Token-2022 image has 296
cyclic SCCs. The destination scan at 3681 reached 3722 in 37 steps for a
first-record hit and 91 with a preceding ImmutableOwner record. The latter
includes the back edge. [Found.sound](../Trjitt/Decompile/Tlv.lean) links
the returned pointer to the inductive first-record specification and the
remaining reference execution.

## Token-2022 TransferChecked

In `Trjitt.Decompile.Token2022`, `execute c b sys cu n` means
`runFuel c.prog sys n (scenarioVm c.loaded c.prog b cu)`.

```lean
theorem plain_sound (c : Image elf) (b : ByteArray) (sys : SyscallHandler)
    (cu : Int64) (n : Nat) (h : (plain c b sys cu n).toOption.isSome = true) :
    Effect b (credited b 0) 0 (execute c b sys cu n)

theorem withFee_sound (c : Image elf) (b : ByteArray) (sys : SyscallHandler)
    (cu : Int64) (n : Nat) (epoch : UInt64)
    (h : (withFee c b sys cu n epoch).toOption.isSome = true) :
    WithFeeEffect b epoch (execute c b sys cu n)
```

Both results identify the serialized mint and signing owner keys, tag 12,
successful exit, zero r0 and the entire final input. The deserializer stamps
four original lengths. The generated [updates](../Trjitt/Decompile/Settlement.lean)
then debit the source by the request and credit the destination by the
request less the fee. Their sum plus the fee equals the original sum. The
supplied mint's supply word is unchanged.

For the exact generated accounting formula, see
[`settle_correct`](../Trjitt/Decompile/Accounting.lean). It proves the
balance equations from bounds and matching pre-state fields for arbitrary
buffers. `stamp_inputs` proves that stamping preserves those fields.

The [fee case](../Trjitt/Decompile/Fee.lean) also increases the first
destination TransferFeeAmount by exactly
`min(maximum, (amount * basisPoints + 9999) / 10000)` using natural division.
The checker validates the live epoch and selected schedule, wide product,
rounding numerator, quotient inequalities, cap branch and TLV pointer.
These are execution checks at the arithmetic helper boundaries. The proof
does not establish the helpers for all possible arguments. The current
path requires a leading TransferFeeConfig and a positive fee. The tests
exercise both rounding and the maximum.

`#derive_update` generates the functions and proof-producing transformers
from relocated words plus live read and store annotations. The surrounding
checks require exact input frames across setup, lookup and cleanup. The
two success theorems do not prove that every well-formed input passes.

## Callee contracts

A syscall or CPI callee is the `SyscallHandler` parameter of the reference
semantics. [Contract](../Trjitt/Decompile/Contract.lean) states what a
callee may do in one invocation. `Meets sys hash pre eff ok` says that for
every state satisfying `pre`, the outcome, continuing or halting, differs
from the input only within `eff`: the physical bytes of a per-region
footprint, `r0` when `eff.result` holds, the return data when
`eff.returns` holds, and a CU meter that never increases. The PC, frames,
fault fields, read-only data, layout and the other registers are fixed.
`ok` constrains a continuing result further. `run_syscall` reduces the
syscall instruction to one handler call. `solanaBuiltinSyscallHandler c`,
for every syscall configuration `c` (the program's `AgaveConfig`, whether
pointers are alignment-checked, the input buffer's host address modulo 16),
meets exact contracts for `sol_log_`, `sol_memset_`, `sol_memcpy_`,
`sol_memmove_` and `sol_memcmp_` with the written bytes, `r0 = 0` and the
CU charge. `CpiContract sys hash W` covers an arbitrary CPI callee writing
inside `W`. The built-in handler aborts both invoke entry points without
effects, so it meets every CPI contract and never continues.

## Function summaries

A [Summary](../Trjitt/Decompile/Summary.lean) of an internal function is
one statement about every state at its entry inside some call: if `pre`
holds and the meter can pay for `bound` instructions, the callee returns
within the bound to the frame it was entered with (frames popped, r6 to
r10 restored from it) and `post` relates the entry and return states.
Nothing about the caller's frames, registers or memory is assumed beyond
`pre`. `Summary.call` is the call rule: at `callImm S.entry` with a
decoded target and room for one more frame, the caller continues at the
next PC with its own frames and r6 to r10 after at most `bound + 1`
instructions. Callee proofs use step lemmas on the entry state with a
given PC, charge, register record and memory, so they never inspect the
caller's frames; `Runs` threads store results and loaded words through a
straight-line proof.

The memory half of the frame rule is
[MemFrame.load_store_apart](../Trjitt/Decompile/MemFrame.lean): after a
successful store, a load whose virtual byte range is apart from the store's
returns what it returned before, for every `AgaveConfig`, including v0
stacks with frame gaps (apart virtual ranges in different frames map to
apart physical frames). Extended regions must be absent. `Writable` says a
store lands in a writable region; stores keep it and the layout.

[Multi3](../Trjitt/Decompile/Multi3.lean) summarizes compiler-builtins
`__multi3(ret, a_lo, a_hi, b_lo, b_hi)`, the 44 slots at PC 66264 of the
pinned Token-2022 image, called from 30 sites including the transfer fee
multiply at 46376. `Multi3.summary` holds for every program whose text
decodes to those slots and every syscall handler. Its precondition asks
that the two spill slots below the callee's frame pointer and the 16
result bytes be writable, apart from each other and free of address
wrap-around. Its postcondition gives the low and high words at `ret`, the
returned registers, an unchanged value for every load apart from the
result and the spill slots, and the layout. `low_high` proves the two
words are the low 128 bits of `(a_hi:a_lo) * (b_hi:b_lo)`.
`Multi3.certify` checks the slots and all 30 call sites in an ELF, and
`Certificate.call` applies the one summary at any of them; the regression
requires the certificate on the pinned image. The summary does not yet
replace the wide-product execution check in the fee path, which needs the
fee path's caller state at 46376.

## Symbolic execution

[SymExec](../Trjitt/Decompile/SymExec.lean) is a total function `Sym.run`
over symbolic states: registers and memory contents are expressions over
the serialized input bytes, while PCs, call frames and every address stay
concrete. A branch whose condition does not fold follows a hint (or an
oracle input) and records the condition it assumed. The run rejects unresolved addresses and indirect
targets, syscalls outside the context's supported keys and charges past
its compute budget. Instruction loads and stores dispatch as
`loadWithCfg` and `storeWithCfg`, including v0 stack frame gaps.

[SymStep](../Trjitt/Decompile/SymStep.lean) proves it once for every
program:

```lean
theorem run_sound (ha : Agrees cx p) (hv : ρ.ver = cx.ver) (hsys : SysOk cx.cfg sys)
    (hbud : (budget : Int) ≤ c0) :
    ∀ n σ s hints acc o h' conds, Rel cx ρ c0 σ s →
      run cx oracle stop budget n σ hints acc = .ok (o, h', conds) →
      (∀ x ∈ conds, x.holds ρ) →
      ∃ s', Rel cx ρ c0 o.st s' ∧ ∃ k, ∀ fuel, runFuel p sys (k + fuel) s =
        (match o with
          | .next _ => runFuel p sys fuel s'
          | .exit _ => .halt .ok s')
```

`Rel` relates the PC, registers, saved frames, the compute units (initial
budget less the charged units), every stack, heap and input byte (as the
evaluation of its symbolic cell under `ρ`) and the read-only bytes the
context names. `Agrees` says each instruction the context lists is the one
the verified program fetches. `SysOk cfg sys` asks that the copy and log
syscalls continue and meet `Contract.CopyOk` (with its frame) or
`Contract.LogOk` whenever the reference preconditions hold, slices
translated under `cfg`; `sys_ok_builtin c` proves this for
`solanaBuiltinSyscallHandler c` with `cfg = c.vm`.

`trjitt-decompile --sym` measures a run on the pinned Token-2022 image
with the example TransferChecked input, concrete and with the three amounts
symbolic.

### Universal static-precondition Token-2022 `TransferChecked`

[Token2022Cert](../Trjitt/Decompile/Token2022Cert.lean) discharges `Agrees`
and initial `Rel` against `AgaveConfig.forElf` (`version = .v0`, entry
`39404`, `enableStackFrameGaps = true`) for any ELF passing
`Token2022Static.certify`, and links two `SymPlan` segment instances cut at
the balance-settlement PC `31775` via `Sym.absStC_same` (`checkPlan2_sound`).
[Token2022AtaPaths](../Trjitt/Decompile/Token2022AtaPaths.lean) and
[Token2022KycPaths](../Trjitt/Decompile/Token2022KycPaths.lean) kernel-check
the symbolic runs, and [Token2022Static](../Trjitt/Decompile/Token2022Static.lean)
restates the recorded conditions over decoded `Token.Meta` and
`Token.Account` fields:

```lean
theorem Token2022Cert.transferChecked_ata170 {elf b : ByteArray} (c : Token2022Cert elf)
    (srcImm dstImm : Bool) (hpre : Ata170Pre srcImm dstImm b)
    {sc : SyscallCfg} (hvm : sc.vm = c.prog.cfg)
    (cu : Int64) (fuel : Nat) (hbud : (ataCu srcImm dstImm : Int) ≤ cu.toInt) :
    ∃ out,
      runFuel c.prog (solanaBuiltinSyscallHandler sc) (ataSteps srcImm dstImm + fuel)
        (scenarioVm c.image c.prog b cu) = .halt .ok out ∧
      out.getReg 0 = 0 ∧
      out.cu.toInt = cu.toInt - (ataCu srcImm dstImm : Int) ∧
      Token2022.Balances b out.mem.input.data (Token2022.fields b) 0 ∧
      out.mem.input.data = Token2022.credited b 0
```

* `transferChecked_plain165` (`StaticPlain165 b := Ata170Pre false false b`,
  `1651 + fuel` steps, `1791` CU) covers base 165-byte Token-2022 accounts
  with an 82-byte mint.
* `transferChecked_ata170_both` (`StaticAta170 b := Ata170Pre true true b`,
  `1891 + fuel` steps, `2031` CU) and `transferChecked_ata170` (`1771 + fuel`
  steps / `1911` CU when one endpoint is 170 bytes) cover mainnet 170-byte
  `ImmutableOwner` associated token accounts (`AccountType::Account = 2` at
  `+165` and `ExtensionType::ImmutableOwner = 7`, length `0`, at `+166..170`).
* `transferChecked_kyc_ata170` and `transferChecked_kyc_permanent_delegate`
  (`KycAta170Pre byPermDelegate b`, `2871 + fuel` steps / `3011` CU for
  `byPermDelegate = true`, `2863 + fuel` steps / `3003` CU for `false`) cover
  a 207-byte extended mint carrying `DefaultAccountState` (tag `6`, length
  `1`) and `PermanentDelegate` (tag `12`, length `32`) paired with two
  170-byte `ImmutableOwner` ATAs, proving on the relocated bytecode that the
  mint's permanent delegate transfers tokens out of `src` without the account
  owner's signature.
* `credited_untouched` proves the full byte frame outside the four 4-byte
  original-length header stamps and two 8-byte balance words, and
  `Token2022Static.Witnesses` provides closed pure-kernel witnesses for every
  precondition (checked against `corpus/mainnet/spl_token_2022.so` in
  `trjitt-decompile --check`).

An unbounded TLV scan over an arbitrary extension list still needs a symbolic
cursor loop rule through `iterate_sound`.
The syscall slice functions (`resolveReadSlice`, `blitGuestSliceFrom`,
`Contract.locate`, the executor's `readRegion` and `writeRegion`) translate
a stack slice by `MemRegion.sliceOffset`, the runtime's rule: on a gapped
stack a slice starting in a gap faults and any other is the contiguous
physical range after squeezing out the gaps below it. Instruction loads
and stores (`offsetOfGapped`) also fault when an access runs past the end
of its frame; the runtime (`solana-sbpf` `vm_to_host_buffer`, Firedancer
`fd_vm_mem_haddr`) does not, so the two agree on accesses within a frame.

## Transfer hooks and limits

[Hook.pending](../Trjitt/Decompile/Hook.lean) checks a zero-fee TransferChecked
prefix through the Rust CPI at PC 44340. `Site.invoke_eq` specifies
continuation with remaining fuel or abort at the call PC. `Pending.protected`
holds for every handler meeting `CpiContract sys invokeRust W`: the callee
may change any byte of `W`, return data and its program ID, set r0 and
spend CU. W must include all writable aliases. The two balances and the
supply survive the call, on both outcomes, only if `W` misses all 24 bytes.
A permitted overlap gives no such guarantee. The two outcomes
resume at the returned VM or halt with PC reset to the call site. No CPI privilege
check, rollback or subsequent write-back is inferred. With real PDA derivation
in `solanaBuiltinSyscallHandler`, the built-in handler derives the extra-account
meta list PDA and aborts directly at the CPI site (`PC 44340`); the regression
checks both the real PDA derivation and a stubbed address lookup across
continuing and aborting CPI outcomes. Its CPI entry is proved to meet
the CPI contract with an empty footprint, so `Pending.protected` applies.

[StepIndexedCpi](../Trjitt/Decompile/StepIndexedCpi.lean) uses the CU
charge before invocation to justify a strictly smaller index at reentry.
`foreign_ownership_wall` requires a CPI footprint contract, monotone
credits and a world invariant stable under those writes.
`hook_pending_balances` carries the three protected words to the final
outcome given callee and residual-program safety. The executable
`reentrant_depth2_witness` uses a separate modeled program with a CPI at
the same PC. Three invocations move balances from 600/400 to 570/430 and
preserve the private sentinel. It does not assert that the deployed runtime
permits arbitrary reentry.

Use `--emit ELF INPUT` for straight-line v0 paths with a serialized input.
For new static proofs, start with `--lift` and supply the domain invariants,
callee specifications and loop variants at the boundaries. Runtime account
authentication, transaction rollback and ledger commit remain separate.
