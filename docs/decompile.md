# From deployed bytecode to theorems

`trjitt-decompile` turns a deployed ELF file into Lean definitions, together with proofs that they do what the bytecode does. On top of that, [`Trjitt/Decompile`](../Trjitt/Decompile) has theorems about programs on mainnet: every way through SPL Token's `Transfer`, Token-2022 transfers with and without fees, a small vault. Nothing here trusts a decompiler. What it writes is checked against the reference interpreter, `Sbpf.runFuel`, instruction by instruction.

| Program | What is proved | For which inputs | Where |
| :--- | :--- | :--- | :--- |
| SPL Token `Transfer` | The outcome: success with both balances, or one of eight errors | Every three-account input of the stated layout, with at least 168 instructions and 268 units | [`TransferPaths`](../Trjitt/Decompile/TransferPaths.lean) |
| SPL Token `TransferChecked` | Both balances, every other byte unchanged, exact units | Transfers by the owner, for any length of the owner's data but 355 | [`Checked`](../Trjitt/Decompile/Checked.lean) |
| SPL Token `Transfer` and `TransferChecked`, on accounts | The accounts after the instruction and the exact units, from the accounts before it | Transfers by the owner: with or without a delegate, native accounts, amounts of zero | [`VerifiedTokenFastPath`](../Trjitt/Decompile/VerifiedTokenFastPath.lean) |
| Token-2022 `TransferChecked`, no fee | The same, with exact steps and units | Accounts of 165 or 170 bytes; a mint with a permanent delegate | [`Token2022Static`](../Trjitt/Decompile/Token2022Static.lean) |
| Token-2022 with a transfer fee | The fee, both balances and the amount withheld | One layout of the accounts, every amount and every rate up to 10,000 basis points; the scan for the extension on any layout | [`Token2022FullSpec`](../Trjitt/Decompile/Token2022FullSpec.lean) |
| A vault of 56 instructions (sBPF v3) | Result, cost and writes, as a decision tree over the input | Every input, with at least 47 units | [`V3`](../Trjitt/Decompile/V3.lean) |

These are statements about the bytecode under the reference semantics. That compiled code does the same is the subject of other theorems: [`ExportsProved.lean`](../Trjitt/ExportsProved.lean) says what the C interface returns for `Quick` and `Full` (`registries_export`) and what running it does on models of x86-64 and ARMv8-A (`image_x64`, `image_arm64`). Both kinds speak about `Sbpf.runFuel`, so they fit together.

- [Lifting a program](#lifting-a-program)
- [How a proof is put together](#how-a-proof-is-put-together): segments, loops, callees, functions, memory
- [Symbolic execution](#symbolic-execution)
- [SPL Token](#spl-token), [Token-2022](#token-2022), [transfer hooks](#transfer-hooks)
- [From one path to synthesized traces](#from-one-path-to-synthesized-traces)
- [Reproduce](#reproduce), [Limits](#limits)

## Lifting a program

Build the executable once and give it an ELF file. The output is a Lean module. No input buffer and no branch hints are needed.

```sh
lake build trjitt-decompile
.lake/build/bin/trjitt-decompile --lift corpus/mainnet/spl_token.so \
  --entry 225 --max-blocks 16 --ns TokenDispatch --out TokenDispatch.lean
lake env lean TokenDispatch.lean
```

[`AutoLift`](../Trjitt/Decompile/AutoLift.lean) accepts sBPF v0 to v3. Program counters count slots of eight bytes. The default entry is that of the ELF file; an entry in the middle of a block splits it. Without `--out` the module goes to standard output, `--ns` names its namespace (`Lifted`), and without `--max-blocks` everything reachable is lifted. A line on standard error compares what was lifted with what is reachable.

The lifter follows both sides of every branch, direct callees and the places calls return to. It cuts the code into segments without cycles, which end at joins, loops, calls, system calls and exits. It guesses no target for an indirect call. Where it stops, because a target is unknown or lies outside the selection, the machine state is handed to the caller's proof.

The module contains, for the example above:

- `TokenDispatch.checkElf elf` loads and verifies the file and compares each lifted instruction with the relocated program. Its result, `ImageCert elf`, is what the theorems ask for. Only the lifted code is pinned; other bytes may differ.
- `block_225` computes a precondition from the state at the entry, a continuation `K` at the join and a condition `Φ` on halts. `block_225_wp` proves it, `block_225_wpn` adds the number of instructions, and `arms_226` shows the two sides of the branch as separate obligations.
- `segment_225_wp` puts a segment together. `entry_wp` runs the entry block and up to `visits` more, and leaves the obligation `∀ t, K t → WP c.prog sys Φ t` where it stops. The rules `WP.cut`, `WP.call` and `WP.loop_wf` discharge such obligations.

## How a proof is put together

**Segments.** `Trjitt.Decompile.decompile elf` gives a program as a dependent value `Image elf`. [`Residual`](../Trjitt/Decompile/Residual.lean) specializes the interpreter's step to each instruction, and [`Components`](../Trjitt/Decompile/Components.lean) composes the steps and finds the loops with Tarjan's algorithm. Three measures are kept apart: instructions, visits of a loop, and compute units.

**Loops.** Each loop is iterated as a whole, and iterating agrees with the interpreter for every number of visits, also if it leaves early:

```lean
theorem iterate_sound (inside : VmState → Bool) (body : Segment p) (sys : SyscallHandler)
    (stop : Stop) (n fuel : Nat) (s : VmState) :
    (iterate inside body.run sys stop n fuel s).resume p sys = runFuel p sys fuel s
```

This does not say that a loop makes progress. [`Checkpoints`](../Trjitt/Decompile/Checkpoints.lean) asks for that where it is needed: that a run arrives at each named place and halts at the end. The pinned Token-2022 file has 296 loops.

**Fuel.** [`HigherOrderCF`](../Trjitt/Decompile/HigherOrderCF.lean) keeps apart a program that ends and a proof that ran out of instructions. `run_wp` gives a continuation the symbolic state with the conditions collected on the way, and `plan_sound_wp` links segments.

**System calls and callees.** A system call or a called program is the `SyscallHandler` parameter of the semantics. [`Contract`](../Trjitt/Decompile/Contract.lean) states what one call may do: `Meets sys hash pre eff ok` says that from every state that satisfies `pre` the outcome differs only within `eff`, that is, in the bytes of a footprint per region, in `r0` and the return data if `eff` allows it, and in a meter that never rises. The program counter, frames, layout and the other registers stay. The built-in handler (`solanaBuiltinSyscallHandler c`, for every configuration `c`) meets exact contracts for `sol_log_`, `sol_memset_`, `sol_memcpy_`, `sol_memmove_` and `sol_memcmp_`: the bytes written, `r0 = 0` and the charge. `CpiContract sys hash W` covers any called program that writes inside `W`. The built-in handler refuses both invoke calls without effects.

**Functions.** A [`Summary`](../Trjitt/Decompile/Summary.lean) of an internal function is one statement about every state at its entry: if `pre` holds and the meter covers `bound` instructions, the function returns within the bound to the frame it was called from, with `r6` to `r10` restored, and `post` relates the two states. It assumes nothing else about the caller. `Summary.call` applies it at a call. An example is [`Multi3`](../Trjitt/Decompile/Multi3.lean), the 128-bit multiplication of compiler-builtins, 44 slots that Token-2022 calls from 30 places. `Multi3.summary` holds for every program with those slots and every handler, and `low_high` says that the two result words are the low 128 bits of the product. It does not replace the execution check of the wide product in the fee proof yet.

**Memory.** [`MemFrame.load_store_apart`](../Trjitt/Decompile/MemFrame.lean): after a store, a load from addresses that the store did not touch returns what it did before, for every configuration, stacks with gaps between frames included. It asks that no further regions are mapped.

## Symbolic execution

[`SymExec`](../Trjitt/Decompile/SymExec.lean) is an executor as a total function, `Sym.run`. Registers and memory hold expressions over the bytes of the input; program counters, frames and every address stay concrete. A branch that is not decided follows a hint and records the condition it assumed. The run refuses addresses and indirect targets it cannot resolve, system calls it does not know, and charges beyond its budget.

[`SymStep`](../Trjitt/Decompile/SymStep.lean) proves it once, for every program:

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

`Rel` ties the symbolic state to a machine state under an assignment `ρ` of the unknown bytes: program counter, registers, frames, units, and every byte of stack, heap and input. `Agrees` says that the instructions are those of the verified program, `SysOk` that copies and logs keep their contracts, which `sys_ok_builtin` proves for the built-in handler. Nothing about the hints is trusted: conditions that do not hold are premises that fail.

## SPL Token

`TransferPaths` covers `Transfer` (tag 3) as a whole: transfers by the owner or a delegate, authorities shaped like a multisig, amounts of zero and native accounts. `Token.TransferCertificate.scenario` says which outcome each input has. The program ends with `ok` even when it rejects an instruction, and `r0` then holds the error: invalid account data, incorrect program, missing signature, uninitialized account, insufficient funds, mint mismatch, owner mismatch or frozen account. One detail the theorem shows: a delegate's transfer of zero can change the allowance before the program rejects the account's owner.

The transfer by the owner also has a direct statement, of 76 instructions:

```lean
theorem Certificate.scenario {elf b : ByteArray} (c : Certificate elf)
    (h : transferGuard b)
    (sys : SyscallHandler) (cu : Int64) (fuel : Nat) (budget : 76 ≤ cu.toInt) :
    let vm := scenarioVm c.image c.prog b cu
    runFuel c.prog sys (fuel + 76) vm =
      .halt .ok ((transfer b 0x200001000).vm vm (cu - 76))
```

[`OwnerInput.guard`](../Trjitt/Decompile/Owner.lean) gives the premise in terms of accounts. The token accounts have 165 bytes; the length of the owner's data is symbolic, except that 355 takes the way for multisigs. `Certificate.effects` has the debit, the credit, the equal sum and that no other byte of the input changes. Equal sums over natural numbers need `Fits`, because the machine adds modulo 2⁶⁴.

`TransferChecked` (tag 12) is what mainnet transfers use. It names the mint too, and the program compares the mint's address and its decimals. The proof follows 105 instructions in four segments:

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

It writes the two balances and one stack slot, which `pokes` accounts for, and never the mint. [`CheckedInput.guard`](../Trjitt/Decompile/CheckedInput.lean) gives the premise: four different accounts of the right lengths, initialized and of one mint, equal decimals, the owner's signature, no delegate, no native account, a positive amount and enough funds. `CheckedInput.balances`, `transferChecked_untouched` and `transferChecked_conserves` have the effects. A transfer to oneself is written differently in the input and takes another way.

Closed examples ([`Witness`](../Trjitt/Decompile/Witness.lean), `CheckedWitness`) show that the premises can be met.

### Transfers without the VM

A runtime that sees a transfer can move the tokens itself. It then has to agree with the program in every case it takes, down to the last unit. [`TokenKernel`](../Trjitt/Decompile/TokenKernel.lean) decides this: a function of some forty words of the accounts that returns the units of the instruction, or 0 to leave it to the VM. What an answer means is a theorem about transactions, not about buffers:

```lean
theorem transfer_instr {elf : ByteArray} (c : Certificate elf) {env : Env} {P : Program}
    (dep : Deployed c env P) (R : Real [S, D, A]) (hS : S.2.owner = splTokenProgramId)
    (hD : D.2.owner = splTokenProgramId) (hi : ix.size < 2 ^ 64) {cu : Int64} {keys : List Pubkey}
    (h : transferAnswer tx S D A ix ≠ 0) (fuel : (transferAnswer tx S D A ix).toNat ≤ env.fuel)
    (budget : ((transferAnswer tx S D A ix).toNat : Int) ≤ cu.toInt) :
    runInstr env tx cu ⟨splTokenProgramId, keys, ix⟩ [S, D, A] =
      .ok ([(S.1, debited S.2 (readU64LE ix 1)),
            (D.1, credited D.2 (S.2.data.get! 109 == 1) (readU64LE ix 1)), A],
          cu - Int64.ofInt (transferAnswer tx S D A ix).toNat)
```

`runInstr` serializes the accounts, runs the program with `Sbpf.runFuel`, reads the accounts back and makes the checks of the runtime. `Deployed` says that the program is the certified one, `Real` that no two accounts are the same and that keys have 32 bytes. `checked_instr` is the same for TransferChecked, and `transfer_exec` and `checked_exec` say it of the bank.

The proof has three parts. [`TransferOwner`](../Trjitt/Decompile/TransferOwner.lean) and [`CheckedOwner`](../Trjitt/Decompile/CheckedOwner.lean) decompile the ten paths that `Transfer` and `Checked` leave: a delegate that did not sign, native accounts, an amount of zero. [`RoundTrip`](../Trjitt/Decompile/RoundTrip.lean) shows for any program that an account comes out of the input buffer as it went in, unless a store touched its record. [`TokenGuards`](../Trjitt/Decompile/TokenGuards.lean) derives the premises of the twelve paths from the answer. `Witness.answers` has accounts for each path.

| | plain | delegate | native | both | zero | zero, delegate |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `Transfer` | 76 | 78 | 83 | 85 | 94 | 96 |
| `TransferChecked` | 105 | 107 | 112 | 114 | 122 | 124 |

[`trjitt_token.h`](../include/trjitt_token.h) is the function for C. It loads the words and calls the kernel as Lean compiled it, in 19 ns; the library exports it as `trjitt_token_transfer`. The loads are not proved. [`token_fast_path.c`](../tests/token_fast_path.c) runs random instructions on the compiled program and compares accounts and units for every answer.

Transfers by a delegate or a multisig, to oneself, with an authority that is one of the token accounts, and everything else about tokens run in the VM.

## Token-2022

**Without a fee.** [`Token2022Cert`](../Trjitt/Decompile/Token2022Cert.lean) connects two symbolic runs at the place where the balances are written, for any file that `Token2022Static.certify` accepts. The recorded conditions are restated as facts about decoded mints and accounts:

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

| Theorem | Accounts | Instructions | Units |
| :--- | :--- | ---: | ---: |
| `transferChecked_plain165` | Two accounts of 165 bytes | 1,651 | 1,791 |
| `transferChecked_ata170` | One of them with 170 bytes (`ImmutableOwner`) | 1,771 | 1,911 |
| `transferChecked_ata170_both` | Both with 170 bytes, as mainnet's associated accounts are | 1,891 | 2,031 |
| `transferChecked_kyc_ata170`, by the owner | A mint of 207 bytes with a default state and a permanent delegate | 2,863 | 3,003 |
| `transferChecked_kyc_permanent_delegate` | The same mint, by its permanent delegate | 2,871 | 3,011 |

The last row says of the deployed bytecode that a mint's permanent delegate can move tokens out of an account without its owner's signature. `credited_untouched` says that nothing else in the input changes, apart from four length stamps that the program's entry code writes. `Token2022Static.Witnesses` has an example for each premise. [`TlvAlgebra.kyc_extensions_wp`](../Trjitt/Decompile/TlvAlgebra.lean) carries facts about unrelated memory through the delegate's transfer.

**With a fee.** `Token2022FullSpec.withFee` proves the transfer from the entry of the program to its end on one layout of the accounts, with at least 3,500 units, and `fee_domain` constructs an input for every valid schedule and amount. The fee is `min(maximum, (amount * basisPoints + 9999) / 10000)`; the destination's withheld amount rises by it, and what the destination receives plus the fee is what the source loses. For other layouts, `findTransferFeeAmount` is about the scan over the destination's extensions, any number of them ([`TokenLoop`](../Trjitt/Decompile/TokenLoop.lean)), and `checkPayment` certifies a single payment.

The older theorems `plain_sound` and `withFee_sound` ([`Settlement`](../Trjitt/Decompile/Settlement.lean), [`Fee`](../Trjitt/Decompile/Fee.lean)) have the effects of a run as conclusion and the success of an executable check as premise. `settle_correct` ([`Accounting`](../Trjitt/Decompile/Accounting.lean)) proves the balance equations for arbitrary buffers.

## Other programs

[`V3`](../Trjitt/Decompile/V3.lean) has the vault of the first table: `v3Vault_elf_runFuel_all` covers every length of the input, a truncated one that faults at its first load included, and `v3Vault_wp` gives a caller the decision tree. For `lean_proof_market.so`, `market_short_runFuel` proves that an instruction without accounts and data is rejected, and `market_clock_wp` follows a static system call for the clock up to the load of the timestamp.

## Transfer hooks

[`Hook.pending`](../Trjitt/Decompile/Hook.lean) follows a transfer without a fee up to the call of the hook program. `Site.invoke_eq` says how it goes on: with the remaining instructions, or with an abort at the call. `Pending.protected`: for every handler that meets `CpiContract sys invokeRust W`, both balances and the supply survive the call if `W` misses their 24 bytes. If `W` contains one of them there is no such promise, and `W` has to include every address under which the callee can write.

[`StepIndexedCpi`](../Trjitt/Decompile/StepIndexedCpi.lean) treats programs that are entered again from inside a call. The units charged before a call make a smaller index for what happens in it. `foreign_ownership_wall` needs a footprint for the callee, a meter that only falls, and an invariant that such writes preserve; `hook_pending_balances` carries the three words to the end. `reentrant_depth2_witness` runs a separate modelled program through three nested calls. It does not say that Solana's runtime allows arbitrary reentry.

## From one path to synthesized traces

The theorems above are about one program and were written by hand, with the symbolic executor's help. The same idea, a run followed symbolically and conditions that say when it holds, also works without anybody writing a statement. Then it is a way to execute transactions. Three checkers in this directory do that. For each, Lean proves once that whatever the checker accepts is right, and what it accepts is made by code that nobody trusts.

| Checker | What it accepts | What acceptance means |
| :--- | :--- | :--- |
| `certifyFissionTape` (`FissionTape*.lean`) | A synthesized trace: one way through a whole transaction, with the calls between its programs | `certifyFissionTape_sound`: where its guards hold, the transaction ends with the accounts and units that the trace gives |
| `keep` (`TapeKeep.lean`) | The same for a program that calls no other, and sBPF code for it | `kept_sound`: so does the code, which the proved compiler translates |
| none: `synthesize` (`KindSynth.lean`) | Every merged trace graph that it makes, with loops and shared functions, and the sBPF code for it. `certifyKind` decides the same for a graph from elsewhere | `synthesized_sound`, `kept_kind_sound`; `undo_sound` takes the accounts back if the code gives up |

A trace recorded from one user's transaction holds for others: addresses are derived again when it runs (`derived_spec`), and it holds for every budget that covers it (`certifyFissionTape_budget`). [Split execution and dynamic trace synthesis](symbolic-pool-fission.md) has the whole picture and the measurements.

## Reproduce

```sh
lake build Trjitt.Decompile.Witness Trjitt.Decompile.Tlv Trjitt.Decompile.Hook
lake exe trjitt-decompile --check
.lake/build/bin/trjitt-decompile --emit > TransferReplay.lean
lake env lean TransferReplay.lean
```

The first command needs no program files. `--check` compares `spl_token.so` and `spl_token_2022.so` in `corpus/mainnet` with [the manifest](../corpus/mainnet.sha256), generates [`Transfer.lean`](../Trjitt/Decompile/Transfer.lean) and [`Checked.lean`](../Trjitt/Decompile/Checked.lean) again and compares them byte for byte, runs the comparisons with the interpreter, and runs `--lift` with `lake env lean` for all four versions. It also needs `lean_proof_market.so`. `--emit ELF INPUT` writes a module for a straight run of a v0 program on a given input, `--emit-checked` prints the second module, and `--sym` measures the symbolic executor on Token-2022.

For a proof about another program, start with `--lift`, and supply invariants, contracts of callees and loop variants where it stops.

## Limits

- That a file is accepted and is the pinned one is checked by running code. Lean checks the proofs, given that result.
- The statements are about one program on one input buffer. Who may sign for what, rolling a transaction back and writing accounts to the ledger are the runtime's work. No privilege check of a call between programs is inferred.
- A stack slice for a system call follows the runtime's rule on stacks with gaps. Loads and stores also fault when they cross the end of a frame. The runtime does not do that, so the two agree on accesses within a frame.
- The fee theorems from entry to exit hold for one layout of the accounts.
