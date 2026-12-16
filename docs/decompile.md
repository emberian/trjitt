# Proof-producing sBPF decompilation

The first certificate covers one complete successful tag-3 Transfer path in
`corpus/mainnet/spl_token.so` (v0, 12,826 slots, 107 relocations). It starts
at ELF entry PC 225 and ends at the top-level exit at PC 3798. The binary
is pinned by [the corpus manifest](../corpus/mainnet.sha256).

## Reproduce it

```sh
lake build Trjitt.Decompile.Owner
lake exe trjitt-decompile
.lake/build/bin/trjitt-decompile --emit > TransferReplay.lean
lake env lean TransferReplay.lean
```

The first command needs only the checked-in path bytes. The executable needs
the local corpus. It runs the relocator and strict verifier, checks the code
and input, and compares the generated function with reference execution on
the benchmark's serialized Transfer. The source goes from 1,000,000 to
750,000 and the destination from 5 to 250,005. It also checks short fuel,
short CU, a changed store offset and six inputs outside the path.

## Certificate

Import `Trjitt.Decompile.Owner`. In `Trjitt.Decompile.SplToken`,
`certify elf : Except String (Certificate elf)` checks the equations for
`Sbpf.parseElf` (including relocation), version, entry, `Sbpf.verifyProgram`
and all 76 relocated words used by the path. The kernel checks the following
theorem for **every** such certificate. Acceptance of the corpus file is an
executable check. The kernel does not evaluate the full ELF loader on an
embedded copy of the file.

```lean
theorem Certificate.scenario {elf b : ByteArray} (c : Certificate elf)
    (h : transferGuard b) (sys : SyscallHandler) (cu : Int64) (fuel : Nat)
    (budget : 76 ≤ cu.toInt) :
    let vm := scenarioVm c.image c.prog b cu
    runFuel c.prog sys (fuel + 76) vm =
      .halt .ok ((transfer b 0x200001000).vm vm (cu - 76))
```

`scenarioVm` is the benchmark initializer. `Certificate.run` also allows an
arbitrary initial stack pointer and frame with stack below the contiguous
input at `0x400000000`. Both start with no call frames, r1 pointing to input
and r0 and r2–r9 zero. The result fixes all registers (including r0 = 0),
PC, CU and memory, preserving fault fields and return data. Each of the 75
continuing steps and the exit is independent of the syscall handler.

[OwnerInput](../Trjitt/Decompile/Owner.lean) gives sufficient conditions
for the generated guard. These include two distinct serialized account
slots, initialized accounts with matching mint keys, a signing owner with
empty account data, no delegate, a non-native source and a positive,
funded amount. They describe bytes in the aligned ABI. Authenticity and
runtime validation of the accounts are outside this proof.

The generated memory expression is exposed by `transfer_data`. With
`amount b = readU64LE b 31361`, `src = 160` and `dst = 10664`, it is

```lean
write64 (write64 b src (readU64LE b src - amount b))
        dst (readU64LE b dst + amount b)
```

* `transfer_conserves` proves the natural-number debit, credit and equal
  sum. The guard supplies sufficient funds. `Fits b` additionally requires
  destination balance plus amount below 2⁶⁴ because the binary adds modulo
  2⁶⁴. `Certificate.effects` carries these conclusions through `runFuel`.
* `transfer_untouched` preserves every byte outside [160,168) and
  [10664,10672). `transfer_frame` preserves any disjoint [view](../Trjitt/Decompile/Memory.lean)
  whose predicate depends only on its owned bytes and buffer size.
* The three accounts are source, destination and authority. There is no
  mint account argument. `transfer_supply` preserves any supply word at
  mint + 36 whose full eight bytes are disjoint from both writes. No
  ledger-wide supply invariant or transaction commit is assumed or proved.

## How to extend it

`--emit ELF INPUT [ZERO_PC ...]` takes a v0 ELF and a serialized input.
It prints a Lean module with contiguous runs of relocated words in execution
order. A zero hint specializes a load and adds an equality to the guard.
For Transfer, PC 4281 loads the authority data length. The path is a
proposal. [The elaborator](../Trjitt/Decompile/Generate.lean) symbolically
executes the bytes, simplifies disjoint reads after writes, and emits
`Code`, `Guard`, a register and memory function, and a `_returns` theorem.
[Fetch](../Trjitt/Decompile/Fetch.lean) proves nonzero opcodes cannot be
skipped LDDW high slots. Each decode at its original PC and each edge
against `stepInsn` must check. [Path](../Trjitt/Decompile/Rules.lean)
composes edges with arbitrary residual fuel. The final rule discharges exit.

The generator handles byte and doubleword input loads/stores at fixed
offsets, selected 64-bit ALU and branch operations, and exit. Extend the
edge library and symbolic evaluator together, then instantiate the new
code predicate as in [SplToken](../Trjitt/Decompile/SplToken.lean).
Remaining Transfer paths include zero amounts, duplicate accounts,
delegates, multisig, native tokens, other layouts and errors. General
decompilation still needs branch joins, SCC discovery and inductive loop
certificates, dynamic addresses, calls, syscall and CPI effect contracts,
and generation for other sBPF versions.
