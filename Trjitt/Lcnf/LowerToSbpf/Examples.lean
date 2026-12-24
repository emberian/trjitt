import Trjitt.Lcnf.LowerToSbpf.Function
import Trjitt.Lcnf.LowerToSbpf.Encode

/-!
# Two example programs

`solanaVaultFun` (a deposit or withdrawal on a balance, with a `.zero` parameter, the linear memory
token, `casesTag`, `assertGuard` and a join point with mixed quantities) and `countdownLoopFun`
(a Fibonacci loop whose step swaps two registers), with checks on concrete inputs. `twelveAliveFun`
keeps twelve loaded values alive at once, more than there are registers, so that some live in the stack
frame.
-/

namespace Trjitt.Lcnf

open Trjitt.Sbpf

/-- A deposit or withdrawal on a balance held at `[r1]`.
    Parameters: `0` (`.zero`, an erased proof), `1` (`.one`, the memory token), `2` (`.many`, `r1`,
    the address of the 8-byte balance), `3` (`.many`, `r2`, `0` for deposit and `1` for
    withdrawal) and `4` (`.many`, `r3`, the amount). The join point `10` takes a `.zero`, a
    `.many`, a `.one` and a `.many` parameter, stores the new balance and returns the status.
    A deposit aborts with `0xE001` when the sum overflows, a withdrawal with `0xE002` when the
    balance is short, and any other operation with `0xDEAD`. -/
def solanaVaultFun : LcnfFun where
  name := "solana_vault_deposit_withdraw"
  params := [⟨0, .zero⟩, ⟨1, .one⟩, ⟨2, .many⟩, ⟨3, .many⟩, ⟨4, .many⟩]
  body :=
    .letVal ⟨90, .zero⟩ .erasedProof
      (.jpDecl 10 [⟨20, .zero⟩, ⟨21, .many⟩, ⟨22, .one⟩, ⟨23, .many⟩]
        (.letMemStore ⟨24, .one⟩ .b8 (.var 2) 0 (.var 21) (.var 22)
          (.ret (.var 23) (.var 24)))
        (.letMemLoad ⟨10, .many⟩ ⟨11, .one⟩ .b8 (.var 2) 0 (.var 1)
          (.casesTag (.var 3)
            [ (0,
                .letVal ⟨12, .many⟩ (.primOp .add64 (.var 10) (.var 4))
                  (.assertGuard .ge (.var 12) (.var 10) 0xE001 (.var 11)
                    (.jmp 10 [.erased, .var 12, .var 11, .var 12])))
            , (1,
                .assertGuard .ge (.var 10) (.var 4) 0xE002 (.var 11)
                  (.letVal ⟨13, .many⟩ (.primOp .sub64 (.var 10) (.var 4))
                    (.jmp 10 [.var 90, .var 13, .var 11, .var 13]))) ]
            (.abortWith 0xDEAD (.var 11)))))

/-- Fibonacci by a `jpLoop` whose parameters `(n, a, b)` step to `(n - 1, b, a + b)`, a move of
    two registers into each other, with a `.zero` and a `.one` parameter beside them. -/
def countdownLoopFun : LcnfFun where
  name := "lcnf_fib_loop"
  params := [⟨0, .zero⟩, ⟨1, .one⟩, ⟨2, .many⟩]
  body :=
    .jpLoop 1 [⟨10, .zero⟩, ⟨11, .many⟩, ⟨12, .many⟩, ⟨13, .many⟩, ⟨14, .one⟩]
      [.erased, .var 2, .litU64 0, .litU64 1, .var 1]
      (.ifCond .eq (.var 11) (.litU64 0)
        (.ret (.var 12) (.var 14))
        (.letVal ⟨15, .many⟩ (.primOp .sub64 (.var 11) (.litU64 1))
          (.letVal ⟨16, .many⟩ (.primOp .add64 (.var 12) (.var 13))
            (.jmp 1 [.erased, .var 15, .var 13, .var 16, .var 14]))))

/-- Guest memory whose 64-byte input region holds `initBalance` at offset `0`. -/
def mkVaultMem (initBalance : UInt64) : GuestMem :=
  let emptyReg (va : UInt64) (w : Bool) : MemRegion :=
    { vaddr := va, data := Trjitt.Sbpf.zeroByteArray 64, writable := w }
  let m0 : GuestMem :=
    { rodata := emptyReg 0x100000000 false
      stack  := emptyReg 0x200000000 true
      heap   := emptyReg 0x300000000 true
      input  := emptyReg 0x400000000 true }
  (m0.store .b8 0x400000000 initBalance).getD m0

/-- Both programs pass the checker and compile. -/
example :
    checkQttLinearFun solanaVaultFun = true ∧
    (compileLcnfToSbpf solanaVaultFun).isOk = true ∧
    checkQttLinearFun countdownLoopFun = true ∧
    (compileLcnfToSbpf countdownLoopFun).isOk = true := by
  decide

/-- The hypotheses of `compileLcnfToSbpf_sound` hold for a deposit of 250 on a balance of 1000:
    the compiled program halts with `r0 = 1250` and the balance stored as 1250. The source
    evaluates a withdrawal of 400 to 600, a withdrawal of 2000 to the abort `0xE002`, and the
    loop on 10 to `fib 10 = 55`. -/
example :
    (∃ sbpfProg, compileLcnfToSbpf solanaVaultFun = .ok sbpfProg ∧
      ∃ steps : Nat, steps ≤ (32 + 1) * sbpfProg.numSlots ∧ ∀ (sbpfFuel : Nat) (st0 : VmState),
        steps ≤ sbpfFuel → (steps : Int) ≤ st0.cu.toInt →
        st0.pc = sbpfProg.entryPc → st0.frames = #[] → 11 ≤ st0.regs.size →
        st0.mem = mkVaultMem 1000 →
        st0.getReg 1 = 0x400000000 → st0.getReg 2 = 0 → st0.getReg 3 = 250 →
        ∃ stOpt,
          Sbpf.runFuel sbpfProg defaultSyscallHandler sbpfFuel st0 = .halt .ok stOpt ∧
          stOpt.getReg 0 = 1250 ∧ stOpt.mem = mkVaultMem 1250) ∧
    evalLcnfFun 32 solanaVaultFun [0x400000000, 1, 400] (mkVaultMem 1000) =
      .ok 600 (mkVaultMem 600) ∧
    evalLcnfFun 32 solanaVaultFun [0x400000000, 1, 2000] (mkVaultMem 1000) =
      .abort 0xE002 (mkVaultMem 1000) ∧
    evalLcnfFun 64 countdownLoopFun [10] (mkVaultMem 0) = .ok 55 (mkVaultMem 0) := by
  have hcompV : ∃ p, compileLcnfToSbpf solanaVaultFun = .ok p := by
    cases hc : compileLcnfToSbpf solanaVaultFun with
    | ok p => exact ⟨p, rfl⟩
    | error _ =>
      have h : (compileLcnfToSbpf solanaVaultFun).isOk = true := by decide
      simp [hc, Except.isOk, Except.toBool] at h
  obtain ⟨pV, hpV⟩ := hcompV
  have hevDep : evalLcnfFun 32 solanaVaultFun [0x400000000, 0, 250] (mkVaultMem 1000) =
      .ok 1250 (mkVaultMem 1250) := by
    rfl
  obtain ⟨steps, hstepsLe, hOpt⟩ := compileLcnfToSbpf_sound solanaVaultFun pV hpV 32
    [0x400000000, 0, 250] (mkVaultMem 1000) 1250 (mkVaultMem 1250) hevDep
  refine ⟨⟨pV, hpV, steps, hstepsLe, fun sf st0 hf hcu hpc hfr hsz hmem hr1 hr2 hr3 => ?_⟩,
    by rfl, by rfl, by rfl⟩
  have hw : frameWords solanaVaultFun = 0 := frameWords_eq_zero (by decide +kernel)
  rw [hw] at hOpt
  refine hOpt sf st0 hf hcu hpc hfr hsz (frameReady_zero st0) hmem fun i hi => ?_
  match i with
  | 0 => exact hr1
  | 1 => exact hr2
  | 2 => exact hr3

/-- Loads twelve words of the input, then folds them from the last to the first, so that all twelve
    are alive together: `acc := acc * 31 + w[i]`. -/
def twelveAliveFun : LcnfFun where
  name := "twelve_alive"
  params := [⟨0, .one⟩, ⟨1, .many⟩]
  body := loads 12
where
  loads : Nat → LcnfCode
    | 0 => folds 12 (.litU64 7)
    | n + 1 =>
      .letMemLoad ⟨100 + n, .many⟩ ⟨200 + n, .one⟩ .b8 (.var 1) (Int16.ofNat (8 * n))
        (.var (if n = 11 then 0 else 201 + n)) (loads n)
  folds : Nat → LcnfArg → LcnfCode
    | 0, acc => .ret acc (.var 200)
    | n + 1, acc =>
      .letVal ⟨300 + n, .many⟩ (.primOp .mul64 acc (.litU64 31))
        (.letVal ⟨400 + n, .many⟩ (.primOp .add64 (.var (300 + n)) (.var (100 + n)))
          (folds n (.var (400 + n))))

-- It compiles, keeps words in the frame, and the run from a start state with a stack returns what the
-- evaluation returns on the memory without these words, which it leaves unchanged.
#guard
  let bytes := (List.range 96).foldl (fun (b : ByteArray) i => b.push (UInt8.ofNat (i * 37 + 11)))
    ByteArray.empty
  let m : GuestMem :=
    { rodata := ⟨0, ByteArray.empty, false⟩, stack := ⟨0x200000000, ⟨Array.replicate 4096 0⟩, true⟩
      heap := ⟨0x300000000, ByteArray.empty, true⟩, input := ⟨0x400000000, bytes, true⟩ }
  let k := frameWords twelveAliveFun
  match compileLcnfToSbpf twelveAliveFun with
  | .error _ => false
  | .ok p =>
    let st : VmState := { regs := #[0, 0x400000000, 0, 0, 0, 0, 0, 0, 0, 0, entryFp], pc := p.entryPc,
                          cu := 1000, frames := #[], mem := m }
    0 < k && k ≤ 6 &&
    match evalLcnfFun 100 twelveAliveFun [0x400000000] (frameMask k m),
        runFuel p defaultSyscallHandler 1000 st with
    | .ok v _, .halt c st' => c == ExitCode.ok && st'.getReg 0 == v &&
        (frameMask k st'.mem).stack.data == (frameMask k m).stack.data
    | _, _ => false

-- The encoded text of the programs passes `Sbpf.verifyProgram .v3`, which decodes the
-- instructions the compiler produced.
#guard
  [solanaVaultFun, countdownLoopFun, twelveAliveFun].all fun f =>
    match compileLcnfToSbpf f with
    | .ok prog =>
      match Sbpf.verifyProgram .v3 (encodeProgramText prog) 0 with
      | .ok prog' => prog'.insns == prog.insns
      | .error _ => false
    | .error _ => false

end Trjitt.Lcnf
