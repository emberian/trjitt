import Trjitt.Lcnf.LowerToSbpf.Sound
import Trjitt.Lcnf.LowerToSbpf.Encode

/-!
# Two example programs

`solanaVaultFun` (a deposit or withdrawal on a balance, with a `.zero` parameter, the linear memory
token, `casesTag`, `assertGuard` and a join point with mixed quantities) and `countdownLoopFun`
(a Fibonacci loop whose step swaps two registers), with checks on concrete inputs.
-/

namespace Trjitt.Lcnf

open Trjitt.Sbpf
open Trjitt.Lcnf.ParallelMoves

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
      ∃ steps : Nat, steps ≤ 32 * sbpfProg.numSlots ∧ ∀ (sbpfFuel : Nat) (st0 : VmState),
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
  refine hOpt sf st0 hf hcu hpc hfr hsz hmem fun i hi => ?_
  match i with
  | 0 => exact hr1
  | 1 => exact hr2
  | 2 => exact hr3

-- The encoded text of both programs passes `Sbpf.verifyProgram .v3`, which decodes the
-- instructions the compiler produced.
#guard
  [solanaVaultFun, countdownLoopFun].all fun f =>
    match compileLcnfToSbpf f with
    | .ok prog =>
      match Sbpf.verifyProgram .v3 (encodeProgramText prog) 0 with
      | .ok prog' => prog'.insns == prog.insns
      | .error _ => false
    | .error _ => false

end Trjitt.Lcnf
