import Trjitt.Decompile.V3Image
import Trjitt.Decompile.HigherOrderCF

/-! The embedded vault and the mainnet proof market use the same strict
loader and symbolic executor. The vault is closed, the larger binary is
supplied at certificate construction time. -/
namespace Trjitt.Decompile.V3
open Sbpf MainnetBench SvmSyscalls Layout Sym Token HigherOrderCF

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

private theorem vault_verified :
    (match verifyProgramWithConfig .v3 vaultText 0 v3Cfg with
     | .ok p => !hasInternalCall p
     | .error _ => false) = true := by decide +kernel

private theorem vault_code : checkV3Code vaultText v3VaultCode := by decide +kernel
private theorem vault_ro : checkV3Ro vaultRo v3VaultRoTable := by decide +kernel

private theorem bytes_eq {a b : ByteArray} (h : a.data.toList = b.data.toList) : a = b := by
  cases a; cases b; simp_all

/-- Closed ELF certificate. Factoring the parse from the verifier prevents
recomputing ELF header fields for each byte of each instruction. -/
def v3VaultCert : V3Certificate v3VaultElf v3VaultCode v3VaultRoTable 0 40 false :=
  match hl : parseElf v3VaultElf with
  | .error _ => False.elim (by have h := vault_loaded; rw [hl] at h; cases h)
  | .ok img =>
    match hp : verifyProgramWithConfig .v3 vaultText 0 v3Cfg with
    | .error _ => False.elim (by have h := vault_verified; rw [hp] at h; cases h)
    | .ok p => by
      have h := vault_loaded
      rw [hl] at h
      simp only [vaultHeader, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨hv, he⟩, ht⟩, hr⟩, hro⟩, htx⟩ := h
      have er := bytes_eq hro
      have et := bytes_eq htx
      refine ⟨img, p, hl, hv, he, ht, hr, by rw [er]; rfl, ?_, ?_, ?_, ?_⟩
      · rw [v3Cfg_forElf hv, he, et, hv]; exact hp
      · have hvp := vault_verified
        rw [hp] at hvp
        simpa using hvp
      · rw [et]; exact vault_code
      · rw [er]; exact vault_ro

#trjitt_verify_axioms v3VaultCert

/-- Entry, the zero-account branch, the static Clock syscall and the short
instruction error epilogue of the relocated mainnet proof market. -/
def marketCode : Code := [
  (0, #[
    some (Insn.stx (MemWidth.b8) 10 1 (-152)),
    some (Insn.ldx (MemWidth.b8) 0 1 0),
    some (Insn.stx (MemWidth.b8) 10 0 (-176)),
    some (Insn.ldx (MemWidth.b8) 8 10 (-152)),
    some (Insn.alu64Imm (AluOp.add) 8 8),
    some (Insn.alu64Reg (AluOp.mov) 9 8),
    some (Insn.ldx (MemWidth.b8) 6 10 (-176)),
    some (Insn.jcc64Imm (JmpCond.eq) 6 6 0),
    some (Insn.alu64Reg (AluOp.mov) 1 9),
    some (Insn.callImm 765),
    some (Insn.alu64Reg (AluOp.mov) 1 0),
    some (Insn.alu64Imm (AluOp.add) 6 (-1)),
    some (Insn.alu64Reg (AluOp.mov) 9 1),
    some (Insn.ja (-7)),
    some (Insn.ldx (MemWidth.b8) 0 9 0),
    some (Insn.stx (MemWidth.b8) 10 0 (-168)),
    some (Insn.jcc64Imm (JmpCond.ge) 0 3 1),
    some (Insn.lddw 1 12884901888),
    none,
    some (Insn.ja 743),
    some (Insn.alu64Reg (AluOp.mov) 0 9),
    some (Insn.alu64Imm (AluOp.add) 0 8),
    some (Insn.stx (MemWidth.b8) 10 0 (-160)),
    some (Insn.alu64Reg (AluOp.mov) 6 0),
    some (Insn.ldx (MemWidth.b8) 5 10 (-168)),
    some (Insn.alu64Reg (AluOp.add) 6 5),
    some (Insn.ldx (MemWidth.b1) 0 9 8),
    some (Insn.stx (MemWidth.b8) 10 0 (-184)),
    some (Insn.alu64Reg (AluOp.mov) 1 10),
    some (Insn.alu64Imm (AluOp.add) 1 (-40)),
    some (Insn.callSyscall SYS_SOL_GET_CLOCK_SYSVAR),
    some (Insn.alu64Reg (AluOp.mov) 1 0),
    some (Insn.ldx (MemWidth.b8) 7 10 (-8)),
    some (Insn.ldx (MemWidth.b8) 1 10 (-152)),
    some (Insn.ldx (MemWidth.b1) 1 1 8),
    some (Insn.jcc64Imm (JmpCond.eq) 1 3 255)]),
  (763, #[some (Insn.alu64Reg (AluOp.mov) 0 1), some (Insn.exit)])]

abbrev MarketCert (elf : ByteArray) := V3Certificate elf marketCode [] 0 0 true

def certifyMarket (elf : ByteArray) : Except String (MarketCert elf) :=
  certifyV3 elf marketCode [] 0 0 true

#trjitt_verify_axioms certifyMarket
end Trjitt.Decompile.V3
