import Trjitt.Backend.X64SyscallHost
import Trjitt.Backend.X64StoreCallback

/-!
# The window tables, in both forms

`tbl_of_winTables`: the tables as rows of region metadata are the tables as twenty words.
`tblWords_of_mapped`: those words are the ones the context of a mapped guest memory gives.
-/

namespace Trjitt.Backend.X64MemBetween

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64HostOracle
open Trjitt.Backend.X64StoreFault Trjitt.Backend.X64Adequacy Trjitt.Backend.X64Rel
open Trjitt.Backend.X64OpSimCall

section Tables

variable {a : X64Abi} {ver : Version} {cfg : AgaveConfig} {vm : VmState} {m : ZellicX86.Memory}

/-- The words of the read and the write entry of a tag. -/
theorem entry_words (ver : Version) (cfg : AgaveConfig) (a : X64Abi) (vm : VmState) (tag : Nat) (ht : tag < 5) :
    (roEntry a ver cfg vm tag = (tblFinal a ver cfg vm (2 * tag), tblFinal a ver cfg vm (2 * tag + 1))) ∧
    (wrEntry a cfg vm tag = (tblFinal a ver cfg vm (10 + 2 * tag), tblFinal a ver cfg vm (10 + 2 * tag + 1))) := by
  have hc : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 := by omega
  unfold tblFinal tblWords tblOver roEntry wrEntry
  constructor <;> cases hl : ver.lowerRodataVaddr <;> cases hg : cfg.enableStackFrameGaps <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [upd, rodataTagOf, hl, hg, ctxWord]

/-- `winTables_of_tbl`, read backwards. -/
theorem tbl_of_winTables (hwf : AbiWf a) (h : WinTables a ver cfg vm m) : Tbl a (tblFinal a ver cfg vm) m := by
  have hD := hwf.stackRoom
  have w : ∀ (d j : Nat), d = 56 + 8 * j → rd64 m (tblWord a j) = load64 m (a.frameBase.add d) := by
    intro d j hd
    unfold X64Abi.frameBase tblWord
    rw [addr_add_add, hd]; rfl
  intro j hj
  rcases Nat.lt_or_ge j 10 with h1 | h1
  · obtain ⟨e, _⟩ := entry_words ver cfg a vm (j / 2) (by omega)
    obtain ⟨r1, r2⟩ := h.ro (j / 2) (by omega)
    rw [e] at r1 r2
    rcases Nat.mod_two_eq_zero_or_one j with hm | hm
    · rw [w (56 + 16 * (j / 2)) j (by omega), r1]; exact congrArg (tblFinal a ver cfg vm) (by omega : 2 * (j / 2) = j)
    · rw [w (56 + 16 * (j / 2) + 8) j (by omega), r2]; exact congrArg (tblFinal a ver cfg vm) (by omega : 2 * (j / 2) + 1 = j)
  · obtain ⟨_, e⟩ := entry_words ver cfg a vm ((j - 10) / 2) (by omega)
    obtain ⟨r1, r2⟩ := h.wr ((j - 10) / 2) (by omega)
    rw [e] at r1 r2
    rcases Nat.mod_two_eq_zero_or_one j with hm | hm
    · rw [w (136 + 16 * ((j - 10) / 2)) j (by omega), r1]; exact congrArg (tblFinal a ver cfg vm) (by omega : 10 + 2 * ((j - 10) / 2) = j)
    · rw [w (136 + 16 * ((j - 10) / 2) + 8) j (by omega), r2]; exact congrArg (tblFinal a ver cfg vm) (by omega : 10 + 2 * ((j - 10) / 2) + 1 = j)

/-- The context of a mapped guest memory holds the words the tables are made of. -/
theorem tblWords_of_mapped {feat : Features} {HL : HostLayout} {s : State} (hL : LayoutOf a HL)
    (h : GuestMapped ver feat (oracleEnv a) HL vm.mem s) :
    tblWords ver cfg (fun k => (oracleEnv a).field64 s.proc.mm.mem (8 * k)) = tblFinal a ver cfg vm := by
  obtain ⟨l1, l2, l3, l4⟩ := hL
  refine X64StoreFault.tblWords_congr ver cfg (fun k hk => ?_) (fun hl => ?_)
  · have hk' : k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 25 ∨ k = 26 ∨
        k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 := by omega
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (h.flat_ptr .rodata).trans l1
    · exact h.flat_len .rodata
    · exact (h.flat_ptr .stack).trans l2
    · exact h.flat_len .stack
    · exact (h.flat_ptr .heap).trans l3
    · exact h.flat_len .heap
    · exact (h.flat_ptr .input).trans l4
    · exact h.flat_len .input
    · exact (h.flat_wptr .stack (by decide)).trans l2
    · exact h.flat_wlen .stack (by decide)
    · exact (h.flat_wptr .heap (by decide)).trans l3
    · exact h.flat_wlen .heap (by decide)
    · exact (h.flat_wptr .input (by decide)).trans l4
    · exact h.flat_wlen .input (by decide)
  · have h1 := h.rodata_vaddr
    rw [hl] at h1
    exact h1

end Tables

#trjitt_verify_axioms tbl_of_winTables
#trjitt_verify_axioms tblWords_of_mapped

end Trjitt.Backend.X64MemBetween
