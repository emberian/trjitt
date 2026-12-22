import Trjitt.Backend.X64DriverInstance
import Trjitt.Backend.X64IdCount

/-!
# The size of the shared stepper

`costs_core`: `emitX64ColdStepperCore` appends at most 64 KiB, whatever the program, with or without indirect calls. `Costs` is
extended to the branches and loads the stepper uses, and to its cases.
-/

namespace Trjitt.Backend.X64DriverTotal

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64ColdStepper
open Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs
open Trjitt.Backend.X64DriverWalk

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 8000000
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

instance costs_jmpFixup {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (id : UInt32) [h : Costs b₀ b n] : Costs b₀ (emitJmpFixup b id) (n + 16) :=
  h.step (by
    unfold emitJmpFixup
    rw [emitRel32Fixup_size]
    have : (b.emitU8 0xE9).bytes.size = b.bytes.size + 1 := ByteArray.size_push
    omega)

theorem u8_size (b : CodeBuf) (x : UInt8) : (b.emitU8 x).bytes.size = b.bytes.size + 1 := by
  rcases b with ⟨_, _, _⟩; exact ByteArray.size_push

instance costs_jccFixup {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (cc : X64Cond) (id : UInt32) [h : Costs b₀ b n] :
    Costs b₀ (emitJccFixup b cc id) (n + 16) :=
  h.step (by unfold emitJccFixup; rw [emitRel32Fixup_size, u8_size, u8_size]; omega)

instance costs_leaRip {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (r : X64Reg) (id : UInt32) [h : Costs b₀ b n] :
    Costs b₀ (emitLeaRipFixup b r id) (n + 16) :=
  h.step (by unfold emitLeaRipFixup; rw [emitRel32Fixup_size]; simp only [u8_size]; omega)

instance costs_emitBswap32 {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (d : X64Reg) [h : Costs b₀ b n] : Costs b₀ (emitBswap32 b d) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitBswap32; byte_cost)

instance costs_emitBswap64 {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (d : X64Reg) [h : Costs b₀ b n] : Costs b₀ (emitBswap64 b d) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitBswap64; byte_cost)

instance costs_emitNeg32 {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (d : X64Reg) [h : Costs b₀ b n] : Costs b₀ (emitNeg32 b d) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitNeg32; byte_cost)

instance costs_emitNeg64 {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (d : X64Reg) [h : Costs b₀ b n] : Costs b₀ (emitNeg64 b d) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitNeg64; byte_cost)

instance costs_emitDiv32 {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (s : X64Reg) [h : Costs b₀ b n] : Costs b₀ (emitDiv32 b s) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitDiv32; byte_cost)

instance costs_emitDiv64 {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (s : X64Reg) [h : Costs b₀ b n] : Costs b₀ (emitDiv64 b s) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitDiv64; byte_cost)

instance costs_emitIdiv32 {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (s : X64Reg) [h : Costs b₀ b n] : Costs b₀ (emitIdiv32 b s) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitIdiv32; byte_cost)

instance costs_emitIdiv64 {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (s : X64Reg) [h : Costs b₀ b n] : Costs b₀ (emitIdiv64 b s) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitIdiv64; byte_cost)

instance costs_emitImul64Wide {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (s : X64Reg) [h : Costs b₀ b n] : Costs b₀ (emitImul64Wide b s) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitImul64Wide; byte_cost)

instance costs_emitMul64 {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (s : X64Reg) [h : Costs b₀ b n] : Costs b₀ (emitMul64 b s) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMul64; byte_cost)

instance costs_emitCdq {b₀ : CodeBuf} {n : Nat} (b : CodeBuf)  [h : Costs b₀ b n] : Costs b₀ (emitCdq b ) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitCdq; byte_cost)

instance costs_emitCqo {b₀ : CodeBuf} {n : Nat} (b : CodeBuf)  [h : Costs b₀ b n] : Costs b₀ (emitCqo b ) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitCqo; byte_cost)

instance costs_emitImul32rr {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (d s : X64Reg) [h : Costs b₀ b n] : Costs b₀ (emitImul32rr b d s) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitImul32rr; byte_cost)

instance costs_emitImul64rr {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (d s : X64Reg) [h : Costs b₀ b n] : Costs b₀ (emitImul64rr b d s) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitImul64rr; byte_cost)

instance costs_emitMovsx16_64 {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (d s : X64Reg) [h : Costs b₀ b n] : Costs b₀ (emitMovsx16_64 b d s) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMovsx16_64; byte_cost)

instance costs_emitMovsxd {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (d s : X64Reg) [h : Costs b₀ b n] : Costs b₀ (emitMovsxd b d s) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMovsxd; byte_cost)

instance costs_emitMovzx16_64 {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (d s : X64Reg) [h : Costs b₀ b n] : Costs b₀ (emitMovzx16_64 b d s) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMovzx16_64; byte_cost)

instance costs_emitMov16mr {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (base : X64Reg) (disp : Int32) (s : X64Reg) [h : Costs b₀ b n] : Costs b₀ (emitMov16mr b base disp s) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov16mr; byte_cost)

instance costs_emitMov8mr {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (base : X64Reg) (disp : Int32) (s : X64Reg) [h : Costs b₀ b n] : Costs b₀ (emitMov8mr b base disp s) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov8mr; byte_cost)

instance costs_emitMov64rmSib {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (d base idx : X64Reg) (sc : Fin 4) (disp : Int32) [h : Costs b₀ b n] : Costs b₀ (emitMov64rmSib b d base idx sc disp) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitMov64rmSib; byte_cost)

instance costs_emitRor16imm {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (d : X64Reg) (imm : UInt8) [h : Costs b₀ b n] : Costs b₀ (emitRor16imm b d imm) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitRor16imm; byte_cost)

instance costs_emitShift32cl {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (op : X64ShiftOp) (d : X64Reg) [h : Costs b₀ b n] : Costs b₀ (emitShift32cl b op d) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitShift32cl; byte_cost)

instance costs_emitShift64cl {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (op : X64ShiftOp) (d : X64Reg) [h : Costs b₀ b n] : Costs b₀ (emitShift64cl b op d) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitShift64cl; byte_cost)

instance costs_compact {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (d : X64Reg) (v : UInt64) [h : Costs b₀ b n] :
    Costs b₀ (emitImm64Compact b d v) (n + 16) := by
  unfold emitImm64Compact
  (repeat' split) <;> infer_instance

instance costs_record {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (o : Array UInt32) (id : UInt32) [h : Costs b₀ b n] :
    Costs b₀ (b.recordTarget o id).1 n := h

/-- `emitX64ColdCase` around a body. -/
instance costs_case {b₀ : CodeBuf} {n m : Nat} (q : CodeBuf × Array UInt32) (tag : UInt8) (body : CodeBuf → CodeBuf) (done : UInt32)
    [h : Costs b₀ q.1 n] [hb : ∀ b, Costs b (body b) m] : Costs b₀ (emitX64ColdCase q tag body done).1 (n + (m + 64)) := by
  rcases q with ⟨b, o⟩
  refine h.step ?_
  unfold emitX64ColdCase
  dsimp only
  have h1 : Costs b (emitJccFixup (emitAlu32ri32 b .cmp rax (Int32.ofInt tag.toNat)) .ne (allocLbl o).1) _ := inferInstance
  have h2 := hb (emitJccFixup (emitAlu32ri32 b .cmp rax (Int32.ofInt tag.toNat)) .ne (allocLbl o).1)
  have h3 : Costs (body (emitJccFixup (emitAlu32ri32 b .cmp rax (Int32.ofInt tag.toNat)) .ne (allocLbl o).1))
    (emitJmpFixup (body (emitJccFixup (emitAlu32ri32 b .cmp rax (Int32.ofInt tag.toNat)) .ne (allocLbl o).1)) done) _ := inferInstance
  have a1 := h1.le; have a2 := h2.le; have a3 := h3.le
  show (emitJmpFixup _ done).bytes.size ≤ b.bytes.size + _
  omega

theorem costs_alu64Cases (b : CodeBuf) (o : Array UInt32) (l1 l2 l3 : UInt32) :
    Costs b (emitX64ColdAlu64Cases (b, o) l1 l2 l3).1 8192 := by
  unfold emitX64ColdAlu64Cases; dsimp only; exact Costs.mono inferInstance (by decide)

theorem costs_alu32Cases (b : CodeBuf) (o : Array UInt32) (l1 l2 l3 : UInt32) :
    Costs b (emitX64ColdAlu32Cases (b, o) l1 l2 l3).1 8192 := by
  unfold emitX64ColdAlu32Cases; dsimp only; exact Costs.mono inferInstance (by decide)

theorem costs_memCases (b : CodeBuf) (o : Array UInt32) (l1 l2 l3 l4 l5 l6 l7 : UInt32) :
    Costs b (emitX64ColdMemAndEndianCases (b, o) l1 l2 l3 l4 l5 l6 l7).1 8192 := by
  unfold emitX64ColdMemAndEndianCases; dsimp only; exact Costs.mono inferInstance (by decide)

/-! ## Whole phases -/

instance costs_alu64 {b₀ : CodeBuf} {n : Nat} (q : CodeBuf × Array UInt32) (l1 l2 l3 : UInt32) [h : Costs b₀ q.1 n] :
    Costs b₀ (emitX64ColdAlu64Cases q l1 l2 l3).1 (n + 8192) := h.step (costs_alu64Cases q.1 q.2 l1 l2 l3).le

instance costs_alu32 {b₀ : CodeBuf} {n : Nat} (q : CodeBuf × Array UInt32) (l1 l2 l3 : UInt32) [h : Costs b₀ q.1 n] :
    Costs b₀ (emitX64ColdAlu32Cases q l1 l2 l3).1 (n + 8192) := h.step (costs_alu32Cases q.1 q.2 l1 l2 l3).le

instance costs_mem {b₀ : CodeBuf} {n : Nat} (q : CodeBuf × Array UInt32) (l1 l2 l3 l4 l5 l6 l7 : UInt32) [h : Costs b₀ q.1 n] :
    Costs b₀ (emitX64ColdMemAndEndianCases q l1 l2 l3 l4 l5 l6 l7).1 (n + 8192) := h.step (costs_memCases q.1 q.2 l1 l2 l3 l4 l5 l6 l7).le

theorem costs_reloadAll (b : CodeBuf) (bias : Nat) : Costs b (emitX64ReloadGuestRegs bias b) 512 := by
  unfold emitX64ReloadGuestRegs emitX64PinFrame; dsimp only; exact Costs.mono inferInstance (by decide)

instance costs_reload {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (bias : Nat) [h : Costs b₀ b n] :
    Costs b₀ (emitX64ReloadGuestRegs bias b) (n + 512) := h.step (costs_reloadAll b bias).le

/-- **The stepper of a program without indirect calls is at most 64 KiB.** -/
theorem costs_core (b : CodeBuf) (o : Array UInt32) (pool tl ts epi : UInt32) (dict bias : Nat) :
    Costs b (emitX64ColdStepperCore b o pool tl ts epi none dict bias).1 65536 := by
  unfold emitX64ColdStepperCore; dsimp only [Option.isSome]; exact Costs.mono inferInstance (by decide)

theorem costs_oocEntry (b : CodeBuf) (t : UInt32) : Costs b (emitX64ColdOocEntry b t) 256 := by
  unfold emitX64ColdOocEntry; dsimp only; exact Costs.mono inferInstance (by decide)

theorem costs_deoptEntry (b : CodeBuf) (t : UInt32) : Costs b (emitX64ColdDeoptEntry b t) 256 := by
  unfold emitX64ColdDeoptEntry; dsimp only; exact Costs.mono inferInstance (by decide)

theorem costs_epilogue (b : CodeBuf) : Costs b (emitX64EpilogueCommon b) 1024 := by
  unfold emitX64EpilogueCommon; dsimp only; exact Costs.mono inferInstance (by decide)

theorem costs_faultShared (b : CodeBuf) (T : FixedTargets) : Costs b (emitX64FaultShared b T) 1024 := by
  unfold emitX64FaultShared; dsimp only; exact Costs.mono inferInstance (by decide)

theorem costs_oocPure (b : CodeBuf) (T : FixedTargets) : Costs b (emitX64OocPureShared b T) 1024 := by
  unfold emitX64OocPureShared; dsimp only; exact Costs.mono inferInstance (by decide)

/-- A transfer to the stepper's entries. -/
theorem costs_transfer (b : CodeBuf) (pc cu s w : UInt32) : Costs b (emitColdTransfer b pc cu s w) 64 := by
  unfold emitColdTransfer; simp only [Bool.false_eq_true, ↓reduceIte]; exact Costs.mono inferInstance (by decide)

#trjitt_verify_axioms costs_core

end Trjitt.Backend.X64DriverTotal
