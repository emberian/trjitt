import Trjitt.Backend.X64DriverItems
import Trjitt.Backend.X64CallHalt
import Trjitt.Backend.X64WinProbeLayout

/-!
# The way out of a compiled program

`testedEpi_compiled`: in the image of a compiled program the meter test stands in front of the exit of a guest without units, and that in
front of the epilogue, as `epilogueTested_haltRel` and `oocExit_haltRel` read them. In front of it, how the encoders look as lists of items.
-/

namespace Trjitt.Backend.X64ColdOoc
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64HostOracle (rd64 rd32 span_add_toNat)
open Trjitt.Backend.X64StoreFault
open Trjitt.Backend.X64Adequacy
open Trjitt.Backend.X64Rel
open Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64SliceSim (X64Ext X64At emittedAt_final)
open Trjitt.Backend.X64LayoutProofs
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-! ## The emitted code as items -/

theorem codeBuf_ext {a b : CodeBuf} (h1 : a.bytes = b.bytes) (h2 : a.pcOffs = b.pcOffs)
    (h3 : a.fixupData = b.fixupData) : a = b := by
  rcases a with ⟨_, _, _⟩; rcases b with ⟨_, _, _⟩; subst h1 h2 h3; rfl

/-- An encoder with known bytes is `emitX64List` of them. -/
theorem as_list {b b' : CodeBuf} {bs : List Byte}
    (h1 : b'.bytes = CodeBuf.pushBytes b.bytes (bs.map byteToU8)) (h2 : b'.pcOffs = b.pcOffs)
    (h3 : b'.fixupData = b.fixupData) : b' = emitX64List b bs :=
  codeBuf_ext (h1.trans (emitX64List_bytes b bs).symm)
    (h2.trans (by rcases b with ⟨_, _, _⟩; rfl)) (h3.trans (by rcases b with ⟨_, _, _⟩; rfl))

section Encoders
variable (b : CodeBuf)

theorem l_alu64rr (op : X64AluOp) (d s : X64Reg) :
    emitAlu64rr b op d s = emitX64List b (alu64rr op d s) := by
  rcases b with ⟨_, _, _⟩; exact as_list (emitAlu64rr_bytes _ op d s) rfl rfl

theorem l_alu32rr (op : X64AluOp) (d s : X64Reg) :
    emitAlu32rr b op d s = emitX64List b (alu32rr op d s) := by
  rcases b with ⟨_, _, _⟩; exact as_list (emitAlu32rr_bytes _ op d s) rfl rfl

theorem l_mov32ri (d : X64Reg) (i : UInt32) :
    emitMov32ri b d i = emitX64List b (Trjitt.Emit.X64Encoder.mov32ri d i) := by
  rcases b with ⟨_, _, _⟩; exact as_list (emitMov32ri_bytes _ d i) rfl rfl

end Encoders

theorem jmp_as_list (b : CodeBuf) (t : UInt32) :
    emitJmpFixup b t = emitItem b (.rel [0xE9#8] t) := by
  change (b.emitU8 0xE9).emitRel32Fixup t fixupKindRel32 = _
  change _ = (emitX64List b [0xE9#8]).emitRel32Fixup t fixupKindRel32
  congr 1

theorem u32_ext (v : UInt32) : v.toBitVec.setWidth 64 = BitVec.ofNat 64 v.toNat := by
  apply BitVec.eq_of_toNat_eq
  have : v.toBitVec.toNat < 2 ^ 32 := v.toBitVec.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; rfl

theorem setWidth_round (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp only [BitVec.toNat_setWidth]
  omega

/-! ## In a compiled program -/

section Compiled

variable {ir : PackedIrProg} {plan : MachPlan}

theorem emitItems_append (b : CodeBuf) (xs ys : List Item) :
    emitItems b (xs ++ ys) = emitItems (emitItems b xs) ys := by
  simp only [emitItems, List.foldl_append]

theorem epilogueTest_emits (b : CodeBuf) (epi : UInt32) : X64OpSimCall.Emits b (emitEpilogueTest b epi) (epilogueTestItems epi) := by
  unfold emitEpilogueTest epilogueTestItems; exact Emits.via rfl

theorem oocExit_emits (b : CodeBuf) : X64OpSimCall.Emits b (emitOocExit b) oocExitItems := by
  unfold emitOocExit oocExitItems; exact Emits.via rfl

/-- **The way out of every compiled program**: the meter test, the exit of a guest without units, the epilogue. -/
theorem testedEpi_compiled (h : DriverFits ir plan) :
    TestedEpiAt (compileX64 ir plan).code (land ir plan) (ir.numSlots + 20).toUInt32 (ir.numSlots + 5).toUInt32
      (ir.numSlots + 0).toUInt32 (sOocPure ir (drvInp plan)).cb := by
  have L20 := compiled_epilogueTested h
  have L5 := compiled_oocPureShared h
  have L0 := compiled_epilogue h
  have wf := wf_compiled h
  have c5 : (sTested ir (drvInp plan)).cb = emitEpilogueTest (sOverrun ir (drvInp plan)).cb (drvTargets ir (drvInp plan)).epilogueCommon := by
    unfold sTested testedPhase; rw [X64LayoutProofs.withCb_cb, markTargetHere_cb]
  have c0 : (sOocPure ir (drvInp plan)).cb = emitOocExit (sTested ir (drvInp plan)).cb := by
    unfold sOocPure oocPurePhase; rw [X64LayoutProofs.withCb_cb, markTargetHere_cb]
  obtain ⟨i1, o1⟩ := X64WinProbeLayout.seg (offs := (compileX64CodeBuf ir plan).2) (ptid := (mkFixedTargets ir.numSlots).pcTable)
    (epilogueTest_emits (sOverrun ir (drvInp plan)).cb (drvTargets ir (drvInp plan)).epilogueCommon) L20.wf wf L20.ext
    fun opc t ht => by
      simp only [epilogueTestItems, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, Item.rel.injEq] at ht
      rw [ht.2]
      have e : (drvTargets ir (drvInp plan)).epilogueCommon.toNat = ir.numSlots + 0 :=
        fixed_toNat ir (drvInp plan) (fixedIds_lt h) (k := 0) (by decide)
      rw [e]
      exact ⟨L0.lt, L0.valid.1⟩
  obtain ⟨i2, o2⟩ := X64WinProbeLayout.seg (offs := (compileX64CodeBuf ir plan).2) (ptid := (mkFixedTargets ir.numSlots).pcTable)
    (oocExit_emits (sTested ir (drvInp plan)).cb) L5.wf wf L5.ext
    fun opc t ht => by simp [oocExitItems] at ht
  have f20 : land ir plan (ir.numSlots + 20).toUInt32 = x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
      (sOverrun ir (drvInp plan)).cb.bytes.size := by
    rw [land_fixed h (by decide)]; unfold finalAt; rw [L20.offset]
  have f5 : land ir plan (ir.numSlots + 5).toUInt32 = x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
      (sTested ir (drvInp plan)).cb.bytes.size := by
    rw [land_fixed h (by decide)]; unfold finalAt; rw [L5.offset]
  have f0 : land ir plan (ir.numSlots + 0).toUInt32 = x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
      (sOocPure ir (drvInp plan)).cb.bytes.size := by
    rw [land_fixed h (by decide)]; unfold finalAt; rw [L0.offset]
  exact {
    testItems := by rw [f20]; exact i1
    oocOff := by rw [f5, f20, c5]; exact o1
    oocItems := by rw [f5]; exact i2
    epiOff := by rw [f0, f5, c0]; exact o2
    epiAt := epilogueAt_compiled h
    epiIn := by rw [land_fixed h (by decide)]; exact L0.inside
    testedIn := by rw [land_fixed h (by decide)]; exact L20.inside
    oocIn := by rw [land_fixed h (by decide)]; exact L5.inside }

end Compiled

#trjitt_verify_axioms testedEpi_compiled

end Trjitt.Backend.X64ColdOoc
