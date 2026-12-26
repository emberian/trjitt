import Trjitt.Backend.X64CallLink
import Trjitt.Backend.X64LazyWidthSteps

/-!
# The call, return and fault code of the emitter, as item lists

`Em` reads an emitter chain structurally and computes the item list it appends. For each piece of
code the call theorems run, the `Emits` fact about the production emitter that writes it.
-/

namespace Trjitt.Backend.X64OpSimCall

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64ColdStepper
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64HostOracle (rd64 rd32 span_add_toNat)
open Trjitt.Backend.X64StoreFault
open Trjitt.Backend.X64Adequacy
open Trjitt.Backend.X64Rel
open Trjitt.Backend.X64CallKit
open Trjitt.Backend.Arm64SliceSim (stepPackedIr_hot)
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites Trjitt.Backend.X64OpSimTrap

/-- `Emits`, with the item list computed from the emitter chain. -/
class Em (b b' : CodeBuf) (is : outParam (List Item)) : Prop where
  out : Emits b b' is

theorem Emits.via {b b' : CodeBuf} {is ys : List Item} [h : Em b b' is] (e : is = ys) :
    Emits b b' ys := e ▸ h.out

instance em_refl (b : CodeBuf) : Em b b [] := ⟨Emits.refl b⟩
instance em_emitMov64rm {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (d s : X64Reg) (o : Int32) :
    Em b (emitMov64rm b1 d s o) (xs ++ [.ins (mov64rm d s o)]) := ⟨h.out.ins (emitMov64rm_bytes b1 d s o) rfl⟩
instance em_emitMov64mr {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (s : X64Reg) (o : Int32) (r : X64Reg) :
    Em b (emitMov64mr b1 s o r) (xs ++ [.ins (mov64mr s o r)]) := ⟨h.out.ins (emitMov64mr_bytes b1 s o r) rfl⟩
instance em_emitPush64 {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r : X64Reg) :
    Em b (emitPush64 b1 r) (xs ++ [.ins (Trjitt.Emit.X64Encoder.push64 r)]) := ⟨h.out.ins (emitPush64_bytes b1 r) rfl⟩
instance em_emitPop64 {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r : X64Reg) :
    Em b (emitPop64 b1 r) (xs ++ [.ins (Trjitt.Emit.X64Encoder.pop64 r)]) := ⟨h.out.ins (emitPop64_bytes b1 r) rfl⟩
instance em_emitAlu64ri32 {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (op : X64AluOp) (r : X64Reg) (i : Int32) :
    Em b (emitAlu64ri32 b1 op r i) (xs ++ [.ins (alu64ri32 op r i)]) := ⟨h.out.ins (emitAlu64ri32_bytes b1 op r i) rfl⟩
instance em_emitAlu64rr {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (op : X64AluOp) (r s : X64Reg) :
    Em b (emitAlu64rr b1 op r s) (xs ++ [.ins (alu64rr op r s)]) := ⟨h.out.ins (emitAlu64rr_bytes b1 op r s) rfl⟩
instance em_emitAlu32rr {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (op : X64AluOp) (r s : X64Reg) :
    Em b (emitAlu32rr b1 op r s) (xs ++ [.ins (alu32rr op r s)]) := ⟨h.out.ins (emitAlu32rr_bytes b1 op r s) rfl⟩
instance em_emitAlu32ri32 {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (op : X64AluOp) (r : X64Reg) (i : Int32) :
    Em b (emitAlu32ri32 b1 op r i) (xs ++ [.ins (alu32ri32 op r i)]) := ⟨h.out.ins (emitAlu32ri32_bytes b1 op r i) rfl⟩
instance em_emitMov32ri {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r : X64Reg) (i : UInt32) :
    Em b (emitMov32ri b1 r i) (xs ++ [.ins (mov32ri r i)]) := ⟨h.out.ins (emitMov32ri_bytes b1 r i) rfl⟩
instance em_emitMov64rr {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r s : X64Reg) :
    Em b (emitMov64rr b1 r s) (xs ++ [.ins (mov64rr r s)]) := ⟨h.out.ins (emitMov64rr_bytes b1 r s) rfl⟩
instance em_emitMov32rr {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r s : X64Reg) :
    Em b (emitMov32rr b1 r s) (xs ++ [.ins (mov32rr r s)]) := ⟨h.out.ins (emitMov32rr_bytes b1 r s) rfl⟩
instance em_emitTest64rr {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r s : X64Reg) :
    Em b (emitTest64rr b1 r s) (xs ++ [.ins (test64rr r s)]) := ⟨h.out.ins (emitTest64rr_bytes b1 r s) rfl⟩
instance em_emitTest32rr {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r s : X64Reg) :
    Em b (emitTest32rr b1 r s) (xs ++ [.ins (test32rr r s)]) := ⟨h.out.ins (X64OpSim.emitTest32rr_bytes b1 r s) rfl⟩
instance em_emitShift32imm {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (op : X64ShiftOp) (r : X64Reg) (i : UInt8) :
    Em b (emitShift32imm b1 op r i) (xs ++ [.ins (shift32imm op r i)]) := ⟨h.out.ins (emitShift32imm_bytes b1 op r i) rfl⟩
instance em_emitShift64imm {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (op : X64ShiftOp) (r : X64Reg) (i : UInt8) :
    Em b (emitShift64imm b1 op r i) (xs ++ [.ins (shift64imm op r i)]) := ⟨h.out.ins (emitShift64imm_bytes b1 op r i) rfl⟩
instance em_emitLea64Sib {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (d s i : X64Reg) (k : Fin 4) (o : Int32) :
    Em b (emitLea64Sib b1 d s i k o) (xs ++ [.ins (lea64Sib d s i k o)]) := ⟨h.out.ins (emitLea64Sib_bytes b1 d s i k o) rfl⟩
instance em_emitCallReg {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r : X64Reg) :
    Em b (emitCallReg b1 r) (xs ++ [.ins (Trjitt.Emit.X64Encoder.callReg r)]) := ⟨h.out.ins (emitCallReg_bytes b1 r) rfl⟩
theorem emitJmpReg_bytes' (b : CodeBuf) (tgt : X64Reg) :
    (emitJmpReg b tgt).bytes = CodeBuf.pushBytes b.bytes ((Trjitt.Emit.X64Encoder.jmpReg tgt).map byteToU8) := by
  simp only [emitJmpReg, Trjitt.Emit.X64Encoder.jmpReg, pushRexOpt_eq, ← pushByteList_eq_pushBytes,
    pushByteList_append, pushByteList, byteToU8]; rfl

theorem emitLeaRipRel_bytes (b : CodeBuf) (dst : X64Reg) (disp : Int32) :
    (emitLeaRipRel b dst disp).bytes = CodeBuf.pushBytes b.bytes ((leaRipRel dst disp).map byteToU8) := by
  simp only [emitLeaRipRel, leaRipRel, pushLe32i_eq, ← pushByteList_eq_pushBytes,
    pushByteList_append, pushByteList, byteToU8, CodeBuf.pushTriple]; rfl

instance em_emitJmpReg {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r : X64Reg) :
    Em b (emitJmpReg b1 r) (xs ++ [.ins (Trjitt.Emit.X64Encoder.jmpReg r)]) := ⟨h.out.ins (emitJmpReg_bytes' b1 r) rfl⟩
instance em_emitLeaRipRel {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r : X64Reg) (d : Int32) :
    Em b (emitLeaRipRel b1 r d) (xs ++ [.ins (leaRipRel r d)]) := ⟨h.out.ins (emitLeaRipRel_bytes b1 r d) rfl⟩
instance em_emitRet {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] :
    Em b (emitRet b1) (xs ++ [.ins (Trjitt.Emit.X64Encoder.ret)]) := ⟨h.out.ins (emitRet_bytes b1) rfl⟩
instance em_emitMovsxd {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r s : X64Reg) :
    Em b (emitMovsxd b1 r s) (xs ++ [.ins (movsxd r s)]) := ⟨h.out.ins (emitMovsxd_bytes b1 r s) rfl⟩
instance em_emitMovsx16_64 {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r s : X64Reg) :
    Em b (emitMovsx16_64 b1 r s) (xs ++ [.ins (movsx16_64 r s)]) := ⟨h.out.ins (emitMovsx16_64_bytes b1 r s) rfl⟩
instance em_emitJccRel8 {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (cc : X64Cond) (o : Int8) :
    Em b (emitJccRel8 b1 cc o) (xs ++ [.ins (jccRel8 cc o)]) := ⟨h.out.ins (emitJccRel8_bytes b1 cc o) rfl⟩
instance em_emitJccRel32 {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (cc : X64Cond) (o : Int32) :
    Em b (emitJccRel32 b1 cc o) (xs ++ [.ins (jccRel32 cc o)]) := ⟨h.out.ins (emitJccRel32_bytes b1 cc o) rfl⟩
instance em_emitJmpRel8 {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (o : Int8) :
    Em b (emitJmpRel8 b1 o) (xs ++ [.ins (jmpRel8 o)]) := ⟨h.out.ins (emitJmpRel8_bytes b1 o) rfl⟩
instance em_emitJmpRel32 {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (o : Int32) :
    Em b (emitJmpRel32 b1 o) (xs ++ [.ins (jmpRel32 o)]) := ⟨h.out.ins (emitJmpRel32_bytes b1 o) rfl⟩
instance em_emitMov32rm {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (d s : X64Reg) (o : Int32) :
    Em b (emitMov32rm b1 d s o) (xs ++ [.ins (mov32rm d s o)]) := ⟨h.out.ins (X64Lazy.emitMov32rm_bytes b1 d s o) rfl⟩
instance em_emitMovzx8rm {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (d s : X64Reg) (o : Int32) :
    Em b (emitMovzx8rm b1 d s o) (xs ++ [.ins (movzx8rm d s o)]) := ⟨h.out.ins (X64Lazy.emitMovzx8rm_bytes b1 d s o) rfl⟩
instance em_emitMovzx16rm {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (d s : X64Reg) (o : Int32) :
    Em b (emitMovzx16rm b1 d s o) (xs ++ [.ins (movzx16rm d s o)]) := ⟨h.out.ins (X64Lazy.emitMovzx16rm_bytes b1 d s o) rfl⟩
instance em_emitMov32mr {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (s : X64Reg) (o : Int32) (r : X64Reg) :
    Em b (emitMov32mr b1 s o r) (xs ++ [.ins (mov32mr s o r)]) := ⟨h.out.ins (X64Lazy.emitMov32mr_bytes b1 s o r) rfl⟩
instance em_emitMov32mi {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (s : X64Reg) (o : Int32) (i : UInt32) :
    Em b (emitMov32mi b1 s o i) (xs ++ [.ins (mov32mi s o i)]) := ⟨h.out.ins (X64Lazy.emitMov32mi_bytes b1 s o i) rfl⟩
instance em_opt {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (skip : Bool) (op : X64AluOp)
    (r : X64Reg) (i : Int32) :
    Em b (if skip = true then b1 else emitAlu64ri32 b1 op r i) (xs ++ optIns skip (alu64ri32 op r i)) :=
  ⟨h.out.opt skip (emitAlu64ri32_bytes b1 op r i) rfl⟩
instance em_callFixup {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (t : UInt32) :
    Em b (emitCallFixup b1 t) (xs ++ [.rel [0xE8#8] t]) :=
  ⟨Emits.rel (bo := b1.emitU8 0xE8) h.out rfl rfl⟩
instance em_jmpFixup {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (t : UInt32) :
    Em b (emitJmpFixup b1 t) (xs ++ [.rel [0xE9#8] t]) :=
  ⟨Emits.rel (bo := b1.emitU8 0xE9) h.out rfl rfl⟩
instance em_jccFixup {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (cc : X64Cond) (t : UInt32) :
    Em b (emitJccFixup b1 cc t) (xs ++ [.rel [0x0F#8, BitVec.ofNat 8 (0x80 + cc.code)] t]) :=
  ⟨Emits.rel (bo := (b1.emitU8 0x0F).emitU8 ((0x80 + cc.code).toUInt8)) h.out rfl rfl⟩
instance em_leaRdx {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (t : UInt32) :
    Em b (emitLeaRipFixup b1 rdx t) (xs ++ [.rel [0x48#8, 0x8D#8, 0x15#8] t]) :=
  ⟨Emits.rel (bo := ((b1.emitU8 0x48).emitU8 0x8D).emitU8 0x15) h.out rfl rfl⟩
instance em_leaRcx {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (t : UInt32) :
    Em b (emitLeaRipFixup b1 rcx t) (xs ++ [.rel [0x48#8, 0x8D#8, 0x0D#8] t]) :=
  ⟨Emits.rel (bo := ((b1.emitU8 0x48).emitU8 0x8D).emitU8 0x0D) h.out rfl rfl⟩

/-- Close `_ = is` for a list built one item at a time. -/
macro "eitems" : tactic => `(tactic|
  (simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] <;> rfl))

/-! ### Direct calls -/

theorem callSite_emits (b : CodeBuf) (pc32 stub : UInt32) (refund : Int) :
    Emits b (emitCallFixup (if refund == 0 then emitMov32ri b rcx pc32
      else emitAlu64ri32 (emitMov32ri b rcx pc32) .add x64Cu (Int32.ofInt refund)) stub)
      (callSiteItems pc32 refund stub) := by
  apply Emits.via
  unfold callSiteItems
  eitems

theorem callBack_emits (b : CodeBuf) (refund : Int) :
    Emits b (if refund == 0 then b else emitAlu64ri32 b .sub x64Cu (Int32.ofInt refund))
      (callBackItems refund) :=
  Emits.opt (Emits.refl b) _ (emitAlu64ri32_bytes _ _ _ _) rfl

/-- The prologue of a direct callee, as items. -/
theorem calleePrologue_emits (n : Nat) (b : CodeBuf) (ver : Version) (cfg : AgaveConfig) (fault : UInt32) :
    Emits b (emitX64CalleePrologue n ver cfg fault b)
      (proItems n (Int32.ofInt ((cfg.maxCallDepth - 1 : Nat) : Int)) (x64CallFrameStep ver cfg) fault) := by
  unfold emitX64CalleePrologue callFrameStep
  dsimp only
  generalize x64CallFrameStep ver cfg = step
  generalize Int32.ofInt ((cfg.maxCallDepth - 1 : Nat) : Int) = maxD
  match n with
  | 0 | 1 | 2 | 3 | 4 =>
    simp only [emitX64CalleeFrame, heldRegs_at, List.foldl_cons, List.foldl_nil]
    apply Emits.via
    unfold proItems thunkGuard pushItems proHead
    simp only [heldRegs_at, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
    rfl
  | n + 5 =>
    show Emits b (emitX64CalleeFrame 5 step _) (proItems 5 maxD step fault)
    simp only [emitX64CalleeFrame, heldRegs_at, List.foldl_cons, List.foldl_nil]
    apply Emits.via
    unfold proItems thunkGuard pushItems proHead
    simp only [heldRegs_at, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
    rfl

theorem depthPad_emits (b : CodeBuf) (epi : UInt32) :
    Emits b (emitJmpFixup (emitMov32ri (emitAlu64ri32 b .add rsp 8) rax
      ExitCode.callDepthExceeded.toUInt32) epi)
      (depthFaultItems epi) := by
  apply Emits.via
  unfold depthFaultItems
  eitems

/-! ### `exit` -/

theorem exitPopRet_emits (n : Nat) (step : Int32) (b : CodeBuf) :
    Emits b (emitX64ExitPopRet n step b) (exitPopRetItems n step) := by
  match n with
  | 0 | 1 | 2 | 3 | 4 =>
    simp only [emitX64ExitPopRet, heldRegs_at, backStep_at, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.foldl_cons, List.foldl_nil]
    apply Emits.via
    unfold exitPopRetItems
    simp only [heldRegs_at, backStep_at, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons, List.map_nil]
    eitems
  | n + 5 =>
    show Emits b (emitX64ExitPopRet 5 step b) (exitPopRetItems 5 step)
    simp only [emitX64ExitPopRet, heldRegs_at, backStep_at, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.foldl_cons, List.foldl_nil]
    apply Emits.via
    unfold exitPopRetItems
    simp only [heldRegs_at, backStep_at, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons, List.map_nil]
    eitems

theorem exitInner_emits (n : Nat) (step : Int32) (b : CodeBuf) (refund : Int) :
    Emits b (emitX64ExitPopRet n step (if refund == 0 then b else emitAlu64ri32 b .add x64Cu (Int32.ofInt refund)))
      (exitInnerItems n step refund) :=
  (Emits.opt (Emits.refl b) _ (emitAlu64ri32_bytes _ _ _ _) rfl).trans (exitPopRet_emits n step _)

theorem exitNested_emits (n : Nat) (step : Int32) (b : CodeBuf) (exitTop : UInt32) (refund : Int) :
    Emits b (emitX64ExitPopRet n step (if refund == 0
        then emitJccFixup (emitTest64rr (emitMov64rm b rax rsp frameOffCallDepth) rax rax) .e exitTop
        else emitAlu64ri32 (emitJccFixup (emitTest64rr (emitMov64rm b rax rsp frameOffCallDepth) rax
          rax) .e exitTop) .add x64Cu (Int32.ofInt refund)))
      (exitNestedItems n step refund exitTop) := by
  have h : Emits b (emitJccFixup (emitTest64rr (emitMov64rm b rax rsp frameOffCallDepth) rax rax) .e exitTop) (exitTest exitTop) := by
    apply Emits.via; unfold exitTest; eitems
  exact h.trans (exitInner_emits n step _ refund)

theorem ofUInt32_toUInt32 (n : Nat) :
    Int32.ofUInt32 n.toUInt32 = Int32.ofInt (n : Int) := by
  apply Int32.toBitVec_inj.mp
  show BitVec.ofNat 32 n = BitVec.ofInt 32 (n : Int)
  rw [BitVec.ofInt_natCast]

theorem toUInt32_beq_zero (n : Nat) (h : n < 2 ^ 32) : (n.toUInt32 == 0) = (n == 0) := by
  have e : n.toUInt32.toNat = n := X64SliceSim.toUInt32_toNat_of_lt h
  by_cases h0 : n = 0
  · subst h0; rfl
  · have h1 : n.toUInt32 ≠ 0 := fun hc => h0 (by rw [← e, hc]; rfl)
    rw [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h0]

theorem int32_toUInt32_beq_zero (r : Int) (h : r.natAbs < 2 ^ 31) :
    ((Int32.ofInt r).toUInt32 == 0) = (r == 0) := by
  have hi : (Int32.ofInt r).toInt = r := by
    change (BitVec.ofInt 32 r).toInt = r
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  by_cases h0 : r = 0
  · subst h0; rfl
  · have h1 : (Int32.ofInt r).toUInt32 ≠ 0 := fun hc => h0 (by
      rw [← hi]
      have : Int32.ofInt r = 0 := Int32.toBitVec_inj.mp (congrArg UInt32.toBitVec hc)
      rw [this]; rfl)
    rw [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h0]

/-- The deferred stub of an `exit` at depth 0, as the driver writes it. -/
theorem exitTop_emits (b : CodeBuf) (pc32 epi : UInt32) (refund : Int) (h31 : refund.natAbs < 2 ^ 31) :
    Emits b (emitJmpFixup (emitAlu32rr (emitMov32ri (if (Int32.ofInt refund).toUInt32 == 0 then b
        else emitAlu64ri32 b .add x64Cu (Int32.ofUInt32 (Int32.ofInt refund).toUInt32)) rcx pc32) .xor rax rax) epi)
      (exitTopItems pc32 refund epi) := by
  rw [int32_toUInt32_beq_zero refund h31]
  have e : Int32.ofUInt32 (Int32.ofInt refund).toUInt32 = Int32.ofInt refund := rfl
  rw [e]
  apply Emits.via
  unfold exitTopItems
  eitems

/-! ### Tested epilogue and OOC exit -/

theorem epilogueTest_emits (b : CodeBuf) (epi : UInt32) :
    Emits b (emitEpilogueTest b epi) (epilogueTestItems epi) := by
  unfold emitEpilogueTest
  apply Emits.via
  unfold epilogueTestItems
  eitems

theorem oocExit_emits (b : CodeBuf) :
    Emits b (emitOocExit b) oocExitItems := by
  unfold emitOocExit
  dsimp only
  apply Emits.via
  unfold oocExitItems
  eitems

/-! ### Faults -/

theorem faultStub_emits (b : CodeBuf) (refundHigh idx shared : UInt32) :
    Emits b (emitJmpFixup (emitMov32ri (if refundHigh == 0 then b
        else emitAlu64ri32 b .add x64Cu (Int32.ofUInt32 refundHigh)) rax idx) shared)
      (faultStubItems refundHigh idx shared) := by
  apply Emits.via
  unfold faultStubItems
  eitems

theorem faultShared_emits (b : CodeBuf) (t : FixedTargets) (epi : UInt32) :
    Emits b (emitX64FaultShared b t epi)
      (faultSharedItems t.faultTable epi) := by
  unfold emitX64FaultShared
  dsimp only
  apply Emits.via
  unfold faultSharedItems
  eitems

/-- The descriptor bytes the driver appends to the fault table. -/
theorem faultDesc_bytes (b : CodeBuf) (d : FaultDesc) :
    ((((b.emitU32LE d.haltPc).emitU16LE d.cuRefund).emitU8 d.exitCode).emitU8 d.auxInfo).bytes =
      CodeBuf.pushBytes b.bytes ((descBytes d.haltPc d.cuRefund d.exitCode d.auxInfo).map
        byteToU8) := by
  have e4 : (toBytesLE d.haltPc.toBitVec 4).map byteToU8 = CodeBuf.u32LEBytes d.haltPc := by
    simp only [toBytesLE, CodeBuf.u32LEBytes]
    rfl
  have e2 : (toBytesLE d.cuRefund.toBitVec 2).map byteToU8 =
      [d.cuRefund.toUInt8, (d.cuRefund >>> 8).toUInt8] := by
    simp only [toBytesLE]
    rfl
  have h1 : (b.emitU32LE d.haltPc).bytes =
      CodeBuf.pushBytes b.bytes (CodeBuf.u32LEBytes d.haltPc) := by
    rcases b with ⟨bytes, pcs⟩
    simp [CodeBuf.emitU32LE, CodeBuf.appendWord_eq_pushWord, CodeBuf.pushWord, CodeBuf.pushBytes,
      CodeBuf.u32LEBytes]
  unfold descBytes
  rw [List.map_append, List.map_append, e4, e2, CodeBuf.pushBytes_append, CodeBuf.pushBytes_append,
    ← h1]
  rfl

#trjitt_verify_axioms callSite_emits
#trjitt_verify_axioms callBack_emits
#trjitt_verify_axioms calleePrologue_emits
#trjitt_verify_axioms depthPad_emits
#trjitt_verify_axioms exitNested_emits
#trjitt_verify_axioms ofUInt32_toUInt32
#trjitt_verify_axioms toUInt32_beq_zero
#trjitt_verify_axioms exitTop_emits
#trjitt_verify_axioms epilogueTest_emits
#trjitt_verify_axioms oocExit_emits
#trjitt_verify_axioms faultStub_emits
#trjitt_verify_axioms faultShared_emits
#trjitt_verify_axioms faultDesc_bytes

end Trjitt.Backend.X64OpSimCall
