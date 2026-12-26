import Trjitt.Backend.X64SysEmit

/-!
# The indirect call and the `emitX64Op` arms, as item lists

`rsbPcTable_emits` covers `emitX64RsbCallPcTableSeq` with its backpatched short branches, `callxStub_emits` the shared stub. The last
section states the four call and return arms of `emitX64Op` itself.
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

/-! ## Patching a short branch -/

/-- Overwrite the displacement byte of a two-byte branch written with a zero field. -/
theorem Emits.patch8 {b b' : CodeBuf} {xs ys : List Item} {o z v : Byte} {pos : Nat}
    (h : Emits b b' (xs ++ .ins [o, z] :: ys)) (hpos : pos = b.bytes.size + itemsLen xs + 1) :
    Emits b (b'.withBytes fun bytes => bytes.set! pos (byteToU8 v)) (xs ++ .ins [o, v] :: ys) := by
  have er : ∀ w : Byte, rawItems (xs ++ .ins [o, w] :: ys) =
      (rawItems xs ++ [byteToU8 o]) ++ byteToU8 w :: rawItems ys := fun w => by
    simp [rawItems, rawItem]
  refine ⟨?_, ?_⟩
  · have hl : (rawItems xs ++ [byteToU8 o]).length = itemsLen xs + 1 := by
      rw [List.length_append, rawItems_length]; rfl
    have e : (b'.withBytes fun bytes => bytes.set! pos (byteToU8 v)).bytes =
        b'.bytes.set! pos (byteToU8 v) := by rcases b'; rfl
    rw [e, h.bytes, er, er, hpos, Nat.add_assoc, ← hl]
    exact pushBytes_set _ _ _ _ _
  · have e : (b'.withBytes fun bytes => bytes.set! pos (byteToU8 v)).fixups = b'.fixups := by
      rcases b'; rfl
    rw [e]
    exact h.fixups.trans (congrArg _ (relocs_ins_len _ xs ys (bs := [o, z]) (bs' := [o, v]) rfl).symm)

/-! ## The pc-table lookup -/

def lkHead (table : UInt32) (pc : X64Reg) (b : CodeBuf) : CodeBuf :=
  let b := emitPush64 b r11
  let b := emitLeaRipFixup b rcx table
  let b := emitMov32rr b rax pc
  let b := emitShift32imm b .shr rax 8
  let b := emitLea64Sib b rax rcx rax ⟨2, by decide⟩ 0
  let b := emitMov32rm b r11 rax 0
  let b := emitAlu64rr b .add r11 rcx
  let b := emitMov32rr b rax pc
  let b := emitAlu32ri32 b .and rax 255
  let b := emitLea64Sib b rax r11 rax ⟨1, by decide⟩ 0
  let b := emitMovzx16rm b rax rax 0
  emitAlu32ri32 b .cmp rax 0xff00

def lkTail (b : CodeBuf) : CodeBuf :=
  emitMov32rm (emitLea64Sib b rax r11 rax ⟨2, by decide⟩ (512 - 4 * 0xff00)) rax rax 0

theorem lookupCallPc_eq (b : CodeBuf) (pc : X64Reg) (table : UInt32) :
    lookupCallPc b pc table =
      (let b1 := lkHead table pc b
       let b2 := lkTail (emitJccRel8 b1 .b 0)
       emitPop64 (b2.withBytes fun bytes => bytes.set! (b1.bytes.size + 1)
         (b2.bytes.size - (b1.bytes.size + 1) - 1).toUInt8) r11) := rfl

def lkHeadItems (table : UInt32) (pc : X64Reg) : List Item :=
  [.ins (Trjitt.Emit.X64Encoder.push64 r11), .rel [0x48#8, 0x8D#8, 0x0D#8] table,
   .ins (mov32rr rax pc), .ins (shift32imm .shr rax 8),
   .ins (lea64Sib rax rcx rax ⟨2, by decide⟩ 0), .ins (mov32rm r11 rax 0),
   .ins (alu64rr .add r11 rcx), .ins (mov32rr rax pc), .ins (alu32ri32 .and rax 255),
   .ins (lea64Sib rax r11 rax ⟨1, by decide⟩ 0), .ins (movzx16rm rax rax 0),
   .ins (alu32ri32 .cmp rax 0xff00)]

def lkTailItems : List Item :=
  [.ins (lea64Sib rax r11 rax ⟨2, by decide⟩ (512 - 4 * 0xff00)), .ins (mov32rm rax rax 0)]

theorem lkHead_emits (b : CodeBuf) (table : UInt32) (pc : X64Reg) :
    Emits b (lkHead table pc b) (lkHeadItems table pc) := by
  unfold lkHead; dsimp only; apply Emits.via; unfold lkHeadItems; eitems

theorem lkTail_emits (b : CodeBuf) : Emits b (lkTail b) lkTailItems := by
  unfold lkTail; apply Emits.via; unfold lkTailItems; eitems

theorem byteToU8_toNat (x : UInt8) : byteToU8 (BitVec.ofNat 8 x.toNat) = x := by
  apply UInt8.eq_of_toBitVec_eq
  show BitVec.ofNat 8 x.toBitVec.toNat = x.toBitVec
  apply BitVec.eq_of_toNat_eq
  simp

theorem jcc8_size (b : CodeBuf) (cc : X64Cond) (o : Int8) :
    (emitJccRel8 b cc o).bytes.size = b.bytes.size + 2 :=
  (Emits.ins (Emits.refl b) (emitJccRel8_bytes b cc o) rfl).size

theorem jmp8_size (b : CodeBuf) (o : Int8) : (emitJmpRel8 b o).bytes.size = b.bytes.size + 2 :=
  (Emits.ins (Emits.refl b) (emitJmpRel8_bytes b o) rfl).size

theorem lookup_emits (b : CodeBuf) (table : UInt32) (pc : X64Reg) :
    Emits b (lookupCallPc b pc table) (lookupItems table pc) := by
  rw [lookupCallPc_eq]
  dsimp only
  have e1 := lkHead_emits b table pc
  have s1 := e1.size
  generalize lkHead table pc b = b1 at e1 s1 ⊢
  have e2 := e1.ins (emitJccRel8_bytes b1 .b 0) rfl
  have st := (lkTail_emits (emitJccRel8 b1 .b 0)).size
  have e3 := e2.trans (lkTail_emits (emitJccRel8 b1 .b 0))
  rw [jcc8_size] at st
  generalize lkTail (emitJccRel8 b1 .b 0) = b2 at e3 st ⊢
  have ht : itemsLen lkTailItems = tailLoadLen := by unfold lkTailItems tailLoadLen; klen
  have hd : b2.bytes.size - (b1.bytes.size + 1) - 1 = tailLoadLen := by rw [st, ht]; omega
  have hv : tailLoadLen.toUInt8 =
      byteToU8 (BitVec.ofNat 8 (Int8.ofInt (tailLoadLen : Int)).toUInt8.toNat) := by decide
  rw [hd, hv]
  have e4 : Emits b b2 (lkHeadItems table pc ++ .ins [0x72#8, 0#8] :: lkTailItems) := by
    have := e3
    rw [List.append_assoc] at this
    exact this
  have e5 := (e4.patch8 (pos := b1.bytes.size + 1)
    (v := BitVec.ofNat 8 (Int8.ofInt (tailLoadLen : Int)).toUInt8.toNat) (by omega)).ins
      (emitPop64_bytes _ r11) rfl
  exact e5

/-! ## The frame and the dispatch -/

instance em_loadGuest {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r : Sbpf.Reg) :
    Em b (emitLoadGuestReg b1 rdx r) (xs ++ [.ins (loadGuest r)]) := by
  refine ⟨?_⟩
  unfold emitLoadGuestReg loadGuest
  by_cases hr : r.toNat < 10
  · have hne : (hostRegOf r == rdx) = false := by
      rw [hostRegOf_lt hr]
      exact beq_eq_false_iff_ne.mpr (hostReg_ne_rdx _)
    simp only [hr, ↓reduceIte, hne, Bool.false_eq_true]
    exact h.out.ins (emitMov64rr_bytes b1 rdx (hostRegOf r)) rfl
  · simp only [hr, ↓reduceIte]
    exact h.out.ins (emitMov64rm_bytes b1 rdx rsp frameOffGuestR10) rfl

instance em_imm64 {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r : X64Reg) (v : UInt64) :
    Em b (emitImm64Compact b1 r v) (xs ++ [.ins (immInsn r v)]) := by
  refine ⟨?_⟩
  unfold emitImm64Compact immInsn
  split
  · exact h.out.ins (emitAlu32rr_bytes b1 .xor r r) rfl
  · split
    · exact h.out.ins (emitMov32ri_bytes b1 r _) rfl
    · split
      · exact h.out.ins (emitMov64ri32_bytes b1 r _) rfl
      · exact h.out.ins (emitMov64ri_bytes b1 r v) rfl

instance em_lookup {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (t : UInt32) (r : X64Reg) :
    Em b (lookupCallPc b1 r t) (xs ++ lookupItems t r) := ⟨h.out.trans (lookup_emits b1 t r)⟩

def ixFrame (step : Int32) (b : CodeBuf) : CodeBuf :=
  let b := emitLeaRipRel b rcx (rsbAfterDisp step)
  let b := emitPush64 b rcx
  let b := emitPush64 b r11
  let b := emitPush64 b r12
  let b := emitPush64 b r13
  let b := emitPush64 b r14
  let b := emitPush64 b rbp
  let b := emitAlu64ri32 b .sub rsp (calleeHeaderBytes + 16)
  let b := emitMov64rm b rcx rsp (112 + frameOffCtx)
  let b := emitMov64mr b rsp frameOffCtx rcx
  let b := emitMov64rm b rcx rsp (112 + frameOffEntryRsp)
  let b := emitMov64mr b rsp frameOffEntryRsp rcx
  let b := emitAlu64ri32 b .add rax 1
  let b := emitMov64mr b rsp frameOffCallDepth rax
  let b := emitMov64rm b rcx rsp (112 + frameOffGuestR10)
  let b := if step == 0 then b else emitAlu64ri32 b .add rcx step
  let b := emitMov64mr b rsp frameOffGuestR10 rcx
  if step == 0 then b else emitAlu64ri32 b .add rbp step

def ixHot (b : CodeBuf) : CodeBuf := emitAlu64rr (emitMovsxd b rdx rax) .add rdx rcx

def ixCold (cold : UInt32) (b : CodeBuf) : CodeBuf :=
  let b := emitAlu32ri32 b .and rax 0x3FFFFFFF
  let b := emitShift64imm b .shl rax 3
  let b := emitMov64mr b rsp 16 rax
  let b := emitMov64mr b rsp 24 rdx
  emitLeaRipFixup b rdx cold

def ixReturn (b : CodeBuf) : CodeBuf := emitJmpReg b rdx

theorem rsbPcTable_eq (ver : Version) (cfg : AgaveConfig) (b : CodeBuf) (table cold : UInt32) :
    emitX64RsbCallPcTableSeq ver cfg b table cold =
      (let b1 := emitTest32rr (lookupCallPc (ixFrame (x64CallFrameStep ver cfg) b) rdx table) rax rax
       let b2 := ixHot (emitJccRel8 b1 .ns 0)
       let b3 := emitJmpRel8 b2 0
       let b4 := ixCold cold b3
       ixReturn (b4.withBytes fun bytes0 =>
         (bytes0.set! (b1.bytes.size + 1)
           (Int8.ofInt ((b3.bytes.size : Int) - ((b1.bytes.size + 2 : Nat) : Int))).toUInt8).set!
             (b2.bytes.size + 1)
           (Int8.ofInt ((b4.bytes.size : Int) - ((b2.bytes.size + 2 : Nat) : Int))).toUInt8)) := rfl

theorem ixFrame_emits (b : CodeBuf) (step : Int32) :
    Emits b (ixFrame step b) (indirectFrameItems step) := by
  unfold ixFrame; dsimp only; apply Emits.via; unfold indirectFrameItems indirectHead; eitems

def hotItems : List Item := [.ins (movsxd rdx rax), .ins (alu64rr .add rdx rcx)]

def coldItems (cold : UInt32) : List Item :=
  [.ins (alu32ri32 .and rax 0x3FFFFFFF), .ins (shift64imm .shl rax 3), .ins (mov64mr rsp 16 rax),
   .ins (mov64mr rsp 24 rdx), .rel [0x48#8, 0x8D#8, 0x15#8] cold]

theorem test32_emits (c : CodeBuf) : Emits c (emitTest32rr c rax rax) [.ins (test32rr rax rax)] := by
  apply Emits.via; eitems

theorem ixHot_emits (c : CodeBuf) : Emits c (ixHot c) hotItems := by
  unfold ixHot; apply Emits.via; unfold hotItems; eitems

theorem ixCold_emits (cold : UInt32) (c : CodeBuf) : Emits c (ixCold cold c) (coldItems cold) := by
  unfold ixCold; dsimp only; apply Emits.via; unfold coldItems; eitems

theorem ixReturn_emits (c : CodeBuf) : Emits c (ixReturn c)
    (.ins (Trjitt.Emit.X64Encoder.jmpReg rdx) :: popItems .indirect) := by
  unfold ixReturn; apply Emits.via; unfold popItems popTail; eitems

theorem dispatchItems_split (cold : UInt32) : dispatchItems cold =
    .ins (test32rr rax rax) :: .ins [0x79#8, BitVec.ofNat 8 (Int8.ofInt ((8 : Nat) : Int)).toUInt8.toNat] ::
      (hotItems ++ .ins [0xEB#8, BitVec.ofNat 8 (Int8.ofInt (coldHalfLen : Int)).toUInt8.toNat] ::
        (coldItems cold ++ [.ins (Trjitt.Emit.X64Encoder.jmpReg rdx)])) := by
  unfold dispatchItems hotItems coldItems
  simp only [List.cons_append, List.nil_append]
  rfl

theorem rsbPcTable_emits (b : CodeBuf) (ver : Version) (cfg : AgaveConfig) (table cold : UInt32) :
    Emits b (emitX64RsbCallPcTableSeq ver cfg b table cold)
      (indirectFrameItems (x64CallFrameStep ver cfg) ++ (lookupItems table ++
        (dispatchItems cold ++ popItems .indirect))) := by
  rw [rsbPcTable_eq]
  dsimp only
  have e1 := ((ixFrame_emits b (x64CallFrameStep ver cfg)).trans (lookup_emits _ table rdx)).trans
    (test32_emits _)
  generalize emitTest32rr (lookupCallPc (ixFrame (x64CallFrameStep ver cfg) b) rdx table) rax rax =
    b1 at e1 ⊢
  have s1 := e1.size
  have hh := ixHot_emits
  have hc := ixCold_emits cold
  have hr := ixReturn_emits
  have e2 := (e1.ins (emitJccRel8_bytes b1 .ns 0) rfl).trans (hh _)
  have s2 := (hh (emitJccRel8 b1 .ns 0)).size
  rw [jcc8_size] at s2
  generalize ixHot (emitJccRel8 b1 .ns 0) = b2 at e2 s2 ⊢
  have e3 := (e2.ins (emitJmpRel8_bytes b2 0) rfl).trans (hc _)
  have s3 := jmp8_size b2 0
  have s4 := (hc (emitJmpRel8 b2 0)).size
  generalize emitJmpRel8 b2 0 = b3 at e3 s3 s4 ⊢
  generalize ixCold cold b3 = b4 at e3 s4 ⊢
  have h8 : b3.bytes.size = b1.bytes.size + 2 + 8 := by
    have h1 : itemsLen hotItems = 6 := by decide
    rw [s3, s2, h1]
  have hl : b4.bytes.size = b2.bytes.size + 2 + coldHalfLen := by
    have h1 : itemsLen (coldItems cold) = coldHalfLen := by unfold coldItems coldHalfLen; klen
    rw [s4, h1, s3]
  have d1 : ((b3.bytes.size : Int) - ((b1.bytes.size + 2 : Nat) : Int)) = ((8 : Nat) : Int) := by omega
  have d2 : ((b4.bytes.size : Int) - ((b2.bytes.size + 2 : Nat) : Int)) = (coldHalfLen : Int) := by omega
  rw [d1, d2]
  have hw : (b4.withBytes fun bytes0 => (bytes0.set! (b1.bytes.size + 1)
      (Int8.ofInt ((8 : Nat) : Int)).toUInt8).set! (b2.bytes.size + 1)
        (Int8.ofInt (coldHalfLen : Int)).toUInt8) =
      (b4.withBytes fun bytes => bytes.set! (b1.bytes.size + 1) (byteToU8 (BitVec.ofNat 8
        (Int8.ofInt ((8 : Nat) : Int)).toUInt8.toNat))).withBytes fun bytes =>
          bytes.set! (b2.bytes.size + 1) (byteToU8 (BitVec.ofNat 8
            (Int8.ofInt (coldHalfLen : Int)).toUInt8.toNat)) := by
    rw [byteToU8_toNat, byteToU8_toNat]
  rw [hw]
  obtain ⟨P, hPd⟩ : ∃ P : List Item, P = indirectFrameItems (x64CallFrameStep ver cfg) ++
    (lookupItems table ++ [.ins (test32rr rax rax)]) := ⟨_, rfl⟩
  have il := fun (xs ys : List Item) =>
    (by simp [itemsLen] : itemsLen (xs ++ ys) = itemsLen xs + itemsLen ys)
  have hP : b1.bytes.size = b.bytes.size + itemsLen P := by
    rw [s1, hPd, il, il, il, il]; omega
  have cv : ∀ {xs ys : List Item} {b' : CodeBuf}, Emits b b' xs → xs = ys → Emits b b' ys :=
    fun h e => e ▸ h
  have e4 : Emits b b4 (P ++ .ins [0x79#8, 0#8] :: (hotItems ++ .ins [0xEB#8, 0#8] ::
      coldItems cold)) := by
    refine cv e3 ?_
    rw [hPd]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl
  have e5 := e4.patch8 (pos := b1.bytes.size + 1)
    (v := BitVec.ofNat 8 (Int8.ofInt ((8 : Nat) : Int)).toUInt8.toNat) (by omega)
  have e6 := Emits.patch8 (xs := P ++ .ins [0x79#8, BitVec.ofNat 8
      (Int8.ofInt ((8 : Nat) : Int)).toUInt8.toNat] :: hotItems) (ys := coldItems cold)
    (o := 0xEB#8) (z := 0#8) (pos := b2.bytes.size + 1)
    (v := BitVec.ofNat 8 (Int8.ofInt (coldHalfLen : Int)).toUInt8.toNat)
    (cv e5 (by simp only [List.append_assoc, List.cons_append])) (by
      have h1 : itemsLen (Item.ins [0x79#8, BitVec.ofNat 8
        (Int8.ofInt ((8 : Nat) : Int)).toUInt8.toNat] :: hotItems) = 8 := by decide
      have h2 : itemsLen hotItems = 6 := by decide
      rw [il, h1]; omega)
  refine cv (e6.trans (hr _)) ?_
  rw [hPd, dispatchItems_split]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem callxSite_emits (b : CodeBuf) (reg : Sbpf.Reg) (pc32 stub : UInt32) (refund : Int) :
    Emits b (emitCallFixup (if refund == 0 then emitMov32ri (emitLoadGuestReg b rdx reg) rcx pc32
        else emitAlu64ri32 (emitMov32ri (emitLoadGuestReg b rdx reg) rcx pc32) .add x64Cu (Int32.ofInt refund)) stub)
      (callxSite reg pc32 refund stub) := by
  apply Emits.via
  unfold callxSite
  eitems

theorem callxStub_emits (b : CodeBuf) (step maxD : Int32) (tv ns : UInt64) (t : FixedTargets) :
    Emits b (emitX64CallxStub b step maxD tv ns t)
      (callxStub step maxD tv ns t.directDepthFault t.pcTable t.coldMidShared t.epilogueTested) := by
  have h1 : ∀ c : CodeBuf, Emits c (emitX64CalleeFrame 5 step
      (if compactCallx tv ns then
        emitX64TargetCheck (emitAlu64ri32 (emitJccFixup (emitAlu64ri32 (emitMov64rm
          (emitShift64imm (emitAlu64rr (emitImm64Compact c rax tv) .sub rdx rax) .shr rdx 3)
          rax rsp (frameOffCallDepth + 8)) .cmp rax maxD) .ae t.directDepthFault) .cmp rdx (Int32.ofUInt32 ns.toUInt32)) .b t.epilogueTested
      else
        (emitMov64rm (emitX64TargetCheck (emitAlu64rr (emitImm64Compact
        (emitShift64imm (emitX64TargetCheck (emitAlu64rr (emitImm64Compact (emitJccFixup (emitAlu64ri32 (emitMov64rm c rax rsp
          (frameOffCallDepth + 8)) .cmp rax maxD) .ae t.directDepthFault) rax tv) .sub rdx rax) .ae t.epilogueTested) .shr rdx 3)
            rax ns) .cmp rdx rax) .b t.epilogueTested) rax rsp (frameOffCallDepth + 8))))
      (callxChecks maxD tv ns t.directDepthFault t.epilogueTested ++ calleeItems 5 step) := by
    intro c
    unfold callxChecks
    split <;> unfold emitX64CalleeFrame emitX64TargetCheck <;>
      simp only [heldRegs_at, List.foldl_cons, List.foldl_nil] <;> apply Emits.via <;>
      simp only [compactChecks, wideChecks, targetCheck, thunkGuard, calleeItems, pushItems, proHead,
        heldRegs_at, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append, List.append_nil] <;> rfl
  have h2 : ∀ c : CodeBuf, Emits c (emitJmpReg (emitLeaRipFixup (emitMov64mr (emitMov64mr (emitShift64imm (emitAlu32ri32 (emitJmpRel8
        (emitAlu64rr (emitMovsxd (emitJccRel8 (emitTest32rr c rax rax) .ns 8) rdx rax) .add rdx rcx) 27) .and rax 0x3FFFFFFF) .shl rax 3)
          rsp 16 rax) rsp 24 rdx) rdx t.coldMidShared) rdx) (dispatchItems t.coldMidShared) := by
    intro c
    apply Emits.via
    unfold dispatchItems
    eitems
  have h := ((h1 b).trans (lookup_emits _ t.pcTable rdx)).trans (h2 _)
  have cv : ∀ {xs ys : List Item} {b b' : CodeBuf}, Emits b b' xs → xs = ys → Emits b b' ys := fun h e => e ▸ h
  refine cv h ?_
  unfold callxStub
  simp only [List.append_assoc, List.cons_append]

#trjitt_verify_axioms Emits.patch8
#trjitt_verify_axioms lookup_emits
#trjitt_verify_axioms rsbPcTable_emits
#trjitt_verify_axioms callxSite_emits
#trjitt_verify_axioms callxStub_emits

end Trjitt.Backend.X64OpSimCall
