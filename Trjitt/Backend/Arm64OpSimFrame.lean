import Trjitt.Backend.Arm64PlanDefs
import Trjitt.Backend.Arm64FrameHost
import Trjitt.Backend.FrameGuest
import Trjitt.Backend.Arm64OpSimBranch

/-!
# ARM64 simulation of the frame family, and of whole hot blocks

The emitted code of a fast-frame access has no bounds check: the optimizer has already placed the
access inside the current frame. `FrameInv` is the block invariant that makes it so. It extends
`HostInv` with the layout facts a store needs (disjoint host spans, caller frames inside the host
stack) and the position of `r10`: at least one whole frame above the base of the guest stack, and
not past its end.

`rel_block` closes the loop: a funded block of ALU and frame slots ending in any direct branch is
a trace that re-establishes the full relation at whichever successor the guest takes.
-/

namespace Trjitt.Backend.Arm64OpSimFrame

open BitVec
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics
open Trjitt.Tactics.LnsymSim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit
open Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.Arm64Encoder
open Trjitt.Emit.Arm64Stepper
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.BitVecBridges hiding uint64_toUInt32_toBitVec
open Trjitt.Backend.Arm64Emit
open Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.Arm64OpSim
open Trjitt.Backend.Arm64SliceSim
open Trjitt.Backend.Arm64OpSimAlu
open Trjitt.Backend.Arm64BranchHost
open Trjitt.Backend.Arm64OpSimBranch
open Trjitt.Backend.Arm64Rel
open Trjitt.Backend.Arm64FrameHost
open Trjitt.Backend.Arm64WholeSim
open Trjitt.Backend.Arm64IsaLemmas (xCu xTmp1 xTmp2 xTmp3 xFrameTop xCallDepth sbpfGpr_ne_31
  sbpfGpr_ne_xTmp1 sbpfGpr_ne_xTmp2 sbpfGpr_ne_xCu sbpfGpr_inj)

export Trjitt.Backend.FrameGuest (stackBase offsetOf_some frameFits offsetOf_frame stored load_stack
  store_stack guest_frameLoad guest_frameStoreReg guest_frameStoreImm guest_frameBump)

/-! ## The invariant -/

/-- `HostInv` plus what an unchecked frame access relies on. `F` is the stack frame size. -/
structure FrameInv (arena : NativeArena) (fixed calls : Bool) (fb : BitVec 64)
    (ret : Stk) (F : Nat) (st : PackedIrState) (s : ArmState) : Prop where
  inv : Inv arena fixed calls fb ret st s
  disj : NativeArenaDisjoint arena
  room : ∃ f : Nat, fb = arena.spBase + BitVec.ofNat 64 f ∧ ret.off st.vm.frames.size ≤ f ∧
    f ≤ arena.spSize
  vaddr : st.vm.mem.stack.vaddr = stackBase
  wr : st.vm.mem.stack.writable = true
  lo : stackBase.toNat + F ≤ (st.vm.getReg 10).toNat
  hi : (st.vm.getReg 10).toNat ≤ stackBase.toNat + st.vm.mem.stack.data.size

section Inv
variable {arena : NativeArena} {fixed calls : Bool} {fb : BitVec 64} {ret : Stk}
  {F : Nat}

theorem frameInv_quiet (st : PackedIrState) (s : ArmState) (st' : PackedIrState) (t : ArmState)
    (hq : Quiet st s st' t) (h : FrameInv arena fixed calls fb ret F st s) :
    FrameInv arena fixed calls fb ret F st' t := by
  have hi := inv_quiet arena fixed calls fb ret st s st' t hq h.inv
  obtain ⟨_, hm, hfr, h10⟩ := hq
  exact ⟨hi, h.disj, by rw [hfr]; exact h.room, by rw [hm]; exact h.vaddr, by rw [hm]; exact h.wr,
    by rw [h10]; exact h.lo, by rw [h10, hm]; exact h.hi⟩

theorem frameInv_frame (st : PackedIrState) (s t : ArmState)
    (hf : Arm64Frame defaultZoneMap scratchMask 0 s t)
    (h : FrameInv arena fixed calls fb ret F st s) : FrameInv arena fixed calls fb ret F st t :=
  frameInv_quiet st s st t ⟨hf, rfl, rfl, rfl⟩ h

theorem read_congr {s t : ArmState} : ∀ (n : Nat) (a : BitVec 64),
    (∀ k, k < n → t.mem (a + BitVec.ofNat 64 k) = s.mem (a + BitVec.ofNat 64 k)) →
    read_mem_bytes n a t = read_mem_bytes n a s
  | 0, _, _ => rfl
  | n + 1, a, h => by
    unfold read_mem_bytes
    have h0 := h 0 (by omega)
    simp only [BitVec.add_zero] at h0
    have h1 := read_congr (s := s) (t := t) n (a + 1#64) (fun k hk => by
      have := h (k + 1) (by omega)
      rw [show a + 1#64 + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k + 1) by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [toNat_add, toNat_ofNat]; omega]
      exact this)
    simp only [read_mem, read_store, h0, h1]

/-- A store inside the guest stack region preserves the host invariant for the updated guest
    memory: the caller frames and the context lie in other host spans. -/
theorem HostInv.store {mem : GuestMem} {frames : Array CallFrame} {r10 : UInt64} {t : ArmState}
    (h : HostInv arena fixed calls fb ret mem frames r10 t) (hd : NativeArenaDisjoint arena)
    (hroom : ∃ f : Nat, fb = arena.spBase + BitVec.ofNat 64 f ∧ ret.off frames.size ≤ f ∧
      f ≤ arena.spSize)
    {mw : MemWidth} {o : Nat} (hb : o + mw.bytes.toNat ≤ mem.stack.data.size) (x : UInt64)
    (pc' : BitVec 64) :
    HostInv arena fixed calls fb ret (writeRegionBytes mem .stack o mw x) frames r10
      (w .PC pc' (write_mem_bytes mw.bytes.toNat (arena.stackPtr + BitVec.ofNat 64 o)
        (setWidth (mw.bytes.toNat * 8) x.toBitVec) t)) := by
  have hp : ProgramLoadedAt t arena.codeBase [] := by intro i hi; simp at hi
  obtain ⟨hm', hc', _, _, hsp⟩ := writeRegionBytes_lnsym_preserves_arena arena mem t []
    .stack (by decide) o mw x hd h.gmem h.ctx hp hb
  obtain ⟨f, hf, h1, h2⟩ := hroom
  have reg : ∀ fld, fld ≠ StateField.PC →
      r fld (w .PC pc' (write_mem_bytes mw.bytes.toNat (arena.stackPtr + BitVec.ofNat 64 o)
        (setWidth (mw.bytes.toNat * 8) x.toBitVec) t)) = r fld t :=
    fun fld hne => (r_of_w_different hne).trans r_of_write_mem_bytes
  -- a word of a caller frame
  have rd : ∀ (j : Nat), j < frames.size → ∀ c, c + 8 ≤ ret.span j →
      read_mem_bytes 8 (frameAt ret fb j + BitVec.ofNat 64 c)
        (w .PC pc' (write_mem_bytes mw.bytes.toNat (arena.stackPtr + BitVec.ofNat 64 o)
          (setWidth (mw.bytes.toNat * 8) x.toBitVec) t)) =
      read_mem_bytes 8 (frameAt ret fb j + BitVec.ofNat 64 c) t := by
    intro j hj c hc
    have ho := ret.off_lt hj
    have hs : ret.off (j + 1) = ret.off j + ret.span j := rfl
    refine read_congr 8 _ (fun k hk => ?_)
    have ha : frameAt ret fb j + BitVec.ofNat 64 c + BitVec.ofNat 64 k =
        arena.spBase + BitVec.ofNat 64 (f - ret.off (j + 1) + c + k) := by
      obtain ⟨g, rfl⟩ : ∃ g, f = g + ret.off (j + 1) := ⟨f - ret.off (j + 1), by omega⟩
      unfold frameAt
      rw [hf, Nat.add_sub_cancel, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel,
        BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rw [ha, ArmState.mem_w_eq_mem]
    exact hsp _ (by omega)
  refine ⟨hc'.of_w (by decide), hm'.of_w _ _, fun hc => (reg _ (by decide)).trans (h.depth hc),
    (reg _ (by decide)).trans h.top, (reg _ (by decide)).trans h.fp,
    (reg _ (by decide)).trans h.sp, h.chain.congr rd (fun _ => reg _ (by decide)) fun _ => rfl⟩

/-- Moving `r10` and the pinned register by the same amount preserves the host invariant. -/
theorem HostInv.bump {mem : GuestMem} {frames : Array CallFrame} {r10 d : UInt64}
    {s t : ArmState}
    (hf : Arm64Frame defaultZoneMap (regBit (gprOf 10).toNat |||
      (regBit xFrameTop.toNat ||| regBit xTmp1.toNat)) 0 s t)
    (h : HostInv arena fixed calls fb ret mem frames r10 s)
    (ht : r (.GPR xFrameTop) t = r (.GPR xFrameTop) s + d.toBitVec) :
    HostInv arena fixed calls fb ret mem frames (r10 + d) t := by
  have hmem : t.mem = s.mem := hf.mem_eq_of_pure
  have rd := fun n a => read_mem_bytes_of_mem_eq hmem n a
  refine ⟨hf.preserve_ctxMetadataLoaded_pure (by decide) h.ctx,
    hf.preserve_guestMemMapped_pure h.gmem,
    fun hc => (hf.gpr xCallDepth (by decide)).trans (h.depth hc), ?_,
    (hf.gpr 29#5 (by decide)).trans h.fp, hf.sp.trans h.sp,
    h.chain.congr (fun _ _ _ _ => rd _ _) (fun _ => hf.gpr 30#5 (by decide)) fun _ => rfl⟩
  · rw [ht, h.top]
    unfold hostFrameTop
    rw [UInt64.toBitVec_add]
    simp only [BitVec.sub_eq_add_neg]
    ac_rfl

end Inv

/-! ## Guest side -/

/-! ## Slots -/

section Slots
variable {arena : NativeArena} {fixed calls : Bool} {fb : BitVec 64} {ret : Stk}
  {F : Nat} {base : BitVec 64} {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
  {s : ArmState}

theorem bias_zero (p a d c : BitVec 64) : p + (a - c) + d = p + (a + d - c) := by
  simp only [BitVec.sub_eq_add_neg]
  ac_rfl

theorem bias_cancel (p a d c k : BitVec 64) : p + (a - c) - k + (d + k) = p + (a + d - c) := by
  rw [BitVec.add_comm d k, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  exact bias_zero p a d c

/-- The pinned register plus the emitted displacement is the host address of the stack byte. -/
theorem frame_address_of {m : GuestMem} {r10 : UInt64} (htop : r (.GPR xFrameTop) s = hostFrameTop arena fixed r10)
    (hv : m.stack.vaddr = stackBase) {mw : MemWidth} {off : Int16} {o : Nat}
    (ho : m.stack.offsetOf (r10 + sextInt64 off.toInt) mw.bytes = some o) :
    r (.GPR xFrameTop) s + BitVec.ofInt 64 (off.toInt + if fixed then 4096 else 0) =
      arena.stackPtr + BitVec.ofNat 64 o := by
  rw [(offsetOf_some ho).1, htop, hv, UInt64.toBitVec_add]
  change _ = arena.stackPtr + (r10.toBitVec + BitVec.ofInt 64 off.toInt - 0x200000000#64)
  unfold hostFrameTop
  cases fixed <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [Int.add_zero, BitVec.sub_zero]
    exact bias_zero _ _ _ _
  · rw [BitVec.ofInt_add]
    exact bias_cancel _ _ _ _ _

theorem frame_address (h : FrameInv arena fixed calls fb ret F st s) {mw : MemWidth} {off : Int16}
    {o : Nat} (ho : st.vm.mem.stack.offsetOf (st.vm.getReg 10 + sextInt64 off.toInt) mw.bytes = some o) :
    r (.GPR xFrameTop) s + BitVec.ofInt 64 (off.toInt + if fixed then 4096 else 0) =
      arena.stackPtr + BitVec.ofNat 64 o := frame_address_of h.inv.top h.vaddr ho

theorem stack_read (h : FrameInv arena fixed calls fb ret F st s) {mw : MemWidth} {o : Nat}
    (hb : o + mw.bytes.toNat ≤ st.vm.mem.stack.data.size) :
    setWidth 64 (read_mem_bytes mw.bytes.toNat (arena.stackPtr + BitVec.ofNat 64 o) s) =
      (readRegionBytes st.vm.mem.stack mw o).toBitVec := by
  apply lnsym_read_mem_bytes_eq_readRegionBytes s arena.stackPtr st.vm.mem.stack mw o
  intro k hk
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (h.inv.gmem.region_synced .stack).2 (o + k) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk o) hb)

/-- The two addressing decisions of the emitter, with the displacement each uses. -/
theorem frameAddr_cases {fixed : Bool} {mw : MemWidth} {off : Int16} (h : off.toInt ≤ 0) :
    (∃ v : Int16, frameAddr fixed mw off = .signed v ∧
      v.toInt = off.toInt + if fixed then 4096 else 0) ∨
    (∃ d : Nat, frameAddr fixed mw off = .scaled d ∧
      (d : Int) = off.toInt + if fixed then 4096 else 0) := by
  have hlo : -32768 ≤ off.toInt := off.toBitVec.le_toInt
  unfold frameAddr
  cases fixed <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact .inl ⟨off, by simp [show ¬ 255 < off.toInt by omega], by omega⟩
  · split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact .inr ⟨_, rfl, by omega⟩
    · exact .inl ⟨_, rfl, int16_ofInt_toInt_eq _ (by omega) (by omega)⟩

theorem slot_of_store {im : ByteArray} {n j o : Nat} {mw : MemWidth} {x : UInt64}
    (hrel : Boundary s st (n + 1)) (hI : FrameInv arena fixed calls fb ret F st s)
    (hb : o + mw.bytes.toNat ≤ st.vm.mem.stack.data.size)
    (guest : stepPackedIr ir sys st = .cont (stored st o mw x))
    (host : StoreHost base im s j mw.bytes.toNat (arena.stackPtr + BitVec.ofNat 64 o)
      (setWidth (mw.bytes.toNat * 8) x.toBitVec)) :
    SlotStep (Keep (FrameInv arena fixed calls fb ret F)) base im ir sys st s n (st.vm.pc + 1) j := by
  obtain ⟨m, k, t, hrun, hf, hk, h1, hat⟩ := host
  have hIt : FrameInv arena fixed calls fb ret F st t := frameInv_frame st s t (quietFrame hf hk.2.2 rfl) hI
  have hbt : Boundary t (charged st (st.vm.pc + 1)) n := boundary_charged hrel hf hk
  refine ⟨_, _, k + 1, guest, rfl, rfl, rfl, rfl, hrun.trans h1, ?_, hat, ?_⟩
  · exact ⟨((r_of_w_different (by decide)).trans r_of_write_mem_bytes).trans hbt.1,
      ((r_of_w_different (by decide)).trans r_of_write_mem_bytes).trans hbt.2.1, fun i =>
      ((r_of_w_different (fun h => StateField.noConfusion h)).trans r_of_write_mem_bytes).trans
        (hbt.2.2 i)⟩
  · exact ⟨HostInv.store hIt.inv hIt.disj hIt.room hb x _, hIt.disj, hIt.room, hIt.vaddr, hIt.wr,
      hIt.lo, by
        change _ ≤ _ + (writeBytesLE st.vm.mem.stack.data o mw x).size
        rw [writeBytesLE_size]; exact hIt.hi⟩

/-- The frame fragment. The emitter's frame ABI must be the one the invariant describes, and
    the guest stack is contiguous. -/
def frameFrag (fixed : Bool) (F : Nat) : Frag := fun ir env _ op =>
  OperandWf ir ∧ fixedFrame4K env.ver env.cfg = fixed ∧ ir.cfg.enableStackFrameGaps = false ∧
    frameSlot F op = true

theorem fits_nonpos {mw : MemWidth} {off : Int16} (h : frameFits F mw off = true) :
    off.toInt ≤ 0 := by
  simp only [frameFits, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

section Host
variable {b cb : CodeBuf} {offs : Array UInt32} {env : EmitEnv} {i pc : Nat} {A : BitVec 64}

/-- The words of a fast-frame load. -/
theorem frameLoad_host {mw : MemWidth} {dst : Reg} {off : Int16} {x : UInt64} (hfix : fixedFrame4K env.ver env.cfg = fixed) (hfs : frameFits F mw off = true)
    (hok : dst.toNat < 10) (here : Here base (applyArm64Fixups cb offs) b i s)
    (ha : r (.GPR xFrameTop) s + BitVec.ofInt 64 (off.toInt + if fixed then 4096 else 0) = A)
    (hv : setWidth 64 (read_mem_bytes mw.bytes.toNat A s) = x.toBitVec) (ext : CodeBufExtends (emitOpToBuf b env pc (.fastFrameLoad mw dst off)) cb) :
    AluHost base (applyArm64Fixups cb offs) dst s (emitOpToBuf b env pc (.fastFrameLoad mw dst off)) (i + measureOpWords env pc (.fastFrameLoad mw dst off)) x := by
  rw [← ha] at hv
  simp only [emitOpToBuf, measureOpWords, hfix] at ext ⊢
  rcases frameAddr_cases (fixed := fixed) (mw := mw) (fits_nonpos hfs) with ⟨v, e, hd⟩ | ⟨d, e, hd⟩ <;>
    simp only [e] at ext ⊢ <;> rw [← hd] at hv
  · exact loadSigned_host hok here hv ext
  · exact loadScaled_host hok (by decide) (by
      have : ∀ k : Fin 10, Arm64IsaLemmas.sbpfGpr k.val ≠ xFrameTop := by decide
      exact this ⟨dst.toNat, hok⟩) here hv ext

/-- The words of a fast-frame store of a register. -/
theorem frameStoreReg_host {mw : MemWidth} {src : Reg} {off : Int16} (hfix : fixedFrame4K env.ver env.cfg = fixed) (hfs : frameFits F mw off = true)
    (hok : src.toNat < 11) (here : Here base (applyArm64Fixups cb offs) b i s)
    (ha : r (.GPR xFrameTop) s + BitVec.ofInt 64 (off.toInt + if fixed then 4096 else 0) = A)
    (ext : CodeBufExtends (emitOpToBuf b env pc (.fastFrameStoreReg mw src off)) cb) :
    StoreHost base (applyArm64Fixups cb offs) s (i + measureOpWords env pc (.fastFrameStoreReg mw src off)) mw.bytes.toNat A
      (setWidth (mw.bytes.toNat * 8) (storeReg (gprOf src) s)) := by
  rw [← ha]
  simp only [emitOpToBuf, measureOpWords, hfix] at ext ⊢
  rcases frameAddr_cases (fixed := fixed) (mw := mw) (fits_nonpos hfs) with ⟨v, e, hd⟩ | ⟨d, e, hd⟩ <;>
    simp only [e] at ext ⊢ <;> rw [← hd]
  · exact storeSigned_host (sbpfGpr_ne_xTmp1 hok) here ext
  · exact storeScaled_host (by decide) (by decide) (sbpfGpr_ne_xTmp1 hok) here ext

/-- The operand of a store of a constant: `XZR` for zero, else the second scratch register. -/
theorem immOperand_host {imm : Int32} (here : Here base (applyArm64Fixups cb offs) b i s) :
    ∀ {bb : CodeBuf}, bb = (if imm == 0 then b else emitMovImm64ToBuf b xTmp2 (sext32To64 imm)) →
      CodeBufExtends bb cb → ∃ (m : UInt32) (t : ArmState),
        HostRun base (applyArm64Fixups cb offs) m s bb
          (i + if imm == 0 then 0 else measureMovImm64Words (sext32To64 imm)) t ∧
        Keeps m (fun _ => True) ∧
        storeReg (if imm == 0 then 31#5 else xTmp2) t = (sext32To64 imm).toBitVec ∧
        ∀ rn, rn ≠ xTmp2 → r (.GPR rn) t = r (.GPR rn) s := by
  rintro _ rfl e
  by_cases hz : (imm == 0) = true
  · simp only [hz, ↓reduceIte] at e ⊢
    obtain rfl : imm = 0 := eq_of_beq hz
    exact ⟨0, s, .refl here, keeps_zero _, by simp only [storeReg, ↓reduceIte]; decide, fun _ _ => rfl⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at e ⊢
    obtain ⟨t, hr, ht⟩ := run_mov (rd := xTmp2) (by decide) (sext32To64 imm) here e
    exact ⟨_, t, hr, keeps_tmp2 _, by unfold storeReg; rw [ite_eq_right (by decide)]; exact ht,
      fun rn hn => hr.frame.gpr _ (regBit_disj_of_ne (Ne.symm hn))⟩

/-- **A store of a constant at a scaled displacement** from the frame register or a window register. -/
theorem storeScaledImm_host {rn : BitVec 5} (hft : rn ≠ 31#5) (hr1 : rn ≠ xTmp1) (hr2 : rn ≠ xTmp2) {mw : MemWidth} {d : Nat} {imm : Int32}
    (here : Here base (applyArm64Fixups cb offs) b i s) (ext : CodeBufExtends (emitFastWinStoreImmToBuf b rn mw d imm) cb) :
    StoreHost base (applyArm64Fixups cb offs) s (i + measureFastWinStoreImmWords mw d imm) mw.bytes.toNat (r (.GPR rn) s + BitVec.ofNat 64 d)
      (setWidth (mw.bytes.toNat * 8) (sext32To64 imm).toBitVec) := by
  have hne : (if imm == 0 then 31#5 else xTmp2) ≠ xTmp1 := by split <;> decide
  have ext' : CodeBufExtends (emitFastWinStoreRegToBuf (if imm == 0 then b else emitMovImm64ToBuf b xTmp2 (sext32To64 imm)) rn mw
      (if imm == 0 then 31#5 else xTmp2) d) cb := by
    unfold emitFastWinStoreImmToBuf at ext
    cases hz : (imm == 0) <;> simp only [hz, Bool.false_eq_true, ↓reduceIte] at ext ⊢ <;> exact ext
  obtain ⟨m, t, hr, hk, hx, ho⟩ := immOperand_host here rfl ((ext_storeScaled _ _ _ _ _).trans ext')
  have hs := (storeScaled_host hft hr1 hne hr.here ext').prepend hr hk
  rw [hx, ho rn hr2] at hs
  exact hs.cast (by unfold measureFastWinStoreImmWords; omega)

/-- The words of a fast-frame store of a constant. -/
theorem frameStoreImm_host {mw : MemWidth} {off : Int16} {imm : Int32} (hfix : fixedFrame4K env.ver env.cfg = fixed) (hfs : frameFits F mw off = true)
    (here : Here base (applyArm64Fixups cb offs) b i s)
    (ha : r (.GPR xFrameTop) s + BitVec.ofInt 64 (off.toInt + if fixed then 4096 else 0) = A)
    (ext : CodeBufExtends (emitOpToBuf b env pc (.fastFrameStoreImm mw off imm)) cb) :
    StoreHost base (applyArm64Fixups cb offs) s (i + measureOpWords env pc (.fastFrameStoreImm mw off imm)) mw.bytes.toNat A
      (setWidth (mw.bytes.toNat * 8) (sext32To64 imm).toBitVec) := by
  have hne : (if imm == 0 then 31#5 else xTmp2) ≠ xTmp1 := by split <;> decide
  simp only [emitOpToBuf, measureOpWords, hfix] at ext ⊢
  rcases frameAddr_cases (fixed := fixed) (mw := mw) (fits_nonpos hfs) with ⟨v, e, hd⟩ | ⟨d, e, hd⟩ <;>
    simp only [e] at ext ⊢ <;> rw [← hd] at ha
  · have ext' : CodeBufExtends (storeSigned (if imm == 0 then b
        else emitMovImm64ToBuf b xTmp2 (sext32To64 imm)) mw (if imm == 0 then 31#5 else xTmp2) v) cb := by
      unfold emitFastFrameStoreImmToBuf at ext
      cases hz : (imm == 0) <;> simp only [hz, Bool.false_eq_true, ↓reduceIte] at ext ⊢ <;> exact ext
    obtain ⟨m, t, hr, hk, hx, hft⟩ := immOperand_host here rfl ((ext_storeSigned _ _ _ _).trans ext')
    have hs := (storeSigned_host hne hr.here ext').prepend hr hk
    rw [hx, hft _ (by decide), ha] at hs
    exact hs.cast (by unfold measureFastFrameStoreImmWords; omega)
  · have h := storeScaledImm_host (imm := imm) (rn := xFrameTop) (by decide) (by decide) (by decide) here ext
    rw [show BitVec.ofNat 64 d = BitVec.ofInt 64 (d : Int) by simp, ha] at h
    exact h

end Host

/-- **Every fast-frame load and store**, 1, 2, 4 and 8 bytes, register and immediate. -/
theorem invSim_frame (arena : NativeArena) (fixed calls : Bool) (fb : BitVec 64)
    (ret : Stk) (F : Nat) (base : BitVec 64) :
    InvSim (FrameInv arena fixed calls fb ret F) base (frameFrag fixed F) := by
  intro b cb offs env i n ir sys st s hfrag hsize hcu hpc hcold hrel hw hsz ext hat hI
  obtain ⟨hwf, hfix, hg, hfs⟩ := hfrag
  have hok := hwf _ hpc
  have here : Here base (applyArm64Fixups cb offs) b i s := ⟨hrel.1, hw, hsz, hat⟩
  generalize hop : ir.getSlot st.vm.pc = op at hfs ext hok ⊢
  cases op <;> simp only [frameSlot, Bool.false_eq_true] at hfs
  case fastFrameLoad mw dst off =>
    simp only [IrOpView.operandOk, wregOk, decide_eq_true_eq] at hok
    obtain ⟨o, ho⟩ := offsetOf_frame hfs hI.vaddr hI.lo hI.hi
    have hb := (offsetOf_some ho).2
    refine (slot_of_alu (b' := emitOpToBuf b env st.vm.pc (.fastFrameLoad mw dst off)) hok hsize hrel (guest_frameLoad hcu hpc hcold hop hg ho) ?_).keep
      frameInv_quiet hI
    exact frameLoad_host hfix hfs hok here (frame_address hI ho) (stack_read hI hb) ext
  case fastFrameStoreReg mw src off =>
    simp only [IrOpView.operandOk, rregOk, decide_eq_true_eq] at hok
    obtain ⟨o, ho⟩ := offsetOf_frame hfs hI.vaddr hI.lo hI.hi
    have ha := frame_address hI ho
    have hx : storeReg (gprOf src) s = (st.vm.getReg src).toBitVec := by
      have hne : gprOf src ≠ 31#5 := sbpfGpr_ne_31 hok
      unfold storeReg
      rw [ite_eq_right hne]
      exact boundaryReg hrel hok
    refine slot_of_store hrel hI (offsetOf_some ho).2 (guest_frameStoreReg hcu hpc hcold hop hg hI.wr ho) ?_
    rw [← hx]
    exact frameStoreReg_host hfix hfs hok here ha ext
  case fastFrameStoreImm mw off imm =>
    obtain ⟨o, ho⟩ := offsetOf_frame hfs hI.vaddr hI.lo hI.hi
    have ha := frame_address hI ho
    exact slot_of_store hrel hI (offsetOf_some ho).2 (guest_frameStoreImm hcu hpc hcold hop hg hI.wr ho) (frameStoreImm_host hfix hfs here ha ext)

/-! ### The manual stack bump -/

/-- Registers a frame bump may write. -/
def bumpMask : UInt32 := regBit (gprOf 10).toNat ||| (regBit xFrameTop.toNat ||| regBit xTmp1.toNat)

theorem bumpOf_emit {op : IrOpView} {delta : Int32} (h : bumpOf op = some delta) (b : CodeBuf) (env : EmitEnv) (pc : Nat) :
    emitOpToBuf b env pc op = emitFrameBumpToBuf b delta ∧ measureOpWords env pc op = measureFrameBumpWords delta := by
  cases op <;> simp only [bumpOf, reduceCtorEq, Option.some.injEq] at h
  · split at h
    · rename_i hc
      cases h
      simp only [emitOpToBuf, measureOpWords, hc, ↓reduceIte]
      exact ⟨trivial, trivial⟩
    · cases h
  · subst h; exact ⟨rfl, rfl⟩

theorem bumpOf_meta {op : IrOpView} {delta : Int32} (h : bumpOf op = some delta) : op.maxCu = 1 ∧ op.slotSpan = 1 ∧ op.slotStride = 1 ∧ opSlotStride op = 1 := by
  cases op <;> simp only [bumpOf, reduceCtorEq] at h <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem guest_bump {op : IrOpView} {delta : Int32} (h : bumpOf op = some delta) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = op) :
    stepPackedIr ir sys st = .cont (wrote st 10 (st.vm.getReg 10 + sext32To64 delta) (st.vm.pc + 1)) := by
  cases op with
  | alu64Imm aop dst imm =>
    simp only [bumpOf] at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, hc⟩ := hc
      cases aop <;> first | exact absurd hc (by decide) | exact guest_alu64Imm hcu hpc hcold hop rfl
    · cases h
  | frameBump d =>
    simp only [bumpOf, Option.some.injEq] at h
    subst h; exact guest_frameBump hcu hpc hcold hop
  | _ => simp only [bumpOf, reduceCtorEq] at h

/-- **A manual frame bump**: `r10` and the pinned
    register move together, so `HostInv` holds for the new `r10`. This is the only op besides
    calls and returns that writes `r10`. The position bounds of `FrameInv` are not among the
    conclusions: nothing bounds a manual bump. -/
theorem slot_frameBump {b cb : CodeBuf} {offs : Array UInt32} {env : EmitEnv} {i n : Nat} {op : IrOpView}
    {delta : Int32} (hb : bumpOf op = some delta) (hop : ir.getSlot st.vm.pc = op)
    (hsize : 11 ≤ st.vm.regs.size) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots)
    (hcold : st.coldMidBlock = false) (hrel : Boundary s st (n + 1)) (hw : CodeBufFixupsWf b)
    (hsz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (emitOpToBuf b env st.vm.pc op) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s) (hI : Inv arena fixed calls fb ret st s) :
    SlotStep (fun st s st' t => Arm64Frame defaultZoneMap bumpMask 0 s t ∧ st'.vm.mem = st.vm.mem ∧ st'.vm.frames = st.vm.frames ∧ Inv arena fixed calls fb ret st' t) base (applyArm64Fixups cb offs) ir sys st s n
      (st.vm.pc + 1) (i + measureOpWords env st.vm.pc op) := by
  obtain ⟨em, mm⟩ := bumpOf_emit hb b env st.vm.pc
  rw [em] at ext
  rw [mm]
  have here : Here base (applyArm64Fixups cb offs) b i s := ⟨hrel.1, hw, hsz, hat⟩
  have h10 : gprOf 10 ≠ 31#5 := by decide
  have hft : xFrameTop ≠ 31#5 := by decide
  have ht1 : xTmp1 ≠ 31#5 := by decide
  -- the host adds the same amount to both registers
  have host : ∃ (m : UInt32) (t : ArmState), HostRun base (applyArm64Fixups cb offs) m s
      (emitFrameBumpToBuf b delta)
      (i + measureFrameBumpWords delta) t ∧ ((m &&& bumpMask) == m) = true ∧
      r (.GPR (gprOf 10)) t = r (.GPR (gprOf 10)) s + (sext32To64 delta).toBitVec ∧
      r (.GPR xFrameTop) t = r (.GPR xFrameTop) s + (sext32To64 delta).toBitVec := by
    have he : (sext32To64 delta).toBitVec = BitVec.ofInt 64 delta.toInt := rfl
    unfold emitFrameBumpToBuf at ext ⊢; unfold measureFrameBumpWords; dsimp only at ext ⊢
    split at ext <;> rename_i c0 <;> simp only [c0, ↓reduceIte, Bool.false_eq_true]
    · have hz : (sext32To64 delta).toBitVec = 0#64 := by
        rw [sext_of_toInt_zero (by simpa using c0)]; rfl
      exact ⟨0, s, .refl here, by decide, by rw [hz, BitVec.add_zero], by rw [hz, BitVec.add_zero]⟩
    split at ext <;> rename_i c1 <;> simp only [c1, ↓reduceIte, Bool.false_eq_true]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at c1
      obtain ⟨t, hr, ht⟩ := run_word (.of_step fun _ => stepSpec_addImm64 _ _ (gprOf 10) (gprOf 10)
        (BitVec.ofNat 12 delta.toInt.toNat) h10) here ((CodeBufExtends.emitArm64Word _ _).trans ext)
      obtain ⟨u, hr', hu⟩ := run_word (.of_step fun _ => stepSpec_addImm64 _ _ xFrameTop xFrameTop
        (BitVec.ofNat 12 delta.toInt.toNat) hft) hr.here ext
      refine ⟨_, u, hr.trans hr', by decide, ?_, ?_⟩
      · rw [hr'.frame.gpr (gprOf 10) (by decide), ht, he, add12_ofInt _ _ (by omega) (by omega)]
      · rw [hu, hr.frame.gpr xFrameTop (by decide), he, add12_ofInt _ _ (by omega) (by omega)]
    split at ext <;> rename_i c2 <;> simp only [c2, ↓reduceIte, Bool.false_eq_true]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at c2
      obtain ⟨t, hr, ht⟩ := run_word (.of_step fun _ => stepSpec_subImm64 _ _ (gprOf 10) (gprOf 10)
        (BitVec.ofNat 12 (-delta.toInt).toNat) h10) here ((CodeBufExtends.emitArm64Word _ _).trans ext)
      obtain ⟨u, hr', hu⟩ := run_word (.of_step fun _ => stepSpec_subImm64 _ _ xFrameTop xFrameTop
        (BitVec.ofNat 12 (-delta.toInt).toNat) hft) hr.here ext
      refine ⟨_, u, hr.trans hr', by decide, ?_, ?_⟩
      · rw [hr'.frame.gpr (gprOf 10) (by decide), ht, he, sub12_ofInt _ _ (by omega) (by omega)]
      · rw [hu, hr.frame.gpr xFrameTop (by decide), he, sub12_ofInt _ _ (by omega) (by omega)]
    split at ext <;> rename_i c3 <;> simp only [c3, ↓reduceIte, Bool.false_eq_true]
    · obtain ⟨t, hr, ht⟩ := run_word (.of_step fun _ => stepSpec_addPage _ _ (gprOf 10) (gprOf 10) delta.toInt h10 c3) here
        ((CodeBufExtends.emitArm64Word _ _).trans ext)
      obtain ⟨u, hr', hu⟩ := run_word (.of_step fun _ => stepSpec_addPage _ _ xFrameTop xFrameTop delta.toInt hft c3) hr.here ext
      exact ⟨_, u, hr.trans hr', by decide, by rw [hr'.frame.gpr (gprOf 10) (by decide), ht, he], by rw [hu, hr.frame.gpr xFrameTop (by decide), he]⟩
    · have e2 := (CodeBufExtends.emitArm64Word _ _).trans ext
      obtain ⟨t, hr, ht⟩ := run_mov ht1 (sext32To64 delta) here
        ((CodeBufExtends.emitArm64Word _ _).trans e2)
      obtain ⟨u, hr', hu⟩ := run_word (.of_step fun _ => stepSpec_addReg64 _ _ (gprOf 10) (gprOf 10)
        xTmp1 h10 h10 ht1) hr.here e2
      obtain ⟨u', hr'', hu'⟩ := run_word (.of_step fun _ => stepSpec_addReg64 _ _ xFrameTop xFrameTop
        xTmp1 hft hft ht1) hr'.here ext
      refine ⟨_, u', ((hr.trans hr').trans hr''), by decide, ?_, ?_⟩
      · rw [hr''.frame.gpr (gprOf 10) (by decide), hu, ht, hr.frame.gpr (gprOf 10) (by decide)]
      · rw [hu', hr'.frame.gpr xTmp1 (by decide), ht, hr'.frame.gpr xFrameTop (by decide),
          hr.frame.gpr xFrameTop (by decide)]
  obtain ⟨m, t, ⟨⟨k, hrun⟩, hf, hhere⟩, hm, e10, etop⟩ := host
  have hfb : Arm64Frame defaultZoneMap bumpMask 0 s t := hf.weaken hm (by decide)
  have hr10 : r (.GPR (gprOf 10)) s = (st.vm.getReg 10).toBitVec := boundaryReg hrel (by decide)
  refine ⟨_, t, k, guest_bump hb hcu hpc hcold hop, rfl, rfl,
    by simp [wrote, PackedIrState.setReg, VmState.setReg], rfl, hrun, ?_, hhere.at', ?_⟩
  · refine boundary_of_frame hrel hfb rfl (by unfold Spares; decide) (fun j => ?_)
    by_cases hj : j.val = 10
    · obtain ⟨j, hjl⟩ := j
      dsimp only at hj
      subst hj
      change r (.GPR (gprOf 10)) t = ((VmState.setReg _ 10 _).getReg 10).toBitVec
      rw [vmState_getReg_setReg_self _ 10 _ (by change 10 < st.vm.regs.size; omega), e10, hr10]
      rfl
    · have hsp : ∀ k : Fin 11, k.val ≠ 10 →
          ((bumpMask &&& regBit (Arm64IsaLemmas.sbpfGpr k.val).toNat) == 0) = true := by decide
      rw [hfb.gpr _ (hsp j hj), hrel.2.2 j]
      change _ = ((VmState.setReg _ 10 _).getReg j.val.toUInt8).toBitVec
      have hne : ∀ k : Fin 11, k.val ≠ 10 → k.val.toUInt8 ≠ 10 := by decide
      rw [vmState_getReg_setReg_ne _ 10 _ _ (hne j hj)]
      rfl
  · have hq : Arm64Frame defaultZoneMap bumpMask 0 s t := hfb
    have e : (wrote st 10 (st.vm.getReg 10 + sext32To64 delta) (st.vm.pc + 1)).vm.getReg 10 =
        st.vm.getReg 10 + sext32To64 delta :=
      vmState_getReg_setReg_self _ 10 _ (by change 10 < st.vm.regs.size; omega)
    refine ⟨hfb, rfl, rfl, ?_⟩
    change HostInv arena fixed calls fb ret st.vm.mem st.vm.frames _ t
    rw [e]
    exact HostInv.bump hq hI etop

/-! ## Whole hot blocks -/

/-- The interior slots of a hot block of `plan`: ALU and frame slots that do not end an
    emission unit. -/
def interior (plan : MachPlan) (fixed : Bool) (F : Nat) : Frag := fun ir env pc op =>
  (aluFrag ir env pc op ∨ frameFrag fixed F ir env pc op) ∧ machPlanEndsUnit ir plan pc = false

theorem invSim_interior (arena : NativeArena) (fixed calls : Bool) (fb : BitVec 64)
    (ret : Stk) (F : Nat) (base : BitVec 64) (plan : MachPlan) :
    InvSim (FrameInv arena fixed calls fb ret F) base (interior plan fixed F) :=
  (((slotSim_alu base).toInv frameInv_quiet).union
    (invSim_frame arena fixed calls fb ret F base)).mono (fun _ _ _ _ h => h.1)

/-- **A funded hot block ending in any direct branch**, as a trace. For every operand-well-formed
    program and plan: if the header, the ALU and frame slots, and the branch are laid out in the
    relocated image, then from the full relation at the header of a guest that can pay the
    block, the host reaches a trace of the whole block. Its exit hands the full relation to
    `entry` at the branch target, or at the word after the branch. -/
theorem rel_block {b bj cb : CodeBuf} {offs : Array UInt32} {env : EmitEnv} {plan : MachPlan}
    {entry : PackedIrState → ArmState → Prop} {halt : ExitCode → VmState → ArmState → Prop}
    {i j jT pcEnd iEnd len : Nat} {tgt : UInt32} (sys : SyscallHandler)
    (hwf : OperandWf ir) (hver : env.ver = ir.version) (cost : UInt32)
    (hcost : cost.toNat = (ir.getSlot pcEnd).maxCu + len) (small : cost.toNat < 4096)
    (hw : CodeBufFixupsWf b)
    (site : BranchSite (b.emitArm64Word (encodeSubsImm64 xCu xCu (BitVec.ofNat 12 cost.toNat)))
      cb offs tgt (i + 1) j 18)
    (ext : CodeBufExtends (emitBlockHeaderToBuf b cost tgt) cb)
    (lay : Laid (interior plan fixed F) ir env cb st.vm.pc (i + 2) pcEnd iEnd len)
    (hend : machPlanEndsUnit ir plan pcEnd = true) (hpcEnd : pcEnd < ir.numSlots)
    (hb : branchSlot (ir.getSlot pcEnd) = true) (hwj : CodeBufFixupsWf bj)
    (hszj : bj.bytes.size = 4 * iEnd)
    (L : Link cb offs (env.pcToBlockId (takenPc pcEnd (ir.getSlot pcEnd))) iEnd
      (measureOpWords env pcEnd (ir.getSlot pcEnd)) jT
      (reachBits env (env.pcToBlockId (takenPc pcEnd (ir.getSlot pcEnd))) (ir.getSlot pcEnd)))
    (extJ : CodeBufExtends (emitOpToBuf bj env pcEnd (ir.getSlot pcEnd)) cb)
    (hsize : 11 ≤ st.vm.regs.size) (hcold : st.coldMidBlock = false)
    (hfund : (cost.toNat : Int) ≤ st.vm.cu.toInt) (hrel : Boundary s st 0)
    (hI : FrameInv arena fixed calls fb ret F st s)
    (hat : AtWord base (applyArm64Fixups cb offs) i s)
    (hentry : ∀ (taken : Bool) (st' : PackedIrState) (t : ArmState),
      st'.vm.pc = (if taken then takenPc pcEnd (ir.getSlot pcEnd)
        else pcEnd + (ir.getSlot pcEnd).slotSpan) →
      11 ≤ st'.vm.regs.size → st'.coldMidBlock = false → Boundary t st' 0 →
      FrameInv arena fixed calls fb ret F st' t →
      AtWord base (applyArm64Fixups cb offs)
        (if taken then jT else iEnd + measureOpWords env pcEnd (ir.getSlot pcEnd)) t →
      entry st' t) :
    ∃ k t, StepN arm64HostMachine k s t ∧
      Arm64CfgTrace ir plan sys entry halt cost.toNat st t := by
  have hpos : 0 < (ir.getSlot pcEnd).maxCu := by
    revert hb; cases ir.getSlot pcEnd <;> simp [branchSlot, IrOpView.maxCu]
  refine trace_block_small frameInv_frame
    (invSim_interior arena fixed calls fb ret F base plan) sys cost hcost hpos small hw site ext
    (fun _ h => h.2) lay hsize hcold hfund hrel hat hI
    (fun st1 t1 hp hs hc hcu1 hb1 ha1 hi1 => ?_)
  subst hp
  obtain ⟨taken, hspan⟩ := sim_branch base (n := 0) (sys := sys) hwf hver hb hs hcu1 hpcEnd hc
    (by rw [Nat.zero_add]; exact hb1) hwj hszj L extJ ha1
  exact trace_exit hb1 hend (hspan.keep frameInv_quiet hi1)
    (fun st' t h1 h2 h3 h4 h5 h6 => hentry taken st' t h1 (Nat.le_trans hs (Nat.le_of_eq h2.symm)) h3 h4 h6 h5)

end Slots

#trjitt_verify_axioms frameInv_quiet
#trjitt_verify_axioms HostInv.store
#trjitt_verify_axioms invSim_frame
#trjitt_verify_axioms slot_frameBump
#trjitt_verify_axioms invSim_interior
#trjitt_verify_axioms rel_block

end Trjitt.Backend.Arm64OpSimFrame
