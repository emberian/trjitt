import Trjitt.Backend.Arm64FrameHost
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

/-! ## The invariant -/

/-- Base of the guest stack. -/
abbrev stackBase : UInt64 := 0x200000000

/-- `HostInv` plus what an unchecked frame access relies on. `F` is the stack frame size. -/
structure FrameInv (arena : NativeArena) (fixed calls : Bool) (fb : BitVec 64)
    (ret : Nat → BitVec 64) (F : Nat) (st : PackedIrState) (s : ArmState) : Prop where
  inv : Inv arena fixed calls fb ret st s
  disj : NativeArenaDisjoint arena
  room : ∃ f : Nat, fb = arena.spBase + BitVec.ofNat 64 f ∧ 64 * st.vm.frames.size ≤ f ∧
    f ≤ arena.spSize
  vaddr : st.vm.mem.stack.vaddr = stackBase
  wr : st.vm.mem.stack.writable = true
  lo : stackBase.toNat + F ≤ (st.vm.getReg 10).toNat
  hi : (st.vm.getReg 10).toNat ≤ stackBase.toNat + st.vm.mem.stack.data.size

section Inv
variable {arena : NativeArena} {fixed calls : Bool} {fb : BitVec 64} {ret : Nat → BitVec 64}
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
    (hroom : ∃ f : Nat, fb = arena.spBase + BitVec.ofNat 64 f ∧ 64 * frames.size ≤ f ∧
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
  have rd : ∀ (j c : Nat), j < frames.size → c + 8 ≤ 64 →
      read_mem_bytes 8 (frameAt fb j + BitVec.ofNat 64 c)
        (w .PC pc' (write_mem_bytes mw.bytes.toNat (arena.stackPtr + BitVec.ofNat 64 o)
          (setWidth (mw.bytes.toNat * 8) x.toBitVec) t)) =
      read_mem_bytes 8 (frameAt fb j + BitVec.ofNat 64 c) t := by
    intro j c hj hc
    refine read_congr 8 _ (fun k hk => ?_)
    have ha : frameAt fb j + BitVec.ofNat 64 c + BitVec.ofNat 64 k =
        arena.spBase + BitVec.ofNat 64 (f - 64 * (j + 1) + c + k) := by
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 64 * (j + 1) := ⟨f - 64 * (j + 1), by omega⟩
      unfold frameAt
      rw [hf, Nat.add_sub_cancel, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel,
        BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rw [ha, ArmState.mem_w_eq_mem]
    exact hsp _ (by omega)
  refine ⟨hc'.of_w (by decide), hm'.of_w _ _, fun hc => (reg _ (by decide)).trans (h.depth hc),
    (reg _ (by decide)).trans h.top, (reg _ (by decide)).trans h.fp,
    (reg _ (by decide)).trans h.sp, fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨a6, a7, a8, a9, a10, atop⟩ := h.saved j hj
    have r0 := rd j 0 hj (by omega)
    rw [BitVec.add_zero] at r0
    exact ⟨r0.trans a6, (rd j 8 hj (by omega)).trans a7, (rd j 16 hj (by omega)).trans a8,
      (rd j 24 hj (by omega)).trans a9, (rd j 32 hj (by omega)).trans a10,
      (rd j 40 hj (by omega)).trans atop⟩
  · have hl := h.link j hj
    by_cases he : j + 1 = frames.size
    · rw [ite_eq_left he] at hl ⊢
      exact (reg _ (by decide)).trans hl
    · rw [ite_eq_right he] at hl ⊢
      exact (rd (j + 1) 48 (by omega) (by omega)).trans hl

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
    (hf.gpr 29#5 (by decide)).trans h.fp, hf.sp.trans h.sp, fun j hj => ?_, fun j hj => ?_⟩
  · rw [ht, h.top]
    unfold hostFrameTop
    rw [UInt64.toBitVec_add]
    simp only [BitVec.sub_eq_add_neg]
    ac_rfl
  · obtain ⟨a6, a7, a8, a9, a10, atop⟩ := h.saved j hj
    exact ⟨(rd _ _).trans a6, (rd _ _).trans a7, (rd _ _).trans a8, (rd _ _).trans a9,
      (rd _ _).trans a10, (rd _ _).trans atop⟩
  · have hl := h.link j hj
    rw [rd, hf.gpr 30#5 (by decide)]
    exact hl

end Inv

/-! ## Guest side -/

theorem offsetOf_some {rg : MemRegion} {a len : UInt64} {o : Nat} (h : rg.offsetOf a len = some o) :
    BitVec.ofNat 64 o = a.toBitVec - rg.vaddr.toBitVec ∧ o + len.toNat ≤ rg.data.size := by
  refine ⟨?_, memRegion_offsetOf_bounds h⟩
  unfold MemRegion.offsetOf at h
  split at h
  · dsimp only at h
    split at h
    · injection h with h
      rw [← h, ← UInt64.toBitVec_sub]
      apply BitVec.eq_of_toNat_eq
      rw [toNat_ofNat]
      exact Nat.mod_eq_of_lt (a - rg.vaddr).toBitVec.isLt
    · cases h
  · cases h

/-- The access at displacement `off` of width `mw` lies in the frame below `r10`. This is the
    condition under which the optimizer selects a fast-frame op on versions with fixed frames. -/
def frameFits (F : Nat) (mw : MemWidth) (off : Int16) : Bool :=
  decide (-(F : Int) ≤ off.toInt) && decide (off.toInt + mw.bytes.toNat ≤ 0)

/-- Inside the frame, the guest access hits the stack region. -/
theorem offsetOf_frame {F : Nat} {mw : MemWidth} {off : Int16} {rg : MemRegion} {r10 : UInt64}
    (hf : frameFits F mw off = true) (hv : rg.vaddr = stackBase)
    (lo : stackBase.toNat + F ≤ r10.toNat) (hi : r10.toNat ≤ stackBase.toNat + rg.data.size) :
    ∃ o, rg.offsetOf (r10 + sextInt64 off.toInt) mw.bytes = some o := by
  simp only [frameFits, Bool.and_eq_true, decide_eq_true_eq] at hf
  have hb : stackBase.toNat = 8589934592 := rfl
  have hlt : r10.toNat < 2 ^ 64 := r10.toBitVec.isLt
  have hoff : -32768 ≤ off.toInt := off.toBitVec.le_toInt
  have ha : (r10 + sextInt64 off.toInt).toNat = (r10.toNat + off.toInt).toNat := by
    change (r10.toBitVec + BitVec.ofInt 64 off.toInt).toNat = _
    rw [toNat_add, toNat_ofInt]
    change (r10.toNat + _) % _ = _
    omega
  have hw : 0 < mw.bytes.toNat := by cases mw <;> decide
  have hge : r10 + sextInt64 off.toInt ≥ rg.vaddr := by
    rw [hv]
    apply UInt64.le_iff_toNat_le.mpr
    rw [ha]
    omega
  have hsub : (r10 + sextInt64 off.toInt - rg.vaddr).toNat =
      (r10 + sextInt64 off.toInt).toNat - stackBase.toNat := by
    rw [hv] at hge ⊢
    exact UInt64.toNat_sub_of_le _ _ hge
  refine ⟨(r10 + sextInt64 off.toInt - rg.vaddr).toNat, ?_⟩
  unfold MemRegion.offsetOf
  rw [ite_eq_left hge]
  dsimp only
  rw [ite_eq_left (by rw [hsub, ha]; omega)]

section Guest
variable {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}

/-- One CU charged, `x` stored at stack offset `o`, control at the next slot. -/
def stored (st : PackedIrState) (o : Nat) (mw : MemWidth) (x : UInt64) : PackedIrState :=
  { st with
    vm := { st.vm with
      cu := st.vm.cu - 1, mem := (writeRegionBytes st.vm.mem .stack o mw x), pc := st.vm.pc + 1 }
    coldMidBlock := false }

theorem load_stack {cfg : AgaveConfig} {m : GuestMem} {mw : MemWidth} {a : UInt64} {o : Nat}
    (hg : cfg.enableStackFrameGaps = false) (h : m.stack.offsetOf a mw.bytes = some o) :
    m.loadWithCfg cfg mw a = some (readRegionBytes m.stack mw o) := by
  unfold GuestMem.loadWithCfg GuestMem.load
  simp only [hg, Bool.not_false, ↓reduceIte, h]
  cases mw <;> rfl

theorem store_stack {cfg : AgaveConfig} {m : GuestMem} {mw : MemWidth} {a x : UInt64} {o : Nat}
    (hg : cfg.enableStackFrameGaps = false) (hw : m.stack.writable = true)
    (h : m.stack.offsetOf a mw.bytes = some o) :
    m.storeWithCfg cfg mw a x = some (writeRegionBytes m .stack o mw x) := by
  unfold GuestMem.storeWithCfg GuestMem.store
  simp only [hg, Bool.not_false, ↓reduceIte, h]
  rw [ite_eq_left hw]
  rfl

theorem guest_frameLoad {mw : MemWidth} {dst : Reg} {off : Int16} {o : Nat}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .fastFrameLoad mw dst off)
    (hg : ir.cfg.enableStackFrameGaps = false)
    (ho : st.vm.mem.stack.offsetOf (st.vm.getReg 10 + sextInt64 off.toInt) mw.bytes = some o) :
    stepPackedIr ir sys st =
      .cont (wrote st dst (readRegionBytes st.vm.mem.stack mw o) (st.vm.pc + 1)) := by
  have hl : GuestMem.loadWithCfg ir.cfg st.vm.mem mw
      (VmState.getReg { st.vm with cu := st.vm.cu - 1 } 10 + sextInt64 off.toInt) =
      some (readRegionBytes st.vm.mem.stack mw o) := load_stack hg ho
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, hl, IrOpView.slotSpan, Bool.false_and]
  rfl

theorem guest_frameStoreReg {mw : MemWidth} {src : Reg} {off : Int16} {o : Nat}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .fastFrameStoreReg mw src off)
    (hg : ir.cfg.enableStackFrameGaps = false) (hw : st.vm.mem.stack.writable = true)
    (ho : st.vm.mem.stack.offsetOf (st.vm.getReg 10 + sextInt64 off.toInt) mw.bytes = some o) :
    stepPackedIr ir sys st = .cont (stored st o mw (st.vm.getReg src)) := by
  have hl : GuestMem.storeWithCfg ir.cfg st.vm.mem mw
      (VmState.getReg { st.vm with cu := st.vm.cu - 1 } 10 + sextInt64 off.toInt)
      (VmState.getReg { st.vm with cu := st.vm.cu - 1 } src) =
      some (writeRegionBytes st.vm.mem .stack o mw (st.vm.getReg src)) := store_stack hg hw ho
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, hl, IrOpView.slotSpan, Bool.false_and]
  rfl

theorem guest_frameStoreImm {mw : MemWidth} {off : Int16} {imm : Int32} {o : Nat}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .fastFrameStoreImm mw off imm)
    (hg : ir.cfg.enableStackFrameGaps = false) (hw : st.vm.mem.stack.writable = true)
    (ho : st.vm.mem.stack.offsetOf (st.vm.getReg 10 + sextInt64 off.toInt) mw.bytes = some o) :
    stepPackedIr ir sys st = .cont (stored st o mw (sext32To64 imm)) := by
  have hl : GuestMem.storeWithCfg ir.cfg st.vm.mem mw
      (VmState.getReg { st.vm with cu := st.vm.cu - 1 } 10 + sextInt64 off.toInt)
      (sext32To64 imm) =
      some (writeRegionBytes st.vm.mem .stack o mw (sext32To64 imm)) := store_stack hg hw ho
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, hl, IrOpView.slotSpan, Bool.false_and]
  rfl

theorem guest_frameBump {delta : Int32}
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hop : ir.getSlot st.vm.pc = .frameBump delta) :
    stepPackedIr ir sys st =
      .cont (wrote st 10 (st.vm.getReg 10 + sext32To64 delta) (st.vm.pc + 1)) := by
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, IrOpView.slotSpan, Bool.false_and]
  rfl

end Guest

/-! ## Slots -/

section Slots
variable {arena : NativeArena} {fixed calls : Bool} {fb : BitVec 64} {ret : Nat → BitVec 64}
  {F : Nat} {base : BitVec 64} {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState}
  {s : ArmState}

theorem bias_zero (p a d c : BitVec 64) : p + (a - c) + d = p + (a + d - c) := by
  simp only [BitVec.sub_eq_add_neg]
  ac_rfl

theorem bias_cancel (p a d c k : BitVec 64) : p + (a - c) - k + (d + k) = p + (a + d - c) := by
  rw [BitVec.add_comm d k, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  exact bias_zero p a d c

/-- The pinned register plus the emitted displacement is the host address of the stack byte. -/
theorem frame_address (h : FrameInv arena fixed calls fb ret F st s) {mw : MemWidth} {off : Int16}
    {o : Nat} (ho : st.vm.mem.stack.offsetOf (st.vm.getReg 10 + sextInt64 off.toInt) mw.bytes = some o) :
    r (.GPR xFrameTop) s + BitVec.ofInt 64 (off.toInt + if fixed then 4096 else 0) =
      arena.stackPtr + BitVec.ofNat 64 o := by
  rw [(offsetOf_some ho).1, h.inv.top, h.vaddr, UInt64.toBitVec_add]
  change _ = arena.stackPtr + ((st.vm.getReg 10).toBitVec + BitVec.ofInt 64 off.toInt - 0x200000000#64)
  unfold hostFrameTop
  cases fixed <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [Int.add_zero, BitVec.sub_zero]
    exact bias_zero _ _ _ _
  · rw [BitVec.ofInt_add]
    exact bias_cancel _ _ _ _ _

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
  · exact .inl ⟨off, rfl, by omega⟩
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

/-- Fast-frame accesses inside the frame of size `F`. -/
def frameSlot (F : Nat) : IrOpView → Bool
  | .fastFrameLoad mw _ off | .fastFrameStoreReg mw _ off | .fastFrameStoreImm mw off _ =>
    frameFits F mw off
  | _ => false

/-- The frame fragment. The emitter's frame ABI must be the one the invariant describes, and
    the guest stack is contiguous. -/
def frameFrag (fixed : Bool) (F : Nat) : Frag := fun ir env _ op =>
  OperandWf ir ∧ fixedFrame4K env.ver env.cfg = fixed ∧ ir.cfg.enableStackFrameGaps = false ∧
    frameSlot F op = true

theorem fits_nonpos {mw : MemWidth} {off : Int16} (h : frameFits F mw off = true) :
    off.toInt ≤ 0 := by
  simp only [frameFits, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- **Every fast-frame load and store**, 1, 2, 4 and 8 bytes, register and immediate. -/
theorem invSim_frame (arena : NativeArena) (fixed calls : Bool) (fb : BitVec 64)
    (ret : Nat → BitVec 64) (F : Nat) (base : BitVec 64) :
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
    have hv := stack_read hI hb
    rw [← frame_address hI ho] at hv
    refine (slot_of_alu (b' := emitOpToBuf b env st.vm.pc (.fastFrameLoad mw dst off)) hok hsize hrel (guest_frameLoad hcu hpc hcold hop hg ho) ?_).keep
      frameInv_quiet hI
    simp only [emitOpToBuf, measureOpWords, hfix] at ext ⊢
    rcases frameAddr_cases (fixed := fixed) (mw := mw) (fits_nonpos hfs) with ⟨v, e, hd⟩ | ⟨d, e, hd⟩ <;>
      simp only [e] at ext ⊢ <;> rw [← hd] at hv
    · exact loadSigned_host hok here hv ext
    · exact loadScaled_host hok here hv ext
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
    rw [← hx, ← ha]
    simp only [emitOpToBuf, measureOpWords, hfix] at ext ⊢
    rcases frameAddr_cases (fixed := fixed) (mw := mw) (fits_nonpos hfs) with ⟨v, e, hd⟩ | ⟨d, e, hd⟩ <;>
      simp only [e] at ext ⊢ <;> rw [← hd]
    · exact storeSigned_host (sbpfGpr_ne_xTmp1 hok) here ext
    · exact storeScaled_host (sbpfGpr_ne_xTmp1 hok) here ext
  case fastFrameStoreImm mw off imm =>
    obtain ⟨o, ho⟩ := offsetOf_frame hfs hI.vaddr hI.lo hI.hi
    have ha := frame_address hI ho
    refine slot_of_store hrel hI (offsetOf_some ho).2 (guest_frameStoreImm hcu hpc hcold hop hg hI.wr ho) ?_
    -- the operand register: `XZR` for zero, else the second scratch register
    have load : ∀ {bb : CodeBuf}, bb = (if imm == 0 then b else emitMovImm64ToBuf b xTmp2 (sext32To64 imm)) →
        CodeBufExtends bb cb → ∃ (m : UInt32) (t : ArmState),
          HostRun base (applyArm64Fixups cb offs) m s bb
            (i + if imm == 0 then 0 else measureMovImm64Words (sext32To64 imm)) t ∧
          Keeps m (fun _ => True) ∧
          storeReg (if imm == 0 then 31#5 else xTmp2) t = (sext32To64 imm).toBitVec ∧
          r (.GPR xFrameTop) t = r (.GPR xFrameTop) s := by
      rintro _ rfl e
      by_cases hz : (imm == 0) = true
      · simp only [hz, ↓reduceIte] at e ⊢
        obtain rfl : imm = 0 := eq_of_beq hz
        exact ⟨0, s, .refl here, keeps_zero _, by simp only [storeReg, ↓reduceIte]; decide, rfl⟩
      · simp only [hz, Bool.false_eq_true, ↓reduceIte] at e ⊢
        obtain ⟨t, hr, ht⟩ := run_mov (rd := xTmp2) (by decide) (sext32To64 imm) here e
        exact ⟨_, t, hr, keeps_tmp2 _, by unfold storeReg; rw [ite_eq_right (by decide)]; exact ht,
          hr.frame.gpr _ (by decide)⟩
    have hne : (if imm == 0 then 31#5 else xTmp2) ≠ xTmp1 := by split <;> decide
    simp only [emitOpToBuf, measureOpWords, hfix] at ext ⊢
    rcases frameAddr_cases (fixed := fixed) (mw := mw) (fits_nonpos hfs) with ⟨v, e, hd⟩ | ⟨d, e, hd⟩ <;>
      simp only [e] at ext ⊢ <;> rw [← hd] at ha
    · have ext' : CodeBufExtends (storeSigned (if imm == 0 then b
          else emitMovImm64ToBuf b xTmp2 (sext32To64 imm)) mw (if imm == 0 then 31#5 else xTmp2) v) cb := by
        unfold emitFastFrameStoreImmToBuf at ext
        cases hz : (imm == 0) <;> simp only [hz, Bool.false_eq_true, ↓reduceIte] at ext ⊢ <;> exact ext
      obtain ⟨m, t, hr, hk, hx, hft⟩ := load rfl ((ext_storeSigned _ _ _ _).trans ext')
      have hs := (storeSigned_host hne hr.here ext').prepend hr hk
      rw [hx, hft, ha] at hs
      exact hs.cast (by unfold measureFastFrameStoreImmWords; omega)
    · have ext' : CodeBufExtends (emitFastWinStoreRegToBuf (if imm == 0 then b
          else emitMovImm64ToBuf b xTmp2 (sext32To64 imm)) xFrameTop mw
          (if imm == 0 then 31#5 else xTmp2) d) cb := by
        unfold emitFastWinStoreImmToBuf at ext
        cases hz : (imm == 0) <;> simp only [hz, Bool.false_eq_true, ↓reduceIte] at ext ⊢ <;> exact ext
      obtain ⟨m, t, hr, hk, hx, hft⟩ := load rfl ((ext_storeScaled _ _ _ _).trans ext')
      have hs := (storeScaled_host hne hr.here ext').prepend hr hk
      rw [hx, hft, show BitVec.ofNat 64 d = BitVec.ofInt 64 (d : Int) by simp, ha] at hs
      exact hs.cast (by unfold measureFastWinStoreImmWords; omega)

/-! ### The manual stack bump -/

/-- Registers a frame bump may write. -/
def bumpMask : UInt32 := regBit (gprOf 10).toNat ||| (regBit xFrameTop.toNat ||| regBit xTmp1.toNat)

/-- **`frameBump`** (`add64 r10, imm` on versions with manual frames): `r10` and the pinned
    register move together, so `HostInv` holds for the new `r10`. This is the only op besides
    calls and returns that writes `r10`. The position bounds of `FrameInv` are not among the
    conclusions: nothing bounds a manual bump. -/
theorem slot_frameBump {b cb : CodeBuf} {offs : Array UInt32} {env : EmitEnv} {i n : Nat}
    {delta : Int32} (hop : ir.getSlot st.vm.pc = .frameBump delta)
    (hsize : st.vm.regs.size = 11) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots)
    (hcold : st.coldMidBlock = false) (hrel : Boundary s st (n + 1)) (hw : CodeBufFixupsWf b)
    (hsz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (emitOpToBuf b env st.vm.pc (.frameBump delta)) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s) (hI : Inv arena fixed calls fb ret st s) :
    SlotStep (Keep (Inv arena fixed calls fb ret)) base (applyArm64Fixups cb offs) ir sys st s n
      (st.vm.pc + 1) (i + measureOpWords env st.vm.pc (.frameBump delta)) := by
  have here : Here base (applyArm64Fixups cb offs) b i s := ⟨hrel.1, hw, hsz, hat⟩
  have h10 : gprOf 10 ≠ 31#5 := by decide
  have hft : xFrameTop ≠ 31#5 := by decide
  have ht1 : xTmp1 ≠ 31#5 := by decide
  -- the host adds the same amount to both registers
  have host : ∃ (m : UInt32) (t : ArmState), HostRun base (applyArm64Fixups cb offs) m s
      (emitOpToBuf b env st.vm.pc (.frameBump delta))
      (i + measureOpWords env st.vm.pc (.frameBump delta)) t ∧ ((m &&& bumpMask) == m) = true ∧
      r (.GPR (gprOf 10)) t = r (.GPR (gprOf 10)) s + (sext32To64 delta).toBitVec ∧
      r (.GPR xFrameTop) t = r (.GPR xFrameTop) s + (sext32To64 delta).toBitVec := by
    have he : (sext32To64 delta).toBitVec = BitVec.ofInt 64 delta.toInt := rfl
    simp only [emitOpToBuf, measureOpWords] at ext ⊢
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
  refine ⟨_, t, k, guest_frameBump hcu hpc hcold hop, rfl, rfl,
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
    change HostInv arena fixed calls fb ret st.vm.mem st.vm.frames _ t
    rw [e]
    exact HostInv.bump hq hI etop

/-! ## Whole hot blocks -/

/-- The interior slots of a hot block of `plan`: ALU and frame slots that do not end an
    emission unit. -/
def interior (plan : MachPlan) (fixed : Bool) (F : Nat) : Frag := fun ir env pc op =>
  (aluFrag ir env pc op ∨ frameFrag fixed F ir env pc op) ∧ machPlanEndsUnit ir plan pc = false

theorem invSim_interior (arena : NativeArena) (fixed calls : Bool) (fb : BitVec 64)
    (ret : Nat → BitVec 64) (F : Nat) (base : BitVec 64) (plan : MachPlan) :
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
    (hsize : st.vm.regs.size = 11) (hcold : st.coldMidBlock = false)
    (hfund : (cost.toNat : Int) ≤ st.vm.cu.toInt) (hrel : Boundary s st 0)
    (hI : FrameInv arena fixed calls fb ret F st s)
    (hat : AtWord base (applyArm64Fixups cb offs) i s)
    (hentry : ∀ (taken : Bool) (st' : PackedIrState) (t : ArmState),
      st'.vm.pc = (if taken then takenPc pcEnd (ir.getSlot pcEnd)
        else pcEnd + (ir.getSlot pcEnd).slotSpan) →
      st'.vm.regs.size = 11 → st'.coldMidBlock = false → Boundary t st' 0 →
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
    (fun st' t h1 h2 h3 h4 h5 h6 => hentry taken st' t h1 (h2.trans hs) h3 h4 h6 h5)

end Slots

#trjitt_verify_axioms frameInv_quiet
#trjitt_verify_axioms HostInv.store
#trjitt_verify_axioms offsetOf_frame
#trjitt_verify_axioms invSim_frame
#trjitt_verify_axioms slot_frameBump
#trjitt_verify_axioms invSim_interior
#trjitt_verify_axioms rel_block

end Trjitt.Backend.Arm64OpSimFrame
