import Trjitt.Backend.Arm64LoadLazy
import Trjitt.Backend.Arm64FrameHost

/-!
# The ARM64 `ldx` slot

`ldx_slot` runs the words `emitOpToBuf` writes for `ldx`, wherever they sit in the relocated image,
and matches them with the guest step: the next slot with the loaded value on success, and the
fault stub when the guest halts with an access violation.
-/

namespace Trjitt.Backend.Arm64SlowMem

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64CoreSpecs Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64OpSim Trjitt.Backend.Arm64SliceSim
open Trjitt.Backend.Arm64OpSimAlu Trjitt.Backend.Arm64FrameHost
open Trjitt.Backend.Arm64HostOracle (GuestMapped EnvWf HostEnv HostCallContract oracleMachine stepN_oracle)
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)

variable {base : BitVec 64} {b cb : CodeBuf} {offs : Array UInt32} {i : Nat} {s : ArmState}

/-! ## The address -/

/-- `emitAddImm64DeltaToBuf` leaves `rn + delta` in `xTmp1` and changes nothing else. -/
theorem address_host {rn : BitVec 5} {delta : Int32} (h31 : rn ≠ 31#5) (h1 : rn ≠ xTmp1)
    (here : Here base (applyArm64Fixups cb offs) b i s)
    (ext : CodeBufExtends (emitAddImm64DeltaToBuf b xTmp1 rn delta) cb) :
    ∃ t, HostRun base (applyArm64Fixups cb offs) (regBit 13) s
        (emitAddImm64DeltaToBuf b xTmp1 rn delta) (i + measureAddImm64DeltaWords xTmp1 rn delta) t ∧
      r (.GPR xTmp1) t = r (.GPR rn) s + (sext32To64 delta).toBitVec := by
  have ht1 : xTmp1 ≠ 31#5 := by decide
  have he : (sext32To64 delta).toBitVec = BitVec.ofInt 64 delta.toInt := rfl
  have hne : (xTmp1 == rn) = false := by simpa using Ne.symm h1
  unfold emitAddImm64DeltaToBuf at ext ⊢; unfold measureAddImm64DeltaWords; dsimp only at ext ⊢
  split at ext <;> rename_i c0 <;> simp only [c0, hne, ↓reduceIte, Bool.false_eq_true] at ext ⊢
  · obtain ⟨t, hr, ht⟩ := run_word (.of_step fun _ => stepSpec_movReg64 _ _ xTmp1 rn ht1 h31) here ext
    refine ⟨t, hr, ?_⟩
    rw [ht, sext_of_toInt_zero (by simpa using c0)]
    exact (BitVec.add_zero _).symm
  split at ext <;> rename_i c1 <;> simp only [c1, ↓reduceIte, Bool.false_eq_true] at ext ⊢
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at c1
    obtain ⟨t, hr, ht⟩ := run_word (.of_step fun _ => stepSpec_addImm64 _ _ xTmp1 rn
      (BitVec.ofNat 12 delta.toInt.toNat) ht1) here ext
    exact ⟨t, hr, by rw [ht, he, add12_ofInt _ _ (by omega) (by omega)]⟩
  split at ext <;> rename_i c2 <;> simp only [c2, ↓reduceIte, Bool.false_eq_true] at ext ⊢
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at c2
    obtain ⟨t, hr, ht⟩ := run_word (.of_step fun _ => stepSpec_subImm64 _ _ xTmp1 rn
      (BitVec.ofNat 12 (-delta.toInt).toNat) ht1) here ext
    exact ⟨t, hr, by rw [ht, he, sub12_ofInt _ _ (by omega) (by omega)]⟩
  · obtain ⟨t, hr, ht⟩ := run_mov ht1 (sext32To64 delta) here ((CodeBufExtends.emitArm64Word _ _).trans ext)
    obtain ⟨u, hr', hu⟩ := run_word (.of_step fun _ => stepSpec_addReg64 _ _ xTmp1 rn xTmp1 ht1 h31 ht1)
      hr.here ext
    have hh := hr.trans hr'
    refine ⟨u, ⟨hh.run, hh.frame.weaken (by decide) (by decide), hh.here⟩, ?_⟩
    rw [hu, ht, hr.frame.gpr rn (regBit_disj_of_ne (a := xTmp1) (b := rn) (Ne.symm h1))]

/-! ## Relocated words -/

/-- The relocated word a fixup leaves in the image. -/
theorem fetch_fixup {tgt : UInt32} {j bits : Nat} {op : BitVec 32} {kind : UInt8}
    (site : BranchSite b cb offs tgt i j bits) (ext : CodeBufExtends (emitFixupWord b op tgt kind) cb)
    (hl : CodeBuf.LoadedArm64 s base (applyArm64Fixups cb offs)) :
    fetch_inst (wordAddr base i) s =
      some (patchArm64Word (UInt32.ofBitVec op) kind (4 * i) (4 * j)).toBitVec := by
  have hm : (b.bytes.size.toUInt32, tgt, kind) ∈ cb.fixups.toList :=
    ext.mem_fixups (by simp [emitFixupWord, CodeBuf.emitArm64Word, CodeBuf.emitU32LE])
  have ha : b.bytes.size.toUInt32.toNat = 4 * i := by
    rw [← site.pos]; simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt site.fits]
  have hr : readU32LE (emitFixupWord b op tgt kind).bytes (4 * i) = UInt32.ofBitVec op := by
    rw [← site.pos]
    exact CodeBuf.readU32LE_of_sliceAt (CodeBuf.sliceAt_emitU32LE b _)
  have hf := applyArm64Fixups_fetch_inst_hit hl site.wf hm ha site.bound
  rwa [ext.readU32LE_eq (by simp [site.pos]), hr, site.dest] at hf

/-! ## The slot -/

/-- One zone for the bytes a quiet slow-load hit writes (`64` B below `sp` + `Hint`). -/
def slowZone (ctx sp : BitVec 64) : ZoneMap := fun a =>
  if (sp.toNat - 64 ≤ a.toNat ∧ a.toNat < sp.toNat) ∨ (ctx.toNat + 0x118 ≤ a.toNat ∧ a.toNat < ctx.toNat + 0x918) then 1 else 0

/-- Registers a slow access to `dst` may change. -/
def slowRegs (dst : BitVec 5) : UInt32 := probeMask ||| regBit dst.toNat

theorem Kept64.frame {t : ArmState} {dst : BitVec 5} (hd : dst ≠ 31#5) (h : Kept64 s t (some dst)) :
    Arm64Frame (slowZone (r (.GPR xCtx) s) (r (.GPR 31#5) s)) (slowRegs dst) 1 s t := by
  have hor : ∀ x y z : UInt32, (((x ||| y) &&& z) == 0) = true → ((x &&& z) == 0) = true ∧ ((y &&& z) == 0) = true := by
    intro x y z hz
    simp only [beq_iff_eq] at hz ⊢
    have hb := congrArg UInt32.toBitVec hz
    simp only [UInt32.toBitVec_and, UInt32.toBitVec_or] at hb
    constructor <;> apply UInt32.eq_of_toBitVec_eq <;> simp only [UInt32.toBitVec_and] <;>
      apply BitVec.eq_of_getLsbD_eq <;> intro k hk <;>
      have hc := congrArg (·.getLsbD k) hb <;>
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, UInt32.toBitVec_zero, BitVec.getLsbD_zero,
        Bool.and_eq_false_iff, Bool.or_eq_false_iff] at hc ⊢ <;>
      rcases hc with hc | hc <;> simp [hc]
  have self : ∀ f : Fin 32, ((regBit f.val &&& regBit f.val) == 0) = false := by decide
  refine ⟨h.err, h.program, ?_, fun reg hm => ?_, fun hm => ?_, fun a ha => ?_⟩
  · exact h.gpr _ (by decide) (by decide) (by decide) (by simpa using Ne.symm hd)
  · obtain ⟨h1, h2⟩ := hor _ _ _ hm
    have out : ∀ x : BitVec 5, ((probeMask &&& regBit x.toNat) == 0) = true → x ≠ xTmp1 ∧ x ≠ xTmp2 ∧ x ≠ xTmp3 := by
      intro x hx
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> revert hx <;> decide
    obtain ⟨n1, n2, n3⟩ := out reg h1
    refine h.gpr reg n1 n2 n3 ?_
    intro he
    injection he with he
    subst he
    have := self reg.toFin
    exact absurd h2 (by simpa using this)
  · exact absurd (hor _ _ _ hm).1 (by decide)
  · refine h.mem a (fun hb => ?_) (fun hb => ?_)
    · unfold Below64 at hb
      rw [slowZone, ite_eq_left (.inl hb)] at ha
      exact absurd ha (by decide)
    · unfold Hint at hb
      rw [slowZone, ite_eq_left (.inr hb)] at ha
      exact absurd ha (by decide)

theorem Kept.frame {t : ArmState} {dst : BitVec 5} (hd : dst ≠ 31#5) (h : Kept s t (some dst)) :
    Arm64Frame (slowZone (r (.GPR xCtx) s) (r (.GPR 31#5) s)) (slowRegs dst) 1 s t :=
  Kept64.frame hd ⟨h.err, h.program, h.gpr, fun a h64 hh =>
    h.mem a (fun h48 => h64 ⟨by unfold Below48 at h48; omega, h48.2⟩) hh⟩

/-- What a slow load to `dst` leaves alone: guest memory, frames and `r10`, and on the host all but
    the scratch registers, `dst`, 64 bytes below the stack pointer and the guess table. -/
def SlowLoaded (dst : BitVec 5) : Effect := fun st s st' t =>
  Kept64 s t (some dst) ∧ st'.vm.mem = st.vm.mem ∧ st'.vm.frames = st.vm.frames ∧
    st'.vm.getReg 10 = st.vm.getReg 10

/-- The load faulted (after consulting the host once if the candidate entry carried
    `TRJITT_EXT_REGION_LAZY_READ`): the guest halts, and the host is at the stub with `addr` in `xTmp3`. -/
def LoadTrap {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    (H : HostCallContract ver env sys) (L : HostLayout) (T : Nat) (base : BitVec 64) (ir : PackedIrProg)
    (st : PackedIrState) (s : ArmState) (g : HostSide) (w : MemWidth) (addr : UInt64) (F : Nat) : Prop :=
  stepPackedIr ir sys st = .halt .accessViolation
      (loadFaultVm ir.cfg { st.vm with cu := st.vm.cu - 1 } w addr) ∧
    ∃ k t, StepN (oracleMachine H) k (s, g) (t, g) ∧ r .PC t = wordAddr base F ∧ StoreKept env T s t ∧
      r (.GPR xTmp3) t = addr.toBitVec ∧ ∃ L' : HostLayout, L'.flatPtr = L.flatPtr ∧ HostMem ver env L' st.vm.mem T t

theorem sext_off (off : Int16) : sext32To64 (Int32.ofInt off.toInt) = sextInt64 off.toInt := by
  unfold sext32To64 sextInt64
  have h1 := off.toInt_lt
  have h2 := off.le_toInt
  rw [Int32.toInt_ofInt_of_le (by omega) (by omega)]

theorem keeps_slow {dst : Reg} (hd : dst.toNat < 10) : Keeps (slowRegs (gprOf dst)) (· ≠ dst.toNat) := by
  have key : ∀ d : Fin 10, ((slowRegs (sbpfGpr d.val) &&& regBit xCu.toNat) == 0) = true ∧
      (∀ j : Fin 11, j.val ≠ d.val → ((slowRegs (sbpfGpr d.val) &&& regBit (sbpfGpr j.val).toNat) == 0) = true) ∧
      ((slowRegs (sbpfGpr d.val) &&& scratchMask) == slowRegs (sbpfGpr d.val)) = true := by decide
  obtain ⟨h1, h2, h3⟩ := key ⟨dst.toNat, hd⟩
  exact ⟨h1, fun j hj hne => h2 ⟨j, hj⟩ hne, h3⟩

/-- **The `ldx` slot.** -/
theorem ldx_slot {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState} {emv : EmitEnv}
    {env : HostEnv} {L : HostLayout} {w : MemWidth} {dst src : Reg} {off : Int16} {n J F T : Nat}
    (H : HostCallContract ir.version env sys) (g : HostSide)
    (hop : ir.getSlot st.vm.pc = .ldx w dst src off) (hd : dst.toNat < 10) (hs : src.toNat < 11)
    (hg : ir.cfg.enableStackFrameGaps = false)
    (hsize : 11 ≤ st.vm.regs.size) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots)
    (hcold : st.coldMidBlock = false) (hrel : Boundary s st (n + 1)) (hw : CodeBufFixupsWf b)
    (hsz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (emitOpToBuf b emv st.vm.pc (.ldx w dst src off)) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s)
    -- the two relocated words: the call of the helper at word `J`, the branch to the stub at `F`
    (call : ∀ b3 : CodeBuf, b3.bytes.size = 4 * (i + measureSlowLoadWords src off - 4) →
      BranchSite b3 cb offs emv.helperLoadSlow (i + measureSlowLoadWords src off - 4) J 25)
    (trap : ∀ b5 : CodeBuf, b5.bytes.size = 4 * (i + measureSlowLoadWords src off - 2) →
      BranchSite b5 cb offs (emv.avLoadStubOf st.vm.pc) (i + measureSlowLoadWords src off - 2) F 18)
    (helper : HelperAt false base J s (lazyLoadHelperWords ir.version))
    (hm : HostMem ir.version env L st.vm.mem T s) (hwf : EnvWf env)
    (hx : r (.GPR xCtx) s = env.ctx) (hT : (r (.GPR 29#5) s).toNat = T) (hsp : CheckSPAlignment s)
    (hlo : env.stack.base.toNat + 176 ≤ (r (.GPR 31#5) s).toNat)
    (hST : (r (.GPR 31#5) s).toNat ≤ T)
    (hhi : T + 160 ≤ env.stack.base.toNat + env.stack.len) :
    let addr := st.vm.getReg src + sextInt64 off.toInt
    SlotStep (SlowLoaded (gprOf dst)) base (applyArm64Fixups cb offs) ir sys st s n (st.vm.pc + 1)
        (i + measureOpWords emv st.vm.pc (.ldx w dst src off)) ∨
      LoadTrap H L T base ir st s g w addr F := by
  intro addr
  have hs31 : gprOf src ≠ 31#5 := sbpfGpr_ne_31 hs
  have hs13 : gprOf src ≠ xTmp1 := by
    have : ∀ j : Fin 11, sbpfGpr j.val ≠ xTmp1 := by decide
    exact this ⟨src.toNat, hs⟩
  have hd31 : gprOf dst ≠ 31#5 := sbpfGpr_ne_31 (by omega)
  simp only [emitOpToBuf, measureOpWords] at ext ⊢
  unfold emitSlowLoadToBuf at ext
  dsimp only at ext
  -- the address, then the six words
  have m1 : measureSlowLoadWords src off = measureAddImm64DeltaWords xTmp1 (gprOf src) (Int32.ofInt off.toInt) + 6 := rfl
  generalize hA : measureAddImm64DeltaWords xTmp1 (gprOf src) (Int32.ofInt off.toInt) = A at m1
  have z1 : (emitAddImm64DeltaToBuf b xTmp1 (gprOf src) (Int32.ofInt off.toInt)).bytes.size = 4 * (i + A) := by
    rw [emitAddImm64DeltaToBuf_size, hA, hsz]; omega
  generalize hb1 : emitAddImm64DeltaToBuf b xTmp1 (gprOf src) (Int32.ofInt off.toInt) = b1 at ext z1
  have z2 : (b1.emitArm64Word (encodeMovz64 xTmp2 (BitVec.ofNat 16 w.bytes.toNat) 0#2)).bytes.size = 4 * (i + A + 1) := by
    rw [emitArm64Word_size, z1]; omega
  generalize hb2 : b1.emitArm64Word (encodeMovz64 xTmp2 (BitVec.ofNat 16 w.bytes.toNat) 0#2) = b2 at ext z2
  have z3 : (b2.emitArm64Word (encodeStp64Pre 30#5 xTmp1 31#5 (BitVec.ofInt 7 (-2)))).bytes.size = 4 * (i + A + 2) := by
    rw [emitArm64Word_size, z2]; omega
  generalize hb3 : b2.emitArm64Word (encodeStp64Pre 30#5 xTmp1 31#5 (BitVec.ofInt 7 (-2))) = b3 at ext z3
  have sc := call b3 (by rw [z3, m1]; omega)
  rw [m1, show i + (A + 6) - 4 = i + A + 2 by omega] at sc
  unfold emitBlToTarget at ext
  have z4 : (emitFixupWord b3 (encodeBl 0#26) emv.helperLoadSlow fixupBl26).bytes.size = 4 * (i + A + 3) := by
    rw [emitFixupWord_size, z3]; omega
  generalize hb4 : emitFixupWord b3 (encodeBl 0#26) emv.helperLoadSlow fixupBl26 = b4 at ext z4
  have z5 : (b4.emitArm64Word (encodeLdp64Post 30#5 xTmp3 31#5 2#7)).bytes.size = 4 * (i + A + 4) := by
    rw [emitArm64Word_size, z4]; omega
  generalize hb5 : b4.emitArm64Word (encodeLdp64Post 30#5 xTmp3 31#5 2#7) = b5 at ext z5
  have st5 := trap b5 (by rw [z5, m1]; omega)
  rw [m1, show i + (A + 6) - 2 = i + A + 4 by omega] at st5
  simp only [emitCbzToTarget, ↓reduceIte] at ext
  have z6 : (emitFixupWord b5 (encodeCbz64 xTmp1 0#19) (emv.avLoadStubOf st.vm.pc) fixupCbz64).bytes.size = 4 * (i + A + 5) := by
    rw [emitFixupWord_size, z5]; omega
  have x6 := (CodeBufExtends.emitArm64Word _ _).trans ext
  have x5 := (CodeBufExtends.emitFixupWord b5 (encodeCbz64 xTmp1 0#19) (emv.avLoadStubOf st.vm.pc) fixupCbz64 st5.fits).trans x6
  have x4 : CodeBufExtends b4 cb := (hb5 ▸ CodeBufExtends.emitArm64Word b4 _).trans x5
  have x3 : CodeBufExtends b3 cb := (hb4 ▸ CodeBufExtends.emitFixupWord b3 _ _ _ sc.fits).trans x4
  have x2 : CodeBufExtends b2 cb := (hb3 ▸ CodeBufExtends.emitArm64Word b2 _).trans x3
  have x1 : CodeBufExtends b1 cb := (hb2 ▸ CodeBufExtends.emitArm64Word b1 _).trans x2
  obtain ⟨s1, h1, v1⟩ := address_host hs31 hs13 ⟨hrel.1, hw, hsz, hat⟩ (hb1 ▸ x1)
  rw [hA, hb1] at h1
  have f1 := h1.frame
  have src1 : r (.GPR (gprOf src)) s = (st.vm.getReg src).toBitVec := boundaryReg hrel hs
  have v1' : r (.GPR xTmp1) s1 = addr.toBitVec := by rw [v1, src1, sext_off]; rfl
  have wf1 := h1.here.wf
  have wf2 : CodeBufFixupsWf b2 := hb2 ▸ wf1.emitArm64Word _
  have wf3 : CodeBufFixupsWf b3 := hb3 ▸ wf2.emitArm64Word _
  have wf4 : CodeBufFixupsWf b4 := hb4 ▸ wf3.emitFixupWord _ _ _ sc.fits
  have wf5 : CodeBufFixupsWf b5 := hb5 ▸ wf4.emitArm64Word _
  have wf6 := wf5.emitFixupWord (encodeCbz64 xTmp1 0#19) (emv.avLoadStubOf st.vm.pc) fixupCbz64 st5.fits
  have hl := h1.here.at'.1
  have mem1 : s1.mem = s.mem := f1.mem_eq_of_pure
  have hlp := helper.of_program f1.prog
  have hm1 : HostMem ir.version env L st.vm.mem T s1 := hm.congr hwf mem1
  obtain ⟨k1, r1⟩ := h1.run
  have guestLoad : GuestMem.loadWithCfg ir.cfg st.vm.mem w addr = st.vm.mem.load w addr := by
    unfold GuestMem.loadWithCfg; simp only [hg, Bool.not_false, ↓reduceIte]
  cases hv : st.vm.mem.load w addr with
  | none =>
    obtain ⟨k, t, hk, pc, kp, a3, hhost⟩ := slowLoadLazy_miss H base (i + A) J F T w g
      h1.here.at'.2 f1.err (CheckSPAlignment_of_r_sp_eq f1.sp hsp)
      (fetch_emitted_word wf1 z1 (hb2 ▸ x2) hl) (fetch_emitted_word wf2 z2 (hb3 ▸ x3) hl)
      (fetch_fixup sc (hb4 ▸ x4) hl) (fetch_emitted_word wf4 z4 (hb5 ▸ x5) hl)
      (fetch_fixup st5 x6 hl) ⟨sc.lo, sc.hi⟩ ⟨st5.lo, st5.hi⟩ hlp hwf hm1
      ((f1.gpr _ (by decide)).trans hx)
      ((congrArg BitVec.toNat (f1.gpr _ (by decide))).trans hT)
      (by rw [f1.sp]; exact hlo) (by rw [f1.sp]; exact hST) hhi addr v1' hv
    have kp' : StoreKept env T s t :=
      ⟨kp.err, kp.program.trans f1.prog, fun rn n1 n2 n3 n4 =>
        (kp.gpr rn n1 n2 n3 n4).trans (f1.gpr rn (regBit_disj_of_ne (a := xTmp1) (b := rn) (Ne.symm n1))),
       fun a ha1 ha2 ha3 => (kp.above a (by rw [f1.sp]; exact ha1) ha2 ha3).trans (congrFun mem1 a)⟩
    refine .inr ⟨?_, _, t, (stepN_oracle H g r1).trans hk, pc, kp', a3, hhost⟩
    have hl' : GuestMem.loadWithCfg ir.cfg st.vm.mem w
        (VmState.getReg { st.vm with cu := st.vm.cu - 1 } src + sextInt64 off.toInt) = none := guestLoad.trans hv
    rw [stepPackedIr_hot hcu hpc hcold hop]
    simp only [stepOpView, hl']
    rfl
  | some x =>
    obtain ⟨k, t, hk, pc, kp, hval⟩ := slowLoadLazy_hit base (i + A) J F w (gprOf dst) hd31
      h1.here.at'.2 f1.err (CheckSPAlignment_of_r_sp_eq f1.sp hsp)
      (fetch_emitted_word wf1 z1 (hb2 ▸ x2) hl) (fetch_emitted_word wf2 z2 (hb3 ▸ x3) hl)
      (fetch_fixup sc (hb4 ▸ x4) hl) (fetch_emitted_word wf4 z4 (hb5 ▸ x5) hl)
      (fetch_fixup st5 x6 hl) (fetch_emitted_word wf6 z6 ext hl)
      ⟨sc.lo, sc.hi⟩ ⟨st5.lo, st5.hi⟩ hlp hm1.mapped hwf ((f1.gpr _ (by decide)).trans hx)
      (by rw [f1.sp]; exact ⟨by omega, by omega⟩) addr x v1' hv
    have kp' : Kept64 s t (some (gprOf dst)) :=
      ⟨kp.err, kp.program.trans f1.prog, fun rn n1 n2 n3 n4 =>
        (kp.gpr rn n1 n2 n3 n4).trans (f1.gpr rn (regBit_disj_of_ne (a := xTmp1) (b := rn) (Ne.symm n1))),
       fun a ha hh => (kp.mem a (by rw [f1.sp]; exact ha) (by rw [f1.gpr _ (by decide)]; exact hh)).trans
        (congrFun mem1 a)⟩
    have guest : stepPackedIr ir sys st = .cont (wrote st dst x (st.vm.pc + 1)) := by
      have hl' : GuestMem.loadWithCfg ir.cfg st.vm.mem w
          (VmState.getReg { st.vm with cu := st.vm.cu - 1 } src + sextInt64 off.toInt) = some x := guestLoad.trans hv
      rw [stepPackedIr_hot hcu hpc hcold hop]
      simp only [stepOpView, hl', IrOpView.slotSpan, Bool.false_and]
      rfl
    refine .inl ⟨_, t, _, guest, rfl, rfl, by simp [wrote, PackedIrState.setReg, VmState.setReg], rfl,
      r1.trans hk, boundary_wrote (by omega) hsize hrel (kp'.frame hd31) (keeps_slow hd) hval,
      ⟨loadedArm64_of_program_eq hat.1 kp'.program, by rw [pc, m1]; congr 1⟩, kp', rfl, rfl,
      vmState_getReg_setReg_ne _ dst 10 x (fun h => by rw [← h] at hd; exact absurd hd (by decide))⟩

#trjitt_verify_axioms Kept64.frame
#trjitt_verify_axioms Kept.frame
#trjitt_verify_axioms ldx_slot
#trjitt_verify_axioms address_host
#trjitt_verify_axioms fetch_fixup

end Trjitt.Backend.Arm64SlowMem
