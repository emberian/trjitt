import Trjitt.Backend.Arm64CallxHost

/-!
# Indirect calls on ARM64

`callReg_slot` is the `callx` slot: the depth check, the resolver, the pushed frame and the branch. The
callee is a block's entry, or for a slot inside a block the shared cold entry. A full call stack and a
bad target go to their stubs, and `callReg_halt` takes them to the C caller.
-/

namespace Trjitt.Backend.Arm64Call

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64OpSimAlu
open Trjitt.Backend.Arm64BranchHost Trjitt.Backend.Arm64ExtStepper Trjitt.Backend.Arm64OpSim
open Trjitt.Backend.Arm64Walk Trjitt.Backend.Arm64Rel Trjitt.Backend.Arm64SlowMem
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64OpSimDiv
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.Arm64FaultPath (run_adr)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xWin0 xWin1 xCallDepth xFrameTop sbpfGpr)

section
variable {base : BitVec 64} {s t : ArmState}

/-! ## The invariant across scratch stack bytes -/

/-- What the invariant reads lies at and above the stack pointer. -/
theorem memInv_scratch {ver : Version} {arena : NativeArena} {env : HostEnv} {fixed calls : Bool} {fb : BitVec 64}
    {ret : Nat → BitVec 64} {st : PackedIrState} (h : MemInv ver arena env fixed calls fb ret st s)
    (hmem : ∀ a : BitVec 64, a.toNat < (r (.GPR 31#5) s).toNat - 64 ∨ (r (.GPR 31#5) s).toNat ≤ a.toNat → t.mem a = s.mem a)
    (reg : ∀ rn ∈ ([0#5, 29#5, 30#5, 31#5, xCallDepth, xFrameTop] : List (BitVec 5)), r (.GPR rn) t = r (.GPR rn) s) :
    MemInv ver arena env fixed calls fb ret st t := by
  have hsn := h.sp_toNat
  have hf := fb.isLt
  have hroom := h.room
  have hsr := h.stackRoom
  obtain ⟨hcr, L, hp, hM⟩ := kept_reads h (lo := (r (.GPR 31#5) s).toNat - 64) (hi := (r (.GPR 31#5) s).toNat)
    (by omega) (by omega) hmem
  have old : ∀ j, j < st.vm.frames.size → ∀ d, d + 8 ≤ 64 →
      read_mem_bytes 8 (frameAt fb j + BitVec.ofNat 64 d) t = read_mem_bytes 8 (frameAt fb j + BitVec.ofNat 64 d) s := by
    intro j hj d hd
    have ha := frameAt_nat (fb := fb) (j := j) (by omega)
    refine read_congr (by decide) (fun k hk => hmem _ (.inr ?_))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, add_nat (by omega)]
    omega
  obtain ⟨hc, hgm, hdepth, htop, hfp0, hsp0, hsaved, hl⟩ := h.inv
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := hc
  obtain ⟨g1, g2, _, g4, g5, _, g7, g8, _, g10, g11, _⟩ := hgm
  have hsync : ∀ rid, RegionBytesSynced (arena.regionPtr rid) (getRegion st.vm.mem rid) t := by
    intro rid k hk
    have := hM.mapped.flat_sync rid k hk
    rwa [hp rid] at this
  refine ⟨⟨⟨(reg _ (by simp)).trans c0, (hcr 104 (by omega)).trans c1, (hcr 112 (by omega)).trans c2,
      (hcr 120 (by omega)).trans c3, (hcr 128 (by omega)).trans c4, (hcr 136 (by omega)).trans c5,
      (hcr 144 (by omega)).trans c6, (hcr 152 (by omega)).trans c7, (hcr 160 (by omega)).trans c8⟩,
    ⟨g1, g2, hsync .rodata, g4, g5, hsync .stack, g7, g8, hsync .heap, g10, g11, hsync .input⟩,
    fun hcl => (reg _ (by simp)).trans (hdepth hcl), (reg _ (by simp)).trans htop, (reg _ (by simp)).trans hfp0,
    (reg _ (by simp)).trans hsp0, fun j hj => ?_, fun j hj => ?_⟩, h.site, h.room, L, hp, hM⟩
  · obtain ⟨a6, a7, a8, a9, a10, atop⟩ := hsaved j hj
    have s0 := old j hj 0 (by omega)
    simp only [BitVec.add_zero] at s0
    exact ⟨s0.trans a6, (old j hj 8 (by omega)).trans a7, (old j hj 16 (by omega)).trans a8,
      (old j hj 24 (by omega)).trans a9, (old j hj 32 (by omega)).trans a10, (old j hj 40 (by omega)).trans atop⟩
  · have hl0 := hl j hj
    by_cases hin : j + 1 = st.vm.frames.size
    · rw [ite_eq_left hin] at hl0 ⊢
      exact (reg _ (by simp)).trans hl0
    · rw [ite_eq_right hin] at hl0 ⊢
      exact (old (j + 1) (by omega) 48 (by omega)).trans hl0

end

/-! ## The slot -/

section Slot
variable {base : BitVec 64} {b cb : CodeBuf} {offs : Array UInt32} {i n : Nat} {s : ArmState}
  {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState} {emv : EmitEnv}
  {arena : NativeArena} {env : HostEnv} {fixed : Bool} {fb : BitVec 64} {ret : Nat → BitVec 64}

local notation "img" => applyArm64Fixups cb offs

theorem guest_callReg {reg : Reg} (hop : ir.getSlot st.vm.pc = .callReg reg) (hcu : ¬ st.vm.cu ≤ 0)
    (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false) :
    stepPackedIr ir sys st = if st.vm.frames.size + 1 ≥ ir.cfg.maxCallDepth then
        .halt .callDepthExceeded { st.vm with cu := st.vm.cu - 1 }
      else match callxSlot ir.cfg.textVaddr ir.numSlots (st.vm.getReg reg) with
        | none => .halt .invalidCallTarget { st.vm with cu := st.vm.cu - 1 }
        | some tgt => .cont (called ir st tgt (!ir.isLeader tgt)) := by
  have hg : ({ st.vm with cu := st.vm.cu - 1 } : VmState).getReg reg = st.vm.getReg reg := rfl
  rw [stepPackedIr_hot hcu hpc hcold hop]
  simp only [stepOpView, hg, IrOpView.slotSpan]
  unfold callxSlot
  by_cases h1 : st.vm.frames.size + 1 ≥ ir.cfg.maxCallDepth
  · simp only [h1, ↓reduceIte]
  by_cases h2 : st.vm.getReg reg < ir.cfg.textVaddr
  · simp only [h1, h2, ↓reduceIte]
  by_cases h3 : (st.vm.getReg reg - ir.cfg.textVaddr).toNat / 8 ≥ ir.numSlots
  · simp only [h1, h2, h3, ↓reduceIte]
  · simp only [h1, h2, h3, ↓reduceIte]
    rfl

/-- The guest halts, and the host is at stub `q`: the guest registers and the meter less `n` units in place,
    and memory as it was but for 64 scratch bytes below the stack pointer. -/
def CallTrap (base : BitVec 64) (im : ByteArray) (ir : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState)
    (s : ArmState) (code : ExitCode) (vm' : VmState) (n q : Nat) : Prop :=
  stepPackedIr ir sys st = .halt code vm' ∧ ∃ k t, StepN arm64HostMachine k s t ∧ Boundary t { vm := vm' } n ∧
    AtWord base im q t ∧ r (.GPR xCtx) t = r (.GPR xCtx) s ∧ r (.GPR 29#5) t = r (.GPR 29#5) s ∧
    ∀ a : BitVec 64, a.toNat < (r (.GPR 31#5) s).toNat - 64 ∨ (r (.GPR 31#5) s).toNat ≤ a.toNat → t.mem a = s.mem a

/-- Where an indirect call lands for table word `e` of slot `tgt`: at the entry `e` bytes into the image, or at
    the cold entry with the slot and its cold-pool offset in the window registers. -/
def Landing (base : BitVec 64) (jc : Nat) (e : BitVec 32) (tgt : Nat) (t : ArmState) : Prop :=
  (e.msb = false → r .PC t = base + e.setWidth 64) ∧
  (e.msb = true → r .PC t = wordAddr base jc ∧ r (.GPR xWin1) t = BitVec.ofNat 64 tgt ∧
    r (.GPR xWin0) t = ((e &&& 0x7FFFFFFF#32).setWidth 64) <<< 3)

/-- A leader's landing is the word its block starts at. -/
theorem Landing.leader {jc : Nat} {e : BitVec 32} {tgt K : Nat} {t : ArmState} (h : Landing base jc e tgt t)
    (hK : e.toNat = 4 * K) (hlt : 4 * K < 2 ^ 31) : r .PC t = wordAddr base K := by
  have hm : e.msb = false := by rw [BitVec.msb_eq_decide]; exact decide_eq_false (by omega)
  rw [h.1 hm]
  unfold wordAddr
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hK]

theorem push_ext {b : CodeBuf} {ver : Version} {cfg : AgaveConfig} {stub : UInt32}
    (h : (emitCallPushToBuf b ver cfg stub).bytes.size < 2 ^ 32) : CodeBufExtends b (emitCallPushToBuf b ver cfg stub) := by
  have e := (push_exts (b := b) (ver := ver) (cfg := cfg) (tgt := stub) (.refl _)).2.2
  refine CodeBufExtends.trans ?_ e
  have hs := Nat.lt_of_le_of_lt e.bytesPrefix.1 h
  unfold depthGuard at hs ⊢
  refine CodeBufExtends.trans ?_ (ext_bcond _ _ _ _ hs)
  split
  · exact CodeBufExtends.emitArm64Word _ _
  · exact (ext_mov _ _ _).trans (CodeBufExtends.emitArm64Word _ _)

/-- The slot's buffers, after the depth check. -/
theorem callReg_emit (b : CodeBuf) (emv : EmitEnv) (pc : Nat) (reg : Reg) :
    emitOpToBuf b emv pc (.callReg reg) =
      ((emitCallPushToBuf (emitCbzToTarget ((emitBlToTarget (((depthGuard b emv.cfg (emv.callDepthStubOf pc)).emitArm64Word
        (encodeMovReg64 xTmp1 (gprOf reg))).emitArm64Word (encodeStp64Pre 30#5 31#5 31#5 (BitVec.ofInt 7 (-2)))) emv.helperCallx).emitArm64Word
        (encodeLdp64Post 30#5 31#5 31#5 2#7)) xTmp1 (emv.invalidCallOf pc) true) emv.ver emv.cfg (emv.callDepthStubOf pc)).emitArm64Word
        (encodeBlr xTmp1)).emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7) ∧
    measureOpWords emv pc (.callReg reg) = depthWords emv.cfg + 5 + measureCallPushWords emv.ver emv.cfg + 2 := ⟨rfl, rfl⟩

/-- **The `callReg` slot**, at every call depth, for every target address. `entry` is the pc table's word for
    each slot. -/
theorem callReg_slot (H : HostCallContract ir.version env sys) (g : HostSide) {reg : Reg}
    (hop : ir.getSlot st.vm.pc = .callReg reg) (hreg : reg.toNat < 11) (hver : emv.ver = ir.version) (hcfg : emv.cfg = ir.cfg)
    (hmax : ir.cfg.maxCallDepth < 2 ^ 64) (hbump : callStackBumpBytes ir.version ir.cfg < 2 ^ 64) (hslots : ir.numSlots < 2 ^ 62)
    (hsize : st.vm.regs.size = 11) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hrel : Boundary s st (n + 1)) (hw : CodeBufFixupsWf b) (hsz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (emitOpToBuf b emv st.vm.pc (.callReg reg)) cb) (hat : AtWord base img i s) {jd jv jh : Nat}
    (Ld : Link cb offs (emv.callDepthStubOf st.vm.pc) i (measureOpWords emv st.vm.pc (.callReg reg)) jd 18)
    (Lv : Link cb offs (emv.invalidCallOf st.vm.pc) i (measureOpWords emv st.vm.pc (.callReg reg)) jv 18)
    (Lh : Link cb offs emv.helperCallx i (measureOpWords emv st.vm.pc (.callReg reg)) jh 25)
    -- the image does not start at address 0, where the resolver's answers would read as "no target"
    (hb0 : base ≠ 0#64) (hbfit : base.toNat + 2 ^ 32 ≤ 2 ^ 64)
    -- the resolver, its table and the cold entry
    {bh : CodeBuf} {table cold : UInt32} {off : UInt64} {jt jc : Nat} {entry : Nat → BitVec 32}
    (wh : CodeBufFixupsWf bh) (ph : bh.bytes.size = 4 * jh)
    (xh : CodeBufExtends (emitCallxHelperToBuf bh ir.cfg ir.numSlots table cold off) cb)
    (St : ∀ b' : CodeBuf, b'.bytes.size = 4 * (jh + measureCallxHelperWords ir.cfg ir.numSlots - 19) →
      BranchSite b' cb offs table (jh + measureCallxHelperWords ir.cfg ir.numSlots - 19) jt 18)
    (Sc : ∀ b' : CodeBuf, b'.bytes.size = 4 * (jh + measureCallxHelperWords ir.cfg ir.numSlots - 4) →
      BranchSite b' cb offs cold (jh + measureCallxHelperWords ir.cfg ir.numSlots - 4) jc 18)
    (hjc : 4 * jc < 2 ^ 32) (hoff : off.toNat = 4 * jt)
    (htab : ∀ tgt, tgt < ir.numSlots → ∀ M : Memory,
      (∀ a : BitVec 64, a.toNat < (r (.GPR 31#5) s).toNat - 64 ∨ (r (.GPR 31#5) s).toNat ≤ a.toNat → M a = s.mem a) →
      PcEntry M base jt tgt (entry tgt))
    (I : MemInv ir.version arena env fixed true fb ret st s)
    (deep : env.stack.base.toNat + 176 + 64 * ir.cfg.maxCallDepth ≤ fb.toNat)
    (hret : ret (st.vm.pc + 1) = wordAddr base (i + measureOpWords emv st.vm.pc (.callReg reg) - 1)) :
    (∃ tgt, callxSlot ir.cfg.textVaddr ir.numSlots (st.vm.getReg reg) = some tgt ∧
        stepPackedIr ir sys st = .cont (called ir st tgt (!ir.isLeader tgt)) ∧
        ∃ k t, StepN (oracleMachine H) k (s, g) (t, g) ∧ Boundary t (called ir st tgt (!ir.isLeader tgt)) n ∧
          CodeBuf.LoadedArm64 t base img ∧ Landing base jc (entry tgt) tgt t ∧
          MemInv ir.version arena env fixed true fb ret (called ir st tgt (!ir.isLeader tgt)) t ∧ ∀ x : BitVec 64, (r (.GPR 31#5) s).toNat ≤ x.toNat → t.mem x = s.mem x) ∨
      CallTrap base img ir sys st s .callDepthExceeded { st.vm with cu := st.vm.cu - 1 } n jd ∨
      CallTrap base img ir sys st s .invalidCallTarget { st.vm with cu := st.vm.cu - 1 } n jv := by
  have here : Here base img b i s := ⟨hrel.1, hw, hsz, hat⟩
  have hg := guest_callReg (sys := sys) hop hcu hpc hcold
  have hroom := I.room
  have hf := fb.isLt
  have hdep := I.inv.depth rfl
  have hsr := I.stackRoom
  have hlt := (r (.GPR 31#5) s).isLt
  have small := Ld.small
  obtain ⟨em, mm⟩ := callReg_emit b emv st.vm.pc reg
  rw [em] at ext
  rw [mm] at Ld Lv Lh hret
  rw [hver, hcfg] at ext Ld Lv Lh hret
  generalize hP : measureCallPushWords ir.version ir.cfg = P at *
  generalize hD : depthWords ir.cfg = D at *
  -- the buffers
  have zg : (depthGuard b ir.cfg (emv.callDepthStubOf st.vm.pc)).bytes.size = 4 * (i + D) := by
    rw [← hD]
    unfold depthGuard depthWords
    split <;> simp [measureBcondWords, hsz] <;> omega
  generalize hbg : depthGuard b ir.cfg (emv.callDepthStubOf st.vm.pc) = bg at ext zg
  have z1 : (bg.emitArm64Word (encodeMovReg64 xTmp1 (gprOf reg))).bytes.size = 4 * (i + D + 1) := by rw [emitArm64Word_size, zg]; omega
  generalize hb1 : bg.emitArm64Word (encodeMovReg64 xTmp1 (gprOf reg)) = b1 at ext z1
  have z2 : (b1.emitArm64Word (encodeStp64Pre 30#5 31#5 31#5 (BitVec.ofInt 7 (-2)))).bytes.size = 4 * (i + D + 2) := by
    rw [emitArm64Word_size, z1]; omega
  generalize hb2 : b1.emitArm64Word (encodeStp64Pre 30#5 31#5 31#5 (BitVec.ofInt 7 (-2))) = b2 at ext z2
  unfold emitBlToTarget at ext
  have z3 : (emitFixupWord b2 (encodeBl 0#26) emv.helperCallx fixupBl26).bytes.size = 4 * (i + D + 3) := by
    rw [emitFixupWord_size, z2]; omega
  generalize hb3 : emitFixupWord b2 (encodeBl 0#26) emv.helperCallx fixupBl26 = b3 at ext z3
  have z4 : (b3.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)).bytes.size = 4 * (i + D + 4) := by
    rw [emitArm64Word_size, z3]; omega
  generalize hb4 : b3.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7) = b4 at ext z4
  have z5 : (emitCbzToTarget b4 xTmp1 (emv.invalidCallOf st.vm.pc) true).bytes.size = 4 * (i + D + 5) := by
    simp [measureBcondWords, z4]; omega
  generalize hb5 : emitCbzToTarget b4 xTmp1 (emv.invalidCallOf st.vm.pc) true = b5 at ext z5
  have z6 : (emitCallPushToBuf b5 ir.version ir.cfg (emv.callDepthStubOf st.vm.pc)).bytes.size = 4 * (i + D + 5 + P) := by
    rw [emitCallPushToBuf_size, z5, hP]; omega
  have x7 := (CodeBufExtends.emitArm64Word _ _).trans ext
  have x6 := (CodeBufExtends.emitArm64Word _ _).trans x7
  have hle := x6.bytesPrefix.1
  rw [z6] at hle
  have x5 : CodeBufExtends b5 cb := (push_ext (by rw [z6]; omega)).trans x6
  have x4 : CodeBufExtends b4 cb := by
    rw [← hb5] at x5
    exact (CodeBufExtends.emitFixupWord b4 (encodeCbz64 xTmp1 0#19) (emv.invalidCallOf st.vm.pc) fixupCbz64 (by omega)).trans x5
  have x3 : CodeBufExtends b3 cb := (hb4 ▸ CodeBufExtends.emitArm64Word b3 _).trans x4
  have x2 : CodeBufExtends b2 cb := (hb3 ▸ CodeBufExtends.emitFixupWord b2 _ _ _ (by omega)).trans x3
  have x1 : CodeBufExtends b1 cb := (hb2 ▸ CodeBufExtends.emitArm64Word b1 _).trans x2
  have xg : CodeBufExtends bg cb := (hb1 ▸ CodeBufExtends.emitArm64Word bg _).trans x1
  have guard := depth_host (d := st.vm.frames.size) (by omega) hmax hdep here (hbg ▸ xg) (Ld.sub (Nat.le_refl _) (by omega))
  rw [hD] at guard
  by_cases hdeep : st.vm.frames.size + 1 ≥ ir.cfg.maxCallDepth
  · rw [ite_eq_left hdeep] at hg
    obtain ⟨m, hk, k, t, hr, hf', ha⟩ := guard.1 (maxDepth_le.mpr hdeep)
    refine .inr (.inl ⟨hg, k, t, hr, boundary_of_frame hrel hf' rfl hk.1 (fun j => ?_), ha, hf'.gpr _ (hk.2.2.spares (by unfold Spares; decide)),
      hf'.gpr _ (hk.2.2.spares (by unfold Spares; decide)), fun a _ => congrFun hf'.mem_eq_of_pure a⟩)
    rw [hf'.gpr (sbpfGpr j.val) (hk.2.1 j.val j.isLt trivial), hrel.2.2 j]; rfl
  rw [ite_eq_right hdeep] at hg
  have hlt' : st.vm.frames.size < maxDepth ir.cfg := by
    have := (not_congr (maxDepth_le (cfg := ir.cfg) (d := st.vm.frames.size))).mpr hdeep; omega
  obtain ⟨m1, t1, hk1, h1⟩ := guard.2 hlt'
  rw [hbg] at h1
  have r31 : gprOf reg ≠ 31#5 := Arm64IsaLemmas.sbpfGpr_ne_31 hreg
  obtain ⟨t2, h2, v2⟩ := run_word (.of_step fun a => stepSpec_movReg64 _ a xTmp1 (gprOf reg) (by decide) r31) h1.here (hb1 ▸ x1)
  rw [hb1] at h2
  have f1 : Arm64Frame defaultZoneMap callxMask 0 s t1 := within (within h1.frame hk1) (by decide)
  have f2 : Arm64Frame defaultZoneMap callxMask 0 s t2 := within (f1.trans h2.frame) (by decide)
  have v2 : r (.GPR xTmp1) t2 = (st.vm.getReg reg).toBitVec := by
    have key : ∀ k : Fin 11, ((callxMask &&& regBit (sbpfGpr k.val).toNat) == 0) = true := by decide
    rw [v2, f1.gpr (gprOf reg) (key ⟨reg.toNat, hreg⟩)]
    have e := hrel.2.2 ⟨reg.toNat, hreg⟩
    rw [show (reg.toNat).toUInt8 = reg from UInt8.ofNat_toNat ..] at e
    exact e
  -- the link register and the resolver
  obtain ⟨t3, r3, p3, e3, g3, sp3, o3, m3⟩ := pushzr (a := 30#5) (by decide) (CheckSPAlignment_of_r_sp_eq f2.sp I.spAligned)
    h2.here.at'.2 h2.here.err (fetch_emitted_word h2.here.wf h2.here.pos (hb2 ▸ x2) h2.here.at'.1)
  rw [f2.sp] at sp3 m3
  have h3 : Here base img b2 (i + D + 2) t3 :=
    ⟨e3, hb2 ▸ h2.here.wf.emitArm64Word _, z2, loadedArm64_of_program_eq h2.here.at'.1 g3, p3⟩
  have s4 := Lh.site h3 (by omega) (by omega) (by omega)
  obtain ⟨f4, p4, l4⟩ := (Arm64CoreSpecs.stepSpec_bl_patched defaultZoneMap base _ (i + D + 2) jh s4.lo s4.hi).sound t3 e3
    ⟨p3, fetch_fixup s4 (hb3 ▸ x3) h3.at'.1⟩
  have r4 := stepN_arm64HostMachine_of_runSteps 1 t3
  generalize runSteps stepi_arm64_ext 1 t3 = t4 at f4 p4 l4 r4
  have n16 := sp_sub (s := s) 16 (by omega)
  have mem3 : ∀ a : BitVec 64, a.toNat < (r (.GPR 31#5) s).toNat - 64 ∨ (r (.GPR 31#5) s).toNat ≤ a.toNat → t3.mem a = s.mem a := fun a ha =>
    (congrFun m3 a).trans ((mem_write16_other _ _ _ _ (by omega) (by omega)).trans (congrFun f2.mem_eq_of_pure a))
  have m4 : t4.mem = t3.mem := f4.mem_eq_of_pure
  have loaded4 := loadedArm64_of_program_eq h3.at'.1 f4.prog
  obtain ⟨t5, R⟩ := callx_host (v := st.vm.getReg reg) (entry := entry) (jt := jt) (jc := jc) hslots
    (⟨f4.err, wh, ph, loaded4, p4⟩ : Here base img bh jh t4) xh
    (by rw [f4.gpr _ (by decide), o3 _ (by decide), v2]) small St Sc hoff
    (fun tgt ht => htab tgt ht t4.mem (fun a ha => (congrFun m4 a).trans (mem3 a ha)))
  have m5 : t5.mem = t3.mem := R.frame.mem_eq_of_pure.trans m4
  have loaded5 := loadedArm64_of_program_eq loaded4 R.frame.prog
  have sp5 : r (.GPR 31#5) t5 = r (.GPR 31#5) s - 16#64 := R.frame.sp.trans (f4.sp.trans sp3)
  -- the link register back
  have wb3 : CodeBufFixupsWf b3 := hb3 ▸ h3.wf.emitFixupWord _ _ _ s4.fits
  obtain ⟨t6, r6, p6, e6, g6, m6, sp6, l6, o6⟩ := popzr (a := 30#5) (by decide)
    (aligned_sub s I.spAligned t5 (-1) (sp5.trans (sub_ofInt 1 (by decide)))) (R.pc.trans l4) R.frame.err
    (fetch_emitted_word wb3 z3 (hb4 ▸ x4) loaded5)
  have sp6' : r (.GPR 31#5) t6 = r (.GPR 31#5) s := by rw [sp6, sp5, BitVec.sub_add_cancel]
  have link6 : r (.GPR 30#5) t6 = r (.GPR 30#5) s := by
    rw [l6, sp5, read_congr (s := t3) (by decide) (fun k _ => congrFun m5 _), read_congr (by decide) (fun k _ => congrFun m3 _),
      read16_write16_same _ _ _ (by omega)]
    exact (pair_lo _ _).trans (f2.gpr _ (by decide))
  have h6 : Here base img b4 (i + D + 4) t6 :=
    ⟨e6, hb4 ▸ wb3.emitArm64Word _, z4, loadedArm64_of_program_eq loaded5 g6, p6⟩
  -- no target?
  have s7 := Lv.site h6 (by omega) (by omega) (by omega)
  have x5' : CodeBufExtends (emitFixupWord b4 (encodeCbz64 xTmp1 0#19) (emv.invalidCallOf st.vm.pc) fixupCbz64) cb := by
    rw [← hb5] at x5; exact x5
  obtain ⟨f7, p7⟩ := (Arm64CoreSpecs.stepSpec_cbz64_patched defaultZoneMap base xTmp1 (by decide) (i + D + 4) jv s7.lo s7.hi).sound t6 e6
    ⟨p6, fetch_fixup s7 x5' h6.at'.1⟩
  have r7 := stepN_arm64HostMachine_of_runSteps 1 t6
  generalize runSteps stepi_arm64_ext 1 t6 = t7 at f7 p7 r7
  have all7 : ∀ rn, r (.GPR rn) t7 = r (.GPR rn) t6 := fun rn => f7.gpr rn (by simp)
  have from5 : ∀ rn, rn ≠ 31#5 → rn ≠ 30#5 → r (.GPR rn) t7 = r (.GPR rn) t5 := fun rn a1 a2 => (all7 rn).trans (o6 rn a1 a2)
  have keep7 : ∀ rn : BitVec 5, ((callxMask &&& regBit rn.toNat) == 0) = true → rn ≠ 31#5 → rn ≠ 30#5 → r (.GPR rn) t7 = r (.GPR rn) s :=
    fun rn h0 a1 a2 => (from5 rn a1 a2).trans ((R.frame.gpr rn h0).trans ((f4.gpr rn (regBit_disj_of_ne (a := 30#5) (b := rn) (Ne.symm a2))).trans
      ((o3 rn a1).trans (f2.gpr rn h0))))
  have guest7 : ∀ k : Fin 11, r (.GPR (sbpfGpr k.val)) t7 = r (.GPR (sbpfGpr k.val)) s := by
    intro k
    have key : ∀ k : Fin 11, ((callxMask &&& regBit (sbpfGpr k.val).toNat) == 0) = true ∧ sbpfGpr k.val ≠ 31#5 ∧ sbpfGpr k.val ≠ 30#5 := by decide
    exact keep7 _ (key k).1 (key k).2.1 (key k).2.2
  have mem7 : ∀ a : BitVec 64, a.toNat < (r (.GPR 31#5) s).toNat - 64 ∨ (r (.GPR 31#5) s).toNat ≤ a.toNat → t7.mem a = s.mem a := fun a ha =>
    (congrFun (f7.mem_eq_of_pure.trans (m6.trans m5)) a).trans (mem3 a ha)
  have loaded7 := loadedArm64_of_program_eq h6.at'.1 f7.prog
  obtain ⟨k1, rr1⟩ := h1.run
  obtain ⟨k2, rr2⟩ := h2.run
  obtain ⟨k5, rr5⟩ := R.run
  have run7 := (((((rr1.trans rr2).trans (.succ r3 (.zero _))).trans r4).trans rr5).trans (.succ r6 (.zero _))).trans r7
  have ans := R.answer
  rw [all7 xTmp1 |>.symm] at p7
  have a7 : r (.GPR xTmp1) t7 = r (.GPR xTmp1) t5 := from5 _ (by decide) (by decide)
  cases hsl : callxSlot ir.cfg.textVaddr ir.numSlots (st.vm.getReg reg) with
  | none =>
    rw [hsl] at hg ans
    rw [a7, ite_eq_left ans] at p7
    exact .inr (.inr ⟨hg, _, t7, run7, ⟨f7.err, (keep7 _ (by decide) (by decide) (by decide)).trans (hrel.2.1.trans (cu_refund_step st.vm.cu n)),
      fun k => (guest7 k).trans (hrel.2.2 k)⟩, ⟨loaded7, p7⟩, keep7 _ (by decide) (by decide) (by decide),
      keep7 _ (by decide) (by decide) (by decide), mem7⟩)
  | some tgt =>
    rw [hsl] at hg ans
    obtain ⟨hot, coldA⟩ := ans
    -- the resolver's answer is a real address
    have bpos : 0 < base.toNat := by
      rcases Nat.eq_zero_or_pos base.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq h) hb0
      · exact h
    have ne : r (.GPR xTmp1) t5 ≠ 0#64 := by
      have en := (entry tgt).isLt
      cases hm : (entry tgt).msb with
      | false =>
        rw [hot hm]
        intro h0
        have := congrArg BitVec.toNat h0
        rw [BitVec.toNat_add, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans en (by decide)), Nat.mod_eq_of_lt (by omega)] at this
        exact absurd this (by simp; omega)
      | true =>
        rw [(coldA hm).1]
        intro h0
        have := congrArg BitVec.toNat h0
        unfold wordAddr at this
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 4 * jc < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)] at this
        exact absurd this (by simp; omega)
    rw [a7, ite_eq_right ne] at p7
    have sp7 : r (.GPR 31#5) t7 = r (.GPR 31#5) s := (all7 _).trans sp6'
    have I7 : MemInv ir.version arena env fixed true fb ret st t7 := memInv_scratch I mem7 (by
      intro rn hrn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrn
      rcases hrn with rfl | rfl | rfl | rfl | rfl | rfl
      · exact keep7 _ (by decide) (by decide) (by decide)
      · exact keep7 _ (by decide) (by decide) (by decide)
      · exact (all7 _).trans link6
      · exact sp7
      · exact keep7 _ (by decide) (by decide) (by decide)
      · exact keep7 _ (by decide) (by decide) (by decide))
    have hrel7 : Boundary t7 st (n + 1) := ⟨f7.err, (keep7 _ (by decide) (by decide) (by decide)).trans hrel.2.1,
      fun k => (guest7 k).trans (hrel.2.2 k)⟩
    have h7 : Here base img b5 (i + D + 5) t7 := by
      refine ⟨f7.err, ?_, z5, loaded7, p7⟩
      rw [← hb5]
      exact h6.wf.emitFixupWord (encodeCbz64 xTmp1 0#19) _ fixupCbz64 s7.fits
    -- the frame
    obtain ⟨k8, u, r8, hu, E⟩ := push_host (d := st.vm.frames.size) (by omega) hmax hbump (I7.inv.depth rfl) hlt' I7.spAligned
      (by rw [sp7]; omega) h7 x6 (Ld.sub (by omega) (by omega))
    rw [hP] at hu
    -- the branch
    have fb9 : fetch_inst (r .PC u) u = some (encodeBlr xTmp1) := by
      rw [hu.at'.2]; exact fetch_emitted_word hu.wf hu.pos x7 hu.at'.1
    generalize ht : w .PC (r (.GPR xTmp1) u) (w (.GPR 30#5) (r .PC u + 4#64) u) = t
    have step9 : (oracleMachine H).step (u, g) (t, g) := .inl ⟨.inr ⟨hu.err, xTmp1, by decide, .inl ⟨fb9, ht.symm⟩⟩, rfl⟩
    have rt : ∀ rn : BitVec 5, rn ≠ 30#5 → r (.GPR rn) t = r (.GPR rn) u := by
      intro rn h; rw [← ht, r_of_w_different (by simp), r_of_w_different (by simp [h])]
    have err9 : r .ERR t = .None := by rw [← ht, r_of_w_different (by decide), r_of_w_different (by decide)]; exact hu.err
    have mem9 : t.mem = u.mem := by rw [← ht]; simp only [ArmState.mem_w_eq_mem]
    have prog9 : t.program = u.program := by rw [← ht]; simp only [w_program]
    have link9 : r (.GPR 30#5) t = ret (st.vm.pc + 1) := by
      rw [← ht, r_of_w_different (by decide), r_of_w_same, hu.at'.2, wordAddr_succ, hret]
      congr 1; omega
    have pc9 : r .PC t = r (.GPR xTmp1) t5 := by
      rw [← ht, r_of_w_same, E.other _ (by decide) (by decide) (by decide) (by decide) (by decide), a7]
    obtain ⟨hb9, I9⟩ := called_inv (tgt := tgt) (cold := !ir.isLeader tgt) I7 rfl hrel7 hsize (by omega) E err9 mem9 rt link9
    have win : ∀ rn ∈ ([xWin0, xWin1] : List (BitVec 5)), r (.GPR rn) t = r (.GPR rn) t5 := by
      intro rn hrn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrn
      rcases hrn with rfl | rfl
      · rw [rt _ (by decide), E.other _ (by decide) (by decide) (by decide) (by decide) (by decide), from5 _ (by decide) (by decide)]
      · rw [rt _ (by decide), E.other _ (by decide) (by decide) (by decide) (by decide) (by decide), from5 _ (by decide) (by decide)]
    exact .inl ⟨tgt, rfl, hg, _, t, (stepN_oracle H g (run7.trans r8)).trans (.succ step9 (.zero _)), hb9,
      loadedArm64_of_program_eq hu.at'.1 prog9, ⟨fun hm => pc9.trans (hot hm), fun hm => ⟨pc9.trans (coldA hm).1,
        (win _ (by simp)).trans (coldA hm).2.1, (win _ (by simp)).trans (coldA hm).2.2⟩⟩, I9,
      fun x hx => (congrFun mem9 x).trans ((E.pushed.mem x (.inr (by rw [sp7]; exact hx))).trans (mem7 x (.inr hx)))⟩

/-- **A `callx` that traps ends at the C caller.** The stub's table entry must survive scratch writes below the
    stack pointer. -/
theorem callReg_halt {ctx sp ra : BitVec 64} {bCom : CodeBuf} {iCom q : Nat} {code : ExitCode} {vm' : VmState} {aux : BitVec 8}
    (E : Arm64FaultPath.Epilogue bCom cb iCom) (T : CallTrap base img ir sys st s code vm' n q)
    (S : ∀ M : Memory, (∀ a : BitVec 64, a.toNat < (r (.GPR 31#5) s).toNat - 64 ∨ (r (.GPR 31#5) s).toNat ≤ a.toNat → M a = s.mem a) →
      Arm64FaultPath.StubAt base cb offs ctx M q iCom vm'.pc n code aux)
    (hcode : code ≠ .syscallAbort) (hn : n < 65536) (hpc : vm'.pc < 2 ^ 32)
    (hc : r (.GPR xCtx) s = ctx) (hf : r (.GPR 29#5) s = fb) (hfb : (r (.GPR 31#5) s).toNat ≤ fb.toNat)
    (C : Arm64FaultPath.Caller ctx sp ra fb s.mem) :
    stepPackedIr ir sys st = .halt code vm' ∧ ∃ k t, StepN arm64HostMachine k s t ∧ haltRel ctx sp ra code vm' t := by
  obtain ⟨hg, k, t, hk, hb, hat, hx, hfp, hm⟩ := T
  obtain ⟨bs, bh, idx, helper, ft, ep, jh, jt, w1, p1, x1, L1, w2, p2, x2, site, L2, En, hi, ap⟩ := (S t.mem hm).stub
  obtain ⟨k1, u, hk1, hau, hu, hx1, hr, hmu⟩ := Arm64FaultPath.stub_jump ⟨hb.1, w1, p1, hat⟩ x1 L1
  have hrn : (BitVec.ofNat 16 n).toNat = n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn
  have Ct : Arm64FaultPath.Caller ctx sp ra fb t.mem := by
    refine { C with link := ?_ }
    rw [← read_state, read_congr (s := s) (by decide) (fun k hk => hm _ (.inr ?_)), read_state]
    · exact C.link
    · have := C.fbHi
      rw [show (176#64 : BitVec 64) = BitVec.ofNat 64 176 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add, add_nat (by omega)]
      omega
  obtain ⟨k2, v, hk2, hh, _⟩ := Arm64FaultPath.fault_halt (vm := vm') E ⟨hu, w2, p2, hau⟩ x2 site L2 hcode hpc
    (by rw [hrn]
        exact ⟨hu, (hr _ (by decide)).trans hb.2.1, fun j => (hr _ (Arm64IsaLemmas.sbpfGpr_ne_xTmp1 j.isLt)).trans (hb.2.2 j)⟩)
    ((hr _ (by decide)).trans (hx.trans hc)) ((hr _ (by decide)).trans (hfp.trans hf)) (by rw [hmu]; exact Ct) hx1
    (by rw [hmu]; exact En) hi ap
  exact ⟨hg, _, v, (hk.trans hk1).trans hk2, hh⟩

end Slot

#trjitt_verify_axioms memInv_scratch
#trjitt_verify_axioms guest_callReg
#trjitt_verify_axioms push_ext
#trjitt_verify_axioms Landing.leader
#trjitt_verify_axioms callReg_slot
#trjitt_verify_axioms callReg_halt

end Trjitt.Backend.Arm64Call
