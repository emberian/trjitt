import Trjitt.Backend.Arm64CallDivDriver
import Trjitt.Backend.Arm64CallRegSim
import Trjitt.Backend.Arm64PrologueSim

/-!
# Indirect calls, syscalls and the entry in the relocated image

The slots of `Arm64CallRegSim` and `Arm64SyscallSim` and the prologue, with every branch hypothesis
replaced by `relocOk`: stubs, helpers, the pc table and the cold entry are where their targets resolve
to.

`relocOk_of_small` says what `relocOk` asks of an image that every branch can span. Two things do not
follow from the size: `TBZ` reaches 32 KiB, so its sites must have been chosen near, and `relocOk` keeps
32 words of slack, so the last 128 bytes below 1 MiB are not covered.
-/

namespace Trjitt.Backend.Arm64Relocation

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64OpSimAlu
open Trjitt.Backend.Arm64BranchHost Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.Arm64Call Trjitt.Backend.Arm64Rel
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xWin0 xWin1)

section
variable {b cb : CodeBuf} {offs : Array UInt32} {tgt : UInt32} {op : BitVec 32} {i q len : Nat}

/-- An `ADR` whose target the relocation pass checked, seen from the emitted run around it. -/
theorem relocOk_adr (R : relocOk cb offs = true) (ext : CodeBufExtends (emitFixupWord b op tgt fixupAdr21) cb)
    (hs : b.bytes.size = 4 * q) : ∀ b' : CodeBuf, b'.bytes.size = 4 * q → BranchSite b' cb offs tgt q (wordOf offs tgt) 18 := by
  intro b' hs'
  have hle := ext.bytesPrefix.1
  rw [emitFixupWord_size] at hle
  have hsm := relocOk_small R
  have hm : (b.bytes.size.toUInt32, tgt, fixupAdr21) ∈ cb.fixups.toList :=
    ext.mem_fixups (by simp [emitFixupWord, CodeBuf.emitArm64Word, CodeBuf.emitU32LE])
  have ha : b.bytes.size.toUInt32.toNat = 4 * q := by
    rw [← hs]; simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : b.bytes.size < 2 ^ 32)]
  have hr := R
  simp only [relocOk, Bool.and_eq_true] at hr
  have hf := List.all_eq_true.mp hr.2 _ hm
  have hk : kindBits fixupAdr21 = none := by decide
  simp only [reaches, hk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ha] at hf
  obtain ⟨⟨⟨_, hb⟩, hal⟩, hlo, hhi⟩ := hf
  refine ⟨relocOk_wf R, hs', by omega, hb, by unfold wordOf; omega, ?_, ?_⟩ <;> unfold wordOf <;> omega

/-! ## What the image size gives -/

/-- What one recorded word needs beyond the image size. -/
def placedAt (size : Nat) (offs : Array UInt32) (f : Fixup) : Prop :=
  f.1.toNat % 4 = 0 ∧ f.2.1.toNat < offs.size ∧ offs[f.2.1.toNat]!.toNat % 4 = 0 ∧ offs[f.2.1.toNat]!.toNat ≤ size ∧
  f.2.2 ≤ 9 ∧ (kindBits f.2.2 = some 13 → reaches offs f = true)

/-- **`relocOk` for an image 128 bytes short of 1 MiB**, from the driver's bookkeeping and the reach of its
    `TBZ` words. -/
theorem relocOk_of_small (hs : cb.bytes.size + 128 ≤ 2 ^ 20) (hc : chained cb.bytes.size cb.fixups.toList = true)
    (hf : ∀ f ∈ cb.fixups.toList, placedAt cb.bytes.size offs f) : relocOk cb offs = true := by
  have hin := (chained_wf hc).1
  simp only [relocOk, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨by omega, hc⟩, List.all_eq_true.mpr fun f hfm => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hf f hfm
  have hi := hin f hfm
  have key : ∀ k : Fin 10, kindBits k.val.toUInt8 = some 25 ∨ kindBits k.val.toUInt8 = some 18 ∨ kindBits k.val.toUInt8 = some 13 ∨
      kindBits k.val.toUInt8 = none := by decide
  have hk5 : f.2.2.toNat < 10 := by have : f.2.2.toNat ≤ 9 := h5; omega
  have hk := key ⟨f.2.2.toNat, hk5⟩
  rw [show (f.2.2.toNat).toUInt8 = f.2.2 from UInt8.ofNat_toNat ..] at hk
  rcases hk with hk | hk | hk | hk
  · simp only [reaches, hk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, slack]
    exact ⟨⟨⟨h1, h2⟩, h3⟩, by omega, by omega⟩
  · simp only [reaches, hk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, slack]
    exact ⟨⟨⟨h1, h2⟩, h3⟩, by omega, by omega⟩
  · exact h6 hk
  · simp only [reaches, hk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨⟨h1, h2⟩, h3⟩, by omega, by omega⟩

/-- The size alone is not enough: a short image with one `TBZ` out of its 32 KiB. -/
theorem small_not_relocOk : ∃ (cb : CodeBuf) (offs : Array UInt32), cb.bytes.size < 2 ^ 20 ∧
    chained cb.bytes.size cb.fixups.toList = true ∧ relocOk cb offs = false := by
  refine ⟨emitFixupWord (CodeBuf.emptyWithCapacity 0 0) 0#32 0 (8 : UInt8), #[0x10000], ?_, ?_, ?_⟩ <;> decide +kernel

end

/-! ## The slots -/

section Slots
variable {base : BitVec 64} {b cb : CodeBuf} {offs : Array UInt32} {i n : Nat} {s : ArmState}
  {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState} {emv : EmitEnv} {arena : NativeArena} {env : HostEnv}
  {fixed calls : Bool} {fb : BitVec 64} {ret : Stk}

local notation "img" => applyArm64Fixups cb offs

/-- **The `callSyscall` slot in the relocated image.** -/
theorem syscall_slot_linked (R : relocOk cb offs = true) (H : HostCallContract ir.version env sys) {hash : UInt32}
    (hop : ir.getSlot st.vm.pc = .callSyscall hash) (hsys : TargetSyscallWf sys)
    (hsize : st.vm.regs.size = 11) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hrel : Boundary s st 1) (hw : CodeBufFixupsWf b) (hsz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (emitOpToBuf b emv st.vm.pc (.callSyscall hash)) cb) (hat : AtWord base img i s)
    (hh : HasWords base (wordOf offs emv.helperSyscall) s (syscallWords ir.version fixed))
    (I : MemInv ir.version arena env fixed calls fb ret st s) :
    SyscallOutcome H base img ir arena fixed calls fb ret st s hash
      (i + measureOpWords emv st.vm.pc (.callSyscall hash)) (wordOf offs (emv.syscallAbortOf st.vm.pc)) := by
  have hM : measureMovImm64Words hash.toUInt64 ≤ 4 := by unfold measureMovImm64Words; dsimp only; (repeat' split) <;> omega
  have z2 : (emitMovImm64ToBuf (b.emitArm64Word (encodeStp64Pre 30#5 31#5 31#5 (BitVec.ofInt 7 (-2)))) xTmp1 hash.toUInt64).bytes.size =
      4 * (i + 1 + measureMovImm64Words hash.toUInt64) := by rw [emitMovImm64ToBuf_size, emitArm64Word_size, hsz]; omega
  have ext' := ext
  simp only [emitOpToBuf] at ext'
  have e4 : CodeBufExtends ((emitBlToTarget (emitMovImm64ToBuf (b.emitArm64Word (encodeStp64Pre 30#5 31#5 31#5 (BitVec.ofInt 7 (-2))))
      xTmp1 hash.toUInt64) emv.helperSyscall).emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)) cb :=
    (fixup_ext (op := encodeCbnz64 xTmp1 0#19) (tgt := emv.syscallAbortOf st.vm.pc) (kind := fixupCbnz64) R ext' (by
      simp only [emitCbnzToTarget, ↓reduceIte, emitFixupWord_size]; omega)).trans ext'
  have e3 := (CodeBufExtends.emitArm64Word _ _).trans e4
  refine syscall_slot H hop hsys hsize hcu hpc hcold hrel hw hsz ext hat ?_ ?_ hh I
  · exact relocOk_link (q := i + 1 + measureMovImm64Words hash.toUInt64) (op := encodeBl 0#26) (kind := fixupBl26) R e3 rfl z2
      (by omega) (by simp only [measureOpWords]; omega) (by simp only [measureOpWords, slack]; omega)
  · exact relocOk_link (q := i + 3 + measureMovImm64Words hash.toUInt64) (op := encodeCbnz64 xTmp1 0#19) (kind := fixupCbnz64) R ext' rfl
      (by simp only [emitArm64Word_size, emitBlToTarget_size, z2]; omega) (by omega)
      (by simp only [measureOpWords]; omega) (by simp only [measureOpWords, slack]; omega)

/-- The resolver's two `ADR`s. -/
theorem callx_sites (R : relocOk cb offs = true) {bh : CodeBuf} {cfg : AgaveConfig} {N jh : Nat} {table cold : UInt32} {off : UInt64}
    (ph : bh.bytes.size = 4 * jh) (xh : CodeBufExtends (emitCallxHelperToBuf bh cfg N table cold off) cb) :
    (∀ b' : CodeBuf, b'.bytes.size = 4 * (jh + measureCallxHelperWords cfg N - 19) →
      BranchSite b' cb offs table (jh + measureCallxHelperWords cfg N - 19) (wordOf offs table) 18) ∧
    (∀ b' : CodeBuf, b'.bytes.size = 4 * (jh + measureCallxHelperWords cfg N - 4) →
      BranchSite b' cb offs cold (jh + measureCallxHelperWords cfg N - 4) (wordOf offs cold) 18) := by
  have hW : measureCallxHelperWords cfg N = measureMovImm64Words cfg.textVaddr + measureMovImm64Words (UInt64.ofNat N) + 24 := rfl
  rw [callx_eq] at xh
  have e8 := ((CodeBufExtends.emitArm64Word _ _).trans (CodeBufExtends.emitArm64Word _ _)).trans xh
  have z1 : (callxHigh (callxLow bh cfg N) N).bytes.size = 4 * (jh + measureCallxHelperWords cfg N - 19) := by
    simp only [callxHigh, callxLow, emitArm64Word_size, emitMovImm64ToBuf_size, ph, hW]; omega
  have z3 : (callxHot (callxEntry (callxHigh (callxLow bh cfg N) N) table) off).bytes.size = 4 * (jh + measureCallxHelperWords cfg N - 7) := by
    simp only [callxHot, callxEntry, emitArm64Word_size, emitFixupWord_size, z1, hW]; omega
  unfold callxCold at e8
  have c4 := (CodeBufExtends.emitArm64Word _ _).trans e8
  have c1 := (emit3 _ _ _ _).trans ((fixup_ext (op := encodeAdr xTmp1 0#21) (tgt := cold) (kind := fixupAdr21) R c4
    (by rw [emitFixupWord_size]; omega)).trans c4)
  refine ⟨?_, relocOk_adr R c4 (by simp only [emitArm64Word_size, z3]; omega)⟩
  unfold callxHot at c1
  have h1 := ((emit3 _ _ _ _).trans (emit3 _ _ _ _)).trans ((CodeBufExtends.emitArm64Word _ _).trans c1)
  unfold callxEntry at h1
  exact relocOk_adr R ((emit3 _ _ _ _).trans ((CodeBufExtends.emitArm64Word _ _).trans h1)) z1

/-- **The `callReg` slot in the relocated image**, at every call depth, for every target address. -/
theorem callReg_slot_linked (R : relocOk cb offs = true) (H : HostCallContract ir.version env sys) (g : HostSide) {reg : Reg}
    (hop : ir.getSlot st.vm.pc = .callReg reg) (hreg : reg.toNat < 11) (hver : emv.ver = ir.version) (hcfg : emv.cfg = ir.cfg)
    (hmax : ir.cfg.maxCallDepth < 2 ^ 64) (hbump : callStackBumpBytes ir.version ir.cfg < 2 ^ 64) (hslots : ir.numSlots < 2 ^ 62)
    (hlen : measureOpWords emv st.vm.pc (.callReg reg) ≤ slack)
    (hsize : st.vm.regs.size = 11) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hrel : Boundary s st (n + 1)) (hw : CodeBufFixupsWf b) (hsz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (emitOpToBuf b emv st.vm.pc (.callReg reg)) cb) (hat : AtWord base img i s)
    (hb0 : base ≠ 0#64) (hbfit : base.toNat + 2 ^ 32 ≤ 2 ^ 64)
    -- the resolver is where its target resolves to, and knows how far the table is from the image's start
    {bh : CodeBuf} {table cold : UInt32} {off : UInt64} {entry : Nat → BitVec 32}
    (wh : CodeBufFixupsWf bh) (ph : bh.bytes.size = 4 * wordOf offs emv.helperCallx)
    (xh : CodeBufExtends (emitCallxHelperToBuf bh ir.cfg ir.numSlots table cold off) cb) (hoff : off.toNat = 4 * wordOf offs table)
    (htab : ∀ tgt, tgt < ir.numSlots → ∀ M : Memory,
      (∀ a : BitVec 64, a.toNat < (r (.GPR 31#5) s).toNat - 64 ∨ (r (.GPR 31#5) s).toNat ≤ a.toNat → M a = s.mem a) →
      PcEntry M base (wordOf offs table) tgt (entry tgt))
    (I : MemInv ir.version arena env fixed true fb ret st s)
    (ho : ret.out st.vm.frames.size = false) (deep : env.stack.base.toNat + 176 + 80 * ir.cfg.maxCallDepth ≤ fb.toNat)
    (hret : ret.site (st.vm.pc + 1) = wordAddr base (i + measureOpWords emv st.vm.pc (.callReg reg) - 1)) :
    (∃ tgt, callxSlot ir.cfg.textVaddr ir.numSlots (st.vm.getReg reg) = some tgt ∧
        stepPackedIr ir sys st = .cont (called ir st tgt (!ir.isLeader tgt)) ∧
        ∃ k t, StepN (oracleMachine H) k (s, g) (t, g) ∧ Boundary t (called ir st tgt (!ir.isLeader tgt)) n ∧
          CodeBuf.LoadedArm64 t base img ∧ Landing base (wordOf offs cold) (entry tgt) tgt t ∧
          MemInv ir.version arena env fixed true fb ret (called ir st tgt (!ir.isLeader tgt)) t ∧ ∀ x : BitVec 64, (r (.GPR 31#5) s).toNat ≤ x.toNat → t.mem x = s.mem x) ∨
      CallTrap base img ir sys st s .callDepthExceeded { st.vm with cu := st.vm.cu - 1 } n (wordOf offs (emv.callDepthStubOf st.vm.pc)) ∨
      CallTrap base img ir sys st s .invalidCallTarget { st.vm with cu := st.vm.cu - 1 } n (wordOf offs (emv.invalidCallOf st.vm.pc)) := by
  obtain ⟨em, mm⟩ := callReg_emit b emv st.vm.pc reg
  have small := relocOk_small R
  have ext' := em ▸ ext
  have e7 := ((CodeBufExtends.emitArm64Word _ _).trans (CodeBufExtends.emitArm64Word _ _)).trans ext'
  have e6 := (push_ext (Nat.lt_of_le_of_lt e7.bytesPrefix.1 small)).trans e7
  -- sizes up to the branch on the answer
  have zg : (depthGuard b emv.cfg (emv.callDepthStubOf st.vm.pc)).bytes.size = 4 * (i + depthWords emv.cfg) := by
    unfold depthGuard depthWords
    split <;> simp [measureBcondWords, hsz] <;> omega
  have hD : 0 < depthWords emv.cfg := by unfold depthWords; omega
  have e5 := (fixup_ext (op := encodeCbz64 xTmp1 0#19) (tgt := emv.invalidCallOf st.vm.pc) (kind := fixupCbz64) R e6 (by
    simp only [emitCbzToTarget, ↓reduceIte, emitFixupWord_size]; omega)).trans e6
  have e4 := (CodeBufExtends.emitArm64Word _ _).trans e5
  have e3 := (fixup_ext (op := encodeBl 0#26) (tgt := emv.helperCallx) (kind := fixupBl26) R e4 (by
    simp only [emitBlToTarget_size]; omega)).trans e4
  have eg := ((CodeBufExtends.emitArm64Word _ _).trans (CodeBufExtends.emitArm64Word _ _)).trans e3
  obtain ⟨St, Sc⟩ := callx_sites R ph xh
  refine callReg_slot H g hop hreg hver hcfg hmax hbump hslots hsize hcu hpc hcold hrel hw hsz ext hat ?_ ?_ ?_ hb0 hbfit wh ph xh St Sc
    ?_ hoff htab I ho deep hret
  · unfold depthGuard at eg
    refine relocOk_link (q := i + depthWords emv.cfg - 1) (op := encodeBcond Cond.cs 0#19) (kind := fixupBcond19) R eg rfl ?_ ?_ ?_ hlen
    · unfold depthWords
      split <;> simp only [emitArm64Word_size, emitMovImm64ToBuf_size, hsz] <;> omega
    · omega
    · rw [mm]; omega
  · exact relocOk_link (q := i + depthWords emv.cfg + 4) (op := encodeCbz64 xTmp1 0#19) (kind := fixupCbz64) R e6 rfl
      (by simp only [emitArm64Word_size, emitBlToTarget_size, zg]; omega) (by omega) (by rw [mm]; omega) hlen
  · exact relocOk_link (q := i + depthWords emv.cfg + 2) (op := encodeBl 0#26) (kind := fixupBl26) R e4 rfl
      (by simp only [emitArm64Word_size, zg]; omega) (by omega) (by rw [mm]; omega) hlen
  · have := (offs[cold.toNat]!).toNat_lt
    unfold wordOf; omega

/-- The length hypothesis holds for the runtime's configurations. -/
theorem callReg_short : ∀ v ∈ ([.v0, .v1, .v2, .v3] : List Version), ∀ gaps : Bool,
    depthWords { AgaveConfig.forVersion v with enableStackFrameGaps := gaps } + 5 +
      measureCallPushWords v { AgaveConfig.forVersion v with enableStackFrameGaps := gaps } + 2 ≤ slack := by decide

/-- **The prologue in the relocated image.** -/
theorem prologue_entry_linked (R : relocOk cb offs = true) {ver : Version} {cfg : AgaveConfig} {ra : BitVec 64} {vm : VmState}
    {entry : UInt32} (ret : Stk) (calls : Bool) (hg : cfg.enableStackFrameGaps = false) (A : AbiCall ver env fb ra vm s)
    (hframes : vm.frames = #[]) (hw : CodeBufFixupsWf b) (hsz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (emitPrologueToBuf b ver cfg calls entry) cb) (hat : AtWord base img i s) :
    ∃ k t L, StepN arm64HostMachine k s t ∧ Boundary t { vm := vm } 0 ∧ AtWord base img (wordOf offs entry) t ∧
      MemInv ver (arenaOf (bareArena env) L vm.mem) env (fixedFrame4K ver cfg) calls fb ret { vm := vm } t ∧
      Arm64FaultPath.Caller env.ctx (r (.GPR 31#5) s) ra fb t.mem := by
  refine prologue_entry ret calls hg A hframes hw hsz ext hat ?_
  rw [prologueWords_emitted b ver cfg calls entry hg] at ext
  exact relocOk_link (op := encodeB 0#26) (kind := fixupB26) R ext rfl (by rw [emitArm64Words_size, hsz]; omega)
    (Nat.le_refl _) (by omega) (by decide)

end Slots

#trjitt_verify_axioms relocOk_adr
#trjitt_verify_axioms relocOk_of_small
#trjitt_verify_axioms small_not_relocOk
#trjitt_verify_axioms syscall_slot_linked
#trjitt_verify_axioms callx_sites
#trjitt_verify_axioms callReg_slot_linked
#trjitt_verify_axioms callReg_short
#trjitt_verify_axioms prologue_entry_linked

end Trjitt.Backend.Arm64Relocation
