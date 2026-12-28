import Trjitt.Backend.Arm64PlanDefs
import Trjitt.Backend.Arm64OpSimDiv
import Trjitt.Backend.Arm64StxSlot
import Trjitt.Backend.Arm64SkewLdx

/-!
# The ARM64 relocation pass

`applyArm64Fixups` writes a branch displacement into every word the driver recorded, truncating it
to the field. `relocOk` is the check that no displacement was truncated: over the final buffer and
its resolved targets, every recorded word lies in bounds and apart from the others, its target is
resolved to a word address, and the distance fits the field with `slackOf` words to spare. It is a
computable function of what `compileArm64Full` returns.

From it alone, `relocOk_site` gives the `BranchSite` of any relocated word anywhere in the buffer,
and `relocOk_link` the `Link` of the slot around it. So the relocated-branch hypotheses of the
memory and division slots follow, with the helper and the stub at the words their targets resolve to.
-/

namespace Trjitt.Backend.Arm64Relocation
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64OpSimAlu
open Trjitt.Backend.Arm64BranchHost Trjitt.Backend.Arm64OpSimDiv Trjitt.Backend.Arm64SlowMem
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.X64OpSimDivMacro (divOp)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx)

/-- The longest `TBZ` the driver emits: a block of 8165 words at offset 128 that ends in a bit test back to its start counts 8191 in
    `partitionIslands` (24 for the reserve, one for the jump at the end of an island, one for the far form of the test). It is in reach with the
    slack of its slot. With `slack` it would not be. -/
theorem tbz_longest : 8165 + 24 + 1 + 1 < 8192 ∧ reaches #[128] (128 + 4 * 8164, 0, 8) = true ∧ ¬ 8164 + slack ≤ 2 ^ 13 := by decide

theorem chained_wf {size : Nat} : ∀ {fs : List Fixup}, chained size fs = true →
    (∀ f ∈ fs, f.1.toNat + 4 ≤ size) ∧ FixupListSorted fs
  | [], _ => ⟨fun _ h => (List.not_mem_nil h).elim, List.Pairwise.nil⟩
  | [f], h => by
    refine ⟨fun g hg => ?_, List.pairwise_singleton _ f⟩
    rw [List.mem_singleton.mp hg]
    exact of_decide_eq_true h
  | f :: g :: rest, h => by
    simp only [chained, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hb, hs⟩ := chained_wf h.2
    have hfg : ∀ x ∈ g :: rest, f.1.toNat + 4 ≤ x.1.toNat := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1
      · have := (List.pairwise_cons.mp hs).1 x hx
        omega
    refine ⟨fun x hx => ?_, List.pairwise_cons.mpr ⟨hfg, hs⟩⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · have := hb g (List.mem_cons_self ..)
      omega
    · exact hb x hx

section
variable {b cb : CodeBuf} {offs : Array UInt32} {tgt : UInt32} {op : BitVec 32} {kind : UInt8} {i q len bits : Nat}

/-- The word a target id resolves to. -/
abbrev wordOf (offs : Array UInt32) (tgt : UInt32) : Nat := offs[tgt.toNat]!.toNat / 4

theorem relocOk_wf (R : relocOk cb offs = true) : CodeBufFixupsWf cb := by
  simp only [relocOk, Bool.and_eq_true] at R
  exact ⟨(chained_wf R.1.2).1, (chained_wf R.1.2).2⟩

theorem relocOk_small (R : relocOk cb offs = true) : cb.bytes.size < 2 ^ 32 := by
  simp only [relocOk, Bool.and_eq_true, decide_eq_true_eq] at R
  exact R.1.1

theorem relocOk_link (R : relocOk cb offs = true) (ext : CodeBufExtends (emitFixupWord b op tgt kind) cb)
    (hk : kindBits kind = some bits) (hs : b.bytes.size = 4 * q) (h1 : i ≤ q) (h2 : q < i + len)
    (hlen : len ≤ slack) (h13 : bits = 13 → len ≤ 3 := by intro h; first | omega | exact absurd h (by decide)) :
    Link cb offs tgt i len (wordOf offs tgt) bits := by
  have hle := ext.bytesPrefix.1
  rw [emitFixupWord_size] at hle
  have hsm := (relocOk_small R)
  have hm : (b.bytes.size.toUInt32, tgt, kind) ∈ cb.fixups.toList :=
    ext.mem_fixups (by simp [emitFixupWord, CodeBuf.emitArm64Word, CodeBuf.emitU32LE])
  have ha : b.bytes.size.toUInt32.toNat = 4 * q := by
    rw [← hs]; simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : b.bytes.size < 2 ^ 32)]
  have hr := R
  simp only [relocOk, Bool.and_eq_true] at hr
  have hf := List.all_eq_true.mp hr.2 _ hm
  simp only [reaches, hk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ha] at hf
  obtain ⟨⟨⟨_, hb⟩, hal⟩, hlo, hhi⟩ := hf
  have hq : 4 * q / 4 = q := by omega
  rw [hq] at hlo hhi
  refine ⟨(relocOk_wf R), hsm, hb, by unfold wordOf; omega, fun p hp1 hp2 => ?_⟩
  have hz : ((2 ^ bits : Nat) : Int) = (2 : Int) ^ bits := by push_cast; rfl
  rw [← hz]
  unfold wordOf
  generalize offs[tgt.toNat]!.toNat / 4 = j at *
  generalize 2 ^ bits = B at *
  have hs : len ≤ slackOf bits := by
    unfold slackOf
    split
    · exact h13 ‹_›
    · exact hlen
  generalize slackOf bits = sl at *
  omega

theorem relocOk_site (R : relocOk cb offs = true) (ext : CodeBufExtends (emitFixupWord b op tgt kind) cb)
    (hk : kindBits kind = some bits) (hs : b.bytes.size = 4 * q) {b' : CodeBuf}
    (hs' : b'.bytes.size = 4 * q) : BranchSite b' cb offs tgt q (wordOf offs tgt) bits := by
  have L := relocOk_link R (i := q) (len := 1) ext hk hs (Nat.le_refl _) (by omega) (by decide) (fun _ => by decide)
  have hle := ext.bytesPrefix.1
  rw [emitFixupWord_size] at hle
  have hr := L.reach q (Nat.le_refl _) (by omega)
  exact ⟨L.wf, hs', by rw [hs', ← hs]; exact Nat.lt_of_le_of_lt (by omega) L.small, L.bound, L.dest, hr.1, hr.2⟩

/-! ## Memory slots -/

theorem fixup_ext (R : relocOk cb offs = true) {b' : CodeBuf} (h : CodeBufExtends b' cb) (hle : b.bytes.size ≤ b'.bytes.size) :
    CodeBufExtends b (emitFixupWord b op tgt kind) :=
  CodeBufExtends.emitFixupWord _ _ _ _ (Nat.lt_of_le_of_lt (Nat.le_trans hle h.bytesPrefix.1) (relocOk_small R))

/-- The call and the trap branch of a slow access: `BL` at word `q`, one word, `CBZ` at `q + 2`. -/
theorem access_sites (R : relocOk cb offs = true) {b3 : CodeBuf} {w : BitVec 32} {helper stub : UInt32}
    (ext : CodeBufExtends (emitCbzToTarget ((emitBlToTarget b3 helper).emitArm64Word w) xTmp1 stub true) cb)
    (hs : b3.bytes.size = 4 * q) :
    (∀ b' : CodeBuf, b'.bytes.size = 4 * q → BranchSite b' cb offs helper q (wordOf offs helper) 25) ∧
    (∀ b' : CodeBuf, b'.bytes.size = 4 * (q + 2) → BranchSite b' cb offs stub (q + 2) (wordOf offs stub) 18) := by
  have ext' : CodeBufExtends (emitFixupWord ((emitFixupWord b3 (encodeBl 0#26) helper fixupBl26).emitArm64Word w)
      (encodeCbz64 xTmp1 0#19) stub fixupCbz64) cb := ext
  have hs2 : ((emitFixupWord b3 (encodeBl 0#26) helper fixupBl26).emitArm64Word w).bytes.size = 4 * (q + 2) := by
    rw [emitArm64Word_size, emitFixupWord_size, hs]; omega
  have e1 := ((CodeBufExtends.emitArm64Word _ w).trans (fixup_ext (op := encodeCbz64 xTmp1 0#19) (tgt := stub)
    (kind := fixupCbz64) R ext' (by rw [emitFixupWord_size]; omega))).trans ext'
  exact ⟨fun b' h => relocOk_site R e1 rfl hs h, fun b' h => relocOk_site R ext' rfl hs2 h⟩

end

section Slots
variable {base : BitVec 64} {b cb : CodeBuf} {offs : Array UInt32} {i n : Nat} {s : ArmState}
  {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState} {emv : EmitEnv} {env : HostEnv}
  {L : HostLayout} {w : MemWidth} {dst src : Reg} {off : Int16}

/-- **The `ldx` slot in the relocated image.** The helper and the stub are where their targets
    resolve to. `helper` admits what the driver lays out,
    `emitArm64ExtFast` and then the lookup helper. The two store slots are alike. -/
theorem ldx_slot_linked {T : Nat} (R : relocOk cb offs = true)
    (H : HostCallContract ir.version env sys X64HostOracle.TableOk) (g : HostSide)
    (hop : ir.getSlot st.vm.pc = .ldx w dst src off) (hd : dst.toNat < 10) (hs : src.toNat < 11)
    (hg : ir.cfg.enableStackFrameGaps = false)
    (hsize : 11 ≤ st.vm.regs.size) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots)
    (hcold : st.coldMidBlock = false) (hrel : Boundary s st (n + 1)) (hw : CodeBufFixupsWf b)
    (hsz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (emitOpToBuf b emv st.vm.pc (.ldx w dst src off)) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s)
    (helper : HelperAt false base (wordOf offs emv.helperLoadSlow) s (lazyLoadHelperWords ir.version))
    (hm : HostMem ir.version env L st.vm.mem T s X64HostOracle.TableOk) (hwf : EnvWf env)
    (hx : r (.GPR xCtx) s = env.ctx) (hT : (r (.GPR 29#5) s).toNat = T) (hsp : CheckSPAlignment s)
    (hlo : env.stack.base.toNat + 176 ≤ (r (.GPR 31#5) s).toNat)
    (hST : (r (.GPR 31#5) s).toNat ≤ T)
    (hhi : T + 160 ≤ env.stack.base.toNat + env.stack.len) :
    let addr := st.vm.getReg src + sextInt64 off.toInt
    SlotStep (SlowLoaded (gprOf dst)) base (applyArm64Fixups cb offs) ir sys st s n (st.vm.pc + 1)
        (i + measureOpWords emv st.vm.pc (.ldx w dst src off)) ∨
      LoadTrap H L T base ir st s g w addr (wordOf offs (emv.avLoadStubOf st.vm.pc)) := by
  have m1 : measureSlowLoadWords src off = measureAddImm64DeltaWords xTmp1 (gprOf src) (Int32.ofInt off.toInt) + 6 := rfl
  obtain ⟨c, t⟩ := access_sites (q := i + measureSlowLoadWords src off - 4) R
    ((CodeBufExtends.emitArm64Word _ (encodeLoadWidth w (gprOf dst) xTmp1 0#12)).trans ext)
    (by simp only [emitArm64Word_size, emitAddImm64DeltaToBuf_size, hsz]; omega)
  rw [show i + measureSlowLoadWords src off - 4 + 2 = i + measureSlowLoadWords src off - 2 by omega] at t
  exact ldx_slot H g hop hd hs hg hsize hcu hpc hcold hrel hw hsz ext hat c t helper hm hwf hx hT hsp hlo hST hhi

/-- **The `ldx` slot in the relocated image, for any table policy.** -/
theorem ldx_slot_linked_oracle {T : Nat} (R : relocOk cb offs = true)
    (H : HostCallContract ir.version env sys) (g : HostSide)
    (hop : ir.getSlot st.vm.pc = .ldx w dst src off) (hd : dst.toNat < 10) (hs : src.toNat < 11)
    (hg : ir.cfg.enableStackFrameGaps = false)
    (hsize : 11 ≤ st.vm.regs.size) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots)
    (hcold : st.coldMidBlock = false) (hrel : Boundary s st (n + 1)) (hw : CodeBufFixupsWf b)
    (hsz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (emitOpToBuf b emv st.vm.pc (.ldx w dst src off)) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s)
    (helper : HelperAt false base (wordOf offs emv.helperLoadSlow) s (lazyLoadHelperWords ir.version))
    (hm : HostMem ir.version env L st.vm.mem T s) (hwf : EnvWf env)
    (hx : r (.GPR xCtx) s = env.ctx) (hT : (r (.GPR 29#5) s).toNat = T) (hsp : CheckSPAlignment s)
    (hlo : env.stack.base.toNat + 176 ≤ (r (.GPR 31#5) s).toNat)
    (hST : (r (.GPR 31#5) s).toNat ≤ T)
    (hhi : T + 160 ≤ env.stack.base.toNat + env.stack.len) :
    let addr := st.vm.getReg src + sextInt64 off.toInt
    (∃ x t k, stepPackedIr ir sys st = .cont (wrote st dst x (st.vm.pc + 1)) ∧
      StepN (oracleMachine H) k (s, g) (t, g) ∧
      Boundary t (wrote st dst x (st.vm.pc + 1)) n ∧
      AtWord base (applyArm64Fixups cb offs) (i + measureOpWords emv st.vm.pc (.ldx w dst src off)) t ∧
      AfterRead ir.version env policy L st.vm.mem T (gprOf dst) s t) ∨
      ReadTrap H L T base ir st s g w addr (wordOf offs (emv.avLoadStubOf st.vm.pc)) := by
  have m1 : measureSlowLoadWords src off = measureAddImm64DeltaWords xTmp1 (gprOf src) (Int32.ofInt off.toInt) + 6 := rfl
  obtain ⟨c, t⟩ := access_sites (q := i + measureSlowLoadWords src off - 4) R
    ((CodeBufExtends.emitArm64Word _ (encodeLoadWidth w (gprOf dst) xTmp1 0#12)).trans ext)
    (by simp only [emitArm64Word_size, emitAddImm64DeltaToBuf_size, hsz]; omega)
  rw [show i + measureSlowLoadWords src off - 4 + 2 = i + measureSlowLoadWords src off - 2 by omega] at t
  exact ldx_slot_oracle H g hop hd hs hg hsize hcu hpc hcold hrel hw hsz ext hat c t helper hm hwf hx hT hsp hlo hST hhi

theorem storeHead_sites (R : relocOk cb offs = true) {stub : UInt32} (hsz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (storeHeadBuf b emv w dst off stub) cb) :
    (∀ b3 : CodeBuf, b3.bytes.size = 4 * (i + storeHeadLen dst off - 3) →
      BranchSite b3 cb offs emv.helperStoreSlow (i + storeHeadLen dst off - 3) (wordOf offs emv.helperStoreSlow) 25) ∧
    (∀ b5 : CodeBuf, b5.bytes.size = 4 * (i + storeHeadLen dst off - 1) →
      BranchSite b5 cb offs stub (i + storeHeadLen dst off - 1) (wordOf offs stub) 18) := by
  have m1 : storeHeadLen dst off = measureAddImm64DeltaWords xTmp1 (gprOf dst) (Int32.ofInt off.toInt) + 5 := rfl
  obtain ⟨c, t⟩ := access_sites (q := i + storeHeadLen dst off - 3) R ext
    (by simp only [emitArm64Word_size, emitAddImm64DeltaToBuf_size, hsz]; omega)
  rw [show i + storeHeadLen dst off - 3 + 2 = i + storeHeadLen dst off - 1 by omega] at t
  exact ⟨c, t⟩

variable {T : Nat}

/-- **The `stx` slot in the relocated image.** -/
theorem stx_slot_linked (R : relocOk cb offs = true) (H : HostCallContract ir.version env sys) (g : HostSide)
    (P : StoreHere H L T base (wordOf offs emv.helperStoreSlow) st.vm.mem s)
    (hop : ir.getSlot st.vm.pc = .stx w dst src off) (hd : dst.toNat < 11) (hs : src.toNat < 11)
    (hg : ir.cfg.enableStackFrameGaps = false) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots)
    (hcold : st.coldMidBlock = false) (hrel : Boundary s st (n + 1)) (hw : CodeBufFixupsWf b)
    (hsz : b.bytes.size = 4 * i) (ext : CodeBufExtends (emitOpToBuf b emv st.vm.pc (.stx w dst src off)) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    OSlotStep H (StoreEff ir.version env L T) base (applyArm64Fixups cb offs) ir st s g n (st.vm.pc + 1)
        (i + measureOpWords emv st.vm.pc (.stx w dst src off)) ∨
      StoreTrap H L T base ir st s g w (st.vm.getReg dst + sextInt64 off.toInt)
        (wordOf offs (emv.avStoreStubOf st.vm.pc)) := by
  obtain ⟨c, t⟩ := storeHead_sites (emv := emv) (w := w) (dst := dst) (off := off) R hsz
    ((CodeBufExtends.emitArm64Word _ (encodeStoreWidth w (gprOf src) xTmp1 0#12)).trans ext)
  exact stx_slot H g P hop hd hs hg hcu hpc hcold hrel hw hsz ext hat c t

/-- **The `stImm` slot in the relocated image.** -/
theorem stImm_slot_linked {imm : Int32} (R : relocOk cb offs = true) (H : HostCallContract ir.version env sys)
    (g : HostSide) (P : StoreHere H L T base (wordOf offs emv.helperStoreSlow) st.vm.mem s)
    (hop : ir.getSlot st.vm.pc = .stImm w dst off imm) (hd : dst.toNat < 11)
    (hg : ir.cfg.enableStackFrameGaps = false) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots)
    (hcold : st.coldMidBlock = false) (hrel : Boundary s st (n + 1)) (hw : CodeBufFixupsWf b)
    (hsz : b.bytes.size = 4 * i) (ext : CodeBufExtends (emitOpToBuf b emv st.vm.pc (.stImm w dst off imm)) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    OSlotStep H (StoreEff ir.version env L T) base (applyArm64Fixups cb offs) ir st s g n (st.vm.pc + 1)
        (i + measureOpWords emv st.vm.pc (.stImm w dst off imm)) ∨
      StoreTrap H L T base ir st s g w (st.vm.getReg dst + sextInt64 off.toInt)
        (wordOf offs (emv.avStoreStubOf st.vm.pc)) := by
  have head : CodeBufExtends (storeHeadBuf b emv w dst off (emv.avStoreStubOf st.vm.pc)) cb := by
    have ext' : CodeBufExtends (if imm == 0 then
      (storeHeadBuf b emv w dst off (emv.avStoreStubOf st.vm.pc)).emitArm64Word (encodeStoreWidth w 31#5 xTmp1 0#12)
      else (emitMovImm64ToBuf (storeHeadBuf b emv w dst off (emv.avStoreStubOf st.vm.pc)) xTmp2 (sext32To64 imm)).emitArm64Word
        (encodeStoreWidth w xTmp2 xTmp1 0#12)) cb := ext
    split at ext'
    · exact (CodeBufExtends.emitArm64Word _ _).trans ext'
    · exact ((ext_mov _ _ _).trans (CodeBufExtends.emitArm64Word _ _)).trans ext'
  obtain ⟨c, t⟩ := storeHead_sites R hsz head
  exact stImm_slot H g P hop hd hg hcu hpc hcold hrel hw hsz ext hat c t

/-! ## Division slots -/

theorem minGuard_link (R : relocOk cb offs = true) {w32 : Bool} {rd : BitVec 5} {dov : UInt32} {i₀ len q : Nat}
    (ext : CodeBufExtends (minGuard w32 b rd dov) cb) (hs : b.bytes.size = 4 * q) (h1 : i₀ ≤ q + 2)
    (h2 : q + 2 < i₀ + len) (hlen : len ≤ slack) : Link cb offs dov i₀ len (wordOf offs dov) 18 := by
  unfold minGuard at ext
  exact relocOk_link (op := encodeBcond Cond.eq 0#19) (kind := fixupBcond19) R ext rfl
    (by simp only [emitArm64Word_size, hs]; omega) h1 h2 hlen

theorem zeroGuard_link (R : relocOk cb offs = true) {w32 : Bool} {rs : BitVec 5} {dz : UInt32} {len : Nat}
    (ext : CodeBufExtends (zeroGuard w32 b rs dz) cb) (hs : b.bytes.size = 4 * i)
    (h2 : 2 ≤ len) (hlen : len ≤ slack) : Link cb offs dz i len (wordOf offs dz) 18 := by
  cases w32
  · simp only [zeroGuard, Bool.false_eq_true, ↓reduceIte] at ext
    exact relocOk_link (op := encodeCbz64 rs 0#19) (kind := fixupCbz64) R ext rfl hs (Nat.le_refl _) (by omega) hlen
  · simp only [zeroGuard, ↓reduceIte] at ext
    exact relocOk_link (op := encodeCbz32 rs 0#19) (kind := fixupCbz32) R ext rfl hs (Nat.le_refl _) (by omega) hlen

theorem divReg_links (R : relocOk cb offs = true) {w32 sg q : Bool} {rd rs : BitVec 5} {dz dov : UInt32}
    (ext : CodeBufExtends (divReg w32 sg q b rd rs dz dov) cb) (hs : b.bytes.size = 4 * i) :
    Link cb offs dz i (divRegWords sg q) (wordOf offs dz) 18 ∧
    (sg = true → Link cb offs dov i (divRegWords sg q) (wordOf offs dov) 18) := by
  have hW : 2 ≤ divRegWords sg q ∧ divRegWords sg q ≤ slack :=
    (by decide : ∀ sg q, 2 ≤ divRegWords sg q ∧ divRegWords sg q ≤ slack) sg q
  unfold divReg at ext
  have e3 := (divTail_ext _ _ _ _ _ _).trans ext
  have fit3 := Nat.lt_of_le_of_lt e3.bytesPrefix.1 (relocOk_small R)
  cases sg
  · simp only [Bool.false_eq_true, ↓reduceIte] at e3
    exact ⟨zeroGuard_link R e3 hs hW.1 hW.2, fun h => absurd h (by decide)⟩
  · simp only [↓reduceIte] at e3 fit3
    have e2 := (ovfGuard_ext w32 _ _ _ _ fit3).trans e3
    refine ⟨zeroGuard_link R e2 hs hW.1 hW.2, fun _ => ?_⟩
    unfold ovfGuard at e3
    exact minGuard_link (q := i + 1 + 2) R e3
      (by simp only [emitArm64Word_size, zeroGuard_size, hs]; omega) (by omega)
      (by simp only [divRegWords, ↓reduceIte]; split <;> omega) hW.2

theorem divImm_links (R : relocOk cb offs = true) {w32 sg q m1 zero : Bool} {rd : BitVec 5} {u : UInt64}
    {dz dov : UInt32} (ext : CodeBufExtends (divImm w32 sg q m1 b rd u zero dz dov) cb)
    (hs : b.bytes.size = 4 * i) :
    (zero = true → Link cb offs dz i (divImmWords w32 sg q m1 u zero) (wordOf offs dz) 25) ∧
    ((sg && m1 && !zero) = true → Link cb offs dov i (divImmWords w32 sg q m1 u zero) (wordOf offs dov) 18) := by
  constructor
  · rintro rfl
    simp only [divImm, divImmWords, ↓reduceIte] at ext ⊢
    exact relocOk_link (op := encodeB 0#26) (kind := fixupB26) R ext rfl hs (Nat.le_refl _) (by omega) (by decide)
  · intro h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    simp only [divImm, divImmWords, Bool.false_eq_true, ↓reduceIte, Bool.and_self] at ext ⊢
    have e : CodeBufExtends (minGuard w32 b rd dov) cb := by
      refine CodeBufExtends.trans ?_ ext
      unfold divM1
      have := (CodeBufExtends.emitArm64Word (minGuard w32 b rd dov) (negWord w32 q rd)).trans
        (CodeBufExtends.emitArm64Word _ encodeNop)
      cases w32
      · exact this
      · exact this.trans (CodeBufExtends.emitArm64Word _ encodeNop)
    exact minGuard_link R e hs (by omega) (by cases w32 <;> simp) (by cases w32 <;> decide)

/-- **Every dividing slot in the relocated image.** The stubs are where the slot's two fault targets
    resolve to. -/
theorem sim_div_linked (R : relocOk cb offs = true) (hwf : OperandWf ir) (hver : emv.ver = ir.version)
    (hdiv : divSlot (ir.getSlot st.vm.pc) = true) (hsize : 11 ≤ st.vm.regs.size)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hrel : Boundary s st (n + 1)) (hw : CodeBufFixupsWf b) (hsz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (emitOpToBuf b emv st.vm.pc (ir.getSlot st.vm.pc)) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    DivOutcome base (applyArm64Fixups cb offs) ir sys st s n
      (i + measureOpWords emv st.vm.pc (ir.getSlot st.vm.pc))
      (wordOf offs (emv.divZeroStubOf st.vm.pc)) (wordOf offs (emv.divOvfStubOf st.vm.pc)) := by
  have links : (zeroSite ir.version (ir.getSlot st.vm.pc) = true →
        Link cb offs (emv.divZeroStubOf st.vm.pc) i (measureOpWords emv st.vm.pc (ir.getSlot st.vm.pc))
          (wordOf offs (emv.divZeroStubOf st.vm.pc)) (zeroBits (ir.getSlot st.vm.pc))) ∧
      (ovfSite ir.version (ir.getSlot st.vm.pc) = true →
        Link cb offs (emv.divOvfStubOf st.vm.pc) i (measureOpWords emv st.vm.pc (ir.getSlot st.vm.pc))
          (wordOf offs (emv.divOvfStubOf st.vm.pc)) 18) := by
    clear hat hrel
    generalize ir.getSlot st.vm.pc = op at hdiv ext ⊢
    cases op <;> simp only [divSlot, Bool.false_eq_true, Bool.not_eq_true'] at hdiv <;>
      obtain ⟨sg, q, rfl, hsg⟩ := divOp_of hdiv <;>
      simp only [ovfSite, zeroSite, zeroBits, signedSlot, hsg, ← Bool.and_assoc, Bool.and_true, forall_const]
    case alu64Imm dst imm =>
      simp only [emitOpToBuf, measureOpWords, divOp_add, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hver, (emitAlu64Imm_div _ _ _ _ _ _ _ _).1,
        (emitAlu64Imm_div b ir.version sg q dst imm 0 0).2] at ext ⊢
      exact divImm_links R ext hsz
    case alu32Imm dst imm =>
      simp only [emitOpToBuf, measureOpWords, hver, (emitAlu32Imm_div _ _ _ _ _ _ _ _).1,
        (emitAlu32Imm_div b ir.version sg q dst imm 0 0).2] at ext ⊢
      exact divImm_links R ext hsz
    case alu64Reg dst src =>
      simp only [emitOpToBuf, measureOpWords, (emitAlu64Reg_div _ _ _ _ _ _ _).1,
        (emitAlu64Reg_div b sg q dst src 0 0).2] at ext ⊢
      exact divReg_links R ext hsz
    case alu32Reg dst src =>
      simp only [emitOpToBuf, measureOpWords, hver, (emitAlu32Reg_div _ _ _ _ _ _ _ _).1,
        (emitAlu32Reg_div b ir.version sg q dst src 0 0).2] at ext ⊢
      exact divReg_links R ext hsz
  exact sim_div base hwf hver hdiv hsize hcu hpc hcold hrel hw hsz links.1 links.2 ext hat

end Slots

#trjitt_verify_axioms relocOk_wf
#trjitt_verify_axioms tbz_longest
#trjitt_verify_axioms relocOk_link
#trjitt_verify_axioms relocOk_site
#trjitt_verify_axioms ldx_slot_linked
#trjitt_verify_axioms stx_slot_linked
#trjitt_verify_axioms stImm_slot_linked
#trjitt_verify_axioms sim_div_linked

end Trjitt.Backend.Arm64Relocation
