import Trjitt.Backend.Arm64WinCheck
import Trjitt.Backend.Arm64FrameSlot
import Trjitt.Backend.Arm64SkewLdx
import Trjitt.Backend.X64LoadGuest
import Trjitt.Backend.Arm64OpSimMacro
import Trjitt.Backend.X64GuardedSlots

/-!
# Accesses through a checked window, on ARM64

Behind a slice's checks the window registers `x16` and `x17` hold the host pointers of their windows (`Held`). A load or a store of the slice is then
one access off its register, and it cannot fail. `winLoad_slot`, `winStore_slot`: that is the guest's step. The windows
stay held: a slot of the slice writes neither window register, and nothing in it moves a region.

`Held` names its own description of the host's memory. Any other that fits the same memory says the same about a window (`WinHeld.agree`).
-/

namespace Trjitt.Backend.Arm64SlowMem
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64OpSimAlu Trjitt.Backend.Arm64OpSim
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64FrameHost Trjitt.Backend.Arm64OpSimFrame Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.X64HostOracle (HostLayout HostSide Regions regionOf)
open Trjitt.Backend.X64StoreFaultGuest (Within offsetOf_of_within offsetOf_eq_none_iff)
open Trjitt.Backend.X64OpSimMem (WinPtr win_offset)
open Trjitt.Backend.GuestStore

/-! ## Guest loads -/

section Guest
variable {m : GuestMem} {cfg : AgaveConfig} {w : MemWidth} {addr : UInt64}

/-- A load inside a flat region reads that region. -/
theorem load_in_flat (hm : Regions m) (low : m.rodata.vaddr.toNat + m.rodata.data.size ≤ 2 * 2 ^ 32) (hcfg : cfg.enableStackFrameGaps = false)
    {rid : MemRegionId} (hin : Within (getRegion m rid) addr w.bytes.toNat) :
    m.loadWithCfg cfg w addr = some (readRegionBytes (getRegion m rid) w (addr.toNat - (getRegion m rid).vaddr.toNat)) := by
  have hpos := (memWidth_bytes_pos w).1
  have hself := offsetOf_of_within hin
  have hother : ∀ rid', rid' ≠ .rodata → rid ≠ rid' → (getRegion m rid').offsetOf addr w.bytes = none := by
    intro rid' h1 h2
    refine offsetOf_eq_none_iff.mpr fun hw => ?_
    by_cases hr : rid = .rodata
    · subst hr
      have h := ((flat_within_iff hm h1 hpos).mp hw).1
      have ht : 2 ≤ X64StoreFaultGuest.flatTag rid' := by cases rid' <;> first | exact absurd rfl h1 | decide
      obtain ⟨a, b⟩ := hin
      have a : m.rodata.vaddr.toNat ≤ addr.toNat := a
      have b : addr.toNat - m.rodata.vaddr.toNat + w.bytes.toNat ≤ m.rodata.data.size := b
      omega
    · exact flat_within_unique hm hr h1 h2 hpos hin hw
  rw [X64StoreFaultGuest.loadWithCfg_eq hcfg]
  cases rid with
  | stack => simp only [getRegion] at hself ⊢; simp only [hself]
  | input =>
    have h1 := hother .stack (by decide) (by decide)
    simp only [getRegion] at hself h1 ⊢; simp only [hself, h1]
  | heap =>
    have h1 := hother .stack (by decide) (by decide)
    have h2 := hother .input (by decide) (by decide)
    simp only [getRegion] at hself h1 h2 ⊢; simp only [hself, h1, h2]
  | rodata =>
    have h1 := hother .stack (by decide) (by decide)
    have h2 := hother .input (by decide) (by decide)
    have h3 := hother .heap (by decide) (by decide)
    simp only [getRegion] at hself h1 h2 h3 ⊢; simp only [hself, h1, h2, h3]

/-- A load inside an ext region reads that region. -/
theorem load_in_ext (hm : Regions m) (hcfg : cfg.enableStackFrameGaps = false) {i : Nat} (hi : i < m.extRegions.size)
    (hin : Within (m.extRegions[i]!) addr w.bytes.toNat) :
    m.loadWithCfg cfg w addr = some (readRegionBytes (m.extRegions[i]!) w (addr.toNat - (m.extRegions[i]!).vaddr.toNat)) := by
  have hpos := (memWidth_bytes_pos w).1
  have hnf : ∀ rid, (getRegion m rid).offsetOf addr w.bytes = none := fun rid => offsetOf_eq_none_iff.mpr (ext_within_not_flat hm hi hpos hin rid)
  have h1 := hnf .stack
  have h2 := hnf .input
  have h3 := hnf .heap
  have h4 := hnf .rodata
  simp only [getRegion] at h1 h2 h3 h4
  rw [X64StoreFaultGuest.loadWithCfg_eq hcfg]
  simp only [h1, h2, h3, h4, findExtRegionIdx_of_within hm hi hpos hin]

end Guest

/-! ## Accesses through a window pointer -/

section Win
variable {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem} {s : ArmState} {va span δ : Nat} {wr : Bool} {p : BitVec 64}
  {cfg : AgaveConfig} {w : MemWidth} {addr : UInt64}

/-- The bytes at a window offset are a guest load. -/
theorem winPtr_load (h : WinPtr L m va span wr p) (hm : GuestMapped ver env L m s) (hcfg : cfg.enableStackFrameGaps = false)
    (hδ : δ + w.bytes.toNat ≤ span) (ha : addr.toNat = va + δ) :
    ∃ v, m.loadWithCfg cfg w addr = some v ∧ setWidth 64 (read_mem_bytes w.bytes.toNat (p + BitVec.ofNat 64 δ) s) = v.toBitVec := by
  have hw := (memWidth_bytes_pos w).1
  haveI := hm.policy_ok
  obtain ⟨o, hv, hne, lo, hi, -, hp⟩ := h.region hm.ext_ok
  subst hp
  have hin : Within (regionOf m o) addr w.bytes.toNat := ⟨by omega, by omega⟩
  have hl : m.loadWithCfg cfg w addr = some (readRegionBytes (regionOf m o) w (addr.toNat - (regionOf m o).vaddr.toNat)) := by
    cases o with
    | table => exact absurd rfl hne
    | flat rid => exact load_in_flat (GuestMapped.regions hm) hm.rodata_low hcfg hin
    | ext i => exact load_in_ext (GuestMapped.regions hm) hcfg hv hin
  refine ⟨_, hl, ?_⟩
  have e : ZellicX86.Addr.add (L.base o) (va - (regionOf m o).vaddr.toNat) + BitVec.ofNat 64 δ = L.base o + BitVec.ofNat 64 (addr.toNat - (regionOf m o).vaddr.toNat) := by
    show L.base o + BitVec.ofNat 64 _ + _ = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  rw [e]
  refine lnsym_read_mem_bytes_eq_readRegionBytes s _ _ w _ fun k hk => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact owner_sync hm hv (by have := hin.2; omega)

/-- A guest store at an offset of a writable window lands at the same offset of the pointer. -/
theorem winPtr_store (h : WinPtr L m va span true p) (hm : GuestMapped ver env L m s)
    (hδ : δ + w.bytes.toNat ≤ span) (ha : addr.toNat = va + δ) : WritesTo L m addr w (p + BitVec.ofNat 64 δ) := by
  have hw := (memWidth_bytes_pos w).1
  have hg := GuestMapped.regions hm
  haveI := hm.policy_ok
  obtain ⟨o, hv, hne, lo, hi, hwr, hp⟩ := h.region hm.ext_ok
  subst hp
  have hin : Within (regionOf m o) addr w.bytes.toNat := ⟨by omega, by omega⟩
  have e : ZellicX86.Addr.add (L.base o) (va - (regionOf m o).vaddr.toNat) + BitVec.ofNat 64 δ = L.base o + BitVec.ofNat 64 (addr.toNat - (regionOf m o).vaddr.toNat) := by
    show L.base o + BitVec.ofNat 64 _ + _ = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hwr := hwr rfl
  rw [e]
  cases o with
  | table => exact absurd rfl hne
  | flat rid =>
    have hrid : rid ≠ .rodata := fun e => by
      subst e; have h2 := hm.rodata_ro; exact absurd (Eq.symm hwr |>.trans h2) (by decide)
    exact .flat rid hrid hwr hin rfl (fun cfg x hc => by rw [store_flat hg hc hrid x hin]; exact ite_eq_left hwr)
  | ext i => exact .ext i hv hwr hin rfl (fun cfg x hc => by rw [store_ext hg hc hv x hin]; exact ite_eq_left hwr)

/-- The number of entries is in the context. -/
theorem count_eq {L' : HostLayout} {m' : GuestMem} (hm : GuestMapped ver env L m s) (hm' : GuestMapped ver env L' m' s) : L'.count = L.count := by
  have e := congrArg BitVec.toNat (hm'.ext_count.symm.trans hm.ext_count)
  have b := hm.owned_canon _ .table
  have b' := hm'.owned_canon _ .table
  unfold HostSpan.canonicalLa48 la48UserLimit at b b'
  dsimp only at b b'
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
  exact e

/-- Two descriptions of one memory agree on a window. -/
theorem winPtr_agree {L' : HostLayout} (h : WinPtr L m va span wr p) (hm : GuestMapped ver env L m s) (hm' : GuestMapped ver env L' m s) : WinPtr L' m va span wr p := by
  cases h with
  | flat rid lo hi hwr hp => exact .flat rid lo hi hwr (by rw [hp, ← hm.flat_ptr rid, ← hm'.flat_ptr rid])
  | ext i hi lo hb hwr hp =>
    have ht : L'.extPtr = L.extPtr := hm'.ext_ptr.symm.trans hm.ext_ptr
    have hi' : i < L'.count := by rw [count_eq hm hm']; exact hi
    obtain ⟨a1, a2, a3, a4⟩ := hm.ext_at i hi
    obtain ⟨b1, b2, b3, b4⟩ := hm'.ext_at i hi'
    rw [ht] at b1 b2 b3 b4
    have e1 := b1.symm.trans a1
    have e2 := b2.symm.trans a2
    have e3 := b3.symm.trans a3
    have e4 := b4.symm.trans a4
    exact .ext i hi' (by rw [e1]; exact lo) (by rw [e1, e2]; exact hb) (by rw [e4]; exact hwr) (by rw [e1, e3]; exact hp)

end Win

/-! ## Held windows -/

/-- The register of guard `g`'s window holds the window's host pointer. -/
def WinHeld (L : HostLayout) (st : PackedIrState) (s : ArmState) (g : WindowGuardPlan) : Prop :=
  (st.vm.getReg g.baseReg + sextInt64 g.minOff.toInt).toNat + g.span.toNat ≤ 2 ^ 64 ∧
  WinPtr L st.vm.mem (st.vm.getReg g.baseReg + sextInt64 g.minOff.toInt).toNat g.span.toNat g.writable (r (.GPR (winRegOf g.winSlot)) s)

/-- **The windows of `gs` are held.** -/
def Held (ver : Version) (env : HostEnv) (gs : List WindowGuardPlan) (st : PackedIrState) (s : ArmState) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  ∀ g ∈ gs, ∃ L, GuestMapped ver env L st.vm.mem s ∧ WinHeld L st s g

section Keep
variable {ver : Version} {env : HostEnv} {L : HostLayout} {st st' : PackedIrState} {s t : ArmState} {g : WindowGuardPlan} {gs : List WindowGuardPlan}

theorem winRegOf_cases (ws : UInt8) : winRegOf ws = xWin0 ∨ winRegOf ws = xWin1 := by unfold winRegOf; split <;> simp

/-- A held window under the description at hand. -/
theorem Held.at (h : Held ver env gs st s) (hg : g ∈ gs) (hm : GuestMapped ver env L st.vm.mem s) : WinHeld L st s g := by
  obtain ⟨L', h1, h2, h3⟩ := h g hg
  exact ⟨h2, winPtr_agree h3 h1 hm⟩

/-- A window stays held over a step that keeps the window registers, the base register of the window and the places of the regions. -/
theorem WinHeld.keep (h : WinHeld L st s g) (hr : r (.GPR (winRegOf g.winSlot)) t = r (.GPR (winRegOf g.winSlot)) s)
    (hb : st'.vm.getReg g.baseReg = st.vm.getReg g.baseReg) (hl : ExtMemLayoutEq st.vm.mem st'.vm.mem) : WinHeld L st' t g := by
  unfold WinHeld at h ⊢
  rw [hr, hb]
  exact ⟨h.1, X64OpSimMem.WinPtr.layout h.2 hl⟩

/-- A slot that only computes keeps every window whose base it does not write. -/
theorem Held.quiet (h : Held ver env gs st s) (hwf : EnvWf env) (hq : Quiet st s st' t) (hb : ∀ g ∈ gs, st'.vm.getReg g.baseReg = st.vm.getReg g.baseReg) : Held ver env gs st' t := by
  intro g hg
  obtain ⟨L, h1, h2⟩ := h g hg
  obtain ⟨hf, hm, -, -⟩ := hq
  have hme := hf.mem_eq_of_pure
  refine ⟨L, by rw [hm]; exact h1.frame (fun _ _ a _ _ => congrFun hme a) (fun _ _ => congrFun hme _), h2.keep ?_ (hb g hg) (by rw [hm]; exact extMemLayoutEq_refl _)⟩
  rcases winRegOf_cases g.winSlot with e | e <;> rw [e] <;> exact hf.gpr _ (by decide)

end Keep

/-! ## What a slot of a checked slice leaves alone -/

section Spares
variable {ir : PackedIrProg} {sys : SyscallHandler} {st st' : PackedIrState}

/-- **An operation writes no register outside its mask.** -/
theorem computed_spares {op : IrOpView} (hcls : aluSlot op = true ∨ Arm64OpSimMacro.macroSlot op = true) (hw : op.operandOk ir.version ir.numSlots st.vm.pc = true)
    (h : stepOpView ir sys op st false = .cont st' ∨ ∃ d sh, stepOpView ir sys op st false = .contSpan d st' sh) {r : Reg} (hr : op.defRegMask &&& IrOpView.regBit r = 0) :
    st'.vm.getReg r = st.vm.getReg r := by
  have key : ∀ {d : Reg} {v : UInt64} (vm : VmState), d.toNat < 10 → IrOpView.regBit d &&& IrOpView.regBit r = 0 → (vm.setReg d v).getReg r = vm.getReg r := fun vm hd h =>
    vmState_getReg_setReg_ne vm _ _ _ (Ne.symm (X64BlockRun.regBit_ne (by omega) h))
  have fixed : ∀ {n : Nat} {t : PackedIrState}, (stepMacroFixed st n t = .cont st' ∨ ∃ d sh, stepMacroFixed st n t = .contSpan d st' sh) → st' = t := by
    intro n t h
    unfold stepMacroFixed stepMacroCond at h
    rcases h with h | ⟨_, _, h⟩ <;> dsimp only at h <;> (repeat' split at h) <;> cases h <;> rfl
  rcases hcls with hc | hc
  · have hd := aluSlot_dst hw hc
    cases op <;> simp only [aluSlot, Bool.false_eq_true] at hc <;> simp only [IrOpView.defRegMask] at hr <;>
      rcases h with h | ⟨_, _, h⟩ <;> simp only [stepOpView] at h <;> (repeat' split at h) <;>
      first
        | (cases h; done)
        | (cases h; exact key _ (by first | exact hd | exact hd.1) hr)
  · cases op <;> simp only [Arm64OpSimMacro.macroSlot, Bool.false_eq_true] at hc
    case nop c =>
      rcases h with h | ⟨_, _, h⟩ <;> simp only [stepOpView, stepMacroFixed, stepMacroCond] at h <;> (repeat' split at h) <;> first | (cases h; done) | (cases h; rfl)
    case macroOp kind sp cT cA r0 r1 r2 r3 a0 a1 =>
      have hw0 : r0.toNat < 10 := by
        cases kind <;> simp only [Bool.false_eq_true] at hc <;> simp only [IrOpView.operandOk, macroOperandOk, Bool.and_eq_true, wregOk, decide_eq_true_eq] at hw <;> omega
      cases kind <;> simp only [Bool.false_eq_true] at hc <;> simp only [IrOpView.defRegMask] at hr <;> simp only [stepOpView, stepMacroOp] at h <;>
        first
          | (rw [fixed h]; exact key _ hw0 hr)
          | ((repeat' split at h) <;> first
              | (rw [fixed h]; exact key _ hw0 hr)
              | (rcases h with h | ⟨_, _, h⟩ <;> exact absurd h (by simp)))

/-- So does a selecting macro, whatever it selects. -/
theorem cond_spares {op : IrOpView} (hc : Arm64OpSimMacro.condSlot op = true) (hw : op.operandOk ir.version ir.numSlots st.vm.pc = true)
    (h : stepOpView ir sys op st false = .cont st' ∨ ∃ d sh, stepOpView ir sys op st false = .contSpan d st' sh) {r : Reg} (hr : op.defRegMask &&& IrOpView.regBit r = 0) :
    st'.vm.getReg r = st.vm.getReg r := by
  have key : ∀ {d : Reg} {v : UInt64} (vm : VmState), d.toNat < 10 → IrOpView.regBit d &&& IrOpView.regBit r = 0 → (vm.setReg d v).getReg r = vm.getReg r := fun vm hd h =>
    vmState_getReg_setReg_ne vm _ _ _ (Ne.symm (X64BlockRun.regBit_ne (by omega) h))
  have cond : ∀ {n : Nat} {f : Nat → Nat} {t : PackedIrState}, (stepMacroCond st n f t = .cont st' ∨ ∃ d sh, stepMacroCond st n f t = .contSpan d st' sh) → st' = t := by
    intro n f t h
    unfold stepMacroCond at h
    rcases h with h | ⟨_, _, h⟩ <;> dsimp only at h <;> (repeat' split at h) <;> cases h <;> rfl
  cases op <;> simp only [Arm64OpSimMacro.condSlot, Bool.false_eq_true] at hc
  rename_i kind sp cT cA r0 r1 r2 r3 a0 a1
  have hw0 : r0.toNat < 10 := by
    cases kind <;> simp only [Bool.false_eq_true] at hc <;> simp only [IrOpView.operandOk, macroOperandOk, Bool.and_eq_true, wregOk, decide_eq_true_eq] at hw <;> omega
  cases kind <;> simp only [Bool.false_eq_true] at hc <;> simp only [IrOpView.defRegMask] at hr <;> simp only [stepOpView, stepMacroOp] at h <;>
    (rw [cond h]; exact key _ hw0 hr)

end Spares

/-! ## The slots -/

section Slots
variable {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState} {arena : NativeArena} {env : HostEnv} {fixed calls : Bool} {fb base : BitVec 64}
  {ret : Arm64Rel.Stk} {n i : Nat} {s : ArmState} {b cb : CodeBuf} {offs : Array UInt32} {emv : EmitEnv} {g : WindowGuardPlan} {gs : List WindowGuardPlan} {L : HostLayout}

theorem winRegOf_facts (ws : UInt8) : winRegOf ws ≠ 31#5 ∧ winRegOf ws ≠ xTmp1 ∧ winRegOf ws ≠ xTmp2 ∧ ∀ k : Fin 11, sbpfGpr k.val ≠ winRegOf ws := by
  rcases winRegOf_cases ws with e | e <;> rw [e] <;> decide

/-- **A load through a window.** -/
theorem winLoad_slot (H : Held ir.version env gs st s) (hgs : g ∈ gs) {mw : MemWidth} {dst : Reg} {off : Int16} {delta : UInt16}
    (hop : ir.getSlot st.vm.pc = .fastWinLoad g.winSlot mw dst g.baseReg off delta)
    (ho : g.minOff.toInt + (delta.toNat : Int) = off.toInt) (hs : delta.toNat + mw.bytes.toNat ≤ g.span.toNat)
    (hd : dst.toNat < 10) (hg : ir.cfg.enableStackFrameGaps = false) (hv : PackedIrStateValid st) (hsize : 11 ≤ st.vm.regs.size)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false) (hrel : Boundary s st (n + 1)) (hw : CodeBufFixupsWf b)
    (hsz : b.bytes.size = 4 * i) (ext : CodeBufExtends (emitOpToBuf b emv st.vm.pc (.fastWinLoad g.winSlot mw dst g.baseReg off delta)) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s) :
    SlotStep Quiet base (applyArm64Fixups cb offs) ir sys st s n (st.vm.pc + 1) (i + measureOpWords emv st.vm.pc (.fastWinLoad g.winSlot mw dst g.baseReg off delta)) := by
  obtain ⟨L, hm, hW⟩ := H g hgs
  have hpos := (memWidth_bytes_pos mw).1
  obtain ⟨v, hl, hval⟩ := winPtr_load (cfg := ir.cfg) (w := mw) hW.2 hm hg hs (win_offset hW.1 (by omega) ho)
  obtain ⟨f1, -, -, f4⟩ := winRegOf_facts g.winSlot
  have host := loadScaled_host (offs := offs) hd f1 (f4 ⟨dst.toNat, by omega⟩) ⟨hrel.1, hw, hsz, hat⟩ hval ext
  exact slot_of_alu hd hsize hrel (X64OpSimMem.guest_fastWinLoad hcu hpc hcold hop hg hv hl) host

/-- **A store through a window**, given its guest step and its words. -/
theorem winStore_slot (hm : HostMem ir.version env L st.vm.mem fb.toNat s) (hW : WinHeld L st s g) {mw : MemWidth} {off : Int16} {delta : UInt16} {x : UInt64} {im : ByteArray} {j : Nat}
    (ho : g.minOff.toInt + (delta.toNat : Int) = off.toInt) (hs : delta.toNat + mw.bytes.toNat ≤ g.span.toNat) (hwr : g.writable = true)
    (hg : ir.cfg.enableStackFrameGaps = false) (hrel : Boundary s st (n + 1)) (hfb : env.stack.base.toNat ≤ fb.toNat)
    (I : MemInv ir.version arena env fixed calls fb ret st s)
    (guest : ∀ m', st.vm.mem.storeWithCfg ir.cfg mw (st.vm.getReg g.baseReg + sextInt64 off.toInt) x = some m' →
      stepPackedIr ir sys st = .cont (X64OpSimMem.storedTo st m'))
    (host : StoreHost base im s j mw.bytes.toNat (r (.GPR (winRegOf g.winSlot)) s + BitVec.ofNat 64 delta.toNat) (setWidth (mw.bytes.toNat * 8) x.toBitVec)) :
    SlotStep (DirectEff ir.version env L fb.toNat) base im ir sys st s n (st.vm.pc + 1) j := by
  have hpos := (memWidth_bytes_pos mw).1
  have h2 := hW.2
  rw [hwr] at h2
  have to := winPtr_store (w := mw) h2 hm.mapped hs (win_offset hW.1 (by omega) ho)
  obtain ⟨m', hst⟩ : ∃ m', st.vm.mem.storeWithCfg ir.cfg mw (st.vm.getReg g.baseReg + sextInt64 off.toInt) x = some m' := by
    cases to with
    | flat _ _ _ _ _ hs => exact ⟨_, hs _ _ hg⟩
    | ext _ _ _ _ _ hs => exact ⟨_, hs _ _ hg⟩
  exact directStore_slot hfb hg hrel I hm to hst (guest m' hst) host

/-- A direct store keeps every window whose base it does not write. -/
theorem Held.direct {st' : PackedIrState} {t : ArmState} {T : Nat} (h : Held ir.version env gs st s) (hm : HostMem ir.version env L st.vm.mem T s) (hq : DirectEff ir.version env L T st s st' t)
    (hb : ∀ g ∈ gs, st'.vm.getReg g.baseReg = st.vm.getReg g.baseReg) : Held ir.version env gs st' t := by
  intro g hg
  refine ⟨L, hq.same.mapped, (h.at hg hm.mapped).keep ?_ (hb g hg) hq.layout⟩
  rcases winRegOf_cases g.winSlot with e | e <;> rw [e] <;> exact hq.kept.gpr _ (by decide) (by decide) (by decide) (by decide)

/-- A lazy-read load keeps every window whose base it does not write: the host only widens rows in place. -/
theorem Held.afterRead {st' : PackedIrState} {t : ArmState} {T : Nat} {dst : Reg} (hd : dst.toNat < 10)
    (h : Held ir.version env gs st s) (hm : HostMem ir.version env L st.vm.mem T s)
    (hq : AfterRead ir.version env policy L st.vm.mem T (gprOf dst) s t) (hmem : st'.vm.mem = st.vm.mem)
    (hb : ∀ g ∈ gs, st'.vm.getReg g.baseReg = st.vm.getReg g.baseReg) : Held ir.version env gs st' t := by
  obtain ⟨L', -, wide, hm'⟩ := hq.mapped
  intro g hg
  have hW := h.at hg hm.mapped
  have hreg : r (.GPR (winRegOf g.winSlot)) t = r (.GPR (winRegOf g.winSlot)) s := by
    obtain ⟨-, n1, n2, n4⟩ := winRegOf_facts g.winSlot
    exact hq.kept _ (Ne.symm (n4 ⟨dst.toNat, by omega⟩)) n1 n2
      (by rcases winRegOf_cases g.winSlot with e | e <;> rw [e] <;> decide)
      (by rcases winRegOf_cases g.winSlot with e | e <;> rw [e] <;> decide)
  refine ⟨L', by rw [hmem]; exact hm'.mapped, ?_⟩
  unfold WinHeld at hW ⊢
  rw [hreg, hb g hg, hmem]
  exact ⟨hW.1, hW.2.wider wide⟩

end Slots

#trjitt_verify_axioms computed_spares
#trjitt_verify_axioms winPtr_load
#trjitt_verify_axioms winPtr_store
#trjitt_verify_axioms winPtr_agree
#trjitt_verify_axioms winLoad_slot
#trjitt_verify_axioms winStore_slot
#trjitt_verify_axioms Held.direct

end Trjitt.Backend.Arm64SlowMem
