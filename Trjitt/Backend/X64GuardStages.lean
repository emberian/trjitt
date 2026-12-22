import Trjitt.Backend.X64GuardPlace
import Trjitt.Backend.X64ColdSliceGuest

/-!
# The stages of a guarded slice on the host

What the host does between the slot a guarded slice starts at and its first operation, one stage at a time and under one layout of
guest memory (`Inside`): the first guard (`first_live`), the second (`second_live`), and the copies of the pointers (`saves_live`).
A guard probes its window or takes the pointer back from a vector register a certificate speaks for. `mended_holds`: behind a
replay the repair makes the certificates good again.
-/

namespace Trjitt.Backend.X64ProgramSim

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64Proofs
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs Trjitt.Backend.X64DriverWalk
open Trjitt.Backend.X64HostOracle (HostLayout HostCallContract HostSide)
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64Rel Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64OpSimMem (MemInv FramePos WinAt WinPtr)
open Trjitt.Backend.X64OpSimSlow Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64RunSlots
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ColdOoc Trjitt.Backend.X64MemBetween
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64EntryLive Trjitt.Backend.X64WholeSim
open Trjitt.Backend.X64ReturnSites Trjitt.Backend.PlanFlow Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.X64OpSimWinGuard Trjitt.Backend.X64WinProbeSite
open Trjitt.Backend.X64ColdSlice Trjitt.Backend.X64ColdBroke
open Trjitt.Backend.X64ColdRepair (repaired slotVal cleared)
open Trjitt.Backend.X64WinRestore

/-! ## Behind a replay -/

/-- What the frame registers hold after the reloads, for one register. -/
theorem reload_val {cfg : AgaveConfig} {st : PackedIrState} (y : Fin 16) (off : Int16) : ∀ (l : List X64Xmm.Frame) (v : Fin 16 → BitVec 64)
    (o : Option Int16), (o = some off → v y = slotVal cfg st off) →
    l.foldl (fun v f => if y = xreg f.xmm then some f.off else v) o = some off →
    (l.foldl (fun v f y => if y = xreg f.xmm then slotVal cfg st f.off else v y) v) y = slotVal cfg st off
  | [], _, _, h, h1 => h h1
  | f :: l, v, o, h, h1 => reload_val y off l _ _ (by
      by_cases hy : y = xreg f.xmm
      · simp only [hy, ↓reduceIte]; intro e; rw [Option.some.inj e]
      · simp only [hy, ↓reduceIte]; exact h) h1

theorem reload_mem (y : Fin 16) (off : Int16) : ∀ (l : List X64Xmm.Frame) (o : Option Int16), 
    l.foldl (fun v f => if y = xreg f.xmm then some f.off else v) o = some off → o = some off ∨ ∃ f ∈ l, f.off = off
  | [], _, h => .inl h
  | f :: l, o, h => by
    rcases reload_mem y off l _ h with h | ⟨g, hg, e⟩
    · dsimp only at h
      split at h
      · exact .inr ⟨f, List.mem_cons_self, Option.some.inj h⟩
      · exact .inl h
    · exact .inr ⟨g, List.mem_cons_of_mem _ hg, e⟩

theorem reload_skip {cfg : AgaveConfig} {st : PackedIrState} (y : Fin 16) : ∀ (l : List X64Xmm.Frame) (v : Fin 16 → BitVec 64),
    (∀ f ∈ l, xreg f.xmm ≠ y) → (l.foldl (fun v f y => if y = xreg f.xmm then slotVal cfg st f.off else v y) v) y = v y
  | [], _, _ => rfl
  | f :: l, v, h => (reload_skip y l _ fun g hg => h g (List.mem_cons_of_mem _ hg)).trans (ite_eq_right (Ne.symm (h f List.mem_cons_self)))

/-- **Behind the repair of a replay a mended certificate holds.** `hld`: the frame slots it reloads are there. -/
theorem mended_holds {cfg : AgaveConfig} {HL : HostLayout} {st : PackedIrState} {s : State} {h : X64Xmm.Hint} {v : Fin 16 → BitVec 64}
    (hv : ∀ y, xmmLo s y = repaired cfg st h v y) {c : Cert} (hm : mended h c = true) (hr : 7 ≤ c.reg.toNat ∧ c.reg.toNat < 16)
    (hld : ∀ f ∈ h.repair, ∃ x, st.vm.mem.loadWithCfg cfg .b8 (st.vm.getReg 10 + sextInt64 f.off.toInt) = some x) : c.Holds cfg HL st s := by
  cases c with
  | win x base mo span wr =>
    simp only [mended, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hm
    refine ⟨hr, .inl ?_⟩
    rw [hv]
    unfold repaired
    rw [reload_skip _ _ _ hm.2]
    exact ite_eq_left hm.1
  | slot x off =>
    have hm : _ = some off := beq_iff_eq.mp hm
    refine ⟨hr, ?_⟩
    rcases reload_mem _ _ _ _ hm with e | ⟨f, hf, rfl⟩
    · cases e
    · obtain ⟨w, hw⟩ := hld f hf
      refine ⟨w, hw, ?_⟩
      rw [hv]
      unfold repaired
      rw [reload_val (cfg := cfg) (st := st) _ _ _ _ none (by simp) hm]
      unfold slotVal; rw [hw]; rfl

/-! ## The stages -/

variable {arch : X64Arch} {a : X64Abi} {ir : PackedIrProg} {plan : MachPlan} {fast : Bool} {sys : SyscallHandler}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys}
  {vmE : VmState} {st : PackedIrState} {n : Nat} {HL : HostLayout} {cs : List Cert}

/-- Between the checks of a slice: the invariant under one layout of guest memory. -/
abbrev Inside (arch : X64Arch) (a : X64Abi) (ir : PackedIrProg) (plan : MachPlan) (vmE : VmState) (HL : HostLayout) (st : PackedIrState)
    (n k : Nat) (t : State) : Prop :=
  MemInv ir.version ir.cfg arch.profile.feat (oracleEnv a) HL (a.site vmE (x64FrameBias ir plan.cfg) (RetAt ir plan a.codeBase)
    (ThunkAt ir plan a.codeBase)) (entryTop a) st t ∧ X64Boundary t st n ∧
  X64At arch.profile.feat a.codeBase (compileX64 ir plan).code k t

theorem image_eq (ir : PackedIrProg) (plan : MachPlan) :
    (finalizeX64CodeBuf (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable).1 =
      (compileX64 ir plan).code := (compileX64_code ir plan).symm

/-- No certificate speaks of the registers window pointers are mirrored in. -/
theorem cert_apart {c : Cert} {s : State} (h : c.Holds ir.cfg HL st s) {ws : UInt8} (hw : ws = 0 ∨ ws = 1) : xreg c.reg ≠ mirror ws := by
  have r := h.range
  intro e
  have e1 := congrArg Fin.val e
  rw [show (xreg c.reg).val = c.reg.toNat from Nat.mod_eq_of_lt r.2] at e1
  have : (mirror ws).val < 7 := by rcases hw with h | h <;> rw [h] <;> decide
  omega

theorem hold_past {s t : State} {spill : Bool} {ws : UInt8} (hC : AllHold ir.cfg HL cs st s) (hw : ws = 0 ∨ ws = 1)
    (hx : ∀ y, (spill = true → y ≠ mirror ws) → xmmLo t y = xmmLo s y) : AllHold ir.cfg HL cs st t := fun c hc =>
  (hC c hc).same (hx _ fun _ => cert_apart (hC c hc) hw)

/-- **A pointer taken back from a vector register.** The guest does not move; the certificates stay good. -/
theorem restore_live (X : Setting arch a ir plan fast H) {x : EmitState} {g : WindowGuardPlan} {u : X64Xmm.Use} {w0 w1 : Bool} {dt : UInt32}
    {ms : X64Arch.MachineState} (hslot : g.winSlot = 0 ∨ g.winSlot = 1) (h0 : 0 < g.span.toNat) (hS : Serves cs u g) (hC : AllHold ir.cfg HL cs st ms.1)
    (hw : CodeBufFixupsWf x.cb) (ext : X64Ext (restoreWindow x g u (spillOf w0 w1 g) dt).cb (compileX64CodeBuf ir plan).1)
    (hdt : InImage ir plan dt) (hL : Inside arch a ir plan vmE HL st n (offAt ir plan x) ms.1) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN arch.machine k ms mt ∧ AllHold ir.cfg HL cs st mt.1 ∧
      mt.1.cpu.gpr.get (winHostReg (1 - g.winSlot)) = ms.1.cpu.gpr.get (winHostReg (1 - g.winSlot)) ∧
      xmmLo mt.1 (mirror (1 - g.winSlot)) = xmmLo ms.1 (mirror (1 - g.winSlot)) ∧
      ((Inside arch a ir plan vmE HL st n (offAt ir plan (restoreWindow x g u (spillOf w0 w1 g) dt)) mt.1 ∧ Holds HL w0 w1 g st mt.1) ∨
        Inside arch a ir plan vmE HL st n (finalAt ir plan dt.toNat) mt.1) := by
  obtain ⟨hn, mo, span, wr, hc, hwr, δ, e1, e2, e3⟩ := hS
  obtain ⟨⟨r1, r2⟩, hv⟩ := hC _ hc
  obtain ⟨hI, hR, hA⟩ := hL
  have h := X.cov.fits
  have eimg := image_eq ir plan
  rw [restoreWindow_cb] at ext
  have hx : (⟨u.xmm.toNat, r2⟩ : Fin 16) = xreg u.xmm := xreg_of_lt r2
  obtain ⟨k, mt, s1, s2, s3, s4, s5, -, s6⟩ := sim_restoreWindow (a := arch) (cfg := ir.cfg) (offs := (compileX64CodeBuf ir plan).2)
    (tid := (mkFixedTargets ir.numSlots).pcTable) hslot r2 hI hR hw (wf_compiled h) h.bytes ext
    (fun _ => ⟨hdt.lt, compiled_valid h _ hdt.lt, by rw [eimg]; exact hdt.inside⟩) (by rw [eimg]; exact hA) (fun hne => by
      rw [hx] at hne ⊢
      obtain ⟨hnw, hp⟩ := hv.resolve_left (hne hn)
      -- the guard's window lies `δ` bytes into the certificate's
      have hsp := span.toNat_lt
      have hδ : (UInt64.ofNat δ).toNat = δ := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      have eva : (st.vm.getReg g.baseReg + sextInt64 g.minOff.toInt).toNat = (st.vm.getReg g.baseReg + sextInt64 mo.toInt).toNat + δ := by
        rw [← e1, sextInt64_add_nat, ← UInt64.add_assoc, UInt64.toNat_add, hδ]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨by rw [eva]; omega, ?_⟩
      rw [eva]
      refine hp.sub e3 hwr ?_
      show _ + BitVec.ofNat 64 δ = _ + _
      congr 1
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_signExtend_of_le (by decide), show u.delta.toBitVec.toInt = u.delta.toInt from rfl, e2, BitVec.toInt_ofNat']
      exact Int.bmod_eq_of_le (by omega) (by omega))
  rw [eimg, ← restoreWindow_cb] at s6
  have hne : ∀ {y : Fin 16}, y = mirror (1 - g.winSlot) → y ≠ mirror g.winSlot := by
    rintro y rfl; rcases hslot with h | h <;> rw [h] <;> decide
  refine ⟨k, mt, s1, hold_past hC hslot s5, s4 _ (by rcases hslot with h | h <;> rw [h] <;> decide), s5 _ fun _ => hne rfl, ?_⟩
  rcases s6 with ⟨q1, q2, q3⟩ | ⟨-, -, q1⟩
  · exact .inl ⟨⟨s2, s3, q1⟩, q2, q3⟩
  · exact .inr ⟨s2, s3, q1⟩

/-- **A register copied to a vector register.** -/
theorem copy_live (X : Setting arch a ir plan fast H) {b : CodeBuf} {x : UInt8} {r : X64Reg} (hx : x.toNat < 16) (hw : CodeBufFixupsWf b)
    (ext : X64Ext (emitMovqXmmFromGpr b x r) (compileX64CodeBuf ir plan).1) {ms : X64Arch.MachineState}
    (hL : Inside arch a ir plan vmE HL st n (x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 b.bytes.size) ms.1) :
    ∃ mt : X64Arch.MachineState, StepN arch.machine 1 ms mt ∧ Inside arch a ir plan vmE HL st n
        (x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (emitMovqXmmFromGpr b x r).bytes.size) mt.1 ∧
      mt.1.cpu.gpr = ms.1.cpu.gpr ∧ ∀ y, xmmLo mt.1 y = if y = xreg x then ms.1.cpu.gpr.get r else xmmLo ms.1 y := by
  obtain ⟨hI, hR, hA⟩ := hL
  obtain ⟨mt, h1, h2, h3, h4, h5, h6, -⟩ := X64ScratchRun.piece_run (a := arch) (Q := fun _ => True) (tid := (mkFixedTargets ir.numSlots).pcTable)
    hI hR hw (wf_compiled X.cov.fits) ext (emitMovqXmmFromGpr_bytes b x r hx) (by rcases b with ⟨_, _, _⟩; rfl) (by rw [image_eq]; exact hA)
    (fun _ _ => rfl) (fun e o cf zf h hc => (X64StoreFault.K.movqXmmFromGpr h _ _ _ (hc _ rfl rfl) rfl).mono fun t ht => ⟨_, _, trivial, ht⟩)
  rw [image_eq] at h4
  refine ⟨mt, h1, ⟨h2, h3, h4⟩, h5, fun y => ?_⟩
  unfold xmmLo
  rw [h6, xreg_of_lt hx]
  by_cases e : y = xreg x
  · rw [ite_eq_left e, e]; exact X64StoreFault.vecSetXmmLo_self _ _ _
  · rw [ite_eq_right e, X64StoreFault.vecSetXmmLo_ne _ e]

/-- **The copies a slice makes of its pointers.** -/
theorem saves_live (X : Setting arch a ir plan fast H) {x : EmitState} {h : X64Xmm.Hint} (h0 : h.save0.toNat < 16) (h1 : h.save1.toNat < 16)
    (hw : CodeBufFixupsWf x.cb) (ext : X64Ext (saveWindows x h).cb (compileX64CodeBuf ir plan).1) {ms : X64Arch.MachineState}
    (hL : Inside arch a ir plan vmE HL st n (offAt ir plan x) ms.1) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN arch.machine k ms mt ∧ Inside arch a ir plan vmE HL st n (offAt ir plan (saveWindows x h)) mt.1 ∧
      mt.1.cpu.gpr = ms.1.cpu.gpr ∧ ∀ y, xmmLo mt.1 y = if h.save1 ≠ 0 ∧ y = xreg h.save1 then ms.1.cpu.gpr.get rcx else
        if h.save0 ≠ 0 ∧ y = xreg h.save0 then ms.1.cpu.gpr.get rdx else xmmLo ms.1 y := by
  have key : ∀ {b : CodeBuf} {s : UInt8} {r : X64Reg} {ms : X64Arch.MachineState}, s.toNat < 16 → CodeBufFixupsWf b →
      X64Ext (if s = 0 then b else emitMovqXmmFromGpr b s r) (compileX64CodeBuf ir plan).1 →
      Inside arch a ir plan vmE HL st n (x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 b.bytes.size) ms.1 →
      ∃ (k : Nat) (mt : X64Arch.MachineState), StepN arch.machine k ms mt ∧ Inside arch a ir plan vmE HL st n
        (x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (if s = 0 then b else emitMovqXmmFromGpr b s r).bytes.size) mt.1 ∧
        mt.1.cpu.gpr = ms.1.cpu.gpr ∧ ∀ y, xmmLo mt.1 y = if s ≠ 0 ∧ y = xreg s then ms.1.cpu.gpr.get r else xmmLo ms.1 y := by
    intro b s r ms hs hw ext hL
    by_cases e : s = 0
    · rw [ite_eq_left e] at ext ⊢
      exact ⟨0, ms, .zero _, hL, rfl, fun y => (ite_eq_right fun h => h.1 e).symm⟩
    · rw [ite_eq_right e] at ext ⊢
      obtain ⟨mt, r1, r2, r3, r4⟩ := copy_live X hs hw ext hL
      exact ⟨1, mt, r1, r2, r3, fun y => by rw [r4]; simp only [ne_eq, e, not_false_eq_true, true_and]⟩
  have eb : (saveWindows x h).cb = if h.save1 = 0 then (if h.save0 = 0 then x.cb else emitMovqXmmFromGpr x.cb h.save0 rdx)
      else emitMovqXmmFromGpr (if h.save0 = 0 then x.cb else emitMovqXmmFromGpr x.cb h.save0 rdx) h.save1 rcx := by
    unfold saveWindows
    by_cases e0 : h.save0 = 0 <;> by_cases e1 : h.save1 = 0 <;> simp [e0, e1, X64LayoutProofs.withCb_cb]
  unfold offAt at hL ⊢
  rw [eb] at ext ⊢
  have g1 : Grew x.cb (if h.save0 = 0 then x.cb else emitMovqXmmFromGpr x.cb h.save0 rdx) := by split <;> infer_instance
  have g2 : Grew (if h.save0 = 0 then x.cb else emitMovqXmmFromGpr x.cb h.save0 rdx) (if h.save1 = 0 then
      (if h.save0 = 0 then x.cb else emitMovqXmmFromGpr x.cb h.save0 rdx)
      else emitMovqXmmFromGpr (if h.save0 = 0 then x.cb else emitMovqXmmFromGpr x.cb h.save0 rdx) h.save1 rcx) := by
    generalize (if h.save0 = 0 then x.cb else emitMovqXmmFromGpr x.cb h.save0 rdx) = c; split <;> infer_instance
  have hs := ext.bytes.1; have h32 := (wf_compiled X.cov.fits).sizeLt; have l2 := g2.le
  have w1 := (g1.ext (by omega) hw).2
  obtain ⟨k1, m1, r1, L1, e1, x1⟩ := key h0 hw ((g2.ext (by omega) w1).1.trans ext) hL
  obtain ⟨k2, m2, r2, L2, e2, x2⟩ := key h1 w1 ext L1
  exact ⟨_, m2, r1.trans r2, L2, e2.trans e1, fun y => by rw [x2, x1, e1]⟩

/-- **The certificates behind the copies.** -/
theorem behind_hold {i : Nat} {sl : MachSlice} {g0 : WindowGuardPlan} {g1 : Option WindowGuardPlan} (G : GuardOk ir plan i fast sl g0 g1)
    {s t : State} {w0 w1 : Bool} (hC : AllHold ir.cfg HL cs st s) (hW : ∀ g ∈ guardPair g0 g1, Holds HL w0 w1 g st s)
    (hx : ∀ y, xmmLo t y = if (hintAt ir plan sl.startPc.toNat).save1 ≠ 0 ∧ y = xreg (hintAt ir plan sl.startPc.toNat).save1 then s.cpu.gpr.get rcx else
        if (hintAt ir plan sl.startPc.toNat).save0 ≠ 0 ∧ y = xreg (hintAt ir plan sl.startPc.toNat).save0 then s.cpu.gpr.get rdx else xmmLo s y) :
    AllHold ir.cfg HL (behindGuards (hintAt ir plan sl.startPc.toNat) (guardPair g0 g1) cs) st t := by
  have R0 := G.save0
  have R1 := G.save1
  have AP := G.apart
  generalize hintAt ir plan sl.startPc.toNat = h at *
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨hc, hn⟩ := List.mem_filter.mp hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hn
    have r := (hC c hc).range
    refine (hC c hc).same ?_
    rw [hx, ite_eq_right, ite_eq_right]
    · rintro ⟨e, e'⟩; exact hn.1 (xreg_inj r.2 (R0.resolve_left e).1.2 e')
    · rintro ⟨e, e'⟩; exact hn.2 (xreg_inj r.2 (R1.resolve_left e).1.2 e')
  · obtain ⟨g, hg, hc⟩ := List.mem_flatMap.mp hc
    have P := (hW g hg).ptr
    unfold savedCert at hc
    split at hc
    · cases hc
    · rename_i hne
      rw [List.mem_singleton] at hc
      subst hc
      have hne : saveOf h g ≠ 0 := by simpa using hne
      rcases G.slot g hg with e | e
      · have es : saveOf h g = h.save0 := by unfold saveOf; rw [e]; rfl
        rw [es] at hne ⊢
        have r := (R0.resolve_left hne).1
        refine ⟨r, .inr ⟨P.1, ?_⟩⟩
        rw [hx, ite_eq_right, ite_eq_left ⟨hne, rfl⟩]
        · have := P.2; rw [e] at this; exact this
        · rintro ⟨e1, e2⟩; exact (AP.resolve_left hne) (xreg_inj r.2 (R1.resolve_left e1).1.2 e2)
      · have es : saveOf h g = h.save1 := by unfold saveOf; rw [e]; rfl
        rw [es] at hne ⊢
        have r := (R1.resolve_left hne).1
        refine ⟨r, .inr ⟨P.1, ?_⟩⟩
        rw [hx, ite_eq_left ⟨hne, rfl⟩]
        have := P.2; rw [e] at this; exact this

/-- **The resolver is asked for the first window.** The host is behind the inline check with the window's pointer, or at the label
    of the replay. -/
theorem external_live (X : Setting arch a ir plan fast H) {l1 l2 : List ColdDeoptTask} {d : ColdDeoptTask}
    (hl : (sHot ir (drvInp plan)).coldDeopts.toList = l1 ++ d :: l2) (ho : d.loopOoc = none)
    (hk : coldTakes ir d.startPc.toNat (stopOf ir d) 0 = true) {miss after helper res : UInt32}
    (hx : d.external = some (miss, after, helper)) {g : WindowGuardPlan} {bs : CodeBuf}
    (hP : ExternalBound arch.profile ir.version (oracleEnv a) (compileX64CodeBuf ir plan).1 bs (compileX64CodeBuf ir plan).2
      (mkFixedTargets ir.numSlots).pcTable helper res g)
    (hslot : g.winSlot = 0 ∨ g.winSlot = 1) (h0 : 0 < g.span.toNat) (hafter : InImage ir plan after) 
    {ms : X64Arch.MachineState}
    (hva : ms.1.cpu.gpr.get (winHostReg g.winSlot) = (st.vm.getReg g.baseReg + sextInt64 g.minOff.toInt).toBitVec)
    (hL : Inside arch a ir plan vmE HL st n (finalAt ir plan miss.toNat) ms.1) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN arch.machine k ms mt ∧ (∀ y, xmmLo mt.1 y = xmmLo ms.1 y) ∧
      ((Inside arch a ir plan vmE HL st n (finalAt ir plan after.toNat) mt.1 ∧
          WinAt HL st mt.1 (winHostReg g.winSlot) g.baseReg g.minOff.toInt g.span.toNat g.writable) ∨
        Inside arch a ir plan vmE HL st n (finalAt ir plan d.targetId.toNat) mt.1) := by
  have h := X.cov.fits
  have Y := task_laid h X.starts hl ho hk
  obtain ⟨-, L, -, -, -, B, gU, hSd⟩ := compiled_deopt h hl ho
  have L := L _ hx
  have eH : (entrySt ir plan l1 d).cb = externalSite (deoptAt ir plan l1).cb helper after := by
    unfold entrySt deoptHead
    rw [markTargetHere_cb, hx]
    dsimp only
    rw [X64LayoutProofs.withCb_cb, markTargetHere_cb]
    rfl
  have eimg := image_eq ir plan
  have em : finalAt ir plan miss.toNat = x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
      (deoptAt ir plan l1).cb.bytes.size := by unfold finalAt; rw [L.offset]
  obtain ⟨hI, h1, h2⟩ := hL
  obtain ⟨k, mt, r1, r2, r3, -, r5, r6⟩ := sim_externalMiss (a := arch) (cfg := ir.cfg) (after := after) hslot h0 hI h1
    gU.wf (wf_compiled h) h.bytes (by rw [eimg]; exact X.img) (by rw [← eH]; exact Y.entry.ext) hP hafter.lt (compiled_valid h _ hafter.lt)
    (by rw [eimg]; exact hafter.inside) (by rw [eimg, ← em]; exact h2) hva
  rw [eimg, ← eH, ← Y.label] at r6
  exact ⟨k, mt, r1, r5, r6.imp (fun h => ⟨⟨r2, r3, h.1⟩, h.2⟩) fun h => ⟨r2, r3, h⟩⟩

/-- **Behind the inline check** the window's pointer is copied to its vector register, if the slice asks for it. -/
theorem spill_live (X : Setting arch a ir plan fast H) {s : EmitState} {g : WindowGuardPlan} {w0 w1 : Bool}
    (hslot : g.winSlot = 0 ∨ g.winSlot = 1) (hw : CodeBufFixupsWf (fpMark s g).cb)
    (ext : X64Ext (fpEnd s g (spillOf w0 w1 g)).cb (compileX64CodeBuf ir plan).1) {ms : X64Arch.MachineState}
    (hL : Inside arch a ir plan vmE HL st n (offAt ir plan (fpMark s g)) ms.1)
    (hW : WinAt HL st ms.1 (winHostReg g.winSlot) g.baseReg g.minOff.toInt g.span.toNat g.writable) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN arch.machine k ms mt ∧
      Inside arch a ir plan vmE HL st n (offAt ir plan (fpEnd s g (spillOf w0 w1 g))) mt.1 ∧ Holds HL w0 w1 g st mt.1 ∧
      ∀ y, (spillOf w0 w1 g = true → y ≠ mirror g.winSlot) → xmmLo mt.1 y = xmmLo ms.1 y := by
  cases hsp : spillOf w0 w1 g with
  | false =>
    refine ⟨0, ms, .zero _, ?_, ⟨hW, fun h => by rw [hsp] at h; cases h⟩, fun _ _ => rfl⟩
    have e : (fpEnd s g false).cb = (fpMark s g).cb := by unfold fpEnd; exact markTargetHere_cb _ _
    unfold offAt; rw [e]; exact hL
  | true =>
    rw [hsp] at ext
    have e : (fpEnd s g true).cb = emitMovqXmmFromGpr (fpMark s g).cb (winSpillXmm g.winSlot) (winHostReg g.winSlot) := by
      unfold fpEnd; simp only [↓reduceIte]; rw [X64LayoutProofs.withCb_cb, markTargetHere_cb]
    rw [e] at ext
    have hm : (winSpillXmm g.winSlot).toNat < 16 := by rcases hslot with h | h <;> rw [h] <;> decide
    have hme : xreg (winSpillXmm g.winSlot) = mirror g.winSlot := by rcases hslot with h | h <;> rw [h] <;> rfl
    obtain ⟨mt, r1, r2, r3, r4⟩ := copy_live X hm hw ext hL
    rw [hme] at r4
    refine ⟨1, mt, r1, by unfold offAt; rw [e]; exact r2, ⟨hW.keep (by rw [r3]) rfl (extMemLayoutEq_refl _), fun _ => ?_⟩, fun y hy => ?_⟩
    · rw [r3, r4, ite_eq_left rfl]
    · rw [r4, ite_eq_right (hy rfl)]

theorem fpEnd_cb (s : EmitState) (g : WindowGuardPlan) (spill : Bool) : (fpEnd s g spill).cb = probeBuf s.cb g spill (fpMiss s) := by
  have e : (fpStub s g).1.cb = s.cb := by
    rw [X64DriverWalk.stubFor_cb, X64DriverWalk.allocTarget_cb, X64DriverWalk.allocTarget_cb]
  unfold fpEnd fpMark probeBuf
  cases spill <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    simp only [X64LayoutProofs.withCb_cb, markTargetHere_cb, e]

#trjitt_verify_axioms mended_holds
#trjitt_verify_axioms restore_live
#trjitt_verify_axioms saves_live
#trjitt_verify_axioms behind_hold
#trjitt_verify_axioms external_live
#trjitt_verify_axioms spill_live

end Trjitt.Backend.X64ProgramSim
