import Trjitt.Backend.X64PlanDefs
import Trjitt.Backend.X64WinRestore
import Trjitt.Backend.X64JumpRun
import Trjitt.Backend.X64ScratchRun
import Trjitt.Backend.X64DriverWalkEmit

/-!
# Vector state behind a cold replay

A slice that was replayed cold goes back into the hot code, which may expect windows and forwarded frame slots in vector
registers. `sim_repairReplay`: the code of `repairReplay` zeroes the windows the plan invalidates, reloads the forwarded frame
slots from guest memory, and leaves the state between slots alone but for `rax`. `sim_jmpRelax` is the jump behind it.
-/

namespace Trjitt.Backend.X64ColdRepair
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64BranchSites Trjitt.Backend.X64RunKit
open Trjitt.Backend.X64OpSim Trjitt.Backend.X64OpSimMacro
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64OpSimMem
open Trjitt.Backend.X64OpSimWinGuard Trjitt.Backend.X64OpSimWinMacro
open Trjitt.Backend.X64StoreFault (Is St Keep)
open Trjitt.Backend.X64ScratchRun
open Trjitt.Backend.FrameGuest (frameFits load_stack)

/-- The guest's 8 bytes at `r10 + off`. -/
def slotVal (cfg : AgaveConfig) (st : PackedIrState) (off : Int16) : BitVec 64 :=
  ((st.vm.mem.loadWithCfg cfg .b8 (st.vm.getReg 10 + sextInt64 off.toInt)).getD 0).toBitVec

/-- What the vector registers hold behind the repair. -/
def repaired (cfg : AgaveConfig) (st : PackedIrState) (h : X64Xmm.Hint) (v : Fin 16 → BitVec 64) : Fin 16 → BitVec 64 :=
  h.repair.foldl (fun v f y => if y = xreg f.xmm then slotVal cfg st f.off else v y)
    fun y => if cleared h.invalidate [7, 8, 9, 10, 11, 12] y then 0 else v y

section

variable {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {HL : HostLayout} {L : X64Site}
  {top : Nat} {n : Int} {st : PackedIrState} {a : X64Arch} {ms : X64Arch.MachineState} {b b' cb : CodeBuf}
  {offs : Array UInt32} {ptid : UInt32}

/-- The host stands between slots at the cursor `b`. -/
structure Here (ver : Version) (cfg : AgaveConfig) (env : HostEnv) (HL : HostLayout) (L : X64Site) (top : Nat) (n : Int) (st : PackedIrState)
    (a : X64Arch) (cb : CodeBuf) (offs : Array UInt32) (ptid : UInt32) (b : CodeBuf) (ms : X64Arch.MachineState) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  inv : MemInv ver cfg a.profile.feat env HL L top st ms.1
  rel : X64Boundary ms.1 st n
  at_ : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs ptid).1 (x64RemapOff cb offs b.bytes.size) ms.1

local notation "Hr" => Here ver cfg env HL L top n st a cb offs ptid

theorem rax_keep {g : Gprs} (v : BitVec 64) : Keep [rax, rcx, rdx] g (g.set rax v) := fun r hr =>
  gprs_get_set_ne _ (fun e => hr (by simp [e])) _

theorem movq_piece (x : UInt8) (hx : x.toNat < 16) (H : Hr b ms) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitMovqXmmFromGpr b x rax) cb) : ∃ mt, StepN a.machine 1 ms mt ∧ Hr (emitMovqXmmFromGpr b x rax) mt ∧
      mt.1.cpu.gpr = ms.1.cpu.gpr ∧ mt.1.proc.mm.mem = ms.1.proc.mm.mem ∧
      ∀ y, xmmLo mt.1 y = if y = xreg x then ms.1.cpu.gpr.get rax else xmmLo ms.1 y := by
  obtain ⟨mt, h1, h2, h3, h4, h5, h6, h7, -, -⟩ := piece_run (Q := fun _ => True) H.inv H.rel hw wf ext
    (emitMovqXmmFromGpr_bytes b x rax hx) (by rcases b with ⟨_, _, _⟩; rfl) H.at_ (fun _ _ => rfl)
    (fun e o cf zf h hc => (X64StoreFault.K.movqXmmFromGpr h _ _ _ (hc _ rfl rfl) rfl).mono fun t ht => ⟨_, _, trivial, ht⟩)
  refine ⟨mt, h1, ⟨h2, h3, h4⟩, h5, h7, fun y => ?_⟩
  have e : xreg x = ⟨x.toNat, hx⟩ := (xreg_of_lt hx).symm
  have ev : ∀ y, xmmLo mt.1 y = xmmLo (afterMovqXmmFromGpr ms.1 ⟨x.toNat, hx⟩ rax) y := fun y => by unfold xmmLo; rw [h6]; rfl
  rw [ev]
  by_cases hy : y = xreg x
  · rw [ite_eq_left hy, hy, e, xmmLo_afterMovqXmmFromGpr_self]
  · rw [ite_eq_right hy, xmmLo_afterMovqXmmFromGpr_ne _ (by rw [← e]; exact hy)]

theorem xor_piece (H : Hr b ms) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitAlu32rr b .xor rax rax) cb) : ∃ mt, StepN a.machine 1 ms mt ∧ Hr (emitAlu32rr b .xor rax rax) mt ∧
      mt.1.cpu.gpr = ms.1.cpu.gpr.set rax 0 ∧ mt.1.proc.mm.mem = ms.1.proc.mm.mem ∧ ∀ y, xmmLo mt.1 y = xmmLo ms.1 y := by
  obtain ⟨mt, h1, h2, h3, h4, h5, h6, h7, -, -⟩ := piece_run (Q := fun _ => True) H.inv H.rel hw wf ext
    (emitAlu32rr_bytes b .xor rax rax) (by rcases b with ⟨_, _, _⟩; rfl) H.at_ (rax_keep 0)
    (fun e o cf zf h hc => (X64StoreFault.K.xor32rr h rax rax _ (hc _ rfl rfl) rfl).mono fun t ht => ⟨_, _, trivial, by
      rw [BitVec.xor_self] at ht; exact ht⟩)
  exact ⟨mt, h1, ⟨h2, h3, h4⟩, h5, h7, fun y => by unfold xmmLo; rw [h6]⟩

/-- Reloading a frame slot into `rax`. -/
theorem slot_piece {F : Nat} (off : Int16) (hg : cfg.enableStackFrameGaps = false) (hF : FramePos F st)
    (hb : L.bias ≤ 3968) (hfit : frameFits F .b8 off = true) (H : Hr b ms) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (emitMov64rm b rax rbp (Int32.ofInt (x64FrameDisp L.bias off).toInt)) cb) :
    ∃ mt, StepN a.machine 1 ms mt ∧ Hr (emitMov64rm b rax rbp (Int32.ofInt (x64FrameDisp L.bias off).toInt)) mt ∧
      mt.1.cpu.gpr = ms.1.cpu.gpr.set rax (slotVal cfg st off) ∧ mt.1.proc.mm.mem = ms.1.proc.mm.mem ∧
      ∀ y, xmmLo mt.1 y = xmmLo ms.1 y := by
  obtain ⟨o, ho, hin, hea⟩ := frame_access H.inv hF hb hfit
  have hg0 := H.inv.inv.gmem.region_synced .stack
  have hread := X64Lazy.readBytesW_of_regionSynced _ _ _ .b8 o hg0.2 hin
  have hv : slotVal cfg st off = rd64 ms.1.proc.mm.mem (Addr.add (L.arena.regionPtr .stack) o) := by
    unfold slotVal
    rw [load_stack hg ho]
    refine Eq.trans hread.symm ?_
    show (ofBytesLE 64 _).setWidth 64 = _
    rw [BitVec.setWidth_eq]; rfl
  obtain ⟨mt, h1, h2, h3, h4, h5, h6, h7, -, -⟩ := piece_run (Q := fun _ => True) H.inv H.rel hw wf ext
    (emitMov64rm_bytes b rax rbp _) (by rcases b with ⟨_, _, _⟩; rfl) H.at_ (rax_keep (slotVal cfg st off))
    (fun e k cf zf h hc => (X64StoreFault.K.mov64rm h rax rbp _ _ _ o (hc _ rfl rfl) (H.inv.inv.perms.regionR .stack)
      (by show o + 8 ≤ L.arena.regionLen .stack; rw [← hg0.1]; exact hin) hea rfl).mono fun t ht => ⟨_, _, trivial, by
        rw [hv]; exact ht⟩)
  exact ⟨mt, h1, ⟨h2, h3, h4⟩, h5, h7, fun y => by unfold xmmLo; rw [h6]⟩

/-- The end of a run that changed `rax` and the vector registers. -/
structure Went (ms mt : X64Arch.MachineState) (w : Fin 16 → BitVec 64) : Prop where
  gpr : ∀ r, r ≠ rax → mt.1.cpu.gpr.get r = ms.1.cpu.gpr.get r
  mem : mt.1.proc.mm.mem = ms.1.proc.mm.mem
  xmm : ∀ y, xmmLo mt.1 y = w y

abbrev clearFold (mask : UInt16) (l : List Nat) (b : CodeBuf) : CodeBuf :=
  l.foldl (fun b i => if clearSlot mask i then emitMovqXmmFromGpr b i.toUInt8 rax else b) b

theorem grew_clearFold (mask : UInt16) : ∀ (l : List Nat) (b : CodeBuf), X64DriverWalk.Grew b (clearFold mask l b)
  | [], b => .refl b
  | i :: l, b => by
    refine X64DriverWalk.Grew.trans ?_ (grew_clearFold mask l _)
    dsimp only
    split <;> infer_instance

theorem clear_run (mask : UInt16) (wf : X64RelaxFixupsWf cb) : ∀ (l : List Nat), (∀ i ∈ l, i.toUInt8.toNat < 16) →
    ∀ (b : CodeBuf) (ms : X64Arch.MachineState), Hr b ms → CodeBufFixupsWf b → X64Ext (clearFold mask l b) cb →
      ms.1.cpu.gpr.get rax = 0 → ∃ k mt, StepN a.machine k ms mt ∧ Hr (clearFold mask l b) mt ∧
        Went ms mt fun y => if cleared mask l y then 0 else xmmLo ms.1 y := by
  intro l
  induction l with
  | nil => exact fun _ b ms H _ _ _ => ⟨0, ms, .zero _, H, ⟨fun _ _ => rfl, rfl, fun y => rfl⟩⟩
  | cons i l ih =>
    intro hl b ms H hw ext h0
    have hl' := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    by_cases hc : clearSlot mask i = true
    · have e : clearFold mask (i :: l) b = clearFold mask l (emitMovqXmmFromGpr b i.toUInt8 rax) := by
        show clearFold mask l (if clearSlot mask i then _ else _) = _; rw [ite_eq_left hc]
      rw [e] at ext ⊢
      have g1 : X64DriverWalk.Grew b (emitMovqXmmFromGpr b i.toUInt8 rax) := inferInstance
      have g2 := grew_clearFold mask l (emitMovqXmmFromGpr b i.toUInt8 rax)
      have hs := ext.bytes.1; have h32 := wf.sizeLt; have l2 := g2.le
      have w1 := (g1.ext (by omega) hw).2
      obtain ⟨m1, r1, H1, eg, em, ex⟩ := movq_piece i.toUInt8 (hl i List.mem_cons_self) H hw wf ((g2.ext (by omega) w1).1.trans ext)
      obtain ⟨k, m2, r2, H2, W⟩ := ih hl' _ m1 H1 w1 ext (by rw [eg]; exact h0)
      refine ⟨_, m2, r1.trans r2, H2, ⟨fun r hr => (W.gpr r hr).trans (by rw [eg]), W.mem.trans em, fun y => ?_⟩⟩
      rw [W.xmm, ex, h0]
      unfold cleared
      rw [List.any_cons, hc, Bool.true_and]
      by_cases hy : y = xreg i.toUInt8
      · subst hy; simp
      · have : (xreg i.toUInt8 == y) = false := beq_eq_false_iff_ne.mpr (Ne.symm hy)
        rw [this, Bool.false_or, ite_eq_right hy]
    · have e : clearFold mask (i :: l) b = clearFold mask l b := by
        show clearFold mask l (if clearSlot mask i then _ else _) = _; rw [ite_eq_right hc]
      rw [e] at ext ⊢
      obtain ⟨k, m2, r2, H2, W⟩ := ih hl' b ms H hw ext h0
      refine ⟨k, m2, r2, H2, ⟨W.gpr, W.mem, fun y => ?_⟩⟩
      rw [W.xmm]
      unfold cleared
      rw [List.any_cons, Bool.eq_false_iff.mpr hc, Bool.false_and, Bool.false_or]

abbrev slotFold (bias : Nat) (l : List X64Xmm.Frame) (b : CodeBuf) : CodeBuf :=
  l.foldl (fun b f => emitMovqXmmFromGpr (emitMov64rm b rax rbp (Int32.ofInt (x64FrameDisp bias f.off).toInt)) f.xmm rax) b

theorem grew_slotFold (bias : Nat) : ∀ (l : List X64Xmm.Frame) (b : CodeBuf), X64DriverWalk.Grew b (slotFold bias l b)
  | [], b => .refl b
  | f :: l, b => X64DriverWalk.Grew.trans (by infer_instance) (grew_slotFold bias l _)

theorem slots_run {F : Nat} (hg : cfg.enableStackFrameGaps = false) (hF : FramePos F st) (hb : L.bias ≤ 3968)
    (wf : X64RelaxFixupsWf cb) : ∀ (l : List X64Xmm.Frame), (∀ f ∈ l, f.xmm.toNat < 16 ∧ frameFits F .b8 f.off = true) →
    ∀ (b : CodeBuf) (ms : X64Arch.MachineState), Hr b ms → CodeBufFixupsWf b → X64Ext (slotFold L.bias l b) cb →
      ∃ k mt, StepN a.machine k ms mt ∧ Hr (slotFold L.bias l b) mt ∧
        Went ms mt (l.foldl (fun v f y => if y = xreg f.xmm then slotVal cfg st f.off else v y) (xmmLo ms.1)) := by
  intro l
  induction l with
  | nil => exact fun _ b ms H _ _ => ⟨0, ms, .zero _, H, ⟨fun _ _ => rfl, rfl, fun y => rfl⟩⟩
  | cons f l ih =>
    intro hl b ms H hw ext
    have ext : X64Ext (slotFold L.bias l (emitMovqXmmFromGpr (emitMov64rm b rax rbp
      (Int32.ofInt (x64FrameDisp L.bias f.off).toInt)) f.xmm rax)) cb := ext
    obtain ⟨hx, hfit⟩ := hl f List.mem_cons_self
    generalize hc1 : emitMov64rm b rax rbp (Int32.ofInt (x64FrameDisp L.bias f.off).toInt) = c1 at ext
    have g1 : X64DriverWalk.Grew b c1 := by rw [← hc1]; infer_instance
    have g2 : X64DriverWalk.Grew c1 (emitMovqXmmFromGpr c1 f.xmm rax) := inferInstance
    have g3 := grew_slotFold L.bias l (emitMovqXmmFromGpr c1 f.xmm rax)
    have hs := ext.bytes.1; have h32 := wf.sizeLt; have l2 := g2.le; have l3 := g3.le
    have w1 := (g1.ext (by omega) hw).2
    obtain ⟨x2, w2⟩ := g2.ext (by omega) w1
    have y2 := (g3.ext (by omega) w2).1.trans ext
    obtain ⟨m1, r1, H1, eg, em, ex⟩ := slot_piece f.off hg hF hb hfit H hw wf (by rw [hc1]; exact x2.trans y2)
    rw [hc1] at H1
    obtain ⟨m2, r2, H2, eg2, em2, ex2⟩ := movq_piece f.xmm hx H1 w1 wf y2
    obtain ⟨k, m3, r3, H3, W⟩ := ih (fun g hg => hl g (List.mem_cons_of_mem _ hg)) _ m2 H2 w2 ext
    refine ⟨_, m3, (r1.trans r2).trans r3, by rw [← hc1] at H3; exact H3, ⟨fun r hr => ?_, W.mem.trans (em2.trans em), fun y => ?_⟩⟩
    · rw [W.gpr r hr, eg2, eg]; exact gprs_get_set_ne _ (Ne.symm hr) _
    · rw [W.xmm, List.foldl_cons]
      have e : xmmLo m2.1 = fun y => if y = xreg f.xmm then slotVal cfg st f.off else xmmLo ms.1 y := by
        funext y
        rw [ex2, eg, gprs_get_set_self, ex]
      rw [e]

theorem repairReplay_cb (es : EmitState) (h : X64Xmm.Hint) :
    (repairReplay es h).cb = slotFold es.targets.frameBias h.repair (clearWindows es h.invalidate).cb := by
  unfold repairReplay
  dsimp only
  generalize es.targets.frameBias = bias
  generalize clearWindows es h.invalidate = t
  generalize h.repair = l
  revert t
  induction l with
  | nil => exact fun t => rfl
  | cons f l ih => intro t; rw [List.foldl_cons, ih, X64LayoutProofs.withCb_cb]; rfl

/-- **The repair behind a cold replay.** -/
theorem sim_repairReplay {F : Nat} (es : EmitState) (h : X64Xmm.Hint) (hbias : es.targets.frameBias = L.bias)
    (hg : cfg.enableStackFrameGaps = false) (hF : h.repair ≠ [] → FramePos F st) (hb : L.bias ≤ 3968)
    (hfit : ∀ f ∈ h.repair, f.xmm.toNat < 16 ∧ frameFits F .b8 f.off = true)
    (H : Hr es.cb ms) (hw : CodeBufFixupsWf es.cb) (wf : X64RelaxFixupsWf cb) (ext : X64Ext (repairReplay es h).cb cb) :
    ∃ k mt, StepN a.machine k ms mt ∧ Hr (repairReplay es h).cb mt ∧ Went ms mt (repaired cfg st h (xmmLo ms.1)) := by
  rw [repairReplay_cb, hbias] at ext ⊢
  have g2 := grew_slotFold L.bias h.repair (clearWindows es h.invalidate).cb
  have hs := ext.bytes.1; have h32 := wf.sizeLt; have l2 := g2.le
  have g1 : X64DriverWalk.Grew es.cb (clearWindows es h.invalidate).cb := inferInstance
  have w1 := (g1.ext (by omega) hw).2
  have y1 := (g2.ext (by omega) w1).1.trans ext
  have first : ∃ k mt, StepN a.machine k ms mt ∧ Hr (clearWindows es h.invalidate).cb mt ∧
      Went ms mt fun y => if cleared h.invalidate [7, 8, 9, 10, 11, 12] y then 0 else xmmLo ms.1 y := by
    rw [clearWindows_cb] at y1 ⊢
    by_cases hm : (h.invalidate == 0) = true
    · rw [ite_eq_left hm]
      have hz : h.invalidate = 0 := by simpa using hm
      have h0 : ∀ y, cleared h.invalidate [7, 8, 9, 10, 11, 12] y = false := fun y => by
        rw [hz]; unfold cleared; simp [clearSlot]
      exact ⟨0, ms, .zero _, H, ⟨fun _ _ => rfl, rfl, fun y => by rw [h0]; rfl⟩⟩
    · rw [ite_eq_right hm] at y1 ⊢
      have g3 : X64DriverWalk.Grew es.cb (emitAlu32rr es.cb .xor rax rax) := inferInstance
      have g4 := grew_clearFold h.invalidate [7, 8, 9, 10, 11, 12] (emitAlu32rr es.cb .xor rax rax)
      have l4 := g4.le
      have hs1 : (clearFold h.invalidate [7, 8, 9, 10, 11, 12] (emitAlu32rr es.cb .xor rax rax)).bytes.size ≤ _ := y1.bytes.1
      have w3 := (g3.ext (by omega) hw).2
      obtain ⟨m1, r1, H1, eg, em, ex⟩ := xor_piece H hw wf ((g4.ext (by omega) w3).1.trans y1)
      obtain ⟨k, m2, r2, H2, W⟩ := clear_run h.invalidate wf [7, 8, 9, 10, 11, 12] (by decide) _ m1 H1 w3 y1
        (by rw [eg]; exact gprs_get_set_self _ _ _)
      refine ⟨_, m2, r1.trans r2, H2, ⟨fun r hr => ?_, W.mem.trans em, fun y => ?_⟩⟩
      · rw [W.gpr r hr, eg]; exact gprs_get_set_ne _ (Ne.symm hr) _
      · rw [W.xmm, ex]
  obtain ⟨k1, m1, r1, H1, W1⟩ := first
  by_cases hn : h.repair = []
  · unfold repaired
    rw [hn] at ext ⊢
    exact ⟨k1, m1, r1, H1, W1⟩
  · obtain ⟨k2, m2, r2, H2, W2⟩ := slots_run hg (hF hn) hb wf h.repair hfit _ m1 H1 w1 ext
    refine ⟨_, m2, r1.trans r2, H2, ⟨fun r hr => (W2.gpr r hr).trans (W1.gpr r hr), W2.mem.trans W1.mem, fun y => ?_⟩⟩
    rw [W2.xmm]
    unfold repaired
    rw [show xmmLo m1.1 = _ from funext W1.xmm]

/-- A relaxed jump to a bound label. -/
theorem sim_jmpRelax {tid : UInt32} (H : Hr b ms) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (hsize : cb.bytes.size < 2 ^ 31)
    (ext : X64Ext (emitJmpRelaxFixup b tid) cb) (hid : tid.toNat < offs.size) (hv : ValidX64TargetOff cb offs[tid.toNat]!.toNat)
    (hin : x64RemapOff cb offs offs[tid.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size) :
    ∃ mt : X64Arch.MachineState, StepN a.machine 1 ms mt ∧ MemInv ver cfg a.profile.feat env HL L top st mt.1 ∧ X64Boundary mt.1 st n ∧
      X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs ptid).1 (x64RemapOff cb offs offs[tid.toNat]!.toNat) mt.1 ∧
      mt.1.cpu.gpr = ms.1.cpu.gpr ∧ mt.1.proc.mm.mem = ms.1.proc.mm.mem ∧ mt.1.cpu.vec = ms.1.cpu.vec := by
  have small : ∀ o, x64RemapOff cb offs o ≤ o := fun o => x64RemapOff_le_self _ _ _
  have e1 := small (emitJmpRelaxFixup b tid).bytes.size
  have e2 := small offs[tid.toNat]!.toNat
  have e3 := hv.1
  have hsz := ext.bytes.1
  have hp := H.inv.inv.proc
  obtain ⟨mt, run, h'⟩ := a.of_execSteps (jmp_either_rel8_or_rel32_spec a.profile ms.1 env.code.base _ _ _ _ H.at_.2 H.at_.1
    H.rel.1.1 (H.at_.2 _ hin).1 (by omega) (by omega) (jmpSite hw wf ext hid hv)) ms.2
  have h : StateAt ms.1 mt.1 _ _ := h'
  refine ⟨mt, run, H.inv.sameMem (by rw [h.proc_eq]) h.pkru_eq (by rw [h.gprs_eq]) (by rw [h.gprs_eq]) (h.ac_eq.trans hp.ac)
    (by rw [h.df_eq]; exact H.inv.df) (by rw [h.thread_eq]; exact hp.shstk) rfl rfl rfl,
    ⟨⟨h.tf_false, H.rel.1.2.1, fun i => by rw [h.gprs_eq]; exact H.rel.1.2.2 i⟩, by rw [h.gprs_eq]; exact H.rel.2⟩,
    ⟨h.rip_eq, loadedX64_of_same_mem_pkru H.at_.2 (by rw [h.proc_eq]) h.pkru_eq⟩, h.gprs_eq, by rw [h.proc_eq], h.vec_eq⟩

end

#trjitt_verify_axioms sim_repairReplay
#trjitt_verify_axioms sim_jmpRelax

end Trjitt.Backend.X64ColdRepair
