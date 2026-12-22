import Trjitt.Backend.X64OpSimWinGuard
import Trjitt.Backend.X64ScratchRun
import Trjitt.Backend.X64DriverWalk

/-!
# A window taken back from a vector register on x86-64

`sim_restoreWindow`: `restoreWindow` loads a window pointer an earlier slice saved, moves it by the
distance between the two windows, and copies it to its mirror when the slice spills. If the register
holds the pointer of the window, the window register does afterwards (`WinAt`); a nullable consumer whose
register was cleared goes to the miss label.
-/

namespace Trjitt.Backend.X64WinRestore

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64BranchSites Trjitt.Backend.X64RunKit
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64OpSimMem Trjitt.Backend.X64OpSimWinGuard
open Trjitt.Backend.X64StoreFault (Is Keep)
open Trjitt.Backend.X64ScratchRun

/-- What `restoreWindow` appends. -/
def restoreBuf (b : CodeBuf) (g : WindowGuardPlan) (u : X64Xmm.Use) (spill : Bool) (miss : UInt32) :
    CodeBuf :=
  let w := winHostReg g.winSlot
  let b := emitMovqGprFromXmm b w u.xmm
  let b := if u.nullable then emitJccRelaxFixup (emitTest64rr b w w) .e miss else b
  let b := if u.delta == 0 then b else emitLea64Disp b w w u.delta
  if spill then emitMovqXmmFromGpr b (winSpillXmm g.winSlot) w else b

theorem restoreWindow_cb (es : EmitState) (g : WindowGuardPlan) (u : X64Xmm.Use) (spill : Bool)
    (miss : UInt32) : (restoreWindow es g u spill miss).cb = restoreBuf es.cb g u spill miss := by
  rcases es with ⟨tk, b⟩; rfl

section Restore

variable {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {HL : HostLayout} {L : X64Site}
  {top n : Nat} {st : PackedIrState} {a : X64Arch} {ms : X64Arch.MachineState} {b b' cb : CodeBuf}
  {offs : Array UInt32} {tid miss : UInt32}

/-- A piece of code that writes only the window register `w` and vector registers. -/
theorem win_piece {w : X64Reg} (hw' : w = rdx ∨ w = rcx) {bs : List Byte} {G : Gprs} {vec : VecRegs}
    {Q : Bool → Prop}
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1) (hrel : X64Boundary ms.1 st n)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (ext : X64Ext b' cb)
    (hb : b'.bytes = CodeBuf.pushBytes b.bytes (bs.map byteToU8)) (hf : b'.fixups = b.fixups)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) (hG : Keep [w] ms.1.cpu.gpr G)
    (run : ∀ (e : Addr) (o : Nat) (cf zf : Bool),
      Is ms.1.cpu.pkru ms.1.cpu.rflags.df ms.1 ⟨Addr.add e o, ms.1.cpu.gpr, ms.1.proc.mm.mem,
        ms.1.cpu.vec, cf, zf⟩ → BytesAt a.profile.feat ms.1 (Addr.add e o) bs →
      ExecSteps a.profile 1 ms.1 (fun t => ∃ cf zf, Q zf ∧ Is ms.1.cpu.pkru ms.1.cpu.rflags.df t
        ⟨Addr.add e (o + bs.length), G, ms.1.proc.mm.mem, vec, cf, zf⟩)) :
    ∃ mt : X64Arch.MachineState, StepN a.machine 1 ms mt ∧
      MemInv ver cfg a.profile.feat env HL L top st mt.1 ∧ X64Boundary mt.1 st n ∧
      X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
        (x64RemapOff cb offs b'.bytes.size) mt.1 ∧
      mt.1.cpu.gpr = G ∧ mt.1.cpu.vec = vec ∧ mt.1.proc.mm.mem = ms.1.proc.mm.mem ∧
      mt.1.cpu.pkru = ms.1.cpu.pkru ∧ Q mt.1.cpu.rflags.zf :=
  piece_run hI hrel hw wf ext hb hf hat
    (hG.mono fun r hr => by
      rw [List.mem_singleton] at hr
      subst hr
      rcases hw' with rfl | rfl <;> simp)
    fun e o cf zf h hc => run e o cf zf h (hc _ rfl rfl)

theorem sim_restoreWindow {g : WindowGuardPlan} {u : X64Xmm.Use} {spill : Bool}
    (hslot : g.winSlot = 0 ∨ g.winSlot = 1) (hx : u.xmm.toNat < 16)
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1) (hrel : X64Boundary ms.1 st n)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (hsize : cb.bytes.size < 2 ^ 31)
    (ext : X64Ext (restoreBuf b g u spill miss) cb)
    (hid : u.nullable = true → miss.toNat < offs.size ∧ ValidX64TargetOff cb offs[miss.toNat]!.toNat ∧
      x64RemapOff cb offs offs[miss.toNat]!.toNat < (finalizeX64CodeBuf cb offs tid).1.size)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (hptr : (u.nullable = true → xmmLo ms.1 ⟨u.xmm.toNat, hx⟩ ≠ 0) →
      (st.vm.getReg g.baseReg + sextInt64 g.minOff.toInt).toNat + g.span.toNat ≤ 2 ^ 64 ∧
      WinPtr HL st.vm.mem (st.vm.getReg g.baseReg + sextInt64 g.minOff.toInt).toNat g.span.toNat
        g.writable (xmmLo ms.1 ⟨u.xmm.toNat, hx⟩ + u.delta.toBitVec.signExtend 64)) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN a.machine k ms mt ∧
      MemInv ver cfg a.profile.feat env HL L top st mt.1 ∧ X64Boundary mt.1 st n ∧
      Keep [winHostReg g.winSlot] ms.1.cpu.gpr mt.1.cpu.gpr ∧
      (∀ y, (spill = true → y ≠ mirror g.winSlot) → xmmLo mt.1 y = xmmLo ms.1 y) ∧
      mt.1.proc.mm.mem = ms.1.proc.mm.mem ∧
      ((X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
          (x64RemapOff cb offs (restoreBuf b g u spill miss).bytes.size) mt.1 ∧
        WinAt HL st mt.1 (winHostReg g.winSlot) g.baseReg g.minOff.toInt g.span.toNat g.writable ∧
        (spill = true →
          mt.1.cpu.gpr.get (winHostReg g.winSlot) = xmmLo mt.1 (mirror g.winSlot))) ∨
       (u.nullable = true ∧ xmmLo ms.1 ⟨u.xmm.toNat, hx⟩ = 0 ∧
        X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
          (x64RemapOff cb offs offs[miss.toNat]!.toNat) mt.1)) := by
  have hwr : winHostReg g.winSlot = rdx ∨ winHostReg g.winSlot = rcx := by
    rcases hslot with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr rfl
  have small : ∀ o, x64RemapOff cb offs o ≤ o := fun o => x64RemapOff_le_self _ _ _
  unfold restoreBuf at ext ⊢
  dsimp only at ext ⊢
  generalize winHostReg g.winSlot = w at *
  generalize hxv : xmmLo ms.1 ⟨u.xmm.toNat, hx⟩ = xv at *
  -- the buffers
  generalize hc1 : emitMovqGprFromXmm b w u.xmm = c1 at ext ⊢
  generalize hc2 : (if u.nullable = true then emitJccRelaxFixup (emitTest64rr c1 w w) .e miss else c1) =
    c2 at ext ⊢
  generalize hc3 : (if (u.delta == 0) = true then c2 else emitLea64Disp c2 w w u.delta) = c3 at ext ⊢
  have g1 : X64DriverWalk.Grew b c1 := by rw [← hc1]; infer_instance
  have g2 : X64DriverWalk.Grew c1 c2 := by rw [← hc2]; split <;> infer_instance
  have g3 : X64DriverWalk.Grew c2 c3 := by rw [← hc3]; split <;> infer_instance
  have g4 : X64DriverWalk.Grew c3 (if spill = true then emitMovqXmmFromGpr c3 (winSpillXmm g.winSlot) w
      else c3) := by split <;> infer_instance
  have hsz := ext.bytes.1
  have h32 := wf.sizeLt
  have l1 := g1.le; have l2 := g2.le; have l3 := g3.le; have l4 := g4.le
  have w1 := (g1.ext (by omega) hw).2
  obtain ⟨x2, w2⟩ := g2.ext (by omega) w1
  obtain ⟨x3, w3⟩ := g3.ext (by omega) w2
  obtain ⟨x4, -⟩ := g4.ext (by omega) w3
  have y3 := x4.trans ext
  have y2 := x3.trans y3
  have y1 := x2.trans y2
  -- the pointer
  obtain ⟨m1, s1, I1, B1, A1, R1, V1, M1, -, -⟩ := win_piece (Q := fun _ => True) hwr hI hrel hw wf y1
    (by rw [← hc1]; exact emitMovqGprFromXmm_bytes _ _ _ hx) (by rw [← hc1]; rfl) hat
    (G := ms.1.cpu.gpr.set w xv) (vec := ms.1.cpu.vec)
    (fun r hr => gprs_get_set_ne _ (fun e => hr (by simp [e])) _)
    (fun e o cf zf h hc => (X64StoreFault.K.movqGprFromXmm h _ _ _ hc rfl).mono fun t ht =>
      ⟨_, _, trivial, by
        have := ht
        rw [show (ms.1.cpu.vec.zmm (xmmOf (⟨u.xmm.toNat, hx⟩ : Fin 16).val)).setWidth 64 = xv from hxv] at this
        exact this⟩)
  -- the null test
  have test : ∃ (k : Nat) (m2 : X64Arch.MachineState), StepN a.machine k m1 m2 ∧
      MemInv ver cfg a.profile.feat env HL L top st m2.1 ∧ X64Boundary m2.1 st n ∧
      m2.1.cpu.gpr = m1.1.cpu.gpr ∧ m2.1.cpu.vec = m1.1.cpu.vec ∧
      m2.1.proc.mm.mem = m1.1.proc.mm.mem ∧
      (((u.nullable = true → xv ≠ 0) ∧ X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
          (x64RemapOff cb offs c2.bytes.size) m2.1) ∨
        (u.nullable = true ∧ xv = 0 ∧ X64At a.profile.feat env.code.base
          (finalizeX64CodeBuf cb offs tid).1 (x64RemapOff cb offs offs[miss.toNat]!.toNat) m2.1)) := by
    cases hn : u.nullable
    · rw [hn] at hc2
      have hc2' : c1 = c2 := hc2
      exact ⟨0, m1, .zero _, I1, B1, rfl, rfl, rfl, Or.inl ⟨fun h => (by cases h), by rw [← hc2']; exact A1⟩⟩
    · obtain ⟨hid1, hv, hin⟩ := hid hn
      rw [hn] at hc2
      simp only [↓reduceIte] at hc2
      have gt : X64DriverWalk.Grew c1 (emitTest64rr c1 w w) := inferInstance
      have gj : X64DriverWalk.Grew (emitTest64rr c1 w w) c2 := by rw [← hc2]; infer_instance
      have lt := gt.le; have lj := gj.le
      have wt := (gt.ext (by omega) w1).2
      have xt := (gj.ext (by omega) wt).1.trans y2
      obtain ⟨mt, st', It, Bt, At, Rt, Vt, Mt, Pt, Zt⟩ := win_piece (Q := fun z => z = (xv &&& xv == 0)) hwr
        I1 B1 w1 wf xt (emitTest64rr_bytes _ _ _) rfl A1 (G := m1.1.cpu.gpr) (vec := m1.1.cpu.vec)
        (fun _ _ => rfl) (fun e o cf zf h hc => (X64StoreFault.K.test64rr h w w _ hc rfl).mono fun t ht =>
          ⟨_, _, by rw [R1, gprs_get_set_self], ht⟩)
      have hJ := jccSite (offs := offs) (ptid := tid) .e wt wf (by rw [hc2]; exact y2) hid1 hv
      rw [hc2] at hJ
      have h1 := small c2.bytes.size
      have h2 := small offs[miss.toNat]!.toNat
      have h3 := hv.1
      obtain ⟨m2, s2, h2'⟩ := a.of_execSteps (jcc_either_rel8_or_rel32_spec a.profile mt.1 env.code.base _ .e
        _ _ _ At.2 At.1 Bt.1.1 (fun _ => (At.2 _ hin).1) (by omega) (by omega) hJ) mt.2
      have h2'' : StateAt mt.1 m2.1 (if ({ mt.1.cpu.rflags with rf := false } : Rflags).cond X64Cond.e.code
        then env.code.base.add (x64RemapOff cb offs offs[miss.toNat]!.toNat) else env.code.base.add _)
        mt.1.cpu.gpr := h2'
      have hc : ({ mt.1.cpu.rflags with rf := false } : Rflags).cond X64Cond.e.code = (xv == 0) := by
        rw [BitVec.and_self] at Zt
        exact Zt
      rw [hc] at h2''
      have hp := It.inv.proc
      have hl2 := loadedX64_of_same_mem_pkru At.2 (by rw [h2''.proc_eq]) h2''.pkru_eq
      refine ⟨_, m2, st'.trans s2, It.sameMem (by rw [h2''.proc_eq]) h2''.pkru_eq (by rw [h2''.gprs_eq])
        (by rw [h2''.gprs_eq]) (h2''.ac_eq.trans hp.ac) (by rw [h2''.df_eq]; exact It.df)
        (by rw [h2''.thread_eq]; exact hp.shstk) rfl rfl rfl,
        ⟨⟨h2''.tf_false, Bt.1.2.1, fun i => by rw [h2''.gprs_eq]; exact Bt.1.2.2 i⟩,
          by rw [h2''.gprs_eq]; exact Bt.2⟩, h2''.gprs_eq.trans Rt, h2''.vec_eq.trans Vt,
        (by rw [h2''.proc_eq]; exact Mt), ?_⟩
      have hr := h2''.rip_eq
      by_cases hz : xv = 0
      · rw [show (xv == 0) = true from beq_iff_eq.mpr hz] at hr
        exact Or.inr ⟨rfl, hz, hr, hl2⟩
      · rw [show (xv == 0) = false from beq_eq_false_iff_ne.mpr hz] at hr
        exact Or.inl ⟨fun _ => hz, hr, hl2⟩
  obtain ⟨k2, m2, s2, I2, B2, R2, V2, M2, hres⟩ := test
  have hkeep2 : Keep [w] ms.1.cpu.gpr m2.1.cpu.gpr := fun r hr => by
    rw [R2, R1]; exact gprs_get_set_ne _ (fun e => hr (by simp [e])) _
  have hxm2 : ∀ y, xmmLo m2.1 y = xmmLo ms.1 y := fun y => by unfold xmmLo; rw [V2, V1]
  rcases hres with ⟨hnz, A2⟩ | ⟨hn, hz, A2⟩
  rotate_left
  · exact ⟨_, m2, s1.trans s2, I2, B2, hkeep2, fun y _ => hxm2 y, M2.trans M1, Or.inr ⟨hn, hz, A2⟩⟩
  obtain ⟨hnw, hW⟩ := hptr hnz
  -- the distance
  have move : ∃ (k : Nat) (m3 : X64Arch.MachineState), StepN a.machine k m2 m3 ∧
      MemInv ver cfg a.profile.feat env HL L top st m3.1 ∧ X64Boundary m3.1 st n ∧
      X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
        (x64RemapOff cb offs c3.bytes.size) m3.1 ∧
      m3.1.cpu.gpr = ms.1.cpu.gpr.set w (xv + u.delta.toBitVec.signExtend 64) ∧
      m3.1.cpu.vec = ms.1.cpu.vec ∧ m3.1.proc.mm.mem = ms.1.proc.mm.mem := by
    cases hd : (u.delta == 0)
    · rw [hd] at hc3
      simp only [Bool.false_eq_true, ↓reduceIte] at hc3
      obtain ⟨m3, s3, I3, B3, A3, R3, V3, M3, -, -⟩ := win_piece (Q := fun _ => True) hwr I2 B2 w2 wf y3
        (by rw [← hc3]; exact emitLea64Disp_bytes _ _ _ _) (by rw [← hc3]; rfl) A2
        (G := ms.1.cpu.gpr.set w (xv + u.delta.toBitVec.signExtend 64)) (vec := m2.1.cpu.vec)
        (fun r hr => by
          rw [R2, R1, gprs_get_set_ne _ (fun e => hr (by simp [e])),
            gprs_get_set_ne _ (fun e => hr (by simp [e]))])
        (fun e o cf zf h hc => (X64StoreFault.K.lea64 h w w u.delta _ hc rfl).mono fun t ht =>
          ⟨_, _, trivial, by
            have := ht
            rw [R2, R1, gprs_get_set_self, gprs_set_set_self] at this
            exact this⟩)
      exact ⟨1, m3, s3, I3, B3, A3, R3, V3.trans (V2.trans V1), M3.trans (M2.trans M1)⟩
    · have h0 : u.delta = 0 := beq_iff_eq.mp hd
      rw [hd] at hc3
      have hc3' : c2 = c3 := hc3
      refine ⟨0, m2, .zero _, I2, B2, by rw [← hc3']; exact A2, ?_, V2.trans V1, M2.trans M1⟩
      rw [R2, R1, h0, show (0 : Int32).toBitVec.signExtend 64 = (0 : BitVec 64) by decide]
      exact congrArg _ (BitVec.add_zero xv).symm
  obtain ⟨k3, m3, s3, I3, B3, A3, R3, V3, M3⟩ := move
  have hkeep3 : Keep [w] ms.1.cpu.gpr m3.1.cpu.gpr := fun r hr => by
    rw [R3]; exact gprs_get_set_ne _ (fun e => hr (by simp [e])) _
  have hxm3 : ∀ y, xmmLo m3.1 y = xmmLo ms.1 y := fun y => by unfold xmmLo; rw [V3]
  have hW3 : WinAt HL st m3.1 w g.baseReg g.minOff.toInt g.span.toNat g.writable := by
    refine ⟨hnw, ?_⟩
    rw [R3, gprs_get_set_self]; exact hW
  have runs := (s1.trans s2).trans s3
  cases spill
  · exact ⟨_, m3, runs, I3, B3, hkeep3, fun y _ => hxm3 y, M3, Or.inl ⟨A3, hW3, fun h => nomatch h⟩⟩
  simp only [↓reduceIte] at ext ⊢
  have hm : (winSpillXmm g.winSlot).toNat < 16 := by
    rcases hslot with h | h <;> rw [h] <;> decide
  have hme : (⟨(winSpillXmm g.winSlot).toNat, hm⟩ : Fin 16) = mirror g.winSlot := by
    apply Fin.ext
    rcases hslot with h | h <;> simp only [h] <;> rfl
  obtain ⟨m4, s4, I4, B4, A4, R4, V4, M4, -, -⟩ := win_piece (Q := fun _ => True) hwr I3 B3 w3 wf ext
    (bs := movqXmmFromGprBytes (mirror g.winSlot) w)
    (by rw [← hme]; exact emitMovqXmmFromGpr_bytes _ _ _ hm) rfl A3 (G := m3.1.cpu.gpr)
    (vec := X64StoreFault.vecSetXmmLo m3.1.cpu.vec (mirror g.winSlot) (m3.1.cpu.gpr.get w))
    (fun _ _ => rfl) (fun e o cf zf h hc => (X64StoreFault.K.movqXmmFromGpr h _ _ _ hc rfl).mono
      fun t ht => ⟨_, _, trivial, ht⟩)
  have hx4 : ∀ y, xmmLo m4.1 y = if y = mirror g.winSlot then m3.1.cpu.gpr.get w else xmmLo m3.1 y := by
    intro y
    unfold xmmLo
    rw [V4]
    by_cases e : y = mirror g.winSlot
    · rw [ite_eq_left e, e]; exact X64StoreFault.vecSetXmmLo_self _ _ _
    · rw [ite_eq_right e, X64StoreFault.vecSetXmmLo_ne _ e]
  refine ⟨_, m4, runs.trans s4, I4, B4, by rw [R4]; exact hkeep3, fun y hy => ?_, M4.trans M3,
    Or.inl ⟨A4, hW3.keep (by rw [R4]) rfl (extMemLayoutEq_refl _), fun _ => ?_⟩⟩
  · rw [hx4, ite_eq_right (hy trivial)]; exact hxm3 y
  · rw [hx4, ite_eq_left rfl, R4]

end Restore

#trjitt_verify_axioms restoreWindow_cb
#trjitt_verify_axioms sim_restoreWindow

end Trjitt.Backend.X64WinRestore
