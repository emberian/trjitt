import Trjitt.Backend.X64PubkeySlowPieces
import Trjitt.Backend.X64PubkeySlowGuest

/-!
# The eight checked loads of the native `pubkeyEqBranch` replay

`rounds_run`: after `k` rounds either all `2 * k` words were loaded, `xmm5` holds their accumulated
difference and `ZF` says whether it is zero, or the host stands at the fault stub of the first word
the guest cannot load.
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64OpSimWinMacro
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64BranchSites Trjitt.Backend.X64RunKit Trjitt.Backend.X64CondBranch
open Trjitt.Backend.X64OpSim Trjitt.Backend.X64OpSimMacro
open Trjitt.Backend.X64OpSimTrap (FaultStubEntry)
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64OpSimMem
open Trjitt.Backend.X64SlowSite Trjitt.Backend.X64SlowExec Trjitt.Backend.X64OpSimSlow
open Trjitt.Backend.X64OpSimRaw Trjitt.Backend.X64ScratchRun
open Trjitt.Backend.X64StoreFault (Is St Keep)
open Trjitt.Backend.Arm64SliceSim (wrote stepPackedIr_hot)

/-- Word `i` of the two keys at `X` and `Y`, in load order. -/
def pkWord (m : GuestMem) (cfg : AgaveConfig) (X Y : UInt64) (i : Nat) : UInt64 :=
  (m.loadWithCfg cfg .b8 (pkAddr X Y i)).getD 0

theorem pkWord_of {m : GuestMem} {cfg : AgaveConfig} {X Y v : UInt64} {i : Nat}
    (h : m.loadWithCfg cfg .b8 (pkAddr X Y i) = some v) :
    m.loadWithCfg cfg .b8 (pkAddr X Y i) = some (pkWord m cfg X Y i) ∧ pkWord m cfg X Y i = v := by
  have : pkWord m cfg X Y i = v := by unfold pkWord; rw [h]; rfl
  exact ⟨by rw [this]; exact h, this⟩

section Rounds

variable {a : X64Arch} {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {HL : HostLayout}
  {L : X64Site} {top : Nat} {n : Int} {st : PackedIrState} {ms : X64Arch.MachineState}
  {b cb : CodeBuf} {offs : Array UInt32} {tid tl : UInt32} {bA bB : Sbpf.Reg} {oA oB : Nat → Int32}
  {av : Nat → UInt32} {X Y : UInt64}

/-- The host at the fault stub of word `j`, all earlier words loaded. -/
def WordFault (a : X64Arch) {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    (H : HostCallContract ver a.profile env sys) (cfg : AgaveConfig) (HL : HostLayout)
    (L : X64Site) (top : Nat) (n : Int) (st : PackedIrState) (ms : X64Arch.MachineState) (g : HostSide)
    (img : ByteArray) (X Y : UInt64) (stub : Nat → Nat) (j : Nat) : Prop :=
  (∀ i, i < j → st.vm.mem.loadWithCfg cfg .b8 (pkAddr X Y i) = some (pkWord st.vm.mem cfg X Y i)) ∧
  st.vm.mem.loadWithCfg cfg .b8 (pkAddr X Y j) = none ∧
  ∃ (k : Nat) (mt : X64Arch.MachineState) (HL' : HostLayout),
    StepN (a.oracleMachine H) k (ms, g) (mt, g) ∧
    HL'.flatPtr = HL.flatPtr ∧
    MemInv ver cfg a.profile.feat env HL' L top st mt.1 ∧ X64Boundary mt.1 st n ∧
    X64At a.profile.feat env.code.base img (stub j) mt.1 ∧
    env.faultVaddr mt.1.proc.mm.mem = (pkAddr X Y j).toBitVec

theorem keep3 {g1 g2 g3 : Gprs} (h1 : Keep [rax, rcx, rdx] g1 g2) (h2 : Keep [rax, rcx] g2 g3) :
    Keep [rax, rcx, rdx] g1 g3 :=
  h1.trans (h2.mono fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    exact hr.elim Or.inl fun h => Or.inr (Or.inl h))

theorem rounds_run {sys : SyscallHandler} {H : HostCallContract ver a.profile env sys}
    {g : HostSide} (hA : bA.toNat < 11) (hB : bB.toNat < 11)
    (eA : ∀ k, k < 4 → guestAddr st bA (oA k) = pkAddr X Y (2 * k))
    (eB : ∀ k, k < 4 → guestAddr st bB (oB k) = pkAddr X Y (2 * k + 1))
    (T : ∀ j, j < 8 → Targets env cb offs tid tl (av j))
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1) (hrel : X64Boundary ms.1 st n)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (hT : LoadsAt a H cfg (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs offs[tl.toNat]!.toNat)) :
    ∀ k, k ≤ 4 → X64Ext (pkRounds b bA bB oA oB tl av k) cb →
      ((∀ i, i < 2 * k →
          st.vm.mem.loadWithCfg cfg .b8 (pkAddr X Y i) = some (pkWord st.vm.mem cfg X Y i)) ∧
        ∃ (m : Nat) (mt : X64Arch.MachineState) (HL' : HostLayout),
          StepN (a.oracleMachine H) m (ms, g) (mt, g) ∧
          HL.Wider HL' ∧
          MemInv ver cfg a.profile.feat env HL' L top st mt.1 ∧ X64Boundary mt.1 st n ∧
          X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
            (x64RemapOff cb offs (pkRounds b bA bB oA oB tl av k).bytes.size) mt.1 ∧
          Keep [rax, rcx, rdx] ms.1.cpu.gpr mt.1.cpu.gpr ∧
          (∀ y, y ≠ 5 → y ≠ 6 → xmmLo mt.1 y = xmmLo ms.1 y) ∧
          xmmLo mt.1 5 = pkAcc (fun i => pkWord st.vm.mem cfg X Y (2 * i))
            (fun i => pkWord st.vm.mem cfg X Y (2 * i + 1)) k ∧
          mt.1.cpu.rflags.zf = (pkAcc (fun i => pkWord st.vm.mem cfg X Y (2 * i))
            (fun i => pkWord st.vm.mem cfg X Y (2 * i + 1)) k == 0)) ∨
      ∃ j, j < 2 * k ∧ WordFault a H cfg HL L top n st ms g (finalizeX64CodeBuf cb offs tid).1 X Y
        (fun j => x64RemapOff cb offs offs[(av j).toNat]!.toNat) j := by
  have hcb := wf.sizeLt
  intro k
  induction k with
  | zero =>
    intro _ ext
    obtain ⟨m, mt, h1, h2, h3, h4, h5, h6, h7, h8⟩ := init_run hI hrel hw wf ext hat
    exact .inl ⟨fun i hi => absurd hi (by omega), m, mt, HL, X64Arch.stepN_oracle_of_machine a H g h1,
      HostLayout.Wider.refl HL, h2, h3, h4, h5, h8, h6, h7⟩
  | succ k ih =>
    intro hk ext
    unfold pkRounds at ext ⊢
    have g0 : X64DriverWalk.Grew b (pkRounds b bA bB oA oB tl av k) := grew_pkRounds k
    generalize pkRounds b bA bB oA oB tl av k = c0 at *
    generalize e1 : emitCheckedLoadPtr c0 .b8 bA (oA k) tl (av (2 * k)) = c1 at ext ⊢
    generalize e2 : pkLeft c1 = c2 at ext ⊢
    generalize e3 : emitCheckedLoadPtr c2 .b8 bB (oB k) tl (av (2 * k + 1)) = c3 at ext ⊢
    have g1 : X64DriverWalk.Grew c0 c1 := by rw [← e1]; infer_instance
    have g2 : X64DriverWalk.Grew c1 c2 := by rw [← e2]; infer_instance
    have g3 : X64DriverWalk.Grew c2 c3 := by rw [← e3]; infer_instance
    have g4 : X64DriverWalk.Grew c3 (pkRight c3) := inferInstance
    have hsz := ext.bytes.1
    have l1 := g1.le; have l2 := g2.le; have l3 := g3.le; have l4 := g4.le
    have w0 := (g0.ext (by omega) hw).2
    obtain ⟨x1, w1⟩ := g1.ext (by omega) w0
    obtain ⟨x2, w2⟩ := g2.ext (by omega) w1
    obtain ⟨x3, w3⟩ := g3.ext (by omega) w2
    obtain ⟨x4, -⟩ := g4.ext (by omega) w3
    have y3 := x4.trans ext
    have y2 := x3.trans y3
    have y1 := x2.trans y2
    rcases ih (by omega) (x1.trans y1) with ⟨old, m, m0, HL0, r0, hw0, i0, b0, a0, k0, o0, acc0, -⟩ | ⟨j, hj, F⟩
    rotate_left
    · exact .inr ⟨j, by omega, F⟩
    -- the left word
    subst e1
    have h1 := word_load (H := H) (g := g) hA i0 b0 w0 wf y1 (T (2 * k) (by omega)) a0 hT
    rw [eA k (by omega)] at h1
    rcases h1 with ⟨n1, m1, HL1, v, r1, hw1, i1, b1, x5, k1, hv, a1, p1, d1⟩ |
      ⟨n1, m1, HL1, r1, hf1, i1, b1, hv, a1, f1⟩
    rotate_left
    · exact .inr ⟨2 * k, by omega, old, hv, _, m1, HL1, r0.trans r1, hf1.trans hw0.flatPtr, i1, b1, a1, f1⟩
    obtain ⟨hv', ev⟩ := pkWord_of hv
    subst e2
    obtain ⟨n2, m2, r2, i2, b2, a2, k2, u2, z2, o2⟩ := left_run i1 b1 w1 wf y2 a1 p1 d1
    -- the right word
    subst e3
    have h3 := word_load (H := H) (g := g) hB i2 b2 w2 wf y3 (T (2 * k + 1) (by omega)) a2 hT
    rw [eB k (by omega)] at h3
    have old1 : ∀ i, i < 2 * k + 1 → st.vm.mem.loadWithCfg cfg .b8 (pkAddr X Y i) =
        some (pkWord st.vm.mem cfg X Y i) := fun i hi => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact old i h
      · rw [h]; exact hv'
    rcases h3 with ⟨n3, m3, HL3, w, r3, hw3, i3, b3, x7, k3, hw', a3, p3, d3⟩ |
      ⟨n3, m3, HL3, r3, hf3, i3, b3, hw', a3, f3⟩
    rotate_left
    · exact .inr ⟨2 * k + 1, by omega, old1, hw', _, m3, HL3,
        ((r0.trans r1).trans (X64Arch.stepN_oracle_of_machine a H g r2)).trans r3,
        hf3.trans (hw0.trans hw1).flatPtr, i3, b3, a3, f3⟩
    obtain ⟨hw'', ew⟩ := pkWord_of hw'
    obtain ⟨n4, m4, r4, i4, b4, a4, k4, u4, z4, o4⟩ := right_run i3 b3 w3 wf ext a3 p3 d3
      ((x7 6).trans z2)
    rw [x7, u2, x5, acc0, ← ev, ← ew] at u4 z4
    refine .inl ⟨fun i hi => ?_, _, m4, HL3,
      (((r0.trans r1).trans (X64Arch.stepN_oracle_of_machine a H g r2)).trans r3).trans
        (X64Arch.stepN_oracle_of_machine a H g r4),
      (hw0.trans hw1).trans hw3, i4, b4, a4, ?_, ?_, u4, z4⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp (show i < (2 * k + 1) + 1 by omega) with h | h
      · exact old1 i h
      · rw [h]; exact hw''
    · exact (keep3 ((keep3 k0 k1).trans k2) k3).trans k4
    · intro y h5 h6
      rw [o4 y h5 h6, x7, o2 y h5 h6, x5, o0 y h5 h6]

end Rounds

#trjitt_verify_axioms rounds_run

end Trjitt.Backend.X64OpSimWinMacro
