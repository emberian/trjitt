import Trjitt.Backend.X64ScratchRun
import Trjitt.Backend.X64DriverWalk
import Trjitt.Backend.X64OpSimFused
import Trjitt.Backend.X64MacroProofs
import Trjitt.Backend.X64OpSimWinGuard
import Trjitt.Backend.X64LazyStackProofs

/-!
# The pieces of the native `pubkeyEqBranch` replay on x86-64

`init_run`, `left_run` and `right_run` are the instructions between the eight checked loads: `xmm5`
holds the OR of the differences so far, `xmm6` the left word while the right one is loaded.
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

/-! ## The four rounds -/

/-- `xmm5 := 0`. -/
def pkInit (b : CodeBuf) : CodeBuf := emitMovqXmmFromGpr (emitAlu32rr b .xor rax rax) 5 rax

/-- `xmm6 := [rax]`. -/
def pkLeft (b : CodeBuf) : CodeBuf := emitMovqXmmFromGpr (emitMov64rm b rdx rax 0) 6 rdx

/-- `xmm5 := (xmm6 xor [rax]) or xmm5`, with `ZF` of the result. -/
def pkRight (b : CodeBuf) : CodeBuf :=
  let b := emitMovqGprFromXmm b rcx 6
  let b := emitMov64rm b rax rax 0
  let b := emitAlu64rr b .xor rcx rax
  let b := emitMovqGprFromXmm b rdx 5
  let b := emitAlu64rr b .or rcx rdx
  emitMovqXmmFromGpr b 5 rcx

/-- The first `k` rounds: `av j` is the fault stub of word `j`. -/
def pkRounds (b : CodeBuf) (bA bB : Sbpf.Reg) (oA oB : Nat → Int32) (tl : UInt32) (av : Nat → UInt32) :
    Nat → CodeBuf
  | 0 => pkInit b
  | k + 1 => pkRight (emitCheckedLoadPtr (pkLeft (emitCheckedLoadPtr
      (pkRounds b bA bB oA oB tl av k) .b8 bA (oA k) tl (av (2 * k)))) .b8 bB (oB k) tl
        (av (2 * k + 1)))

/-- The accumulated difference after `k` rounds. -/
def pkAcc (x y : Nat → UInt64) : Nat → BitVec 64
  | 0 => 0
  | k + 1 => ((x k).toBitVec ^^^ (y k).toBitVec) ||| pkAcc x y k

instance grew_pkInit {b₀ : CodeBuf} (b : CodeBuf) [X64DriverWalk.Grew b₀ b] :
    X64DriverWalk.Grew b₀ (pkInit b) := by
  unfold pkInit; infer_instance

instance grew_pkLeft {b₀ : CodeBuf} (b : CodeBuf) [X64DriverWalk.Grew b₀ b] :
    X64DriverWalk.Grew b₀ (pkLeft b) := by
  unfold pkLeft; infer_instance

instance grew_pkRight {b₀ : CodeBuf} (b : CodeBuf) [X64DriverWalk.Grew b₀ b] :
    X64DriverWalk.Grew b₀ (pkRight b) := by
  unfold pkRight; dsimp only; infer_instance

instance grew_pkRounds {b : CodeBuf} {bA bB : Sbpf.Reg} {oA oB : Nat → Int32} {tl : UInt32}
    {av : Nat → UInt32} : ∀ k, X64DriverWalk.Grew b (pkRounds b bA bB oA oB tl av k)
  | 0 => by unfold pkRounds; infer_instance
  | k + 1 => by
    have := grew_pkRounds (b := b) (bA := bA) (bB := bB) (oA := oA) (oB := oB) (tl := tl) (av := av) k
    unfold pkRounds
    infer_instance

section Rounds

variable {a : X64Arch} {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {HL : HostLayout}
  {L : X64Site} {top : Nat} {n : Int} {st : PackedIrState} {ms : X64Arch.MachineState}
  {b cb : CodeBuf} {offs : Array UInt32} {tid tl : UInt32}

theorem ea_zero (x : BitVec 64) : x + (0 : Int32).toBitVec.signExtend 64 = Addr.add x 0 := by
  rw [X64StoreFault.sext_i32_0]; rfl

theorem init_run (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1)
    (hrel : X64Boundary ms.1 st n) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (pkInit b) cb)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN a.machine k ms mt ∧
      MemInv ver cfg a.profile.feat env HL L top st mt.1 ∧ X64Boundary mt.1 st n ∧
      X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
        (x64RemapOff cb offs (pkInit b).bytes.size) mt.1 ∧
      Keep [rax, rcx, rdx] ms.1.cpu.gpr mt.1.cpu.gpr ∧ xmmLo mt.1 5 = 0 ∧
      mt.1.cpu.rflags.zf = true ∧ (∀ y, y ≠ 5 → y ≠ 6 → xmmLo mt.1 y = xmmLo ms.1 y) := by
  have hb : (pkInit b).bytes = CodeBuf.pushBytes b.bytes ((alu32rr .xor rax rax ++
      movqXmmFromGprBytes 5 rax).map byteToU8) := by
    unfold pkInit
    rw [emitMovqXmmFromGpr_bytes _ _ _ (by decide), emitAlu32rr_bytes, List.map_append,
      CodeBuf.pushBytes_append]
    rfl
  have hz : ∀ x : BitVec 64, (x.setWidth 32 ^^^ x.setWidth 32).setWidth 64 = (0 : BitVec 64) := by
    intro x; simp
  have hzf : ∀ x : BitVec 64, (x.setWidth 32 ^^^ x.setWidth 32 == 0) = true := by
    intro x; simp
  obtain ⟨mt, hs, i1, i2, i3, i4, i5, -, -, i6⟩ := piece_run (k := 1 + 1) (Q := fun z => z = true)
    (G := ms.1.cpu.gpr.set rax 0) (vec := X64StoreFault.vecSetXmmLo ms.1.cpu.vec 5 0) hI hrel hw wf
    ext hb rfl hat (fun r hr => gprs_get_set_ne _ (fun e => hr (by simp [← e])) _)
    (fun e o cf zf h hc => by
      refine ExecSteps.trans (X64StoreFault.K.xor32rr h rax rax _ (hc _ rfl rfl).append_left rfl)
        fun t ht => ?_
      rw [hz] at ht
      refine (X64StoreFault.K.movqXmmFromGpr ht 5 rax _ ((hc t ht.mem ht.pkru).next rfl) rfl).mono
        fun t' ht' => ?_
      rw [gprs_get_set_self] at ht'
      exact ⟨_, _, hzf (ms.1.cpu.gpr.get rax), ht'⟩)
  refine ⟨_, mt, hs, i1, i2, i3, ?_, ?_, i6, fun y h5 _ => by
    unfold xmmLo; rw [i5, X64StoreFault.vecSetXmmLo_ne _ h5]⟩
  · rw [i4]; exact fun r hr => gprs_get_set_ne _ (fun e => hr (by simp [← e])) _
  · unfold xmmLo; rw [i5]; exact X64StoreFault.vecSetXmmLo_self _ _ _

theorem left_run {v : BitVec 64} (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1)
    (hrel : X64Boundary ms.1 st n) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (pkLeft b) cb)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (hp : X86SpanPerm a.profile.feat ms.1 ⟨ms.1.cpu.gpr.get rax, 8⟩ .read)
    (hv : rd64 ms.1.proc.mm.mem (ms.1.cpu.gpr.get rax) = v) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN a.machine k ms mt ∧
      MemInv ver cfg a.profile.feat env HL L top st mt.1 ∧ X64Boundary mt.1 st n ∧
      X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
        (x64RemapOff cb offs (pkLeft b).bytes.size) mt.1 ∧
      Keep [rax, rcx, rdx] ms.1.cpu.gpr mt.1.cpu.gpr ∧ xmmLo mt.1 5 = xmmLo ms.1 5 ∧
      xmmLo mt.1 6 = v ∧ (∀ y, y ≠ 5 → y ≠ 6 → xmmLo mt.1 y = xmmLo ms.1 y) := by
  have hb : (pkLeft b).bytes = CodeBuf.pushBytes b.bytes ((mov64rm rdx rax 0 ++
      movqXmmFromGprBytes 6 rdx).map byteToU8) := by
    unfold pkLeft
    rw [emitMovqXmmFromGpr_bytes _ _ _ (by decide), emitMov64rm_bytes, List.map_append,
      CodeBuf.pushBytes_append]
    rfl
  obtain ⟨mt, hs, i1, i2, i3, i4, i5, -, -, -⟩ := piece_run (k := 1 + 1) (Q := fun _ => True)
    (G := ms.1.cpu.gpr.set rdx v) (vec := X64StoreFault.vecSetXmmLo ms.1.cpu.vec 6 v) hI hrel hw wf
    ext hb rfl hat (fun r hr => gprs_get_set_ne _ (fun e => hr (by simp [← e])) _)
    (fun e o cf zf h hc => by
      refine ExecSteps.trans (X64StoreFault.K.mov64rm h rdx rax 0 _ _ 0 (hc _ rfl rfl).append_left hp
        (Nat.le_refl _) (ea_zero _) rfl) fun t ht => ?_
      rw [addr_add_zero, hv] at ht
      refine (X64StoreFault.K.movqXmmFromGpr ht 6 rdx _ ((hc t ht.mem ht.pkru).next rfl) rfl).mono
        fun t' ht' => ?_
      rw [gprs_get_set_self] at ht'
      exact ⟨_, _, trivial, ht'⟩)
  refine ⟨_, mt, hs, i1, i2, i3, ?_, ?_, ?_, fun y _ h6 => by
    unfold xmmLo; rw [i5, X64StoreFault.vecSetXmmLo_ne _ h6]⟩
  · rw [i4]; exact fun r hr => gprs_get_set_ne _ (fun e => hr (by simp [← e])) _
  · unfold xmmLo; rw [i5, X64StoreFault.vecSetXmmLo_ne _ (by decide)]
  · unfold xmmLo; rw [i5]; exact X64StoreFault.vecSetXmmLo_self _ _ _

/-- The registers after `pkRight`. -/
def rightGprs (g : Gprs) (u v acc : BitVec 64) : Gprs :=
  ((((g.set rcx u).set rax v).set rcx (u ^^^ v)).set rdx acc).set rcx ((u ^^^ v) ||| acc)

theorem rightGprs_keep (g : Gprs) (u v acc : BitVec 64) :
    Keep [rax, rcx, rdx] g (rightGprs g u v acc) := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨h1, h2, h3⟩ := hr
  unfold rightGprs
  rw [gprs_get_set_ne _ (Ne.symm h2), gprs_get_set_ne _ (Ne.symm h3), gprs_get_set_ne _ (Ne.symm h2),
    gprs_get_set_ne _ (Ne.symm h1), gprs_get_set_ne _ (Ne.symm h2)]

theorem right_exec {prof : Profile} {s : State} {pk : BitVec 32} {df : Bool} {e : Addr} {o : Nat}
    {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool} {u v acc : BitVec 64}
    (h : Is pk df s ⟨Addr.add e o, g, mem, vec, cf, zf⟩)
    (hc : ∀ t : State, t.proc.mm.mem = mem → t.cpu.pkru = pk → BytesAt prof.feat t (Addr.add e o)
      (movqGprFromXmmBytes rcx 6 ++ (mov64rm rax rax 0 ++ (alu64rr .xor rcx rax ++
        (movqGprFromXmmBytes rdx 5 ++ (alu64rr .or rcx rdx ++ movqXmmFromGprBytes 5 rcx))))))
    (hp : X86SpanPerm prof.feat s ⟨g.get rax, 8⟩ .read) (hv : rd64 mem (g.get rax) = v)
    (hu : (vec.zmm (xmmOf (6 : Fin 16).val)).setWidth 64 = u)
    (hacc : (vec.zmm (xmmOf (5 : Fin 16).val)).setWidth 64 = acc) :
    ExecSteps prof (1 + (1 + (1 + (1 + (1 + 1))))) s (fun t => ∃ cf' zf',
      zf' = ((u ^^^ v) ||| acc == 0) ∧ Is pk df t
        ⟨Addr.add e (o + (movqGprFromXmmBytes rcx 6 ++ (mov64rm rax rax 0 ++ (alu64rr .xor rcx rax ++
          (movqGprFromXmmBytes rdx 5 ++ (alu64rr .or rcx rdx ++
            movqXmmFromGprBytes 5 rcx))))).length), rightGprs g u v acc, mem,
          X64StoreFault.vecSetXmmLo vec 5 ((u ^^^ v) ||| acc), cf', zf'⟩) := by
  have hs := h
  refine ExecSteps.trans (X64StoreFault.K.movqGprFromXmm h rcx 6 _ (hc _ h.mem h.pkru).append_left rfl)
    fun t1 h1 => ?_
  rw [hu] at h1
  have c1 := fun (t : State) h2 h3 => (hc t h2 h3).next (n := 5) rfl
  refine ExecSteps.trans (X64StoreFault.K.mov64rm h1 rax rax 0 _ ⟨g.get rax, 8⟩ 0
    (c1 t1 h1.mem h1.pkru).append_left (spanPerm_frame (h1.pkru.trans hs.pkru.symm)
      (fun _ _ _ _ => by rw [h1.mem, hs.mem]) hp)
    (Nat.le_refl _) (by rw [gprs_get_set_ne _ (by decide)]; exact ea_zero _) rfl) fun t2 h2 => ?_
  rw [addr_add_zero, hv] at h2
  have c2 := fun (t : State) h2 h3 => (c1 t h2 h3).next (n := (mov64rm rax rax 0).length) rfl
  refine ExecSteps.trans (X64OpSimFused.step_alu64rr_fl prof t2 .xor (by decide) rcx rax h2.tf
    (by rw [h2.rip]; exact (c2 t2 h2.mem h2.pkru).append_left)) fun t3 h3' => ?_
  obtain ⟨cf3, zf3, h3⟩ := X64OpSimWinGuard.is_of_stateAt h2 h3'.base
  rw [h2.rip, addr_add_add, h2.gpr, gprs_get_set_self, gprs_get_set_ne _ (by decide),
    gprs_get_set_self, show evalX64Alu .xor u v = u ^^^ v from rfl] at h3
  have c3 := fun (t : State) h2 h3 => (c2 t h2 h3).next (n := 3) rfl
  refine ExecSteps.trans (X64StoreFault.K.movqGprFromXmm h3 rdx 5 _
    (c3 t3 h3.mem h3.pkru).append_left rfl) fun t4 h4 => ?_
  rw [hacc] at h4
  have c4 := fun (t : State) h2 h3 => (c3 t h2 h3).next (n := 5) rfl
  refine ExecSteps.trans (step_or64rr_zf prof t4 rcx rdx h4.tf
    (by rw [h4.rip]; exact (c4 t4 h4.mem h4.pkru).append_left)) fun t5 h5' => ?_
  obtain ⟨cf5, zf5, h5⟩ := X64OpSimWinGuard.is_of_stateAt h4 h5'.base
  have hz := h5'.flags
  rw [h4.gpr, gprs_get_set_self, gprs_get_set_ne _ (by decide), gprs_get_set_self] at hz
  rw [h4.rip, addr_add_add, h4.gpr, gprs_get_set_self, gprs_get_set_ne _ (by decide),
    gprs_get_set_self] at h5
  have c5 := fun (t : State) h2 h3 => (c4 t h2 h3).next (n := 3) rfl
  refine (X64StoreFault.K.movqXmmFromGpr h5 5 rcx _ (c5 t5 h5.mem h5.pkru) rfl).mono
    fun t6 h6 => ?_
  rw [gprs_get_set_self] at h6
  have hl : o + 5 + (mov64rm rax rax 0).length + 3 + 5 + 3 + 5 =
      o + (movqGprFromXmmBytes rcx 6 ++ (mov64rm rax rax 0 ++ (alu64rr .xor rcx rax ++
          (movqGprFromXmmBytes rdx 5 ++ (alu64rr .or rcx rdx ++
            movqXmmFromGprBytes 5 rcx))))).length := by
    simp only [List.length_append]
    rw [show (movqGprFromXmmBytes rcx 6).length = 5 from rfl,
      show (alu64rr .xor rcx rax).length = 3 from rfl,
      show (movqGprFromXmmBytes rdx 5).length = 5 from rfl,
      show (alu64rr .or rcx rdx).length = 3 from rfl,
      show (movqXmmFromGprBytes 5 rcx).length = 5 from rfl]
    omega
  rw [← hl]
  exact ⟨_, _, h5.zf.symm.trans hz, h6⟩

theorem right_run {u v : BitVec 64} (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1)
    (hrel : X64Boundary ms.1 st n) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (pkRight b) cb)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (hp : X86SpanPerm a.profile.feat ms.1 ⟨ms.1.cpu.gpr.get rax, 8⟩ .read)
    (hv : rd64 ms.1.proc.mm.mem (ms.1.cpu.gpr.get rax) = v) (hu : xmmLo ms.1 6 = u) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN a.machine k ms mt ∧
      MemInv ver cfg a.profile.feat env HL L top st mt.1 ∧ X64Boundary mt.1 st n ∧
      X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
        (x64RemapOff cb offs (pkRight b).bytes.size) mt.1 ∧
      Keep [rax, rcx, rdx] ms.1.cpu.gpr mt.1.cpu.gpr ∧
      xmmLo mt.1 5 = (u ^^^ v) ||| xmmLo ms.1 5 ∧
      mt.1.cpu.rflags.zf = ((u ^^^ v) ||| xmmLo ms.1 5 == 0) ∧
      (∀ y, y ≠ 5 → y ≠ 6 → xmmLo mt.1 y = xmmLo ms.1 y) := by
  generalize hacc : xmmLo ms.1 5 = acc
  have hb : (pkRight b).bytes = CodeBuf.pushBytes b.bytes ((movqGprFromXmmBytes rcx 6 ++
      (mov64rm rax rax 0 ++ (alu64rr .xor rcx rax ++ (movqGprFromXmmBytes rdx 5 ++
        (alu64rr .or rcx rdx ++ movqXmmFromGprBytes 5 rcx))))).map byteToU8) := by
    unfold pkRight
    dsimp only
    rw [emitMovqXmmFromGpr_bytes _ _ _ (by decide), emitAlu64rr_bytes,
      emitMovqGprFromXmm_bytes _ _ _ (by decide), emitAlu64rr_bytes, emitMov64rm_bytes,
      emitMovqGprFromXmm_bytes _ _ _ (by decide)]
    simp only [List.map_append, CodeBuf.pushBytes_append]
    rfl
  have hf : (pkRight b).fixups = b.fixups := by
    have f1 : ∀ c x r, (emitMovqXmmFromGpr c x r).fixups = c.fixups := fun _ _ _ => rfl
    have f2 : ∀ c r x, (emitMovqGprFromXmm c r x).fixups = c.fixups := fun _ _ _ => rfl
    have f3 : ∀ c op r q, (emitAlu64rr c op r q).fixups = c.fixups := fun _ _ _ _ => rfl
    have f4 : ∀ c r q d, (emitMov64rm c r q d).fixups = c.fixups := fun _ _ _ _ => rfl
    unfold pkRight
    dsimp only
    rw [f1, f3, f2, f3, f4, f2]
  obtain ⟨mt, hs, i1, i2, i3, i4, i5, -, -, i6⟩ := piece_run (k := 1 + (1 + (1 + (1 + (1 + 1)))))
    (Q := fun z => z = ((u ^^^ v) ||| acc == 0)) (G := rightGprs ms.1.cpu.gpr u v acc)
    (vec := X64StoreFault.vecSetXmmLo ms.1.cpu.vec 5 ((u ^^^ v) ||| acc)) hI hrel hw wf
    ext hb hf hat (rightGprs_keep _ _ _ _) (fun e o cf zf h hc => right_exec h hc hp hv hu hacc)
  refine ⟨_, mt, hs, i1, i2, i3, by rw [i4]; exact rightGprs_keep _ _ _ _, ?_, i6,
    fun y h5 _ => by unfold xmmLo; rw [i5, X64StoreFault.vecSetXmmLo_ne _ h5]⟩
  unfold xmmLo; rw [i5]; exact X64StoreFault.vecSetXmmLo_self _ _ _

end Rounds

#trjitt_verify_axioms init_run
#trjitt_verify_axioms left_run
#trjitt_verify_axioms right_run

end Trjitt.Backend.X64OpSimWinMacro
