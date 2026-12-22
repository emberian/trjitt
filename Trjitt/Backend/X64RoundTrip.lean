import Trjitt.Backend.X64EntryExit

/-!
# Entry and exit of the x86-64 image, composed

The prologue's postcondition is an epilogue precondition, so entering the image and leaving it
through a clean-exit stub returns to the C caller with its stack pointer and callee-saved
registers, for every image, guest state and well-formed placement.
-/

namespace Trjitt.Backend.X64Adequacy

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs

/-- Execution of an `ExecReach` in the `HostMachine` of `X64Arch`. -/
theorem X64Arch.of_execReach (arch : X64Arch) {s : State} {P : State → Prop}
    (h : ExecReach arch.profile s P) (pos : Nat) :
    ∃ n t, StepN arch.machine n (s, pos) t ∧ P t.1 := by
  obtain ⟨n, t, i, hr, hp⟩ := h arch.oracle arch.quiet pos
  exact ⟨n, (t, i), (arch.steps_iff _ _ _).mpr hr, hp⟩

/-- Execution of `prologue_frameReady` in the `HostMachine` of `X64Arch`. -/
theorem prologue_stepN (arch : X64Arch) (a : X64Abi) (img : ByteArray) (b : CodeBuf)
    (refreshTgt : UInt32) (bias off refreshOff : Nat) (rel : Int32) (vm : VmState) (s : State)
    (pos : Nat)
    (hwf : AbiWf a) (hbias : bias < 2 ^ 31)
    (hemHead : EmittedAt b (prologueHead b) img off)
    (hcall : CodeBuf.SliceAt img (off + 41) ((callRel32 rel).map byteToU8))
    (hemTail : EmittedAt (emitCallFixup (prologueHead b) refreshTgt)
      (prologueTail (emitCallFixup (prologueHead b) refreshTgt) bias) img (off + 46))
    (hrel : a.codeBase.add (off + 46) + rel.toBitVec.signExtend 64 = a.codeBase.add refreshOff)
    (hroff : refreshOff < a.codeLen)
    (hrefresh : RefreshSpec arch.profile a img vm (a.codeBase.add refreshOff))
    (hpre : AbiEntryPre arch.profile a img off vm s) :
    ∃ n t, StepN arch.machine n (s, pos) t ∧
      FrameReady arch.profile a img vm bias
        (off + 46 + (prologueTailInsns bias).flatten.length) t.1 ∧
      OutsideStack a s.proc.mm.mem t.1.proc.mm.mem :=
  X64Arch.of_execReach arch
    (prologue_frameReady arch.profile a img b refreshTgt bias off refreshOff rel vm s hwf hbias
      hemHead hcall hemTail hrel hroff hrefresh hpre) pos

/-- A `FrameReady` state whose `eax` and `rcx` hold an exit code and the halt pc is an
    epilogue entry at the entry frame. -/
theorem FrameReady.toEpilogueEntry {prof : Profile} {a : X64Abi} {img : ByteArray}
    {vm : VmState} {bias entry : Nat} {s : State} (hwf : AbiWf a)
    (h : FrameReady prof a img vm bias entry s) (ec : ExitCode) (hexit : ExitWord ec ((s.cpu.gpr.get rax).setWidth 32))
    (hpc : s.cpu.gpr.get rcx = BitVec.ofNat 64 vm.pc) :
    EpilogueEntry prof a img ec vm (a.stackDepth - 264) s where
  env := h.env
  regs := h.regs
  cu := h.cu
  exit := hexit
  haltPc := hpc
  sp := h.sp
  spFits := by have := hwf.stackRoom; omega
  slotCtx := h.slotCtx
  slotR10 := h.slotR10
  slotEntry := h.slotEntry
  saved := h.saved

/-- What a clean-exit stub does before the shared epilogue: set `rax` and `rcx`, and jump to
    image offset `epi`. -/
def exitTo (a : X64Abi) (s : State) (epi : Nat) (code pc : BitVec 64) : State :=
  s.modCpu fun c => { c with rip := a.codeBase.add epi, gpr := (c.gpr.set rax code).set rcx pc }

theorem exitTo_gpr (a : X64Abi) (s : State) (epi : Nat) (code pc : BitVec 64) :
    (exitTo a s epi code pc).cpu.gpr = (s.cpu.gpr.set rax code).set rcx pc := rfl

theorem FrameReady.exitTo {prof : Profile} {a : X64Abi} {img : ByteArray} {vm : VmState}
    {bias entry : Nat} {s : State} (hwf : AbiWf a) (h : FrameReady prof a img vm bias entry s)
    (epi : Nat) :
    EpilogueEntry prof a img .ok vm (a.stackDepth - 264)
      (exitTo a s epi 0 (BitVec.ofNat 64 vm.pc)) where
  env := {
    imgFits := h.env.imgFits
    loaded := loadedX64_of_same_mem_pkru h.env.loaded rfl rfl
    noAlias := h.env.noAlias
    ctxR := x86_spanPerm_of_same_mem_pkru h.env.ctxR rfl rfl
    ctxW := x86_spanPerm_of_same_mem_pkru h.env.ctxW rfl rfl
    stackR := x86_spanPerm_of_same_mem_pkru h.env.stackR rfl rfl
    stackW := x86_spanPerm_of_same_mem_pkru h.env.stackW rfl rfl
    tf := h.env.tf
    ac := h.env.ac
    shstk := h.env.shstk }
  regs := fun i => by
    rw [exitTo_gpr, gprs_get_set_ne _ (hostReg_ne_rcx i).symm,
        gprs_get_set_ne _ (hostReg_ne_rax i).symm]
    exact h.regs i
  cu := by
    rw [exitTo_gpr, gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide)]
    exact h.cu
  exit := by
    rw [exitTo_gpr, gprs_get_set_ne _ (by decide), gprs_get_set_self]
    exact ⟨fun _ => rfl, fun he => by cases he⟩
  haltPc := by rw [exitTo_gpr, gprs_get_set_self]
  sp := by
    rw [exitTo_gpr, gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide)]
    exact h.sp
  spFits := by have := hwf.stackRoom; omega
  slotCtx := h.slotCtx
  slotR10 := h.slotR10
  slotEntry := h.slotEntry
  saved := h.saved

/-- **Entry and exit compose.** From any state satisfying the SysV entry contract, the prologue
    reaches a state from which a clean-exit stub followed by the 25 epilogue steps returns to
    the C caller in `HaltRel a .ok vm`, with `rsp` popped past the return address, `rip` at the
    return address read from the entry stack, and all six callee-saved registers at their entry
    values. -/
theorem entry_exit_roundtrip (prof : Profile) (a : X64Abi) (img : ByteArray) (b bE : CodeBuf)
    (refreshTgt : UInt32) (bias off refreshOff offE : Nat) (rel : Int32) (vm : VmState)
    (s : State)
    (hwf : AbiWf a) (hbias : bias < 2 ^ 31)
    (hemHead : EmittedAt b (prologueHead b) img off)
    (hcall : CodeBuf.SliceAt img (off + 41) ((callRel32 rel).map byteToU8))
    (hemTail : EmittedAt (emitCallFixup (prologueHead b) refreshTgt)
      (prologueTail (emitCallFixup (prologueHead b) refreshTgt) bias) img (off + 46))
    (hrel : a.codeBase.add (off + 46) + rel.toBitVec.signExtend 64 = a.codeBase.add refreshOff)
    (hroff : refreshOff < a.codeLen)
    (hrefresh : RefreshSpec prof a img vm (a.codeBase.add refreshOff))
    (hemEpi : EmittedAt bE (emitX64EpilogueCommon bE) img offE)
    (hpre : AbiEntryPre prof a img off vm s) :
    ExecReach prof s (fun s1 =>
      ExecSteps prof 25 (exitTo a s1 offE 0 (BitVec.ofNat 64 vm.pc)) (fun s2 =>
        HaltRel a .ok vm s2 ∧
        s2.cpu.rip = load64 s.proc.mm.mem (s.cpu.gpr.get rsp) ∧
        s2.cpu.gpr.get rsp = Addr.add (s.cpu.gpr.get rsp) 8 ∧
        s2.cpu.gpr.get rbx = s.cpu.gpr.get rbx ∧ s2.cpu.gpr.get rbp = s.cpu.gpr.get rbp ∧
        s2.cpu.gpr.get r12 = s.cpu.gpr.get r12 ∧ s2.cpu.gpr.get r13 = s.cpu.gpr.get r13 ∧
        s2.cpu.gpr.get r14 = s.cpu.gpr.get r14 ∧ s2.cpu.gpr.get r15 = s.cpu.gpr.get r15)) := by
  refine (prologue_frameReady prof a img b refreshTgt bias off refreshOff rel vm s hwf hbias
    hemHead hcall hemTail hrel hroff hrefresh hpre).mono fun s1 ⟨hfr, _⟩ => ?_
  refine (epilogue_haltRel prof a img bE offE .ok vm (a.stackDepth - 264) _ hwf hemEpi rfl
    (hfr.exitTo hwf offE)).mono fun s2 hh => ?_
  refine ⟨hh, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hh.rip, hpre.rsp, hpre.ret]
  · rw [hh.rsp, hpre.rsp]
  · rw [hh.rbx, hpre.rbx]
  · rw [hh.rbp, hpre.rbp]
  · rw [hh.r12, hpre.r12]
  · rw [hh.r13, hpre.r13]
  · rw [hh.r14, hpre.r14]
  · rw [hh.r15, hpre.r15]

/-! ## Inhabitation of the hypothesis bundles -/

/-- Guest regions of length zero: the memory `VerifiedTarget.abi_entry_nonvacuous` asks for. -/
theorem regionLens_canonicalEmpty (ver : Version) :
    RegionLens.ofMem (canonicalEmptyGuestMem ver) = .zero := rfl

/-- The entry state satisfies the entry contract for the canonical empty guest memory, under
    `AbiWf` alone. -/
theorem abiEntry_pre_of_empty (prof : Profile) (a : X64Abi) (img : ByteArray) (entryOff : Nat)
    (vm : VmState) (ver : Version) (hwf : AbiWf a) (hmem : vm.mem = canonicalEmptyGuestMem ver)
    (hsz : img.size < a.codeLen) :
    AbiEntryPre prof a img entryOff vm (abiEntry a img entryOff vm) :=
  abiEntry_pre prof a img entryOff vm hwf
    (placed_of_empty hwf (by rw [hmem]; exact regionLens_canonicalEmpty ver)) hsz

/-- A placement with the image at `0x100000`, the context at `0x200000`, a 4088-byte host
    stack ending at `0x300FF8`, and the guest region pointers at `0x400000`. -/
def sampleAbi : X64Abi where
  codeBase := 0x100000#64
  codeLen := 0x100000
  ctx := 0x200000#64
  stackBase := 0x300000#64
  stackDepth := 4088
  retAddr := 0x500000#64
  saved := ⟨0, 0, 0, 0, 0, 0⟩
  rodataPtr := 0x400000#64
  stackPtr := 0x400000#64
  heapPtr := 0x400000#64
  inputPtr := 0x400000#64
  syscallTramp := 0
  userData := 0

/-- `AbiWf` is satisfiable. -/
theorem sampleAbi_wf : AbiWf sampleAbi where
  codeAligned := by decide
  codePages := by decide
  codeReach := by decide
  stackAligned := by decide
  stackRoom := by decide
  retCanon := by decide
  placed := by
    refine ⟨fun i hi => ?_, fun i j hi hj hne => ?_⟩
    · have hi7 : i < 7 := hi
      have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (show _ < _; decide +revert)
    · have hi7 : i < 7 := hi
      have hj7 : j < 7 := hj
      have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      have hd : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact absurd rfl hne
        | (show _ ∨ _; decide +revert)

theorem abiWf_inhabited : ∃ a : X64Abi, AbiWf a := ⟨sampleAbi, sampleAbi_wf⟩

#trjitt_verify_axioms X64Arch.of_execReach
#trjitt_verify_axioms prologue_stepN
#trjitt_verify_axioms FrameReady.exitTo
#trjitt_verify_axioms entry_exit_roundtrip
#trjitt_verify_axioms abiEntry_pre_of_empty
#trjitt_verify_axioms sampleAbi_wf

end Trjitt.Backend.X64Adequacy
