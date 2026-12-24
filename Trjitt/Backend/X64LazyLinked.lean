import Trjitt.AxiomGate
import Trjitt.Backend.X64IndexedWinGuard
import Trjitt.Backend.TargetCfgSim
import Trjitt.Backend.X64Lazy

/-!
# Linked rel32 control transfers of a lazily emitted x86-64 image

`X64Lazy.runtime`, `X64Lazy.compactWithWorkers` and `X64Lazy.compileFunction` all leave
`E9`/`E8`/`0F 8x` instructions whose rel32 field is written by a link pass. The predicates
here state what a linked transfer at byte offset `off` of a mapped image must look like, in the
same style as `IndexedWinGuard.X64JccResolved`, and give the one-step `ZellicX86` rules for
them. The emission-side proofs produce these predicates; the simulation proofs consume them.
-/

namespace Trjitt.Backend.X64Lazy

open BitVec
open ZellicX86 ZellicX86.Decode
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64Proofs
open Trjitt.Backend.IndexedWinGuard

/-- A linked `JMP rel32` at byte offset `off` of `buf`, mapped at `base`, landing at `tgt`. -/
def X64JmpResolved (buf : ByteArray) (base : Addr) (feat : Features) (off : Nat) (tgt : Addr) :
    Prop :=
  ∃ d : Int32,
    CodeBuf.SliceAt buf off ((jmpRel32 d).map byteToU8) ∧
    Addr.add base (off + 5) + d.toBitVec.signExtend 64 = tgt ∧
    Addr.canonical feat.la57 tgt = true

/-- A linked `CALL rel32` at byte offset `off` of `buf`, mapped at `base`, entering `tgt`. -/
def X64CallResolved (buf : ByteArray) (base : Addr) (feat : Features) (off : Nat) (tgt : Addr) :
    Prop :=
  ∃ d : Int32,
    CodeBuf.SliceAt buf off ((callRel32 d).map byteToU8) ∧
    Addr.add base (off + 5) + d.toBitVec.signExtend 64 = tgt ∧
    Addr.canonical feat.la57 tgt = true

/-- `JMP rel32` leaves every flag but `RF` alone. -/
theorem step_jmpRel32_ac (prof : Profile) (s : State) (off : Int32)
    (htf : s.cpu.rflags.tf = false)
    (hcan : Addr.canonical prof.feat.la57 ((s.cpu.rip.add 5) + off.toBitVec.signExtend 64) = true)
    (hcode : BytesAt prof.feat s s.cpu.rip (jmpRel32 off)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' ((s.cpu.rip.add 5) + off.toBitVec.signExtend 64) s.cpu.gpr
        (fun f' => f' = { s.cpu.rflags with rf := false })) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_jmpRel32 prof.feat f off) ?_
  have hsext : BitVec.ofNat 64 (Decode.sext 32 64 off.toUInt32.toNat) = off.toBitVec.signExtend 64 := by
    simpa using decode_sext32_64_toNat off.toUInt32
  trjitt_x86_req
  simp only [hsext, hcan, ↓reduceIte]
  trjitt_x86_req
  exact ⟨_, rfl, ⟨⟨rfl, rfl, by simp [hsext], htf, rfl, rfl, rfl, rfl⟩, rfl⟩⟩

theorem step_x64JmpResolved_ac (prof : Profile) (s : State) (buf : ByteArray) (base : Addr)
    (off : Nat) (tgt : Addr)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (htf : s.cpu.rflags.tf = false)
    (hrip : s.cpu.rip = Addr.add base off)
    (hjmp : X64JmpResolved buf base prof.feat off tgt) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' tgt s.cpu.gpr (fun f' => f' = { s.cpu.rflags with rf := false })) := by
  obtain ⟨d, hsl, htgt, hcan⟩ := hjmp
  have hb : BytesAt prof.feat s s.cpu.rip (jmpRel32 d) := by
    rw [hrip]; exact bytesAt_of_sliceAt_x64 hload hsl
  have hst := step_jmpRel32_ac prof s d htf (by rw [hrip, addr_add_add, htgt]; exact hcan) hb
  refine hst.mono fun s' h => ?_
  simpa only [hrip, addr_add_add, htgt] using h

/-- A linked `CALL rel32` pushes the address of the next instruction and enters `tgt`. -/
theorem step_x64CallResolved (prof : Profile) (s : State) (buf : ByteArray) (base : Addr)
    (off : Nat) (tgt : Addr) (sp : HostSpan) (spOff : Nat)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hshstk : s.thread.shstk = none)
    (hperm : X86SpanPerm prof.feat s sp .write)
    (hsp_lo : 8 ≤ spOff) (hsp_hi : spOff ≤ sp.len)
    (hsp_eq : s.cpu.gpr.get rsp = Addr.add sp.base spOff)
    (hrip : s.cpu.rip = Addr.add base off)
    (hcall : X64CallResolved buf base prof.feat off tgt) :
    ExecSteps prof 1 s (fun s' =>
      s'.proc = (s.withMem (writeBytes s.proc.mm.mem (Addr.add sp.base (spOff - 8))
        (ZellicX86.toBytesLE (Addr.add base (off + 5)) 8))).proc ∧
      s'.thread = s.thread ∧
      s'.cpu.pkru = s.cpu.pkru ∧
      s'.cpu.rip = tgt ∧
      s'.cpu.rflags.tf = false ∧
      s'.cpu.rflags.ac = false ∧
      s'.cpu.gpr = s.cpu.gpr.set rsp (Addr.add sp.base (spOff - 8)) ∧
      s'.cpu.vec = s.cpu.vec) := by
  obtain ⟨d, hsl, htgt, hcan⟩ := hcall
  have hb : BytesAt prof.feat s s.cpu.rip (callRel32 d) := by
    rw [hrip]; exact bytesAt_of_sliceAt_x64 hload hsl
  have hst := X64Proofs.step_callRel32_thread prof s d sp spOff htf hac hshstk hperm hsp_lo hsp_hi
    hsp_eq (by rw [hrip, addr_add_add, htgt]; exact hcan) hb
  refine hst.mono fun s' h => ?_
  simpa only [hrip, addr_add_add, htgt] using h

#trjitt_verify_axioms step_jmpRel32_ac
#trjitt_verify_axioms step_x64JmpResolved_ac
#trjitt_verify_axioms step_x64CallResolved

end Trjitt.Backend.X64Lazy
