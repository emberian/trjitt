import Trjitt.Backend.X64Adequacy

/-!
# The emitted x86-64 prologue and epilogue, for every image and guest state

`emitX64EpilogueCommon` reaches `HaltRel` from any state satisfying `EpilogueEntry`, and
`emitX64Prologue` reaches `FrameReady` from any state satisfying `AbiEntryPre`, both over the
unmodified `ZellicX86.step` and for every quiet oracle.
-/

namespace Trjitt.Backend.X64Adequacy

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs

/-! ## Single steps that keep the thread record and the alignment-check flag -/

/-- One instruction ran: `rip`, registers and memory are as given, and protection keys, the
    trap and alignment-check flags and the thread record are as before. -/
structure Next (s s' : State) (rip' : Addr) (gpr' : Gprs) (mem' : ZellicX86.Memory) : Prop where
  rip    : s'.cpu.rip = rip'
  gpr    : s'.cpu.gpr = gpr'
  mem    : s'.proc.mm.mem = mem'
  pkru   : s'.cpu.pkru = s.cpu.pkru
  tf     : s'.cpu.rflags.tf = false
  ac     : s'.cpu.rflags.ac = false
  thread : s'.thread = s.thread

private theorem checkAccess_rip_rf (feat : Features) (s : State) (sp : HostSpan)
    (acc : Access) (stack : Bool) (off n : Nat) (rip' : Addr) (rf' : Bool)
    (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm feat s sp acc)
    (hin : off + n ≤ sp.len) :
    checkAccess feat
      { proc := s.proc,
        cpu := { gpr := s.cpu.gpr, rip := rip',
                 rflags := { cf := s.cpu.rflags.cf, pf := s.cpu.rflags.pf, af := s.cpu.rflags.af,
                             zf := s.cpu.rflags.zf, sf := s.cpu.rflags.sf, tf := s.cpu.rflags.tf,
                             if_ := s.cpu.rflags.if_, df := s.cpu.rflags.df, of := s.cpu.rflags.of,
                             iopl := s.cpu.rflags.iopl, nt := s.cpu.rflags.nt, rf := rf',
                             vm := s.cpu.rflags.vm, ac := s.cpu.rflags.ac, vif := s.cpu.rflags.vif,
                             vip := s.cpu.rflags.vip, id := s.cpu.rflags.id },
                 seg := s.cpu.seg, x87 := s.cpu.x87, vec := s.cpu.vec, pkru := s.cpu.pkru },
        thread := s.thread }
      ⟨Addr.add sp.base off, stack⟩ acc n = Pure.pure none :=
  x86_checkAccess_of_spanPerm feat _ sp acc stack off n hac hperm hin

theorem next_mov64rr (prof : Profile) (s : State) (dst src : X64Reg)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov64rr dst src)) :
    ExecSteps prof 1 s (fun s' =>
      Next s s' (s.cpu.rip.add (mov64rr dst src).length)
        (s.cpu.gpr.set dst (s.cpu.gpr.get src)) s.proc.mm.mem) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov64rr prof.feat f dst src) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, ?_, rfl, rfl, htf, hac, rfl⟩⟩
  simp

theorem next_mov64ri (prof : Profile) (s : State) (dst : X64Reg) (imm : UInt64)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (Trjitt.Emit.X64Encoder.mov64ri dst imm)) :
    ExecSteps prof 1 s (fun s' =>
      Next s s' (s.cpu.rip.add (Trjitt.Emit.X64Encoder.mov64ri dst imm).length)
        (s.cpu.gpr.set dst imm.toBitVec) s.proc.mm.mem) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov64ri prof.feat f dst imm) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, ?_, rfl, rfl, htf, hac, rfl⟩⟩
  have himm : BitVec.ofNat 64 imm.toNat = imm.toBitVec := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt imm.toBitVec.isLt]
  simp [himm, setWidth_64_self]

theorem next_mov32rr (prof : Profile) (s : State) (dst src : X64Reg)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov32rr dst src)) :
    ExecSteps prof 1 s (fun s' =>
      Next s s' (s.cpu.rip.add (mov32rr dst src).length)
        (s.cpu.gpr.set dst (((s.cpu.gpr.get src).setWidth 32).setWidth 64)) s.proc.mm.mem) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov32rr prof.feat f dst src) ?_
  trjitt_x86_req
  exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, htf, hac, rfl⟩⟩

theorem next_alu64rr (prof : Profile) (s : State) (op : X64AluOp) (hop : op ≠ .cmp)
    (dst src : X64Reg) (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu64rr op dst src)) :
    ExecSteps prof 1 s (fun s' =>
      Next s s' (s.cpu.rip.add (alu64rr op dst src).length)
        (s.cpu.gpr.set dst (evalX64Alu op (s.cpu.gpr.get dst) (s.cpu.gpr.get src)))
        s.proc.mm.mem) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_alu64rr prof.feat f op dst src) ?_
  cases op with
  | cmp => exact absurd rfl hop
  | add | sub | and | or | xor =>
    simp only [X64AluOp.toMn, evalX64Alu]
    trjitt_x86_req
    refine ⟨_, rfl, ⟨rfl, ?_, rfl, rfl, by simp [Rflags.arith, htf], by simp [Rflags.arith, hac], rfl⟩⟩
    simp

theorem next_alu32rr (prof : Profile) (s : State) (op : X64AluOp) (hop : op ≠ .cmp)
    (dst src : X64Reg) (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu32rr op dst src)) :
    ExecSteps prof 1 s (fun s' =>
      Next s s' (s.cpu.rip.add (alu32rr op dst src).length)
        (s.cpu.gpr.set dst
          ((evalX64Alu op ((s.cpu.gpr.get dst).setWidth 32) ((s.cpu.gpr.get src).setWidth 32)).setWidth 64))
        s.proc.mm.mem) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_alu32rr prof.feat f op dst src) ?_
  cases op with
  | cmp => exact absurd rfl hop
  | add | sub | and | or | xor =>
    simp only [X64AluOp.toMn, evalX64Alu]
    trjitt_x86_req
    refine ⟨_, rfl, ⟨rfl, ?_, rfl, rfl, by simp [Rflags.arith, htf], by simp [Rflags.arith, hac], rfl⟩⟩
    simp

theorem next_alu64ri32 (prof : Profile) (s : State) (op : X64AluOp) (hop : op ≠ .cmp)
    (dst : X64Reg) (imm : Int32) (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu64ri32 op dst imm)) :
    ExecSteps prof 1 s (fun s' =>
      Next s s' (s.cpu.rip.add (alu64ri32 op dst imm).length)
        (s.cpu.gpr.set dst (evalX64Alu op (s.cpu.gpr.get dst) (imm.toBitVec.signExtend 64)))
        s.proc.mm.mem) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_alu64ri32 prof.feat f op dst imm) ?_
  have hsext := decode_sext32_64_toNat imm.toUInt32
  have heq : imm.toUInt32.toBitVec = imm.toBitVec := rfl
  cases op with
  | cmp => exact absurd rfl hop
  | add | sub | and | or | xor =>
    simp only [X64AluOp.toMn, evalX64Alu]
    trjitt_x86_req
    refine ⟨_, rfl, ⟨rfl, ?_, rfl, rfl, by simp [Rflags.arith, htf], by simp [Rflags.arith, hac], rfl⟩⟩
    simp [hsext]

theorem next_lea64Sib (prof : Profile) (s : State) (dst base idx : X64Reg)
    (scaleLog2 : Fin 4) (disp : Int32) (hidx_ne : idx ≠ rsp)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (lea64Sib dst base idx scaleLog2 disp)) :
    ExecSteps prof 1 s (fun s' =>
      Next s s' (s.cpu.rip.add (lea64Sib dst base idx scaleLog2 disp).length)
        (s.cpu.gpr.set dst
          (s.cpu.gpr.get base + s.cpu.gpr.get idx * BitVec.ofNat 64 (2 ^ scaleLog2.val) +
           disp.toBitVec.signExtend 64))
        s.proc.mm.mem) := by
  refine ExecSteps.one_of_bytesAt htf hcode
    (fun f => decode_lea64Sib prof.feat f dst base idx scaleLog2 disp hidx_ne) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.lea, effOffset]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, ?_, rfl, rfl, by simp [htf], by simp [hac], rfl⟩⟩
  simp [hsext]

/-- `MOV r64, [base + disp]` from a readable span. -/
theorem next_mov64rm (prof : Profile) (s : State) (dst base : X64Reg) (disp : Int32)
    (sp : HostSpan) (off : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .read)
    (hin : off + 8 ≤ sp.len)
    (hea : s.cpu.gpr.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov64rm dst base disp)) :
    ExecSteps prof 1 s (fun s' =>
      Next s s' (s.cpu.rip.add (mov64rm dst base disp).length)
        (s.cpu.gpr.set dst (load64 s.proc.mm.mem (Addr.add sp.base off))) s.proc.mm.mem) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov64rm prof.feat f dst base disp) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.mov, readOp, memRef, effOffset, Prog.read]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) = Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (64 / 8 : Nat) = 8 by decide,
      checkAccess_rip_rf prof.feat s sp .read _ off 8 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, ?_, rfl, rfl, htf, hac, rfl⟩⟩
  unfold load64
  simp

/-- `MOV [base + disp], r64` into a writable span. -/
theorem next_mov64mr (prof : Profile) (s : State) (base : X64Reg) (disp : Int32) (src : X64Reg)
    (sp : HostSpan) (off : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .write)
    (hin : off + 8 ≤ sp.len)
    (hea : s.cpu.gpr.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov64mr base disp src)) :
    ExecSteps prof 1 s (fun s' =>
      Next s s' (s.cpu.rip.add (mov64mr base disp src).length) s.cpu.gpr
        (writeBytes s.proc.mm.mem (Addr.add sp.base off) (toBytesLE (s.cpu.gpr.get src) 8))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov64mr prof.feat f base disp src) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.mov, readOp, writeOp, memRef, effOffset, Prog.write]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) = Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (64 / 8 : Nat) = 8 by decide,
      checkAccess_rip_rf prof.feat s sp .write _ off 8 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, by simp [State.withMem], rfl, htf, hac, rfl⟩⟩

/-- `MOV [base + disp], r32` into a writable span: the low four bytes of `src`. -/
theorem next_mov32mr (prof : Profile) (s : State) (base : X64Reg) (disp : Int32) (src : X64Reg)
    (sp : HostSpan) (off : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .write)
    (hin : off + 4 ≤ sp.len)
    (hea : s.cpu.gpr.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov32mr base disp src)) :
    ExecSteps prof 1 s (fun s' =>
      Next s s' (s.cpu.rip.add (mov32mr base disp src).length) s.cpu.gpr
        (writeBytes s.proc.mm.mem (Addr.add sp.base off)
          (toBytesLE ((s.cpu.gpr.get src).setWidth 32) 4))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov32mr prof.feat f base disp src) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.mov, readOp, writeOp, memRef, effOffset, Prog.write]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) = Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (32 / 8 : Nat) = 4 by decide,
      checkAccess_rip_rf prof.feat s sp .write _ off 4 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, by simp [State.withMem], rfl, htf, hac, rfl⟩⟩

/-- `PUSH r64` onto a writable span. -/
theorem next_push64 (prof : Profile) (s : State) (r : X64Reg)
    (sp : HostSpan) (spOff : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .write)
    (hsp_lo : 8 ≤ spOff) (hsp_hi : spOff ≤ sp.len)
    (hsp_eq : s.cpu.gpr.get rsp = Addr.add sp.base spOff)
    (hcode : BytesAt prof.feat s s.cpu.rip (Trjitt.Emit.X64Encoder.push64 r)) :
    ExecSteps prof 1 s (fun s' =>
      Next s s' (s.cpu.rip.add (Trjitt.Emit.X64Encoder.push64 r).length)
        (s.cpu.gpr.set rsp (Addr.add sp.base (spOff - 8)))
        (writeBytes s.proc.mm.mem (Addr.add sp.base (spOff - 8))
          (toBytesLE (s.cpu.gpr.get r) 8))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_push64 prof.feat f r) ?_
  have hsp_sub : Addr.add sp.base spOff - 8 = Addr.add sp.base (spOff - 8) := by
    simp only [Addr.add]
    have hsplit : spOff = (spOff - 8) + 8 := by omega
    conv => lhs; rw [hsplit, BitVec.ofNat_add, ← BitVec.add_assoc]
    simp [BitVec.add_sub_cancel]
  have h4 : (4 : ZellicX86.Reg) = rsp := rfl
  dsimp only [exec, Sem.push]
  simp only [Bool.false_eq_true, show ¬ ((64 : Nat) ≠ 64) by decide, ↓reduceIte, readOp,
             ZellicX86.push64, Prog.readReg, Prog.writeReg, Prog.write, done, Prog.bind,
             Bind.bind, Pure.pure, Prog.run, State.modCpu, regOf_val, setWidth_64_self,
             h4, hsp_eq, hsp_sub, show (64 / 8 : Nat) = 8 by decide]
  rw [checkAccess_rip_rf prof.feat s sp .write true (spOff - 8) 8 _ false hac hperm (by omega)]
  simp only [Pure.pure, Req.bind, State.withMem]
  exact ReqAll.pure ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, htf, hac, rfl⟩⟩

/-- `POP r64` (`r ≠ rsp`) from a readable span. -/
theorem next_pop64 (prof : Profile) (s : State) (r : X64Reg)
    (sp : HostSpan) (spOff : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .read)
    (hsp_hi : spOff + 8 ≤ sp.len)
    (hsp_eq : s.cpu.gpr.get rsp = Addr.add sp.base spOff)
    (hcode : BytesAt prof.feat s s.cpu.rip (Trjitt.Emit.X64Encoder.pop64 r)) :
    ExecSteps prof 1 s (fun s' =>
      Next s s' (s.cpu.rip.add (Trjitt.Emit.X64Encoder.pop64 r).length)
        ((s.cpu.gpr.set rsp (Addr.add sp.base (spOff + 8))).set r
          (load64 s.proc.mm.mem (Addr.add sp.base spOff)))
        s.proc.mm.mem) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_pop64 prof.feat f r) ?_
  have hsp_add : Addr.add sp.base spOff + 8 = Addr.add sp.base (spOff + 8) := by
    simp only [Addr.add, BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add spOff 8).symm
  have h4 : (4 : ZellicX86.Reg) = rsp := rfl
  dsimp only [exec, Sem.pop]
  simp only [Bool.false_eq_true, show ¬ ((64 : Nat) ≠ 64) by decide, ↓reduceIte, writeOp,
             ZellicX86.pop64, Prog.readReg, Prog.writeReg, Prog.read, done, Prog.bind,
             Bind.bind, Pure.pure, Prog.run, State.modCpu,
             h4, hsp_eq, show (64 / 8 : Nat) = 8 by decide]
  rw [checkAccess_rip_rf prof.feat s sp .read true spOff 8 _ false hac hperm hsp_hi]
  simp only [Pure.pure, Req.bind, hsp_add]
  refine ReqAll.pure ⟨_, rfl, ⟨rfl, ?_, rfl, rfl, htf, hac, rfl⟩⟩
  simp only [State.modCpu, regOf_val, setWidth_64_self, h4, hsp_eq, show (64 / 8 : Nat) = 8 by decide,
             load64]

/-- `CALL rel32` pushing its return address onto a writable span. -/
theorem next_callRel32 (prof : Profile) (s : State) (off : Int32)
    (sp : HostSpan) (spOff : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hshstk : s.thread.shstk = none)
    (hperm : X86SpanPerm prof.feat s sp .write)
    (hsp_lo : 8 ≤ spOff) (hsp_hi : spOff ≤ sp.len)
    (hsp_eq : s.cpu.gpr.get rsp = Addr.add sp.base spOff)
    (hcan : Addr.canonical prof.feat.la57 ((Addr.add s.cpu.rip 5) + off.toBitVec.signExtend 64) = true)
    (hcode : BytesAt prof.feat s s.cpu.rip (callRel32 off)) :
    ExecSteps prof 1 s (fun s' =>
      Next s s' ((Addr.add s.cpu.rip 5) + off.toBitVec.signExtend 64)
        (s.cpu.gpr.set rsp (Addr.add sp.base (spOff - 8)))
        (writeBytes s.proc.mm.mem (Addr.add sp.base (spOff - 8))
          (toBytesLE (Addr.add s.cpu.rip 5) 8))) :=
  (step_callRel32_thread prof s off sp spOff htf hac hshstk hperm hsp_lo hsp_hi hsp_eq hcan hcode).mono
    fun s' ⟨hproc, hthr, hpkru, hrip, htf', hac', hgpr, _⟩ =>
      ⟨hrip, hgpr, by rw [hproc]; rfl, hpkru, htf', hac', hthr⟩

#trjitt_verify_axioms next_mov64rr
#trjitt_verify_axioms next_mov32rr
#trjitt_verify_axioms next_alu64rr
#trjitt_verify_axioms next_alu32rr
#trjitt_verify_axioms next_alu64ri32
#trjitt_verify_axioms next_lea64Sib
#trjitt_verify_axioms next_mov64rm
#trjitt_verify_axioms next_mov64mr
#trjitt_verify_axioms next_mov32mr
#trjitt_verify_axioms next_push64
#trjitt_verify_axioms next_pop64
#trjitt_verify_axioms next_callRel32


/-! ## Placement facts and the activation invariant -/

theorem AbiWf.codeCanon {a : X64Abi} (h : AbiWf a) : a.codeSpan.canonicalLa48 := h.placed.canon 0
theorem AbiWf.ctxCanon {a : X64Abi} (h : AbiWf a) : a.ctxSpan.canonicalLa48 := h.placed.canon 1
theorem AbiWf.stackCanon {a : X64Abi} (h : AbiWf a) : a.stackSpan.canonicalLa48 := h.placed.canon 2
theorem AbiWf.ctx_code {a : X64Abi} (h : AbiWf a) : a.ctxSpan.disjoint a.codeSpan :=
  h.placed.disj 1 0 (by decide)
theorem AbiWf.stack_code {a : X64Abi} (h : AbiWf a) : a.stackSpan.disjoint a.codeSpan :=
  h.placed.disj 2 0 (by decide)
theorem AbiWf.ctx_stack {a : X64Abi} (h : AbiWf a) : a.ctxSpan.disjoint a.stackSpan :=
  h.placed.disj 1 2 (by decide)

theorem AbiWf.ctx_lt {a : X64Abi} (h : AbiWf a) : a.ctx.toNat + 2328 < 2 ^ 47 := h.ctxCanon
theorem AbiWf.stack_lt {a : X64Abi} (h : AbiWf a) :
    a.stackBase.toNat + (a.stackDepth + 8) < 2 ^ 47 := h.stackCanon
theorem AbiWf.ctx_stack_nat {a : X64Abi} (h : AbiWf a) :
    a.ctx.toNat + 2328 ≤ a.stackBase.toNat ∨ a.stackBase.toNat + (a.stackDepth + 8) ≤ a.ctx.toNat :=
  h.ctx_stack

theorem canonical_of_lt (la57 : Bool) (x : Addr) (h : x.toNat < 2 ^ 47) :
    Addr.canonical la57 x = true := by
  unfold Addr.canonical
  cases la57 with
  | false =>
    have htop : x >>> 47 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt h
    simp [htop]
  | true =>
    have htop : x >>> 56 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (by omega)
    simp [htop]

/-- An instruction that leaves memory alone keeps the activation invariant. -/
theorem HostEnv.next_same {prof : Profile} {a : X64Abi} {img : ByteArray} {s s' : State}
    {rip' : Addr} {gpr' : Gprs} (h : HostEnv prof a img s)
    (hn : Next s s' rip' gpr' s.proc.mm.mem) : HostEnv prof a img s' where
  imgFits := h.imgFits
  loaded := loadedX64_of_same_mem_pkru h.loaded hn.mem hn.pkru
  noAlias := by rw [hn.mem]; exact h.noAlias
  ctxR := x86_spanPerm_of_same_mem_pkru h.ctxR hn.mem hn.pkru
  ctxW := x86_spanPerm_of_same_mem_pkru h.ctxW hn.mem hn.pkru
  stackR := x86_spanPerm_of_same_mem_pkru h.stackR hn.mem hn.pkru
  stackW := x86_spanPerm_of_same_mem_pkru h.stackW hn.mem hn.pkru
  tf := hn.tf
  ac := hn.ac
  shstk := by rw [hn.thread]; exact h.shstk

theorem spanPerm_writeBytes {feat : Features} {s s' : State} {sp : HostSpan} {acc : Access}
    {x : Addr} {bs : List Byte} (hp : X86SpanPerm feat s sp acc)
    (hna : X86PrivNoAlias s.proc.mm.mem)
    (hmem : s'.proc.mm.mem = writeBytes s.proc.mm.mem x bs) (hpkru : s'.cpu.pkru = s.cpu.pkru) :
    X86SpanPerm feat s' sp acc := fun i hi =>
  ⟨(hp i hi).1, by
    rw [hmem, hpkru, x86_writeBytes_preserves_check s.proc.mm.mem feat s.cpu.pkru acc _ _ bs hna]
    exact (hp i hi).2⟩

/-- A store into the context or the host stack keeps the activation invariant. -/
theorem HostEnv.next_write {prof : Profile} {a : X64Abi} {img : ByteArray} {s s' : State}
    {rip' : Addr} {gpr' : Gprs} (hwf : AbiWf a) (h : HostEnv prof a img s)
    (sp : HostSpan) (hsp : sp = a.ctxSpan ∨ sp = a.stackSpan) (k : Nat) (bs : List Byte)
    (hin : k + bs.length ≤ sp.len)
    (hn : Next s s' rip' gpr' (writeBytes s.proc.mm.mem (Addr.add sp.base k) bs)) :
    HostEnv prof a img s' where
  imgFits := h.imgFits
  loaded := by
    have hcan : sp.canonicalLa48 := by
      rcases hsp with rfl | rfl
      · exact hwf.ctxCanon
      · exact hwf.stackCanon
    have hdis : sp.disjoint a.codeSpan := by
      rcases hsp with rfl | rfl
      · exact hwf.ctx_code
      · exact hwf.stack_code
    exact loadedX64_writeBytes_disjoint_span (targetSpan := sp) (codeSpan := a.codeSpan)
      hn.mem hn.pkru h.noAlias hcan hwf.codeCanon hdis hin h.imgFits h.loaded
  noAlias := by rw [hn.mem]; exact x86_writeBytes_preserves_noAlias _ _ _ h.noAlias
  ctxR := spanPerm_writeBytes h.ctxR h.noAlias hn.mem hn.pkru
  ctxW := spanPerm_writeBytes h.ctxW h.noAlias hn.mem hn.pkru
  stackR := spanPerm_writeBytes h.stackR h.noAlias hn.mem hn.pkru
  stackW := spanPerm_writeBytes h.stackW h.noAlias hn.mem hn.pkru
  tf := hn.tf
  ac := hn.ac
  shstk := by rw [hn.thread]; exact h.shstk

theorem HostEnv.ctxMapped {prof : Profile} {a : X64Abi} {img : ByteArray} {s : State}
    (h : HostEnv prof a img s) (i : Nat) (hi : i < 2328) :
    (s.proc.mm.mem.map (pageOf (a.ctx.add i))).isSome = true :=
  x86_mapped_of_check_none (h.ctxW i hi).2

theorem HostEnv.stackMapped {prof : Profile} {a : X64Abi} {img : ByteArray} {s : State}
    (h : HostEnv prof a img s) (i : Nat) (hi : i < a.stackDepth + 8) :
    (s.proc.mm.mem.map (pageOf (a.stackBase.add i))).isSome = true :=
  x86_mapped_of_check_none (h.stackW i hi).2

/-- `base + off + sext(disp)` for a displacement that is the natural number `k`. -/
theorem addr_add_sext (x : Addr) (o : Nat) (d : Int32) (k : Nat)
    (hd : d.toBitVec.signExtend 64 = BitVec.ofNat 64 k) :
    Addr.add x o + d.toBitVec.signExtend 64 = Addr.add x (o + k) := by
  rw [hd]; exact addr_add_add x o k

theorem addr_add_sub (x : Addr) (o k : Nat) (hk : k ≤ o) :
    Addr.add x o - BitVec.ofNat 64 k = Addr.add x (o - k) := by
  simp only [Addr.add]
  have hsplit : o = (o - k) + k := by omega
  conv => lhs; rw [hsplit, BitVec.ofNat_add, ← BitVec.add_assoc]
  simp [BitVec.add_sub_cancel]

/-! ## Instruction slices of an image -/

/-- Consecutive instruction encodings in `img` from offset `off`. -/
def SlicesAt (img : ByteArray) : Nat → List (List Byte) → Prop
  | _, [] => True
  | off, x :: xs => CodeBuf.SliceAt img off (x.map byteToU8) ∧ SlicesAt img (off + x.length) xs

theorem slicesAt_of_flatten (img : ByteArray) (xs : List (List Byte)) (off : Nat)
    (h : CodeBuf.SliceAt img off (xs.flatten.map byteToU8)) : SlicesAt img off xs := by
  induction xs generalizing off with
  | nil => trivial
  | cons x xs ih =>
    rw [List.flatten_cons, List.map_append] at h
    refine ⟨h.append_left, ih _ ?_⟩
    have h2 := h.append_right
    rwa [List.length_map] at h2

theorem emitMov32mr_bytes (b : CodeBuf) (base : X64Reg) (disp : Int32) (src : X64Reg) :
    (emitMov32mr b base disp src).bytes =
      CodeBuf.pushBytes b.bytes ((mov32mr base disp src).map byteToU8) := by
  simp only [emitMov32mr, mov32mr, pushRexOpt_eq, pushMemRM_eq, ← pushByteList_eq_pushBytes,
             pushByteList_append, pushByteList, byteToU8]; rfl

/-- The 25 instructions of `emitX64EpilogueCommon`, as the encoder lists them. -/
def epilogueInsns : List (List Byte) :=
  [ mov64rm rdx rsp frameOffCtx,
    mov64mr rdx 0 rbx, mov64mr rdx 8 rdi, mov64mr rdx 16 rsi, mov64mr rdx 24 r8,
    mov64mr rdx 32 r9, mov64mr rdx 40 r10, mov64mr rdx 48 r11, mov64mr rdx 56 r12,
    mov64mr rdx 64 r13, mov64mr rdx 72 r14,
    mov64rm r8 rsp frameOffGuestR10,
    mov64mr rdx 80 r8, mov64mr rdx ctxOffCu r15, mov32mr rdx ctxOffExitCode rax,
    mov64mr rdx ctxOffHaltPc rcx,
    mov64rm rsp rsp frameOffEntryRsp, alu64ri32 .add rsp entryFrameBytes,
    Trjitt.Emit.X64Encoder.pop64 r15, Trjitt.Emit.X64Encoder.pop64 r14,
    Trjitt.Emit.X64Encoder.pop64 r13, Trjitt.Emit.X64Encoder.pop64 r12,
    Trjitt.Emit.X64Encoder.pop64 rbp, Trjitt.Emit.X64Encoder.pop64 rbx,
    Trjitt.Emit.X64Encoder.ret ]

/-- `emitX64EpilogueCommon` appends exactly `epilogueInsns`. -/
theorem emitX64EpilogueCommon_bytes (b : CodeBuf) :
    (emitX64EpilogueCommon b).bytes =
      CodeBuf.pushBytes b.bytes (epilogueInsns.flatten.map byteToU8) := by
  simp only [emitX64EpilogueCommon, epilogueInsns, emitMov64rm_bytes, emitMov64mr_bytes,
    emitMov32mr_bytes, emitAlu64ri32_bytes, emitPop64_bytes, emitRet_bytes,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append,
    CodeBuf.pushBytes_append]

/-! ## Invariant-carrying steps -/

/-- An activation state at image offset `off` with registers `G` and memory satisfying `M`. -/
structure Inv (prof : Profile) (a : X64Abi) (img : ByteArray) (M : ZellicX86.Memory → Prop)
    (G : Gprs) (off : Nat) (s : State) : Prop where
  env : HostEnv prof a img s
  rip : s.cpu.rip = a.codeBase.add off
  gpr : s.cpu.gpr = G
  mem : M s.proc.mm.mem

section InvSteps

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {M : ZellicX86.Memory → Prop}
  {G : Gprs} {off : Nat} {s : State}

theorem Inv.code (h : Inv prof a img M G off s) {bs : List Byte}
    (hs : CodeBuf.SliceAt img off (bs.map byteToU8)) : BytesAt prof.feat s s.cpu.rip bs := by
  rw [h.rip]; exact bytesAt_of_sliceAt_x64 h.env.loaded hs

/-- A register-only instruction. -/
theorem Inv.reg (h : Inv prof a img M G off s) {L : Nat} {G' : Gprs} {s' : State}
    (hn : Next s s' (s.cpu.rip.add L) G' s.proc.mm.mem) :
    Inv prof a img M G' (off + L) s' :=
  ⟨h.env.next_same hn, by rw [hn.rip, h.rip, addr_add_add], hn.gpr, by rw [hn.mem]; exact h.mem⟩

/-- `mov dst, [rsp + disp]` from the host stack. -/
theorem Inv.loadStack (h : Inv prof a img M G off s) (dst : X64Reg) (disp : Int32) (o : Nat)
    (v : BitVec 64) (hv : ∀ m, M m → load64 m (a.stackBase.add o) = v)
    (hs : CodeBuf.SliceAt img off ((mov64rm dst rsp disp).map byteToU8))
    (hea : G.get rsp + disp.toBitVec.signExtend 64 = a.stackBase.add o)
    (ho : o + 8 ≤ a.stackDepth + 8) :
    ExecSteps prof 1 s (Inv prof a img M (G.set dst v) (off + (mov64rm dst rsp disp).length)) := by
  have hc := h.code hs
  obtain ⟨henv, hrip, rfl, hmem⟩ := h
  refine (next_mov64rm prof s dst rsp disp a.stackSpan o henv.tf henv.ac henv.stackR ho hea hc).mono
    fun s' hn => ?_
  have hg : s'.cpu.gpr = s.cpu.gpr.set dst v := by
    rw [hn.gpr]; exact congrArg _ (hv _ hmem)
  exact ⟨henv.next_same hn, by rw [hn.rip, hrip, addr_add_add], hg, by rw [hn.mem]; exact hmem⟩

/-- `mov dst, [base + disp]` from the context. -/
theorem Inv.loadCtx (h : Inv prof a img M G off s) (dst base : X64Reg) (disp : Int32) (o : Nat)
    (v : BitVec 64) (hv : ∀ m, M m → load64 m (a.ctx.add o) = v)
    (hs : CodeBuf.SliceAt img off ((mov64rm dst base disp).map byteToU8))
    (hea : G.get base + disp.toBitVec.signExtend 64 = a.ctx.add o)
    (ho : o + 8 ≤ 2328) :
    ExecSteps prof 1 s (Inv prof a img M (G.set dst v) (off + (mov64rm dst base disp).length)) := by
  have hc := h.code hs
  obtain ⟨henv, hrip, rfl, hmem⟩ := h
  refine (next_mov64rm prof s dst base disp a.ctxSpan o henv.tf henv.ac henv.ctxR ho hea hc).mono
    fun s' hn => ?_
  have hg : s'.cpu.gpr = s.cpu.gpr.set dst v := by
    rw [hn.gpr]; exact congrArg _ (hv _ hmem)
  exact ⟨henv.next_same hn, by rw [hn.rip, hrip, addr_add_add], hg, by rw [hn.mem]; exact hmem⟩

/-- `mov [base + disp], src` into the context. -/
theorem Inv.storeCtx (hwf : AbiWf a) (h : Inv prof a img M G off s) (base : X64Reg) (disp : Int32)
    (src : X64Reg) (o : Nat) (M' : ZellicX86.Memory → Prop)
    (hM : ∀ m, M m → X86PrivNoAlias m →
      (∀ i, i < 2328 → (m.map (pageOf (a.ctx.add i))).isSome = true) →
      M' (writeBytes m (a.ctx.add o) (toBytesLE (G.get src) 8)))
    (hs : CodeBuf.SliceAt img off ((mov64mr base disp src).map byteToU8))
    (hea : G.get base + disp.toBitVec.signExtend 64 = a.ctx.add o)
    (ho : o + 8 ≤ 2328) :
    ExecSteps prof 1 s (Inv prof a img M' G (off + (mov64mr base disp src).length)) := by
  have hc := h.code hs
  obtain ⟨henv, hrip, rfl, hmem⟩ := h
  refine (next_mov64mr prof s base disp src a.ctxSpan o henv.tf henv.ac henv.ctxW ho hea hc).mono
    fun s' hn => ?_
  exact ⟨henv.next_write hwf a.ctxSpan (Or.inl rfl) o _
           (by rw [zellicX86_toBytesLE_length]; exact ho) hn,
         by rw [hn.rip, hrip, addr_add_add], hn.gpr,
         by rw [hn.mem]; exact hM _ hmem henv.noAlias henv.ctxMapped⟩

/-- `mov [rsp + disp], src` into the host stack. -/
theorem Inv.storeStack (hwf : AbiWf a) (h : Inv prof a img M G off s) (disp : Int32)
    (src : X64Reg) (o : Nat) (M' : ZellicX86.Memory → Prop)
    (hM : ∀ m, M m → X86PrivNoAlias m →
      (∀ i, i < a.stackDepth + 8 → (m.map (pageOf (a.stackBase.add i))).isSome = true) →
      M' (writeBytes m (a.stackBase.add o) (toBytesLE (G.get src) 8)))
    (hs : CodeBuf.SliceAt img off ((mov64mr rsp disp src).map byteToU8))
    (hea : G.get rsp + disp.toBitVec.signExtend 64 = a.stackBase.add o)
    (ho : o + 8 ≤ a.stackDepth + 8) :
    ExecSteps prof 1 s (Inv prof a img M' G (off + (mov64mr rsp disp src).length)) := by
  have hc := h.code hs
  obtain ⟨henv, hrip, rfl, hmem⟩ := h
  refine (next_mov64mr prof s rsp disp src a.stackSpan o henv.tf henv.ac henv.stackW ho hea hc).mono
    fun s' hn => ?_
  exact ⟨henv.next_write hwf a.stackSpan (Or.inr rfl) o _
           (by rw [zellicX86_toBytesLE_length]; exact ho) hn,
         by rw [hn.rip, hrip, addr_add_add], hn.gpr,
         by rw [hn.mem]; exact hM _ hmem henv.noAlias henv.stackMapped⟩

/-- `push r` onto the host stack. -/
theorem Inv.push (hwf : AbiWf a) (h : Inv prof a img M G off s) (r : X64Reg) (o : Nat)
    (M' : ZellicX86.Memory → Prop)
    (hM : ∀ m, M m → X86PrivNoAlias m →
      (∀ i, i < a.stackDepth + 8 → (m.map (pageOf (a.stackBase.add i))).isSome = true) →
      M' (writeBytes m (a.stackBase.add (o - 8)) (toBytesLE (G.get r) 8)))
    (hs : CodeBuf.SliceAt img off ((Trjitt.Emit.X64Encoder.push64 r).map byteToU8))
    (hrsp : G.get rsp = a.stackBase.add o) (hlo : 8 ≤ o) (hhi : o ≤ a.stackDepth + 8) :
    ExecSteps prof 1 s (Inv prof a img M' (G.set rsp (a.stackBase.add (o - 8)))
      (off + (Trjitt.Emit.X64Encoder.push64 r).length)) := by
  have hc := h.code hs
  obtain ⟨henv, hrip, rfl, hmem⟩ := h
  refine (next_push64 prof s r a.stackSpan o henv.tf henv.ac henv.stackW hlo hhi hrsp hc).mono
    fun s' hn => ?_
  exact ⟨henv.next_write hwf a.stackSpan (Or.inr rfl) (o - 8) _
           (by rw [zellicX86_toBytesLE_length]; show o - 8 + 8 ≤ a.stackDepth + 8; omega) hn,
         by rw [hn.rip, hrip, addr_add_add], hn.gpr,
         by rw [hn.mem]; exact hM _ hmem henv.noAlias henv.stackMapped⟩

/-- `pop r` from the host stack. -/
theorem Inv.pop (h : Inv prof a img M G off s) (r : X64Reg) (o : Nat) (v : BitVec 64)
    (hv : ∀ m, M m → load64 m (a.stackBase.add o) = v)
    (hs : CodeBuf.SliceAt img off ((Trjitt.Emit.X64Encoder.pop64 r).map byteToU8))
    (hrsp : G.get rsp = a.stackBase.add o) (ho : o + 8 ≤ a.stackDepth + 8) :
    ExecSteps prof 1 s (Inv prof a img M ((G.set rsp (a.stackBase.add (o + 8))).set r v)
      (off + (Trjitt.Emit.X64Encoder.pop64 r).length)) := by
  have hc := h.code hs
  obtain ⟨henv, hrip, rfl, hmem⟩ := h
  refine (next_pop64 prof s r a.stackSpan o henv.tf henv.ac henv.stackR ho hrsp hc).mono
    fun s' hn => ?_
  have hg : s'.cpu.gpr = (s.cpu.gpr.set rsp (a.stackBase.add (o + 8))).set r v := by
    rw [hn.gpr]; exact congrArg _ (hv _ hmem)
  exact ⟨henv.next_same hn, by rw [hn.rip, hrip, addr_add_add], hg, by rw [hn.mem]; exact hmem⟩

/-- `add/sub dst, imm` with the result named. -/
theorem Inv.alu64ri32 (h : Inv prof a img M G off s) (op : X64AluOp) (hop : op ≠ .cmp)
    (dst : X64Reg) (imm : Int32) (v : BitVec 64)
    (hv : evalX64Alu op (G.get dst) (imm.toBitVec.signExtend 64) = v)
    (hs : CodeBuf.SliceAt img off ((alu64ri32 op dst imm).map byteToU8)) :
    ExecSteps prof 1 s (Inv prof a img M (G.set dst v) (off + (alu64ri32 op dst imm).length)) := by
  have hc := h.code hs
  obtain ⟨henv, hrip, rfl, hmem⟩ := h
  refine (next_alu64ri32 prof s op hop dst imm henv.tf henv.ac hc).mono fun s' hn => ?_
  have hg : s'.cpu.gpr = s.cpu.gpr.set dst v := by rw [hn.gpr, hv]
  exact ⟨henv.next_same hn, by rw [hn.rip, hrip, addr_add_add], hg, by rw [hn.mem]; exact hmem⟩

end InvSteps

/-! ## Epilogue -/

/-- The six saved registers and the return address above the entry frame, as the prologue
    left them. -/
structure SavedFrame (a : X64Abi) (m : ZellicX86.Memory) : Prop where
  r15 : load64 m (a.stackBase.add (a.stackDepth - 48)) = a.saved.r15
  r14 : load64 m (a.stackBase.add (a.stackDepth - 40)) = a.saved.r14
  r13 : load64 m (a.stackBase.add (a.stackDepth - 32)) = a.saved.r13
  r12 : load64 m (a.stackBase.add (a.stackDepth - 24)) = a.saved.r12
  rbp : load64 m (a.stackBase.add (a.stackDepth - 16)) = a.saved.rbp
  rbx : load64 m (a.stackBase.add (a.stackDepth - 8)) = a.saved.rbx
  ret : load64 m (a.stackBase.add a.stackDepth) = a.retAddr

/-- What holds at the first instruction of `emitX64EpilogueCommon`: exit code in `eax`, halt pc
    in `rcx`, meter in `r15`, guest `r0..r9` in their host registers, `rsp` at a frame header
    `spOff` bytes above `stackBase` (any call depth) whose slots hold the context pointer, guest
    `r10` and the entry `rsp`, and the saved registers above the entry frame. -/
structure EpilogueEntry (prof : Profile) (a : X64Abi) (img : ByteArray) (ec : ExitCode)
    (vm : VmState) (spOff : Nat) (s : State) : Prop where
  env       : HostEnv prof a img s
  regs      : ∀ i : Fin 10, s.cpu.gpr.get (hostReg i) = (vm.getReg i.val.toUInt8).toBitVec
  cu        : s.cpu.gpr.get r15 = vm.cu.toBitVec
  exit      : ExitWord ec ((s.cpu.gpr.get rax).setWidth 32)
  haltPc    : s.cpu.gpr.get rcx = BitVec.ofNat 64 vm.pc
  sp        : s.cpu.gpr.get rsp = a.stackBase.add spOff
  spFits    : spOff + 56 ≤ a.stackDepth + 8
  slotCtx   : load64 s.proc.mm.mem (a.stackBase.add (spOff + 8)) = a.ctx
  slotR10   : load64 s.proc.mm.mem (a.stackBase.add (spOff + 32)) = (vm.getReg 10).toBitVec
  slotEntry : load64 s.proc.mm.mem (a.stackBase.add (spOff + 48)) = a.frameBase
  saved     : SavedFrame a s.proc.mm.mem

/-- The words the epilogue stores at `ctx + 8k`: `r0..r10`, then the meter. -/
def finalWord (vm : VmState) (k : Nat) : BitVec 64 :=
  if k < 11 then (vm.getReg k.toUInt8).toBitVec else vm.cu.toBitVec

/-- The first `n` context words hold `W`. -/
def CtxWords (a : X64Abi) (m : ZellicX86.Memory) (n : Nat) (W : Nat → BitVec 64) : Prop :=
  ∀ i, i < n → load64 m (a.ctx.add (8 * i)) = W i

/-- From `m0` to `m` only the context words the epilogue stores changed: `r0..r10`, the meter and the exit code
    (`+0 .. +104`), and the halt pc (`+192 .. +200`). -/
def CtxOnly (a : X64Abi) (m0 m : ZellicX86.Memory) : Prop :=
  ∀ x : Addr, ¬ (a.ctx.toNat ≤ x.toNat ∧ x.toNat < a.ctx.toNat + 104) →
    ¬ (a.ctx.toNat + 192 ≤ x.toNat ∧ x.toNat < a.ctx.toNat + 200) → m.readByte x = m0.readByte x

/-- The host stack is as it was. -/
theorem CtxOnly.load {a : X64Abi} {m0 m : ZellicX86.Memory} (hwf : AbiWf a) (h : CtxOnly a m0 m) (o : Nat)
    (ho : o + 8 ≤ a.stackDepth + 8) :
    load64 m (a.stackBase.add o) = load64 m0 (a.stackBase.add o) := by
  have h1 := hwf.stack_lt
  have h2 := hwf.ctx_stack_nat
  refine load64_congr fun k hk => ?_
  rw [addr_add_add]
  have e : (a.stackBase.add (o + k)).toNat = a.stackBase.toNat + (o + k) := addr_add_toNat _ _ (by omega)
  exact h _ (by omega) (by omega)

theorem CtxOnly.write {a : X64Abi} {m0 m : ZellicX86.Memory} (hwf : AbiWf a)
    (h : CtxOnly a m0 m) (hna : X86PrivNoAlias m) (d : Nat) (bs : List Byte)
    (hd : d + bs.length ≤ 104 ∨ 192 ≤ d ∧ d + bs.length ≤ 200) : CtxOnly a m0 (writeBytes m (a.ctx.add d) bs) := by
  intro x h1 h2
  have hb := hwf.ctx_lt
  refine (x86_readByte_writeBytes_other m _ x bs hna fun i hi hx => ?_).trans (h x h1 h2)
  rw [addr_add_add] at hx
  have e := congrArg BitVec.toNat hx
  rw [addr_add_toNat _ _ (by omega)] at e
  omega

theorem CtxWords.store {a : X64Abi} {m : ZellicX86.Memory} {n : Nat} {W : Nat → BitVec 64}
    (hwf : AbiWf a) (h : CtxWords a m n W) (hna : X86PrivNoAlias m)
    (hmap : ∀ i, i < 2328 → (m.map (pageOf (a.ctx.add i))).isSome = true)
    (hn : n < 35) (v : BitVec 64) (hv : v = W n) :
    CtxWords a (writeBytes m (a.ctx.add (8 * n)) (toBytesLE v 8)) (n + 1) W := by
  have hb := hwf.ctx_lt
  intro i hi
  by_cases hin : i = n
  · subst hin
    rw [load64_write64_same m _ v hna (by rw [addr_add_toNat _ _ (by omega)]; omega)
      (fun k hk => by rw [addr_add_add]; exact hmap _ (by omega))]
    exact hv
  · rw [load64_writeBytes_disjoint m _ _ _ hna (by rw [addr_add_toNat _ _ (by omega)]; omega)
      (by rw [zellicX86_toBytesLE_length, addr_add_toNat _ _ (by omega)]; omega)
      (by rw [zellicX86_toBytesLE_length, addr_add_toNat _ _ (by omega),
              addr_add_toNat _ _ (by omega)]; omega)]
    exact h i (by omega)

theorem CtxWords.write_above {a : X64Abi} {m : ZellicX86.Memory} {n : Nat} {W : Nat → BitVec 64}
    (hwf : AbiWf a) (h : CtxWords a m n W) (hna : X86PrivNoAlias m) (d : Nat) (bs : List Byte)
    (hlo : 8 * n ≤ d) (hhi : d + bs.length ≤ 2328) :
    CtxWords a (writeBytes m (a.ctx.add d) bs) n W := by
  have hb := hwf.ctx_lt
  intro i hi
  rw [load64_writeBytes_disjoint m _ _ _ hna (by rw [addr_add_toNat _ _ (by omega)]; omega)
    (by rw [addr_add_toNat _ _ (by omega)]; omega)
    (by rw [addr_add_toNat _ _ (by omega), addr_add_toNat _ _ (by omega)]; omega)]
  exact h i hi

/-- Memory while the epilogue stores the context: `n` words written, everything else as at entry. -/
def EpiMem (a : X64Abi) (m0 : ZellicX86.Memory) (W : Nat → BitVec 64) (n : Nat)
    (m : ZellicX86.Memory) : Prop :=
  CtxWords a m n W ∧ CtxOnly a m0 m

theorem EpiMem.storeWord {a : X64Abi} {m0 : ZellicX86.Memory} {W : Nat → BitVec 64} {n : Nat}
    (hwf : AbiWf a) (hn : n < 13) (v : BitVec 64) (hv : v = W n) (m : ZellicX86.Memory)
    (h : EpiMem a m0 W n m) (hna : X86PrivNoAlias m)
    (hmap : ∀ i, i < 2328 → (m.map (pageOf (a.ctx.add i))).isSome = true) :
    EpiMem a m0 W (n + 1) (writeBytes m (a.ctx.add (8 * n)) (toBytesLE v 8)) :=
  ⟨h.1.store hwf hna hmap (by omega) v hv,
   h.2.write hwf hna (8 * n) _ (by rw [zellicX86_toBytesLE_length]; omega)⟩

#trjitt_verify_axioms HostEnv.next_same
#trjitt_verify_axioms HostEnv.next_write
#trjitt_verify_axioms slicesAt_of_flatten
#trjitt_verify_axioms emitMov32mr_bytes
#trjitt_verify_axioms emitX64EpilogueCommon_bytes
#trjitt_verify_axioms Inv.loadStack
#trjitt_verify_axioms Inv.loadCtx
#trjitt_verify_axioms Inv.storeCtx
#trjitt_verify_axioms Inv.storeStack
#trjitt_verify_axioms Inv.push
#trjitt_verify_axioms Inv.pop
#trjitt_verify_axioms Inv.alu64ri32
#trjitt_verify_axioms CtxWords.store


theorem finalWord_lt (vm : VmState) {k : Nat} (hk : k < 11) :
    finalWord vm k = (vm.getReg k.toUInt8).toBitVec := by
  unfold finalWord; rw [ite_eq_left hk]

theorem finalWord_cu (vm : VmState) : finalWord vm 11 = vm.cu.toBitVec := by
  unfold finalWord; rw [ite_eq_right (by decide)]

theorem ctx_ea (x : Addr) (d : Int32) (o : Nat)
    (hd : d.toBitVec.signExtend 64 = BitVec.ofNat 64 o) :
    x + d.toBitVec.signExtend 64 = Addr.add x o := by
  rw [hd]; rfl

/-- `mov [base + disp], src32` into the context. -/
theorem Inv.storeCtx32 {prof : Profile} {a : X64Abi} {img : ByteArray}
    {M : ZellicX86.Memory → Prop} {G : Gprs} {off : Nat} {s : State}
    (hwf : AbiWf a) (h : Inv prof a img M G off s) (base : X64Reg) (disp : Int32)
    (src : X64Reg) (o : Nat) (M' : ZellicX86.Memory → Prop)
    (hM : ∀ m, M m → X86PrivNoAlias m →
      (∀ i, i < 2328 → (m.map (pageOf (a.ctx.add i))).isSome = true) →
      M' (writeBytes m (a.ctx.add o) (toBytesLE ((G.get src).setWidth 32) 4)))
    (hs : CodeBuf.SliceAt img off ((mov32mr base disp src).map byteToU8))
    (hea : G.get base + disp.toBitVec.signExtend 64 = a.ctx.add o)
    (ho : o + 4 ≤ 2328) :
    ExecSteps prof 1 s (Inv prof a img M' G (off + (mov32mr base disp src).length)) := by
  have hc := h.code hs
  obtain ⟨henv, hrip, rfl, hmem⟩ := h
  refine (next_mov32mr prof s base disp src a.ctxSpan o henv.tf henv.ac henv.ctxW ho hea hc).mono
    fun s' hn => ?_
  exact ⟨henv.next_write hwf a.ctxSpan (Or.inl rfl) o _
           (by rw [zellicX86_toBytesLE_length]; exact ho) hn,
         by rw [hn.rip, hrip, addr_add_add], hn.gpr,
         by rw [hn.mem]; exact hM _ hmem henv.noAlias henv.ctxMapped⟩

/-- Memory once the exit code is stored. -/
def EpiExit (a : X64Abi) (m0 : ZellicX86.Memory) (W : Nat → BitVec 64) (e : BitVec 32)
    (m : ZellicX86.Memory) : Prop :=
  CtxWords a m 12 W ∧ CtxOnly a m0 m ∧ load32 m (a.ctx.add 96) = e

/-- Memory once the halt pc is stored: the epilogue writes nothing after this. -/
def EpiDone (a : X64Abi) (m0 : ZellicX86.Memory) (W : Nat → BitVec 64) (e : BitVec 32)
    (v : BitVec 64) (m : ZellicX86.Memory) : Prop :=
  CtxWords a m 12 W ∧ CtxOnly a m0 m ∧ load32 m (a.ctx.add 96) = e ∧
  load64 m (a.ctx.add 192) = v

theorem EpiMem.storeExit {a : X64Abi} {m0 : ZellicX86.Memory} {W : Nat → BitVec 64}
    (hwf : AbiWf a) (e : BitVec 32) (m : ZellicX86.Memory)
    (h : EpiMem a m0 W 12 m) (hna : X86PrivNoAlias m)
    (hmap : ∀ i, i < 2328 → (m.map (pageOf (a.ctx.add i))).isSome = true) :
    EpiExit a m0 W e (writeBytes m (a.ctx.add 96) (toBytesLE e 4)) := by
  have hb := hwf.ctx_lt
  refine ⟨h.1.write_above hwf hna 96 _ (by decide) (by rw [zellicX86_toBytesLE_length]; decide),
    h.2.write hwf hna 96 _ (by rw [zellicX86_toBytesLE_length]; decide), ?_⟩
  exact load32_write32_same m _ e hna (by rw [addr_add_toNat _ _ (by omega)]; omega)
    (fun k hk => by rw [addr_add_add]; exact hmap _ (by omega))

theorem EpiExit.storeHaltPc {a : X64Abi} {m0 : ZellicX86.Memory} {W : Nat → BitVec 64}
    {e : BitVec 32} (hwf : AbiWf a) (v : BitVec 64) (m : ZellicX86.Memory)
    (h : EpiExit a m0 W e m) (hna : X86PrivNoAlias m)
    (hmap : ∀ i, i < 2328 → (m.map (pageOf (a.ctx.add i))).isSome = true) :
    EpiDone a m0 W e v (writeBytes m (a.ctx.add 192) (toBytesLE v 8)) := by
  have hb := hwf.ctx_lt
  refine ⟨h.1.write_above hwf hna 192 _ (by decide) (by rw [zellicX86_toBytesLE_length]; decide),
    h.2.1.write hwf hna 192 _ (by rw [zellicX86_toBytesLE_length]; decide), ?_, ?_⟩
  · rw [load32_writeBytes_disjoint m _ _ _ hna (by rw [addr_add_toNat _ _ (by omega)]; omega)
      (by rw [zellicX86_toBytesLE_length, addr_add_toNat _ _ (by omega)]; omega)
      (by rw [zellicX86_toBytesLE_length, addr_add_toNat _ _ (by omega),
              addr_add_toNat _ _ (by omega)]; omega)]
    exact h.2.2
  · exact load64_write64_same m _ v hna (by rw [addr_add_toNat _ _ (by omega)]; omega)
      (fun k hk => by rw [addr_add_add]; exact hmap _ (by omega))

/-- **Universal epilogue.** Wherever the bytes of `emitX64EpilogueCommon b` sit in a loaded
    image, 25 steps from any state satisfying `EpilogueEntry` return to the C caller in
    `HaltRel`: for every image, exit code, guest state, call depth and quiet oracle.
    Of memory they write the results in the context and nothing else. -/
theorem epilogue_run (prof : Profile) (a : X64Abi) (img : ByteArray) (b : CodeBuf)
    (off : Nat) (ec : ExitCode) (vm : VmState) (spOff : Nat) (s : State)
    (hwf : AbiWf a)
    (hem : EmittedAt b (emitX64EpilogueCommon b) img off)
    (hrip : s.cpu.rip = a.codeBase.add off)
    (hpre : EpilogueEntry prof a img ec vm spOff s) :
    ExecSteps prof 25 s (fun t => HaltRel a ec vm t ∧ CtxOnly a s.proc.mm.mem t.proc.mm.mem) := by
  have hsl := slicesAt_of_flatten img epilogueInsns off
    (hem.to_sliceAt (emitX64EpilogueCommon_bytes b)).1
  simp only [epilogueInsns, SlicesAt] at hsl
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, -⟩ := hsl
  have hD := hwf.stackRoom
  have hfit := hpre.spFits
  have hW : ∀ i : Fin 10, s.cpu.gpr.get (hostReg i) = finalWord vm i.val := fun i =>
    (hpre.regs i).trans (finalWord_lt vm (by have := i.isLt; omega)).symm
  have hW0 : s.cpu.gpr.get rbx = finalWord vm 0 := hW ⟨0, by decide⟩
  have hW1 : s.cpu.gpr.get rdi = finalWord vm 1 := hW ⟨1, by decide⟩
  have hW2 : s.cpu.gpr.get rsi = finalWord vm 2 := hW ⟨2, by decide⟩
  have hW3 : s.cpu.gpr.get r8 = finalWord vm 3 := hW ⟨3, by decide⟩
  have hW4 : s.cpu.gpr.get r9 = finalWord vm 4 := hW ⟨4, by decide⟩
  have hW5 : s.cpu.gpr.get r10 = finalWord vm 5 := hW ⟨5, by decide⟩
  have hW6 : s.cpu.gpr.get r11 = finalWord vm 6 := hW ⟨6, by decide⟩
  have hW7 : s.cpu.gpr.get r12 = finalWord vm 7 := hW ⟨7, by decide⟩
  have hW8 : s.cpu.gpr.get r13 = finalWord vm 8 := hW ⟨8, by decide⟩
  have hW9 : s.cpu.gpr.get r14 = finalWord vm 9 := hW ⟨9, by decide⟩
  have hsp : ∀ (d : Int32) (k : Nat), d.toBitVec.signExtend 64 = BitVec.ofNat 64 k →
      s.cpu.gpr.get rsp + d.toBitVec.signExtend 64 = a.stackBase.add (spOff + k) := fun d k hd => by
    rw [hpre.sp]; exact addr_add_sext _ _ d k hd
  have h0 : Inv prof a img (EpiMem a s.proc.mm.mem (finalWord vm) 0) s.cpu.gpr off s :=
    ⟨hpre.env, hrip, rfl, fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ _ => rfl⟩
  refine ExecSteps.trans (n1 := 1) (n2 := 24)
    (h0.loadStack rdx frameOffCtx (spOff + 8) a.ctx
      (fun m hm => (hm.2.load hwf _ (by omega)).trans hpre.slotCtx) c1
      (hsp frameOffCtx 8 (by decide)) (by omega)) fun s1 h1 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 23)
    (h1.storeCtx hwf rdx 0 rbx (8 * 0) (EpiMem a s.proc.mm.mem (finalWord vm) 1)
      (EpiMem.storeWord hwf (by decide) _ hW0) c2
      (ctx_ea a.ctx 0 (8 * 0) (by decide)) (by decide)) fun s2 h2 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 22)
    (h2.storeCtx hwf rdx 8 rdi (8 * 1) (EpiMem a s.proc.mm.mem (finalWord vm) 2)
      (EpiMem.storeWord hwf (by decide) _ hW1) c3
      (ctx_ea a.ctx 8 (8 * 1) (by decide)) (by decide)) fun s3 h3 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 21)
    (h3.storeCtx hwf rdx 16 rsi (8 * 2) (EpiMem a s.proc.mm.mem (finalWord vm) 3)
      (EpiMem.storeWord hwf (by decide) _ hW2) c4
      (ctx_ea a.ctx 16 (8 * 2) (by decide)) (by decide)) fun s4 h4 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 20)
    (h4.storeCtx hwf rdx 24 r8 (8 * 3) (EpiMem a s.proc.mm.mem (finalWord vm) 4)
      (EpiMem.storeWord hwf (by decide) _ hW3) c5
      (ctx_ea a.ctx 24 (8 * 3) (by decide)) (by decide)) fun s5 h5 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 19)
    (h5.storeCtx hwf rdx 32 r9 (8 * 4) (EpiMem a s.proc.mm.mem (finalWord vm) 5)
      (EpiMem.storeWord hwf (by decide) _ hW4) c6
      (ctx_ea a.ctx 32 (8 * 4) (by decide)) (by decide)) fun s6 h6 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 18)
    (h6.storeCtx hwf rdx 40 r10 (8 * 5) (EpiMem a s.proc.mm.mem (finalWord vm) 6)
      (EpiMem.storeWord hwf (by decide) _ hW5) c7
      (ctx_ea a.ctx 40 (8 * 5) (by decide)) (by decide)) fun s7 h7 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 17)
    (h7.storeCtx hwf rdx 48 r11 (8 * 6) (EpiMem a s.proc.mm.mem (finalWord vm) 7)
      (EpiMem.storeWord hwf (by decide) _ hW6) c8
      (ctx_ea a.ctx 48 (8 * 6) (by decide)) (by decide)) fun s8 h8 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 16)
    (h8.storeCtx hwf rdx 56 r12 (8 * 7) (EpiMem a s.proc.mm.mem (finalWord vm) 8)
      (EpiMem.storeWord hwf (by decide) _ hW7) c9
      (ctx_ea a.ctx 56 (8 * 7) (by decide)) (by decide)) fun s9 h9 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 15)
    (h9.storeCtx hwf rdx 64 r13 (8 * 8) (EpiMem a s.proc.mm.mem (finalWord vm) 9)
      (EpiMem.storeWord hwf (by decide) _ hW8) c10
      (ctx_ea a.ctx 64 (8 * 8) (by decide)) (by decide)) fun s10 h10 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 14)
    (h10.storeCtx hwf rdx 72 r14 (8 * 9) (EpiMem a s.proc.mm.mem (finalWord vm) 10)
      (EpiMem.storeWord hwf (by decide) _ hW9) c11
      (ctx_ea a.ctx 72 (8 * 9) (by decide)) (by decide)) fun s11 h11 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 13)
    (h11.loadStack r8 frameOffGuestR10 (spOff + 32) (vm.getReg 10).toBitVec
      (fun m hm => (hm.2.load hwf _ (by omega)).trans hpre.slotR10) c12
      (hsp frameOffGuestR10 32 (by decide)) (by omega)) fun s12 h12 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 12)
    (h12.storeCtx hwf rdx 80 r8 (8 * 10) (EpiMem a s.proc.mm.mem (finalWord vm) 11)
      (EpiMem.storeWord hwf (by decide) _ (finalWord_lt vm (by decide : 10 < 11)).symm) c13
      (ctx_ea a.ctx 80 (8 * 10) (by decide)) (by decide)) fun s13 h13 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 11)
    (h13.storeCtx hwf rdx ctxOffCu r15 (8 * 11) (EpiMem a s.proc.mm.mem (finalWord vm) 12)
      (EpiMem.storeWord hwf (by decide) _ (hpre.cu.trans (finalWord_cu vm).symm)) c14
      (ctx_ea a.ctx ctxOffCu (8 * 11) (by decide)) (by decide)) fun s14 h14 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 10)
    (h14.storeCtx32 hwf rdx ctxOffExitCode rax 96
      (EpiExit a s.proc.mm.mem (finalWord vm) ((s.cpu.gpr.get rax).setWidth 32))
      (EpiMem.storeExit hwf _) c15
      (ctx_ea a.ctx ctxOffExitCode 96 (by decide)) (by decide)) fun s15 h15 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 9)
    (h15.storeCtx hwf rdx ctxOffHaltPc rcx 192
      (EpiDone a s.proc.mm.mem (finalWord vm) ((s.cpu.gpr.get rax).setWidth 32)
        (s.cpu.gpr.get rcx))
      (EpiExit.storeHaltPc hwf _) c16
      (ctx_ea a.ctx ctxOffHaltPc 192 (by decide)) (by decide)) fun s16 h16 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 8)
    (h16.loadStack rsp frameOffEntryRsp (spOff + 48) (a.stackBase.add (a.stackDepth - 264))
      (fun m hm => (hm.2.1.load hwf _ (by omega)).trans hpre.slotEntry) c17
      (hsp frameOffEntryRsp 48 (by decide)) (by omega)) fun s17 h17 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 7)
    (h17.alu64ri32 .add (by decide) rsp entryFrameBytes (a.stackBase.add (a.stackDepth - 48))
      ((addr_add_sext a.stackBase (a.stackDepth - 264) entryFrameBytes 216 (by decide)).trans
        (congrArg (Addr.add a.stackBase) (by omega))) c18) fun s18 h18 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 6)
    (h18.pop r15 (a.stackDepth - 48) a.saved.r15
      (fun m hm => (hm.2.1.load hwf _ (by omega)).trans hpre.saved.r15) c19
      rfl (by omega)) fun s19 h19 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 5)
    (h19.pop r14 (a.stackDepth - 40) a.saved.r14
      (fun m hm => (hm.2.1.load hwf _ (by omega)).trans hpre.saved.r14) c20
      (congrArg (Addr.add a.stackBase) (by omega : a.stackDepth - 48 + 8 = a.stackDepth - 40)) (by omega)) fun s20 h20 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 4)
    (h20.pop r13 (a.stackDepth - 32) a.saved.r13
      (fun m hm => (hm.2.1.load hwf _ (by omega)).trans hpre.saved.r13) c21
      (congrArg (Addr.add a.stackBase) (by omega : a.stackDepth - 40 + 8 = a.stackDepth - 32)) (by omega)) fun s21 h21 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 3)
    (h21.pop r12 (a.stackDepth - 24) a.saved.r12
      (fun m hm => (hm.2.1.load hwf _ (by omega)).trans hpre.saved.r12) c22
      (congrArg (Addr.add a.stackBase) (by omega : a.stackDepth - 32 + 8 = a.stackDepth - 24)) (by omega)) fun s22 h22 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 2)
    (h22.pop rbp (a.stackDepth - 16) a.saved.rbp
      (fun m hm => (hm.2.1.load hwf _ (by omega)).trans hpre.saved.rbp) c23
      (congrArg (Addr.add a.stackBase) (by omega : a.stackDepth - 24 + 8 = a.stackDepth - 16)) (by omega)) fun s23 h23 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 1)
    (h23.pop rbx (a.stackDepth - 8) a.saved.rbx
      (fun m hm => (hm.2.1.load hwf _ (by omega)).trans hpre.saved.rbx) c24
      (congrArg (Addr.add a.stackBase) (by omega : a.stackDepth - 16 + 8 = a.stackDepth - 8)) (by omega)) fun s24 h24 => ?_
  obtain ⟨henv, hrip24, hgpr, hmem⟩ := h24
  have hret : ofBytesLE 64 (readBytes s24.proc.mm.mem (Addr.add a.stackSpan.base a.stackDepth) 8) =
      a.retAddr := (hmem.2.1.load hwf _ (by omega)).trans hpre.saved.ret
  refine (step_ret prof s24 a.stackSpan a.stackDepth henv.tf henv.ac henv.shstk henv.stackR
    (Nat.le_refl _)
    (by rw [hgpr]; exact congrArg (Addr.add a.stackBase) (by omega : a.stackDepth - 8 + 8 = a.stackDepth))
    (by rw [hret]; exact canonical_of_lt _ _ hwf.retCanon)
    (by rw [hrip24]; exact bytesAt_of_sliceAt_x64 henv.loaded c25)).mono fun s25 hst => ?_
  have hm25 : s25.proc.mm.mem = s24.proc.mm.mem := by rw [hst.proc_eq]
  refine ⟨?_, by rw [hm25]; exact hmem.2.1⟩
  exact {
    rip := hst.rip_eq.trans hret
    rsp := by
      rw [hst.gprs_eq, gprs_get_set_self]
      exact (addr_add_add a.stackBase a.stackDepth 8).symm
    rbx := by rw [hst.gprs_eq, hgpr]; rfl
    rbp := by rw [hst.gprs_eq, hgpr]; rfl
    r12 := by rw [hst.gprs_eq, hgpr]; rfl
    r13 := by rw [hst.gprs_eq, hgpr]; rfl
    r14 := by rw [hst.gprs_eq, hgpr]; rfl
    r15 := by rw [hst.gprs_eq, hgpr]; rfl
    regs := fun k hk => by
      rw [hm25]; exact (hmem.1 k (by omega)).trans (finalWord_lt vm hk)
    cu := by rw [hm25]; exact (hmem.1 11 (by decide)).trans (finalWord_cu vm)
    exit := by rw [hm25, hmem.2.2.1]; exact hpre.exit
    haltPc := by rw [hm25]; exact hmem.2.2.2.trans hpre.haltPc }

/-- What the C caller finds in registers and results. -/
theorem epilogue_haltRel (prof : Profile) (a : X64Abi) (img : ByteArray) (b : CodeBuf)
    (off : Nat) (ec : ExitCode) (vm : VmState) (spOff : Nat) (s : State)
    (hwf : AbiWf a)
    (hem : EmittedAt b (emitX64EpilogueCommon b) img off)
    (hrip : s.cpu.rip = a.codeBase.add off)
    (hpre : EpilogueEntry prof a img ec vm spOff s) :
    ExecSteps prof 25 s (HaltRel a ec vm) :=
  (epilogue_run prof a img b off ec vm spOff s hwf hem hrip hpre).mono fun _ h => h.1

#trjitt_verify_axioms epilogue_run
#trjitt_verify_axioms epilogue_haltRel


/-- Execution of `epilogue_haltRel` in the `HostMachine` of `X64Arch`. -/
theorem epilogue_stepN (arch : X64Arch) (a : X64Abi) (img : ByteArray) (b : CodeBuf)
    (off : Nat) (ec : ExitCode) (vm : VmState) (spOff : Nat) (s : State) (pos : Nat)
    (hwf : AbiWf a)
    (hem : EmittedAt b (emitX64EpilogueCommon b) img off)
    (hrip : s.cpu.rip = a.codeBase.add off)
    (hpre : EpilogueEntry arch.profile a img ec vm spOff s) :
    ∃ t, StepN arch.machine 25 (s, pos) t ∧ HaltRel a ec vm t.1 :=
  arch.of_execSteps (epilogue_haltRel arch.profile a img b off ec vm spOff s hwf hem hrip hpre) pos

#trjitt_verify_axioms epilogue_stepN

/-! ## Prologue -/

/-- The 13 instructions of `emitX64Prologue` before its call: save the callee-saved registers,
    open the frame, and write the frame header. -/
def prologueHead (b : CodeBuf) : CodeBuf :=
  let b := emitPush64 b rbx
  let b := emitPush64 b rbp
  let b := emitPush64 b r12
  let b := emitPush64 b r13
  let b := emitPush64 b r14
  let b := emitPush64 b r15
  let b := emitAlu64ri32 b .sub rsp entryFrameBytes
  let b := emitMov64mr b rsp frameOffCtx rdi
  let b := emitAlu32rr b .xor rax rax
  let b := emitMov64mr b rsp frameOffRetAddr rax
  let b := emitMov64mr b rsp frameOffCallDepth rax
  let b := emitMov64mr b rsp frameOffEntryRsp rsp
  emitMov64rr b rsi rsp

/-- The 17 instructions of `emitX64Prologue` after its call: cache guest `r10`, pin `rbp` and
    `r15`, and load guest `r0..r9`. -/
def prologueTail (b : CodeBuf) (bias : Nat) : CodeBuf :=
  let b := emitMov64rm b rax rdi 80
  let b := emitMov64mr b rsp frameOffGuestR10 rax
  let b := emitMov64ri b rbp 0xFFFFFFFE00000000
  let b := emitAlu64rr b .add rbp rax
  let b := emitMov64rm b rcx rdi ctxOffStackPtr
  let b := emitX64PinFrame b rcx bias
  let b := emitMov64rm b r15 rdi ctxOffCu
  let b := emitMov64rm b rbx rdi 0
  let b := emitMov64rm b rsi rdi 16
  let b := emitMov64rm b r8  rdi 24
  let b := emitMov64rm b r9  rdi 32
  let b := emitMov64rm b r10 rdi 40
  let b := emitMov64rm b r11 rdi 48
  let b := emitMov64rm b r12 rdi 56
  let b := emitMov64rm b r13 rdi 64
  let b := emitMov64rm b r14 rdi 72
  emitMov64rm b rdi rdi 8

/-- `emitX64Prologue` is `prologueHead`, the call of the window-table helper, `prologueTail`,
    and a jump to the entry block unless that block follows. -/
theorem emitX64Prologue_eq (b : CodeBuf) (entryTgt refreshTgt : UInt32) (fallthrough : Bool)
    (bias : Nat) :
    emitX64Prologue b entryTgt refreshTgt fallthrough bias =
      (if fallthrough then prologueTail (emitCallFixup (prologueHead b) refreshTgt) bias
       else emitJmpRelaxFixup (prologueTail (emitCallFixup (prologueHead b) refreshTgt) bias)
         entryTgt) := rfl

theorem emitCallFixup_bytes (b : CodeBuf) (t : UInt32) :
    (emitCallFixup b t).bytes = CodeBuf.pushBytes b.bytes ((callRel32 0).map byteToU8) := by
  cases b
  simp [emitCallFixup, CodeBuf.emitU8, CodeBuf.emitRel32Fixup, CodeBuf.emitU32LE,
    CodeBuf.appendWord_eq_pushWord, CodeBuf.pushWord, callRel32, le32i, le32, CodeBuf.pushBytes,
    byteToU8]
  rfl

def prologueHeadInsns : List (List Byte) :=
  [ Trjitt.Emit.X64Encoder.push64 rbx, Trjitt.Emit.X64Encoder.push64 rbp,
    Trjitt.Emit.X64Encoder.push64 r12, Trjitt.Emit.X64Encoder.push64 r13,
    Trjitt.Emit.X64Encoder.push64 r14, Trjitt.Emit.X64Encoder.push64 r15,
    alu64ri32 .sub rsp entryFrameBytes, mov64mr rsp frameOffCtx rdi, alu32rr .xor rax rax,
    mov64mr rsp frameOffRetAddr rax, mov64mr rsp frameOffCallDepth rax,
    mov64mr rsp frameOffEntryRsp rsp, mov64rr rsi rsp ]

theorem prologueHead_bytes (b : CodeBuf) :
    (prologueHead b).bytes =
      CodeBuf.pushBytes b.bytes (prologueHeadInsns.flatten.map byteToU8) := by
  simp only [prologueHead, prologueHeadInsns, emitPush64_bytes, emitAlu64ri32_bytes,
    emitMov64mr_bytes, emitAlu32rr_bytes, emitMov64rr_bytes,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append,
    CodeBuf.pushBytes_append]

theorem prologueHeadInsns_length : prologueHeadInsns.flatten.length = 41 := by decide

/-- The call instruction of the prologue starts 41 bytes in; its `rel32` is at byte 42. -/
theorem prologueHead_size (b : CodeBuf) : (prologueHead b).bytes.size = b.bytes.size + 41 := by
  rw [prologueHead_bytes, CodeBuf.pushBytes_size, List.length_map, prologueHeadInsns_length]

/-- The instruction `emitX64PinFrame b rcx bias` emits. -/
def pinFrameInsn (bias : Nat) : List Byte :=
  if bias == 0 then alu64rr .add rbp rcx
  else lea64Sib rbp rbp rcx 0 (Int32.ofInt (-(bias : Int)))

theorem emitX64PinFrame_bytes (b : CodeBuf) (bias : Nat) :
    (emitX64PinFrame b rcx bias).bytes =
      CodeBuf.pushBytes b.bytes ((pinFrameInsn bias).map byteToU8) := by
  unfold emitX64PinFrame pinFrameInsn
  split
  · exact emitAlu64rr_bytes ..
  · exact emitLea64Sib_bytes ..

def prologueTailInsns (bias : Nat) : List (List Byte) :=
  [ mov64rm rax rdi 80, mov64mr rsp frameOffGuestR10 rax,
    Trjitt.Emit.X64Encoder.mov64ri rbp 0xFFFFFFFE00000000, alu64rr .add rbp rax,
    mov64rm rcx rdi ctxOffStackPtr, pinFrameInsn bias, mov64rm r15 rdi ctxOffCu,
    mov64rm rbx rdi 0, mov64rm rsi rdi 16, mov64rm r8 rdi 24, mov64rm r9 rdi 32,
    mov64rm r10 rdi 40, mov64rm r11 rdi 48, mov64rm r12 rdi 56, mov64rm r13 rdi 64,
    mov64rm r14 rdi 72, mov64rm rdi rdi 8 ]

theorem prologueTail_bytes (b : CodeBuf) (bias : Nat) :
    (prologueTail b bias).bytes =
      CodeBuf.pushBytes b.bytes ((prologueTailInsns bias).flatten.map byteToU8) := by
  simp only [prologueTail, prologueTailInsns, emitMov64rm_bytes, emitMov64mr_bytes,
    emitMov64ri_bytes, emitAlu64rr_bytes, emitX64PinFrame_bytes,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append,
    CodeBuf.pushBytes_append]

theorem prologueTail_size (b : CodeBuf) (bias : Nat) :
    (prologueTail b bias).bytes.size =
      b.bytes.size + (prologueTailInsns bias).flatten.length := by
  rw [prologueTail_bytes, CodeBuf.pushBytes_size, List.length_map]

/-- Image offset after the instructions `xs` placed from `off`. -/
def endOff (off : Nat) : List (List Byte) → Nat
  | [] => off
  | x :: xs => endOff (off + x.length) xs

theorem endOff_eq (off : Nat) (xs : List (List Byte)) :
    endOff off xs = off + xs.flatten.length := by
  induction xs generalizing off with
  | nil => simp [endOff]
  | cons x xs ih => rw [endOff, ih, List.flatten_cons, List.length_append, Nat.add_assoc]

theorem sext_neg_bias (bias : Nat) (h : bias < 2 ^ 31) :
    (Int32.ofInt (-(bias : Int))).toBitVec.signExtend 64 = - BitVec.ofNat 64 bias := by
  have h32 : (Int32.ofInt (-(bias : Int))).toBitVec.toInt = -(bias : Int) := by
    change (BitVec.ofInt 32 (-(bias : Int))).toInt = _
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [← BitVec.ofInt_toInt (x := (Int32.ofInt (-(bias : Int))).toBitVec.signExtend 64),
      BitVec.toInt_signExtend_of_le (by omega), h32, BitVec.ofInt_neg, BitVec.ofInt_natCast]

theorem ExecReach.step {prof : Profile} {s : State} {P Q : State → Prop}
    (h1 : ExecSteps prof 1 s P) (h2 : ∀ s', P s' → ExecReach prof s' Q) : ExecReach prof s Q :=
  ExecReach.trans (ExecReach.of_steps h1) h2

section InvSteps2

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {M : ZellicX86.Memory → Prop}
  {G : Gprs} {off : Nat} {s : State}

theorem Inv.cast (h : Inv prof a img M G off s) {off' : Nat} (e : off = off') :
    Inv prof a img M G off' s := e ▸ h

/-- `xor r32, r32` of a register with itself. -/
theorem Inv.xor32Self (h : Inv prof a img M G off s) (dst : X64Reg)
    (hs : CodeBuf.SliceAt img off ((alu32rr .xor dst dst).map byteToU8)) :
    ExecSteps prof 1 s
      (Inv prof a img M (G.set dst 0#64) (off + (alu32rr .xor dst dst).length)) := by
  have hc := h.code hs
  obtain ⟨henv, hrip, rfl, hmem⟩ := h
  refine (next_alu32rr prof s .xor (by decide) dst dst henv.tf henv.ac hc).mono fun s' hn => ?_
  have hg : s'.cpu.gpr = s.cpu.gpr.set dst 0#64 := by rw [hn.gpr]; simp [evalX64Alu]
  exact ⟨henv.next_same hn, by rw [hn.rip, hrip, addr_add_add], hg, by rw [hn.mem]; exact hmem⟩

theorem Inv.mov64rr (h : Inv prof a img M G off s) (dst src : X64Reg)
    (hs : CodeBuf.SliceAt img off ((mov64rr dst src).map byteToU8)) :
    ExecSteps prof 1 s
      (Inv prof a img M (G.set dst (G.get src)) (off + (mov64rr dst src).length)) := by
  have hc := h.code hs
  obtain ⟨henv, hrip, rfl, hmem⟩ := h
  exact (next_mov64rr prof s dst src henv.tf henv.ac hc).mono fun s' hn =>
    ⟨henv.next_same hn, by rw [hn.rip, hrip, addr_add_add], hn.gpr, by rw [hn.mem]; exact hmem⟩

theorem Inv.mov64ri (h : Inv prof a img M G off s) (dst : X64Reg) (imm : UInt64)
    (hs : CodeBuf.SliceAt img off ((Trjitt.Emit.X64Encoder.mov64ri dst imm).map byteToU8)) :
    ExecSteps prof 1 s
      (Inv prof a img M (G.set dst imm.toBitVec) (off + (Trjitt.Emit.X64Encoder.mov64ri dst imm).length)) := by
  have hc := h.code hs
  obtain ⟨henv, hrip, rfl, hmem⟩ := h
  exact (next_mov64ri prof s dst imm henv.tf henv.ac hc).mono fun s' hn =>
    ⟨henv.next_same hn, by rw [hn.rip, hrip, addr_add_add], hn.gpr, by rw [hn.mem]; exact hmem⟩

theorem Inv.add64rr (h : Inv prof a img M G off s) (dst src : X64Reg)
    (hs : CodeBuf.SliceAt img off ((alu64rr .add dst src).map byteToU8)) :
    ExecSteps prof 1 s
      (Inv prof a img M (G.set dst (G.get dst + G.get src)) (off + (alu64rr .add dst src).length)) := by
  have hc := h.code hs
  obtain ⟨henv, hrip, rfl, hmem⟩ := h
  exact (next_alu64rr prof s .add (by decide) dst src henv.tf henv.ac hc).mono fun s' hn =>
    ⟨henv.next_same hn, by rw [hn.rip, hrip, addr_add_add], hn.gpr, by rw [hn.mem]; exact hmem⟩

theorem Inv.mov32rr (h : Inv prof a img M G off s) (dst src : X64Reg)
    (hs : CodeBuf.SliceAt img off ((mov32rr dst src).map byteToU8)) :
    ExecSteps prof 1 s
      (Inv prof a img M (G.set dst (((G.get src).setWidth 32).setWidth 64))
        (off + (mov32rr dst src).length)) := by
  have hc := h.code hs
  obtain ⟨henv, hrip, rfl, hmem⟩ := h
  exact (next_mov32rr prof s dst src henv.tf henv.ac hc).mono fun s' hn =>
    ⟨henv.next_same hn, by rw [hn.rip, hrip, addr_add_add], hn.gpr, by rw [hn.mem]; exact hmem⟩

/-- The instruction of `emitX64PinFrame b rcx bias`: `rbp := rbp + rcx - bias`. -/
theorem Inv.pinFrame (h : Inv prof a img M G off s) (bias : Nat) (hbias : bias < 2 ^ 31)
    (hs : CodeBuf.SliceAt img off ((pinFrameInsn bias).map byteToU8)) :
    ExecSteps prof 1 s
      (Inv prof a img M (G.set rbp (G.get rbp + G.get rcx - BitVec.ofNat 64 bias))
        (off + (pinFrameInsn bias).length)) := by
  by_cases hb : bias = 0
  · have hi : pinFrameInsn bias = alu64rr .add rbp rcx := by simp [pinFrameInsn, hb]
    rw [hi] at hs ⊢
    have hc := h.code hs
    obtain ⟨henv, hrip, rfl, hmem⟩ := h
    refine (next_alu64rr prof s .add (by decide) rbp rcx henv.tf henv.ac hc).mono fun s' hn => ?_
    have hg : s'.cpu.gpr =
        s.cpu.gpr.set rbp (s.cpu.gpr.get rbp + s.cpu.gpr.get rcx - BitVec.ofNat 64 bias) := by
      rw [hn.gpr, hb]; simp [evalX64Alu]
    exact ⟨henv.next_same hn, by rw [hn.rip, hrip, addr_add_add], hg, by rw [hn.mem]; exact hmem⟩
  · have hi : pinFrameInsn bias = lea64Sib rbp rbp rcx 0 (Int32.ofInt (-(bias : Int))) := by
      simp [pinFrameInsn, hb]
    rw [hi] at hs ⊢
    have hc := h.code hs
    obtain ⟨henv, hrip, rfl, hmem⟩ := h
    refine (next_lea64Sib prof s rbp rbp rcx 0 (Int32.ofInt (-(bias : Int))) (by decide)
      henv.tf henv.ac hc).mono fun s' hn => ?_
    have hg : s'.cpu.gpr =
        s.cpu.gpr.set rbp (s.cpu.gpr.get rbp + s.cpu.gpr.get rcx - BitVec.ofNat 64 bias) := by
      rw [hn.gpr, sext_neg_bias bias hbias]; simp [BitVec.sub_eq_add_neg]
    exact ⟨henv.next_same hn, by rw [hn.rip, hrip, addr_add_add], hg, by rw [hn.mem]; exact hmem⟩

/-- `call rel32` to image offset `tgt`, pushing the return address onto the host stack. -/
theorem Inv.call (hwf : AbiWf a) (h : Inv prof a img M G off s) (rel : Int32) (o tgt : Nat)
    (M' : ZellicX86.Memory → Prop)
    (hM : ∀ m, M m → X86PrivNoAlias m →
      (∀ i, i < a.stackDepth + 8 → (m.map (pageOf (a.stackBase.add i))).isSome = true) →
      M' (writeBytes m (a.stackBase.add (o - 8)) (toBytesLE (a.codeBase.add (off + 5)) 8)))
    (hs : CodeBuf.SliceAt img off ((callRel32 rel).map byteToU8))
    (hrsp : G.get rsp = a.stackBase.add o) (hlo : 8 ≤ o) (hhi : o ≤ a.stackDepth + 8)
    (htgt : a.codeBase.add (off + 5) + rel.toBitVec.signExtend 64 = a.codeBase.add tgt)
    (hcan : Addr.canonical prof.feat.la57 (a.codeBase.add tgt) = true) :
    ExecSteps prof 1 s (Inv prof a img M' (G.set rsp (a.stackBase.add (o - 8))) tgt) := by
  have hc := h.code hs
  obtain ⟨henv, hrip, rfl, hmem⟩ := h
  have hret : Addr.add s.cpu.rip 5 = a.codeBase.add (off + 5) := by rw [hrip, addr_add_add]
  refine (next_callRel32 prof s rel a.stackSpan o henv.tf henv.ac henv.shstk henv.stackW hlo hhi
    hrsp (by rw [hret, htgt]; exact hcan) hc).mono fun s' hn => ?_
  exact ⟨henv.next_write hwf a.stackSpan (Or.inr rfl) (o - 8) _
           (by rw [zellicX86_toBytesLE_length]; show o - 8 + 8 ≤ a.stackDepth + 8; omega) hn,
         by rw [hn.rip, hret, htgt], hn.gpr,
         by rw [hn.mem, hret]; exact hM _ hmem henv.noAlias henv.stackMapped⟩

end InvSteps2

/-- Host stack word `j` below the return address slot (`j = 0`). The six pushes fill words
    `1..6`; the frame at `frameBase` is words `33` (`[rsp+0]`) down to `7` (`[rsp+208]`). -/
def X64Abi.slot (a : X64Abi) (j : Nat) : Addr := a.stackBase.add (a.stackDepth - 8 * j)

/-- The stack words the prologue leaves: return address, saved registers, entry `rsp`
    (`[rsp+48]`), guest `r10` (`[rsp+32]`), context (`[rsp+8]`), and zero for the return-IP and
    call-depth words. -/
def frameWord (a : X64Abi) (vm : VmState) (j : Nat) : BitVec 64 :=
  if j = 0 then a.retAddr
  else if j = 1 then a.saved.rbx
  else if j = 2 then a.saved.rbp
  else if j = 3 then a.saved.r12
  else if j = 4 then a.saved.r13
  else if j = 5 then a.saved.r14
  else if j = 6 then a.saved.r15
  else if j = 27 then a.frameBase
  else if j = 29 then (vm.getReg 10).toBitVec
  else if j = 32 then a.ctx
  else 0

/-- The stack words listed in `S` hold `frameWord`. -/
def Slots (a : X64Abi) (vm : VmState) (m : ZellicX86.Memory) (S : List Nat) : Prop :=
  ∀ j, j ∈ S → load64 m (a.slot j) = frameWord a vm j

/-- `m` agrees with `m0` on every byte outside the host stack. -/
def OutsideStack (a : X64Abi) (m0 m : ZellicX86.Memory) : Prop :=
  ∀ x : Addr, ¬ (a.stackBase.toNat ≤ x.toNat ∧ x.toNat < a.stackBase.toNat + (a.stackDepth + 8)) →
    m.readByte x = m0.readByte x

/-- Memory while the prologue runs. -/
def ProMem (a : X64Abi) (vm : VmState) (m0 : ZellicX86.Memory) (S : List Nat)
    (m : ZellicX86.Memory) : Prop :=
  OutsideStack a m0 m ∧ Slots a vm m S

theorem OutsideStack.stack_write {a : X64Abi} {m0 m : ZellicX86.Memory} (hwf : AbiWf a)
    (h : OutsideStack a m0 m) (hna : X86PrivNoAlias m) (o : Nat) (bs : List Byte)
    (ho : o + bs.length ≤ a.stackDepth + 8) :
    OutsideStack a m0 (writeBytes m (a.stackBase.add o) bs) := by
  have hb := hwf.stack_lt
  intro x hx
  rw [x86_readByte_writeBytes_other m _ x bs hna]
  · exact h x hx
  · intro i hi heq
    apply hx
    rw [heq, addr_add_add, addr_add_toNat _ _ (by omega)]
    omega

theorem Slots.write {a : X64Abi} {vm : VmState} {m : ZellicX86.Memory} {S : List Nat}
    (hwf : AbiWf a) (h : Slots a vm m S) (hna : X86PrivNoAlias m)
    (hmap : ∀ i, i < a.stackDepth + 8 → (m.map (pageOf (a.stackBase.add i))).isSome = true)
    (j : Nat) (hj : j ≤ 34) (hS : ∀ i ∈ S, i ≤ 34 ∧ i ≠ j) (v : BitVec 64) :
    Slots a vm (writeBytes m (a.slot j) (toBytesLE v 8)) S ∧
    load64 (writeBytes m (a.slot j) (toBytesLE v 8)) (a.slot j) = v := by
  have hb := hwf.stack_lt
  have hD := hwf.stackRoom
  constructor
  · intro i hi
    obtain ⟨hi34, hne⟩ := hS i hi
    unfold X64Abi.slot
    rw [load64_writeBytes_disjoint m _ _ _ hna (by rw [addr_add_toNat _ _ (by omega)]; omega)
      (by rw [zellicX86_toBytesLE_length, addr_add_toNat _ _ (by omega)]; omega)
      (by rw [zellicX86_toBytesLE_length, addr_add_toNat _ _ (by omega),
              addr_add_toNat _ _ (by omega)]; omega)]
    exact h i hi
  · unfold X64Abi.slot
    exact load64_write64_same m _ v hna (by rw [addr_add_toNat _ _ (by omega)]; omega)
      (fun k hk => by rw [addr_add_add]; exact hmap _ (by omega))

/-- Storing `frameWord a vm j` into stack word `j` extends the frame. -/
theorem ProMem.store {a : X64Abi} {vm : VmState} {m0 : ZellicX86.Memory} {S : List Nat}
    (hwf : AbiWf a) (j : Nat) (hj : j ≤ 34) (hS : ∀ i ∈ S, i ≤ 34 ∧ i ≠ j)
    (o : Nat) (ho : o = a.stackDepth - 8 * j) (v : BitVec 64) (hv : v = frameWord a vm j)
    (m : ZellicX86.Memory) (h : ProMem a vm m0 S m) (hna : X86PrivNoAlias m)
    (hmap : ∀ i, i < a.stackDepth + 8 → (m.map (pageOf (a.stackBase.add i))).isSome = true) :
    ProMem a vm m0 (j :: S) (writeBytes m (a.stackBase.add o) (toBytesLE v 8)) := by
  subst ho
  have hD := hwf.stackRoom
  obtain ⟨hw, hr⟩ := h.2.write hwf hna hmap j hj hS v
  refine ⟨h.1.stack_write hwf hna _ _ (by rw [zellicX86_toBytesLE_length]; omega), fun i hi => ?_⟩
  rcases List.mem_cons.mp hi with rfl | hi'
  · exact hr.trans hv
  · exact hw i hi'

/-- The helper's return address goes into word 34, below the frame. -/
theorem ProMem.storeRet {a : X64Abi} {vm : VmState} {m0 : ZellicX86.Memory} {S : List Nat}
    (hwf : AbiWf a) (hS : ∀ i ∈ S, i ≤ 34 ∧ i ≠ 34) (v : BitVec 64)
    (m : ZellicX86.Memory) (h : ProMem a vm m0 S m) (hna : X86PrivNoAlias m)
    (hmap : ∀ i, i < a.stackDepth + 8 → (m.map (pageOf (a.stackBase.add i))).isSome = true) :
    ProMem a vm m0 S (writeBytes m (a.slot 34) (toBytesLE v 8)) ∧
    load64 (writeBytes m (a.slot 34) (toBytesLE v 8)) (a.slot 34) = v := by
  have hD := hwf.stackRoom
  obtain ⟨hw, hr⟩ := h.2.write hwf hna hmap 34 (Nat.le_refl _) hS v
  refine ⟨⟨?_, hw⟩, hr⟩
  unfold X64Abi.slot
  exact h.1.stack_write hwf hna _ _ (by rw [zellicX86_toBytesLE_length]; omega)

theorem EntryCtx.of_outside {a : X64Abi} {vm : VmState} {m0 m : ZellicX86.Memory}
    (hwf : AbiWf a) (h : EntryCtx a vm m0) (ho : OutsideStack a m0 m) : EntryCtx a vm m := by
  have hb := hwf.ctx_lt
  have hs := hwf.stack_lt
  have hd := hwf.ctx_stack_nat
  refine ⟨fun k hk => ?_⟩
  rw [← h.word k hk]
  apply load64_congr
  intro t ht
  apply ho
  rw [addr_add_add, addr_add_toNat _ _ (by omega)]
  omega

theorem X64Abi.frameBase_toNat {a : X64Abi} (hwf : AbiWf a) :
    a.frameBase.toNat = a.stackBase.toNat + (a.stackDepth - 264) := by
  have hb := hwf.stack_lt
  exact addr_add_toNat _ _ (by omega)

/-- Stack words outside the two window tables survive anything that writes only the tables. -/
theorem Slots.of_frame {a : X64Abi} {vm : VmState} {m m' : ZellicX86.Memory} {S : List Nat}
    (hwf : AbiWf a) (h : Slots a vm m S) (hS : ∀ j ∈ S, j ≤ 6 ∨ (27 ≤ j ∧ j ≤ 34))
    (hfr : ∀ x : Addr, ¬ (a.frameBase.toNat + 56 ≤ x.toNat ∧ x.toNat < a.frameBase.toNat + 216) →
      m'.readByte x = m.readByte x) : Slots a vm m' S := by
  have hb := hwf.stack_lt
  have hD := hwf.stackRoom
  have hF := X64Abi.frameBase_toNat hwf
  intro j hj
  rw [← h j hj]
  apply load64_congr
  intro t ht
  apply hfr
  unfold X64Abi.slot
  rw [addr_add_add, addr_add_toNat _ _ (by omega), hF]
  have := hS j hj
  omega

theorem OutsideStack.of_frame {a : X64Abi} {m0 m m' : ZellicX86.Memory}
    (hwf : AbiWf a) (h : OutsideStack a m0 m)
    (hfr : ∀ x : Addr, ¬ (a.frameBase.toNat + 56 ≤ x.toNat ∧ x.toNat < a.frameBase.toNat + 216) →
      m'.readByte x = m.readByte x) : OutsideStack a m0 m' := by
  have hD := hwf.stackRoom
  have hF := X64Abi.frameBase_toNat hwf
  intro x hx
  rw [hfr x (by rw [hF]; omega)]
  exact h x hx

/-- What holds at the first instruction of the window-table helper when the prologue calls
    it: `rdi` is the context, `rsi` the frame, the return address is on the stack, and the
    context holds the region metadata of `vm`. -/
structure RefreshPre (prof : Profile) (a : X64Abi) (img : ByteArray) (vm : VmState)
    (retIp : Addr) (s : State) : Prop where
  env      : HostEnv prof a img s
  ctxReg   : s.cpu.gpr.get rdi = a.ctx
  frameReg : s.cpu.gpr.get rsi = a.frameBase
  sp       : s.cpu.gpr.get rsp = a.stackBase.add (a.stackDepth - 272)
  ret      : load64 s.proc.mm.mem (a.stackBase.add (a.stackDepth - 272)) = retIp
  retCanon : Addr.canonical prof.feat.la57 retIp = true
  ctx      : EntryCtx a vm s.proc.mm.mem

/-- What the prologue needs of the helper's return: it resumed at `retIp` with `rsp` popped,
    changed no register other than `rax`, `rcx`, `rdx` and `rsp`, and no memory outside the two
    window tables at `[frameBase + 56, frameBase + 216)`. -/
structure RefreshPost (prof : Profile) (a : X64Abi) (img : ByteArray) (retIp : Addr)
    (s s' : State) : Prop where
  env  : HostEnv prof a img s'
  rip  : s'.cpu.rip = retIp
  sp   : s'.cpu.gpr.get rsp = a.frameBase
  regs : ∀ r : X64Reg, r ≠ rax → r ≠ rcx → r ≠ rdx → r ≠ rsp →
    s'.cpu.gpr.get r = s.cpu.gpr.get r
  mem  : ∀ x : Addr, ¬ (a.frameBase.toNat + 56 ≤ x.toNat ∧ x.toNat < a.frameBase.toNat + 216) →
    s'.proc.mm.mem.readByte x = s.proc.mm.mem.readByte x

/-- The contract of the code at `entry` that the prologue calls to fill the window tables. -/
def RefreshSpec (prof : Profile) (a : X64Abi) (img : ByteArray) (vm : VmState) (entry : Addr) :
    Prop :=
  ∀ (retIp : Addr) (s : State), s.cpu.rip = entry → RefreshPre prof a img vm retIp s →
    ExecReach prof s (RefreshPost prof a img retIp s)

/-- `rbp` as `emitX64PinFrame` leaves it: the guest stack's host pointer plus the distance of
    guest `r10` from the stack's guest address, less the frame bias, all modulo `2^64`. -/
def pinnedFrame (a : X64Abi) (vm : VmState) (bias : Nat) : BitVec 64 :=
  0xFFFFFFFE00000000#64 + (vm.getReg 10).toBitVec + a.stackPtr - BitVec.ofNat 64 bias

/-- The state the prologue hands to the entry block at image offset `entry`: guest `r0..r9`
    in their host registers, the meter in `r15`, `rbp` pinned, `rsp` at the entry frame whose
    header holds zero, the context pointer, guest `r10`, zero and the entry `rsp`, the saved
    registers and return address above the frame, and the context still holding `vm`. -/
structure FrameReady (prof : Profile) (a : X64Abi) (img : ByteArray) (vm : VmState) (bias : Nat)
    (entry : Nat) (s : State) : Prop where
  env       : HostEnv prof a img s
  rip       : s.cpu.rip = a.codeBase.add entry
  regs      : ∀ i : Fin 10, s.cpu.gpr.get (hostReg i) = (vm.getReg i.val.toUInt8).toBitVec
  cu        : s.cpu.gpr.get r15 = vm.cu.toBitVec
  sp        : s.cpu.gpr.get rsp = a.stackBase.add (a.stackDepth - 264)
  frameTop  : s.cpu.gpr.get rbp = pinnedFrame a vm bias
  slotRet   : load64 s.proc.mm.mem (a.stackBase.add (a.stackDepth - 264)) = 0
  slotCtx   : load64 s.proc.mm.mem (a.stackBase.add (a.stackDepth - 264 + 8)) = a.ctx
  slotR10   : load64 s.proc.mm.mem (a.stackBase.add (a.stackDepth - 264 + 32)) =
                (vm.getReg 10).toBitVec
  slotDepth : load64 s.proc.mm.mem (a.stackBase.add (a.stackDepth - 264 + 40)) = 0
  slotEntry : load64 s.proc.mm.mem (a.stackBase.add (a.stackDepth - 264 + 48)) = a.frameBase
  saved     : SavedFrame a s.proc.mm.mem
  ctx       : EntryCtx a vm s.proc.mm.mem

/-- **Universal prologue.** From any state satisfying the SysV entry contract, the prologue
    emitted from `b` (head at `off`, its call resolved to `rel`, tail at `off + 46`) reaches
    `FrameReady` at the byte after its last load, leaving memory outside the host stack
    untouched: for every image, guest state and frame bias, given the contract `RefreshSpec`
    of the helper it calls. -/
theorem prologue_frameReady (prof : Profile) (a : X64Abi) (img : ByteArray) (b : CodeBuf)
    (refreshTgt : UInt32) (bias off refreshOff : Nat) (rel : Int32) (vm : VmState) (s : State)
    (hwf : AbiWf a) (hbias : bias < 2 ^ 31)
    (hemHead : EmittedAt b (prologueHead b) img off)
    (hcall : CodeBuf.SliceAt img (off + 41) ((callRel32 rel).map byteToU8))
    (hemTail : EmittedAt (emitCallFixup (prologueHead b) refreshTgt)
      (prologueTail (emitCallFixup (prologueHead b) refreshTgt) bias) img (off + 46))
    (hrel : a.codeBase.add (off + 46) + rel.toBitVec.signExtend 64 = a.codeBase.add refreshOff)
    (hroff : refreshOff < a.codeLen)
    (hrefresh : RefreshSpec prof a img vm (a.codeBase.add refreshOff))
    (hpre : AbiEntryPre prof a img off vm s) :
    ExecReach prof s (fun s' =>
      FrameReady prof a img vm bias (off + 46 + (prologueTailInsns bias).flatten.length) s' ∧
      OutsideStack a s.proc.mm.mem s'.proc.mm.mem) := by
  have hslH := slicesAt_of_flatten img prologueHeadInsns off
    (hemHead.to_sliceAt (prologueHead_bytes b)).1
  simp only [prologueHeadInsns, SlicesAt] at hslH
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, -⟩ := hslH
  have hslT := slicesAt_of_flatten img (prologueTailInsns bias) (off + 46)
    (hemTail.to_sliceAt (prologueTail_bytes _ bias)).1
  simp only [prologueTailInsns, SlicesAt] at hslT
  obtain ⟨d1, d2, d3, d3', d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, -⟩ := hslT
  have hD := hwf.stackRoom
  obtain ⟨F, hF⟩ : ∃ F : Addr, F = a.stackBase.add (a.stackDepth - 264) := ⟨_, rfl⟩
  have hfa : ∀ (d : Int32) (k o : Nat), d.toBitVec.signExtend 64 = BitVec.ofNat 64 k →
      a.stackDepth - 264 + k = o →
      F + d.toBitVec.signExtend 64 = a.stackBase.add o :=
    fun d k o hd ho => by
      rw [hF]; exact (addr_add_sext _ _ d k hd).trans (congrArg (Addr.add a.stackBase) ho)
  have e_rdi := hpre.rdi
  have e_rsp := hpre.rsp
  have e_rbx := hpre.rbx
  have e_rbp := hpre.rbp
  have e_r12 := hpre.r12
  have e_r13 := hpre.r13
  have e_r14 := hpre.r14
  have e_r15 := hpre.r15
  obtain ⟨g0, hg0⟩ : ∃ g : Gprs, s.cpu.gpr = g := ⟨_, rfl⟩
  rw [hg0] at e_rdi e_rsp e_rbx e_rbp e_r12 e_r13 e_r14 e_r15
  obtain ⟨v_rax, v_rcx, v_rdx, v_rbx, v_rsp, v_rbp, v_rsi, v_rdi, v_r8, v_r9, v_r10, v_r11,
    v_r12, v_r13, v_r14, v_r15⟩ := g0
  change v_rdi = a.ctx at e_rdi
  change v_rsp = a.stackBase.add a.stackDepth at e_rsp
  change v_rbx = a.saved.rbx at e_rbx
  change v_rbp = a.saved.rbp at e_rbp
  change v_r12 = a.saved.r12 at e_r12
  change v_r13 = a.saved.r13 at e_r13
  change v_r14 = a.saved.r14 at e_r14
  change v_r15 = a.saved.r15 at e_r15
  have h0 : Inv prof a img (ProMem a vm s.proc.mm.mem [0])
      ⟨v_rax, v_rcx, v_rdx, v_rbx, v_rsp, v_rbp, v_rsi, v_rdi, v_r8, v_r9, v_r10, v_r11,
       v_r12, v_r13, v_r14, v_r15⟩ off s :=
    ⟨hpre.env, hpre.rip, hg0, fun x _ => rfl,
     fun j hj => by rw [List.mem_singleton.mp hj]; exact hpre.ret⟩
  refine ExecReach.step
    (h0.push hwf rbx a.stackDepth (ProMem a vm s.proc.mm.mem [1, 0])
      (ProMem.store hwf 1 (by decide) (by decide) _ (by omega) _ e_rbx) c1
      e_rsp (by omega) (by omega)) fun s1 h1 => ?_
  refine ExecReach.step
    (h1.push hwf rbp (a.stackDepth - 8) (ProMem a vm s.proc.mm.mem [2, 1, 0])
      (ProMem.store hwf 2 (by decide) (by decide) _ (by omega) _ e_rbp) c2
      rfl (by omega) (by omega)) fun s2 h2 => ?_
  refine ExecReach.step
    (h2.push hwf r12 (a.stackDepth - 16) (ProMem a vm s.proc.mm.mem [3, 2, 1, 0])
      (ProMem.store hwf 3 (by decide) (by decide) _ (by omega) _ e_r12) c3
      (congrArg (Addr.add a.stackBase) (by omega : a.stackDepth - 8 - 8 = a.stackDepth - 16)) (by omega) (by omega)) fun s3 h3 => ?_
  refine ExecReach.step
    (h3.push hwf r13 (a.stackDepth - 24) (ProMem a vm s.proc.mm.mem [4, 3, 2, 1, 0])
      (ProMem.store hwf 4 (by decide) (by decide) _ (by omega) _ e_r13) c4
      (congrArg (Addr.add a.stackBase) (by omega : a.stackDepth - 16 - 8 = a.stackDepth - 24)) (by omega) (by omega)) fun s4 h4 => ?_
  refine ExecReach.step
    (h4.push hwf r14 (a.stackDepth - 32) (ProMem a vm s.proc.mm.mem [5, 4, 3, 2, 1, 0])
      (ProMem.store hwf 5 (by decide) (by decide) _ (by omega) _ e_r14) c5
      (congrArg (Addr.add a.stackBase) (by omega : a.stackDepth - 24 - 8 = a.stackDepth - 32)) (by omega) (by omega)) fun s5 h5 => ?_
  refine ExecReach.step
    (h5.push hwf r15 (a.stackDepth - 40) (ProMem a vm s.proc.mm.mem [6, 5, 4, 3, 2, 1, 0])
      (ProMem.store hwf 6 (by decide) (by decide) _ (by omega) _ e_r15) c6
      (congrArg (Addr.add a.stackBase) (by omega : a.stackDepth - 32 - 8 = a.stackDepth - 40)) (by omega) (by omega)) fun s6 h6 => ?_
  refine ExecReach.step
    (h6.alu64ri32 .sub (by decide) rsp entryFrameBytes F
      (by
        show Addr.add a.stackBase (a.stackDepth - 40 - 8) -
          entryFrameBytes.toBitVec.signExtend 64 = _
        rw [show entryFrameBytes.toBitVec.signExtend 64 = BitVec.ofNat 64 216 by decide,
            addr_add_sub _ _ _ (by omega), hF]
        exact congrArg (Addr.add a.stackBase) (by omega)) c7) fun s7 h7 => ?_
  refine ExecReach.step
    (h7.storeStack hwf frameOffCtx rdi (a.stackDepth - 8 * 32)
      (ProMem a vm s.proc.mm.mem [32, 6, 5, 4, 3, 2, 1, 0])
      (ProMem.store hwf 32 (by decide) (by decide) _ rfl _ e_rdi) c8
      (hfa frameOffCtx 8 _ (by decide) (by omega)) (by omega)) fun s8 h8 => ?_
  refine ExecReach.step (h8.xor32Self rax c9) fun s9 h9 => ?_
  refine ExecReach.step
    (h9.storeStack hwf frameOffRetAddr rax (a.stackDepth - 8 * 33)
      (ProMem a vm s.proc.mm.mem [33, 32, 6, 5, 4, 3, 2, 1, 0])
      (ProMem.store hwf 33 (by decide) (by decide) _ rfl _ rfl) c10
      (hfa frameOffRetAddr 0 _ (by decide) (by omega)) (by omega)) fun s10 h10 => ?_
  refine ExecReach.step
    (h10.storeStack hwf frameOffCallDepth rax (a.stackDepth - 8 * 28)
      (ProMem a vm s.proc.mm.mem [28, 33, 32, 6, 5, 4, 3, 2, 1, 0])
      (ProMem.store hwf 28 (by decide) (by decide) _ rfl _ rfl) c11
      (hfa frameOffCallDepth 40 _ (by decide) (by omega)) (by omega)) fun s11 h11 => ?_
  refine ExecReach.step
    (h11.storeStack hwf frameOffEntryRsp rsp (a.stackDepth - 8 * 27)
      (ProMem a vm s.proc.mm.mem [27, 28, 33, 32, 6, 5, 4, 3, 2, 1, 0])
      (ProMem.store hwf 27 (by decide) (by decide) _ rfl _ hF) c12
      (hfa frameOffEntryRsp 48 _ (by decide) (by omega)) (by omega)) fun s12 h12 => ?_
  refine ExecReach.step (h12.mov64rr rsi rsp c13) fun s13 h13 => ?_
  have h13' := h13.cast (off' := off + 41) (by rfl)
  refine ExecReach.step
    (h13'.call hwf rel (a.stackDepth - 264) refreshOff
      (fun m => ProMem a vm s.proc.mm.mem [27, 28, 33, 32, 6, 5, 4, 3, 2, 1, 0] m ∧
        load64 m (a.stackBase.add (a.stackDepth - 264 - 8)) = a.codeBase.add (off + 41 + 5))
      (fun m hm hna hmap => by
        have e : a.stackDepth - 264 - 8 = a.stackDepth - 8 * 34 := by omega
        rw [e]
        exact ProMem.storeRet hwf (by decide) _ m hm hna hmap)
      hcall hF (by omega) (by omega) hrel
      (HostSpan.canonicalLa48_implies_x86_canonical hwf.codeCanon prof.feat.la57 hroff))
    fun s14 h14 => ?_
  obtain ⟨R, hR⟩ : ∃ R : Addr, R = a.stackBase.add (a.stackDepth - 264 - 8) := ⟨_, rfl⟩
  rw [← hR] at h14
  have hc46 : off + 46 < a.codeLen := by
    have h1 := d1.1
    have h2 := hpre.env.imgFits
    have h3 : 0 < ((mov64rm rax rdi 80).map byteToU8).length := by decide
    omega
  have pre14 : RefreshPre prof a img vm (a.codeBase.add (off + 46)) s14 := {
    env := h14.env
    ctxReg := by rw [h14.gpr]; exact e_rdi
    frameReg := by rw [h14.gpr]; exact hF
    sp := by rw [h14.gpr]; exact hR.trans (congrArg (Addr.add a.stackBase) (by omega))
    ret := by
      rw [show a.stackDepth - 272 = a.stackDepth - 264 - 8 by omega, ← hR]
      exact h14.mem.2
    retCanon := HostSpan.canonicalLa48_implies_x86_canonical hwf.codeCanon prof.feat.la57 hc46
    ctx := hpre.ctx.of_outside hwf h14.mem.1.1 }
  refine ExecReach.trans (hrefresh _ s14 h14.rip pre14) fun s15 hpost => ?_
  have hrdi15 : s15.cpu.gpr.get rdi = a.ctx :=
    (hpost.regs rdi (by decide) (by decide) (by decide) (by decide)).trans pre14.ctxReg
  have hrsp15 : s15.cpu.gpr.get rsp = F := hpost.sp.trans hF.symm
  obtain ⟨g15, hg15⟩ : ∃ g : Gprs, s15.cpu.gpr = g := ⟨_, rfl⟩
  rw [hg15] at hrdi15 hrsp15
  obtain ⟨w_rax, w_rcx, w_rdx, w_rbx, w_rsp, w_rbp, w_rsi, w_rdi, w_r8, w_r9, w_r10, w_r11,
    w_r12, w_r13, w_r14, w_r15⟩ := g15
  change w_rdi = a.ctx at hrdi15
  change w_rsp = F at hrsp15
  have t15 : Inv prof a img (ProMem a vm s.proc.mm.mem [27, 28, 33, 32, 6, 5, 4, 3, 2, 1, 0])
      ⟨w_rax, w_rcx, w_rdx, w_rbx, w_rsp, w_rbp, w_rsi, w_rdi, w_r8, w_r9, w_r10, w_r11,
       w_r12, w_r13, w_r14, w_r15⟩ (off + 46) s15 :=
    ⟨hpost.env, hpost.rip, hg15, h14.mem.1.1.of_frame hwf hpost.mem,
     h14.mem.1.2.of_frame hwf (by decide) hpost.mem⟩
  have hci : ∀ (d : Int32) (o : Nat), d.toBitVec.signExtend 64 = BitVec.ofNat 64 o →
      w_rdi + d.toBitVec.signExtend 64 = a.ctx.add o := fun d o hd => by
    rw [hrdi15]; exact ctx_ea a.ctx d o hd
  have hcw : ∀ (S : List Nat) (k : Nat), k < 35 → ∀ m, ProMem a vm s.proc.mm.mem S m →
      load64 m (a.ctx.add (8 * k)) = ctxWord a vm k := fun S k hk m hm =>
    (hpre.ctx.of_outside hwf hm.1).word k hk
  have hsp15 : ∀ (d : Int32) (k o : Nat), d.toBitVec.signExtend 64 = BitVec.ofNat 64 k →
      a.stackDepth - 264 + k = o →
      w_rsp + d.toBitVec.signExtend 64 = a.stackBase.add o := fun d k o hd ho => by
    rw [hrsp15]; exact hfa d k o hd ho
  refine ExecReach.step
    (t15.loadCtx rax rdi 80 (8 * 10) (ctxWord a vm 10) (hcw _ 10 (by decide)) d1
      (hci 80 (8 * 10) (by decide)) (by decide)) fun s16 t16 => ?_
  refine ExecReach.step
    (t16.storeStack hwf frameOffGuestR10 rax (a.stackDepth - 8 * 29)
      (ProMem a vm s.proc.mm.mem [29, 27, 28, 33, 32, 6, 5, 4, 3, 2, 1, 0])
      (ProMem.store hwf 29 (by decide) (by decide) _ rfl _ rfl) d2
      (hsp15 frameOffGuestR10 32 _ (by decide) (by omega)) (by omega)) fun s17 t17 => ?_
  refine ExecReach.step (t17.mov64ri rbp _ d3) fun s18' t18' => ?_
  refine ExecReach.step (t18'.add64rr rbp rax d3') fun s18 t18 => ?_
  refine ExecReach.step
    (t18.loadCtx rcx rdi ctxOffStackPtr (8 * 15) (ctxWord a vm 15) (hcw _ 15 (by decide)) d4
      (hci ctxOffStackPtr (8 * 15) (by decide)) (by decide)) fun s19 t19 => ?_
  refine ExecReach.step (t19.pinFrame bias hbias d5) fun s20 t20 => ?_
  refine ExecReach.step
    (t20.loadCtx r15 rdi ctxOffCu (8 * 11) (ctxWord a vm 11) (hcw _ 11 (by decide)) d6
      (hci ctxOffCu (8 * 11) (by decide)) (by decide)) fun s21 t21 => ?_
  refine ExecReach.step
    (t21.loadCtx rbx rdi 0 (8 * 0) (ctxWord a vm 0) (hcw _ 0 (by decide)) d7
      (hci 0 (8 * 0) (by decide)) (by decide)) fun s22 t22 => ?_
  refine ExecReach.step
    (t22.loadCtx rsi rdi 16 (8 * 2) (ctxWord a vm 2) (hcw _ 2 (by decide)) d8
      (hci 16 (8 * 2) (by decide)) (by decide)) fun s23 t23 => ?_
  refine ExecReach.step
    (t23.loadCtx r8 rdi 24 (8 * 3) (ctxWord a vm 3) (hcw _ 3 (by decide)) d9
      (hci 24 (8 * 3) (by decide)) (by decide)) fun s24 t24 => ?_
  refine ExecReach.step
    (t24.loadCtx r9 rdi 32 (8 * 4) (ctxWord a vm 4) (hcw _ 4 (by decide)) d10
      (hci 32 (8 * 4) (by decide)) (by decide)) fun s25 t25 => ?_
  refine ExecReach.step
    (t25.loadCtx r10 rdi 40 (8 * 5) (ctxWord a vm 5) (hcw _ 5 (by decide)) d11
      (hci 40 (8 * 5) (by decide)) (by decide)) fun s26 t26 => ?_
  refine ExecReach.step
    (t26.loadCtx r11 rdi 48 (8 * 6) (ctxWord a vm 6) (hcw _ 6 (by decide)) d12
      (hci 48 (8 * 6) (by decide)) (by decide)) fun s27 t27 => ?_
  refine ExecReach.step
    (t27.loadCtx r12 rdi 56 (8 * 7) (ctxWord a vm 7) (hcw _ 7 (by decide)) d13
      (hci 56 (8 * 7) (by decide)) (by decide)) fun s28 t28 => ?_
  refine ExecReach.step
    (t28.loadCtx r13 rdi 64 (8 * 8) (ctxWord a vm 8) (hcw _ 8 (by decide)) d14
      (hci 64 (8 * 8) (by decide)) (by decide)) fun s29 t29 => ?_
  refine ExecReach.step
    (t29.loadCtx r14 rdi 72 (8 * 9) (ctxWord a vm 9) (hcw _ 9 (by decide)) d15
      (hci 72 (8 * 9) (by decide)) (by decide)) fun s30 t30 => ?_
  refine ExecReach.step
    (t30.loadCtx rdi rdi 8 (8 * 1) (ctxWord a vm 1) (hcw _ 1 (by decide)) d16
      (hci 8 (8 * 1) (by decide)) (by decide)) fun s31 t31 => ?_
  have tE := t31.cast (off' := off + 46 + (prologueTailInsns bias).flatten.length)
    (by rw [← endOff_eq]; rfl)
  have hsl := tE.mem.2
  refine ExecReach.refl ⟨{
    env := tE.env
    rip := tE.rip
    regs := by
      intro i
      rw [tE.gpr]
      rcases i with ⟨i, hi⟩
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
          i = 9 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    cu := by rw [tE.gpr]; rfl
    sp := by rw [tE.gpr]; exact hrsp15.trans hF
    frameTop := by rw [tE.gpr]; rfl
    slotRet := by
      rw [show a.stackDepth - 264 = a.stackDepth - 8 * 33 by omega]
      exact hsl 33 (by decide)
    slotCtx := by
      rw [show a.stackDepth - 264 + 8 = a.stackDepth - 8 * 32 by omega]
      exact hsl 32 (by decide)
    slotR10 := by
      rw [show a.stackDepth - 264 + 32 = a.stackDepth - 8 * 29 by omega]
      exact hsl 29 (by decide)
    slotDepth := by
      rw [show a.stackDepth - 264 + 40 = a.stackDepth - 8 * 28 by omega]
      exact hsl 28 (by decide)
    slotEntry := by
      rw [show a.stackDepth - 264 + 48 = a.stackDepth - 8 * 27 by omega]
      exact hsl 27 (by decide)
    saved := ⟨hsl 6 (by decide), hsl 5 (by decide), hsl 4 (by decide), hsl 3 (by decide),
              hsl 2 (by decide), hsl 1 (by decide), hsl 0 (by decide)⟩
    ctx := hpre.ctx.of_outside hwf tE.mem.1 }, tE.mem.1⟩

#trjitt_verify_axioms emitX64Prologue_eq
#trjitt_verify_axioms prologueHead_bytes
#trjitt_verify_axioms prologueTail_bytes
#trjitt_verify_axioms prologue_frameReady

end Trjitt.Backend.X64Adequacy
