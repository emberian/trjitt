import Trjitt.Backend.X64OpSimTrap
import Trjitt.Backend.X64EntryExit

/-!
# The shared fault dispatcher of the x86-64 backend

Single steps of the instructions `emitX64FaultShared` and a fault stub use that had no step
lemma keeping the thread record and the alignment-check flag (`Next`): the `rip`-relative
`lea`, the three narrow loads, `and r32, imm`, the 32-bit immediate shift, `mov r32, imm32`
and `jmp rel32`.

`faultShared_head` walks a fault stub and the dispatcher up to its first push: the eight
instructions that read the fault descriptor out of the code image and write no memory.
-/

namespace Trjitt.Backend.X64OpSimFault

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64Adequacy

/-! ## Single steps -/

theorem checkAccess_rip_rf (feat : Features) (s : State) (sp : HostSpan)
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

/-- Decoding of `lea rdx, [rip + disp32]`. -/
theorem decode_leaRip_rdx (feat : Features) (fetch : Nat → Option Byte) (disp : Int32)
    (hf : FetchMatches fetch (leaRipRel rdx disp)) :
    Decode.decode feat fetch =
      .ok ⟨.lea, 64,
           [.reg ⟨64, 2, false⟩,
            .mem ⟨none, none, none, 1, Decode.sext 32 64 disp.toUInt32.toNat, true, false, 0⟩],
           7, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [leaRipRel, le32i, le32])
  have hb1 := hf 1 (by simp [leaRipRel, le32i, le32])
  have hb2 := hf 2 (by simp [leaRipRel, le32i, le32])
  have hb3 := hf 3 (by simp [leaRipRel, le32i, le32])
  have hb4 := hf 4 (by simp [leaRipRel, le32i, le32])
  have hb5 := hf 5 (by simp [leaRipRel, le32i, le32])
  have hb6 := hf 6 (by simp [leaRipRel, le32i, le32])
  simp only [leaRipRel, le32i, le32, List.cons_append, List.nil_append, List.getElem_cons_zero,
    List.getElem_cons_succ] at hb0 hb1 hb2 hb3 hb4 hb5 hb6
  have hr : rexByte true (decide (rdx.val ≥ 8)) false false = 0x48#8 := by decide
  have hm : modrmByte 0 rdx.val 5 = 0x15#8 := by decide
  rw [hr] at hb0
  rw [hm] at hb2
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (by decide) (by decide)
  have hle := readLE4_u32 fetch 3 (by omega) disp.toUInt32 hb3 hb4 hb5 hb6
  trjitt_x86_decode

/-- `LEA rdx, [rip + disp32]`: `rdx` is the address `disp` past the end of the instruction. -/
theorem next_leaRip_rdx (prof : Profile) (s : State) (disp : Int32)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (leaRipRel rdx disp)) :
    ExecSteps prof 1 s (fun s' =>
      Next s s' (s.cpu.rip.add 7)
        (s.cpu.gpr.set rdx (s.cpu.rip.add 7 + disp.toBitVec.signExtend 64)) s.proc.mm.mem) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_leaRip_rdx prof.feat f disp) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.lea, effOffset]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, ?_, rfl, rfl, by simp [htf], by simp [hac], rfl⟩⟩
  simp [hsext, rdx]

/-- `MOV r32, [base + disp]` from a readable span. -/
theorem next_mov32rm (prof : Profile) (s : State) (dst base : X64Reg) (disp : Int32)
    (sp : HostSpan) (off : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .read)
    (hin : off + 4 ≤ sp.len)
    (hea : s.cpu.gpr.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov32rm dst base disp)) :
    ExecSteps prof 1 s (fun s' =>
      Next s s' (s.cpu.rip.add (mov32rm dst base disp).length)
        (s.cpu.gpr.set dst
          ((ZellicX86.ofBytesLE 32 (readBytes s.proc.mm.mem (Addr.add sp.base off) 4)).setWidth 64))
        s.proc.mm.mem) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov32rm prof.feat f dst base disp) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.mov, readOp, memRef, effOffset, Prog.read]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) = Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (32 / 8 : Nat) = 4 by decide,
      checkAccess_rip_rf prof.feat s sp .read _ off 4 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, ?_, rfl, rfl, htf, hac, rfl⟩⟩
  simp

/-- `MOVZX r32, word [base + disp]` from a readable span. -/
theorem next_movzx16rm (prof : Profile) (s : State) (dst base : X64Reg) (disp : Int32)
    (sp : HostSpan) (off : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .read)
    (hin : off + 2 ≤ sp.len)
    (hea : s.cpu.gpr.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hcode : BytesAt prof.feat s s.cpu.rip (movzx16rm dst base disp)) :
    ExecSteps prof 1 s (fun s' =>
      Next s s' (s.cpu.rip.add (movzx16rm dst base disp).length)
        (s.cpu.gpr.set dst
          ((ZellicX86.ofBytesLE 16 (readBytes s.proc.mm.mem (Addr.add sp.base off) 2)).setWidth 64))
        s.proc.mm.mem) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_movzx16rm prof.feat f dst base disp) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.movzx, readOp, memRef, effOffset, Prog.read]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) = Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (16 / 8 : Nat) = 2 by decide,
      checkAccess_rip_rf prof.feat s sp .read _ off 2 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, ?_, rfl, rfl, htf, hac, rfl⟩⟩
  simp

/-- `MOVZX r32, byte [base + disp]` from a readable span. -/
theorem next_movzx8rm (prof : Profile) (s : State) (dst base : X64Reg) (disp : Int32)
    (sp : HostSpan) (off : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .read)
    (hin : off + 1 ≤ sp.len)
    (hea : s.cpu.gpr.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hcode : BytesAt prof.feat s s.cpu.rip (movzx8rm dst base disp)) :
    ExecSteps prof 1 s (fun s' =>
      Next s s' (s.cpu.rip.add (movzx8rm dst base disp).length)
        (s.cpu.gpr.set dst
          ((ZellicX86.ofBytesLE 8 (readBytes s.proc.mm.mem (Addr.add sp.base off) 1)).setWidth 64))
        s.proc.mm.mem) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_movzx8rm prof.feat f dst base disp) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.movzx, readOp, memRef, effOffset, Prog.read]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) = Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (8 / 8 : Nat) = 1 by decide,
      checkAccess_rip_rf prof.feat s sp .read _ off 1 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, ?_, rfl, rfl, htf, hac, rfl⟩⟩
  simp

set_option linter.unusedSimpArgs false in
/-- `ALU32 r32, imm32` (`ADD`/`OR`/`AND`/`SUB`/`XOR`, zero-extending to 64 bits). -/
theorem next_alu32ri32 (prof : Profile) (s : State) (op : X64AluOp) (hop : op ≠ .cmp)
    (dst : X64Reg) (imm : Int32) (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu32ri32 op dst imm)) :
    ExecSteps prof 1 s (fun s' =>
      Next s s' (s.cpu.rip.add (alu32ri32 op dst imm).length)
        (s.cpu.gpr.set dst
          ((evalX64Alu op ((s.cpu.gpr.get dst).setWidth 32) imm.toBitVec).setWidth 64))
        s.proc.mm.mem) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_alu32ri32 prof.feat f op dst imm) ?_
  have himm : BitVec.ofNat 32 imm.toUInt32.toNat = imm.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    have : imm.toUInt32.toNat = imm.toBitVec.toNat := rfl
    simp [this]
  cases op with
  | cmp => exact absurd rfl hop
  | add | sub | and | or | xor =>
    simp only [X64AluOp.toMn, evalX64Alu]
    trjitt_x86_req
    refine ⟨_, rfl, ⟨rfl, ?_, rfl, rfl, by simp [Rflags.arith, htf], by simp [Rflags.arith, hac], rfl⟩⟩
    simp [himm, bitvec_add_zero_bool, bitvec_sub_zero_bool]

/-- `SHIFT32 r32, imm8` (`SHL`/`SHR`/`SAR`, count masked mod 32, zero-extended to 64 bits). -/
theorem next_shift32imm (prof : Profile) (s : State) (op : X64ShiftOp) (dst : X64Reg) (imm : UInt8)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (shift32imm op dst imm)) :
    ExecSteps prof 1 s (fun s' =>
      Next s s' (s.cpu.rip.add (shift32imm op dst imm).length)
        (s.cpu.gpr.set dst
          ((evalX64Shift op ((s.cpu.gpr.get dst).setWidth 32) (imm.toNat % 32)).setWidth 64))
        s.proc.mm.mem) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_shift32imm prof.feat f op dst imm) ?_
  have himm : (BitVec.ofNat 8 imm.toNat).toNat = imm.toNat := by
    have hlt : imm.toNat < 2 ^ 8 := imm.toBitVec.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  cases op <;> (
    simp only [X64ShiftOp.toMn, evalX64Shift]
    trjitt_x86_req
    by_cases hc0 : imm.toNat % 32 = 0
    · simp only [himm, hc0, ↓reduceIte]
      trjitt_x86_req
      refine ⟨_, rfl, ⟨rfl, ?_, rfl, rfl, htf, hac, rfl⟩⟩
      simp
    · have hlt32 : imm.toNat % 32 < 32 := Nat.mod_lt _ (by omega)
      by_cases hc1 : imm.toNat % 32 = 1
      · simp only [himm, hc1, ↓reduceIte]
        trjitt_x86_req
        refine ⟨_, rfl, ⟨rfl, ?_, rfl, rfl, by simp [Rflags.arith, htf],
          by simp [Rflags.arith, hac], rfl⟩⟩
        simp [hc1]
      · simp only [himm, hc0, hc1, hlt32, ↓reduceIte]
        trjitt_x86_req
        refine ⟨_, rfl, ⟨rfl, ?_, rfl, rfl, by simp [Rflags.arith, htf],
          by simp [Rflags.arith, hac], rfl⟩⟩
        simp)

/-- `MOV r32, imm32` (zero-extending to 64 bits). -/
theorem next_mov32ri (prof : Profile) (s : State) (dst : X64Reg) (imm : UInt32)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov32ri dst imm)) :
    ExecSteps prof 1 s (fun s' =>
      Next s s' (s.cpu.rip.add (mov32ri dst imm).length)
        (s.cpu.gpr.set dst (imm.toBitVec.setWidth 64)) s.proc.mm.mem) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov32ri prof.feat f dst imm) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, ?_, rfl, rfl, htf, hac, rfl⟩⟩
  have himm : BitVec.ofNat 32 imm.toNat = imm.toBitVec := by
    apply BitVec.eq_of_toNat_eq; simp
  simp [himm]

/-- `JMP rel32` to a canonical target. -/
theorem next_jmpRel32 (prof : Profile) (s : State) (off : Int32)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hcan : Addr.canonical prof.feat.la57 ((s.cpu.rip.add 5) + off.toBitVec.signExtend 64) = true)
    (hcode : BytesAt prof.feat s s.cpu.rip (jmpRel32 off)) :
    ExecSteps prof 1 s (fun s' =>
      Next s s' ((s.cpu.rip.add 5) + off.toBitVec.signExtend 64) s.cpu.gpr s.proc.mm.mem) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_jmpRel32 prof.feat f off) ?_
  have hsext : BitVec.ofNat 64 (Decode.sext 32 64 off.toUInt32.toNat) = off.toBitVec.signExtend 64 := by
    simpa using decode_sext32_64_toNat off.toUInt32
  trjitt_x86_req
  simp only [hsext, hcan, ↓reduceIte]
  trjitt_x86_req
  exact ⟨_, rfl, ⟨by simp [hsext], rfl, rfl, rfl, htf, hac, rfl⟩⟩

/-! ## The dispatcher up to its first push -/

/-- The activation invariant at image offset `off`, with the span `dsp` readable. -/
structure FInv (prof : Profile) (a : X64Abi) (img : ByteArray) (dsp : HostSpan)
    (M : ZellicX86.Memory → Prop) (off : Nat) (s : State) : Prop where
  inv : Inv prof a img M s.cpu.gpr off s
  rd  : X86SpanPerm prof.feat s dsp .read

theorem FInv.next {prof : Profile} {a : X64Abi} {img : ByteArray} {dsp : HostSpan}
    {M : ZellicX86.Memory → Prop} {off : Nat} {s : State} (h : FInv prof a img dsp M off s)
    {L : Nat} {G' : Gprs} {s' : State} (hn : Next s s' (s.cpu.rip.add L) G' s.proc.mm.mem) :
    FInv prof a img dsp M (off + L) s' :=
  ⟨⟨h.inv.env.next_same hn, by rw [hn.rip, h.inv.rip, addr_add_add], rfl,
      by rw [hn.mem]; exact h.inv.mem⟩,
    x86_spanPerm_of_same_mem_pkru h.rd hn.mem hn.pkru⟩

theorem FInv.jump {prof : Profile} {a : X64Abi} {img : ByteArray} {dsp : HostSpan}
    {M : ZellicX86.Memory → Prop} {off : Nat} {s : State} (h : FInv prof a img dsp M off s)
    {tgt : Nat} {G' : Gprs} {s' : State} (hn : Next s s' (a.codeBase.add tgt) G' s.proc.mm.mem) :
    FInv prof a img dsp M tgt s' :=
  ⟨⟨h.inv.env.next_same hn, hn.rip, rfl, by rw [hn.mem]; exact h.inv.mem⟩,
    x86_spanPerm_of_same_mem_pkru h.rd hn.mem hn.pkru⟩

/-- The address of descriptor `fidx` in a table at image offset `T`. -/
theorem lea_desc (cb : Addr) (T : Nat) (fidx : UInt32) :
    cb.add T + fidx.toBitVec.setWidth 64 * BitVec.ofNat 64 (2 ^ 3) +
      (0 : Int32).toBitVec.signExtend 64 = cb.add (T + 8 * fidx.toNat) := by
  have h0 : (0 : Int32).toBitVec.signExtend 64 = 0#64 := by first | rfl | decide
  have hlt : fidx.toBitVec.toNat < 2 ^ 32 := fidx.toBitVec.isLt
  have hn : fidx.toNat = fidx.toBitVec.toNat := rfl
  rw [h0]
  apply BitVec.eq_of_toNat_eq
  simp only [Addr.add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    BitVec.toNat_setWidth, hn]
  omega

/-- **A fault stub and the dispatcher up to its first push.** From the first byte of the stub
    `mov eax, fidx; jmp faultShared` at image offset `S`, with the dispatcher at `F` and the
    fault table at `T`, eight steps leave `rdx` at descriptor `fidx`, `rcx` holding its first
    four bytes, `r15` raised by its bytes 4..5 and `rax` holding its byte 7, each
    zero-extended. Memory and every other register are as before. The descriptor's eight
    bytes must be readable; `HostEnv` grants read access to the context and the host stack
    only. -/
theorem faultShared_head (prof : Profile) (a : X64Abi) (img : ByteArray) (S F T : Nat)
    (fidx : UInt32) (s : State)
    (hreach : a.codeLen < 2 ^ 31) (henv : HostEnv prof a img s) (hrip : s.cpu.rip = a.codeBase.add S)
    (hrd : X86SpanPerm prof.feat s ⟨a.codeBase.add (T + 8 * fidx.toNat), 8⟩ .read)
    (hSin : S + (mov32ri rax fidx).length + 5 ≤ img.size) (hFin : F < img.size)
    (hTin : T ≤ img.size)
    (c1 : CodeBuf.SliceAt img S ((mov32ri rax fidx).map byteToU8))
    (c2 : CodeBuf.SliceAt img (S + (mov32ri rax fidx).length)
      ((jmpRel32 (rel32Disp (S + (mov32ri rax fidx).length + 5) F)).map byteToU8))
    (cF : SlicesAt img F
      [leaRipRel rdx (rel32Disp (F + 7) T), lea64Sib rdx rdx rax ⟨3, by decide⟩ 0,
       mov32rm rcx rdx 0, movzx16rm rax rdx 4, alu64rr .add r15 rax, movzx8rm rax rdx 7]) :
    ExecSteps prof 8 s (fun t =>
      FInv prof a img ⟨a.codeBase.add (T + 8 * fidx.toNat), 8⟩ (fun m => m = s.proc.mm.mem)
        (F + 7 + (lea64Sib rdx rdx rax ⟨3, by decide⟩ 0).length + (mov32rm rcx rdx 0).length +
          (movzx16rm rax rdx 4).length + (alu64rr .add r15 rax).length +
          (movzx8rm rax rdx 7).length) t ∧
      t.cpu.gpr.get rcx = (ZellicX86.ofBytesLE 32 (readBytes s.proc.mm.mem
        (a.codeBase.add (T + 8 * fidx.toNat)) 4)).setWidth 64 ∧
      t.cpu.gpr.get r15 = s.cpu.gpr.get r15 + (ZellicX86.ofBytesLE 16 (readBytes s.proc.mm.mem
        ((a.codeBase.add (T + 8 * fidx.toNat)).add 4) 2)).setWidth 64 ∧
      t.cpu.gpr.get rax = (ZellicX86.ofBytesLE 8 (readBytes s.proc.mm.mem
        ((a.codeBase.add (T + 8 * fidx.toNat)).add 7) 1)).setWidth 64 ∧
      t.cpu.gpr.get rdx = a.codeBase.add (T + 8 * fidx.toNat) ∧
      ∀ r, r ≠ rax → r ≠ rcx → r ≠ rdx → r ≠ r15 → t.cpu.gpr.get r = s.cpu.gpr.get r) := by
  have hfit := henv.imgFits
  simp only [SlicesAt] at cF
  obtain ⟨f1, f2, f3, f4, f5, f6, -⟩ := cF
  have hF7 : F + 7 ≤ img.size := f1.1
  have h0 : FInv prof a img ⟨a.codeBase.add (T + 8 * fidx.toNat), 8⟩
      (fun m => m = s.proc.mm.mem) S s := ⟨⟨henv, hrip, rfl, rfl⟩, hrd⟩
  refine ExecSteps.trans (n1 := 1) (n2 := 7)
    (next_mov32ri prof s rax fidx henv.tf henv.ac (h0.inv.code c1)) fun s1 n1 => ?_
  have h1 := h0.next n1
  have g1 := n1.gpr
  have e2 : (s1.cpu.rip.add 5) +
      (rel32Disp (S + (mov32ri rax fidx).length + 5) F).toBitVec.signExtend 64 =
      a.codeBase.add F := by
    rw [h1.inv.rip, addr_add_add, rel32_target_exact _ _ _ (by omega) (by omega)]
  refine ExecSteps.trans (n1 := 1) (n2 := 6)
    (next_jmpRel32 prof s1 _ h1.inv.env.tf h1.inv.env.ac
      (by rw [e2]; exact (henv.loaded F hFin).1) (h1.inv.code c2)) fun s2 n2 => ?_
  rw [e2] at n2
  have h2 := h1.jump n2
  have g2 := n2.gpr
  refine ExecSteps.trans (n1 := 1) (n2 := 5)
    (next_leaRip_rdx prof s2 _ h2.inv.env.tf h2.inv.env.ac (h2.inv.code f1)) fun s3 n3 => ?_
  have h3 := h2.next n3
  have g3 : s3.cpu.gpr = s2.cpu.gpr.set rdx (a.codeBase.add T) := by
    rw [n3.gpr, h2.inv.rip, addr_add_add, rel32_target_exact _ _ _ (by omega) (by omega)]
  refine ExecSteps.trans (n1 := 1) (n2 := 4)
    (next_lea64Sib prof s3 rdx rdx rax ⟨3, by decide⟩ 0 (by decide) h3.inv.env.tf
      h3.inv.env.ac (h3.inv.code f2)) fun s4 n4 => ?_
  have h4 := h3.next n4
  have r4 : s4.cpu.gpr.get rdx = a.codeBase.add (T + 8 * fidx.toNat) := by
    rw [n4.gpr, gprs_get_set_self, g3, gprs_get_set_self,
      gprs_get_set_ne _ (show rdx ≠ rax by decide), g2, g1, gprs_get_set_self]
    exact lea_desc _ _ _
  have g4 := n4.gpr
  refine ExecSteps.trans (n1 := 1) (n2 := 3)
    (next_mov32rm prof s4 rcx rdx 0 ⟨a.codeBase.add (T + 8 * fidx.toNat), 8⟩ 0 h4.inv.env.tf
      h4.inv.env.ac h4.rd (show 0 + 4 ≤ 8 by decide)
      (by rw [r4]; exact ctx_ea _ 0 0 (by decide)) (h4.inv.code f3)) fun s5 n5 => ?_
  have h5 := h4.next n5
  have g5 := n5.gpr
  have r5 : s5.cpu.gpr.get rdx = a.codeBase.add (T + 8 * fidx.toNat) := by
    rw [g5, gprs_get_set_ne _ (show rcx ≠ rdx by decide), r4]
  refine ExecSteps.trans (n1 := 1) (n2 := 2)
    (next_movzx16rm prof s5 rax rdx 4 ⟨a.codeBase.add (T + 8 * fidx.toNat), 8⟩ 4 h5.inv.env.tf
      h5.inv.env.ac h5.rd (show 4 + 2 ≤ 8 by decide)
      (by rw [r5]; exact ctx_ea _ 4 4 (by decide)) (h5.inv.code f4)) fun s6 n6 => ?_
  have h6 := h5.next n6
  have g6 := n6.gpr
  refine ExecSteps.trans (n1 := 1) (n2 := 1)
    (next_alu64rr prof s6 .add (by decide) r15 rax h6.inv.env.tf h6.inv.env.ac
      (h6.inv.code f5)) fun s7 n7 => ?_
  have h7 := h6.next n7
  have g7 := n7.gpr
  have r7 : s7.cpu.gpr.get rdx = a.codeBase.add (T + 8 * fidx.toNat) := by
    rw [g7, gprs_get_set_ne _ (show r15 ≠ rdx by decide), g6,
      gprs_get_set_ne _ (show rax ≠ rdx by decide), r5]
  refine (next_movzx8rm prof s7 rax rdx 7 ⟨a.codeBase.add (T + 8 * fidx.toNat), 8⟩ 7
      h7.inv.env.tf h7.inv.env.ac h7.rd (show 7 + 1 ≤ 8 by decide)
      (by rw [r7]; exact ctx_ea _ 7 7 (by decide)) (h7.inv.code f6)).mono fun s8 n8 => ?_
  have h8 := h7.next n8
  have g8 := n8.gpr
  have m4 : s4.proc.mm.mem = s.proc.mm.mem := h4.inv.mem
  have m5 : s5.proc.mm.mem = s.proc.mm.mem := h5.inv.mem
  have m7 : s7.proc.mm.mem = s.proc.mm.mem := h7.inv.mem
  refine ⟨h8, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g8, gprs_get_set_ne _ (show rax ≠ rcx by decide), g7,
      gprs_get_set_ne _ (show r15 ≠ rcx by decide), g6,
      gprs_get_set_ne _ (show rax ≠ rcx by decide), g5, gprs_get_set_self, m4]
    show (ZellicX86.ofBytesLE 32 (readBytes s.proc.mm.mem
      ((a.codeBase.add (T + 8 * fidx.toNat)).add 0) 4)).setWidth 64 = _
    rw [addr_add_zero]
  · rw [g8, gprs_get_set_ne _ (show rax ≠ r15 by decide), g7, gprs_get_set_self]
    show s6.cpu.gpr.get r15 + s6.cpu.gpr.get rax = _
    rw [g6, gprs_get_set_self, gprs_get_set_ne _ (show rax ≠ r15 by decide), g5,
      gprs_get_set_ne _ (show rcx ≠ r15 by decide), g4,
      gprs_get_set_ne _ (show rdx ≠ r15 by decide), g3,
      gprs_get_set_ne _ (show rdx ≠ r15 by decide), g2, g1,
      gprs_get_set_ne _ (show rax ≠ r15 by decide), m5]
  · rw [g8, gprs_get_set_self, m7]
  · rw [g8, gprs_get_set_ne _ (show rax ≠ rdx by decide), r7]
  · intro r ha hc hd h15
    rw [g8, gprs_get_set_ne _ ha.symm, g7, gprs_get_set_ne _ h15.symm, g6,
      gprs_get_set_ne _ ha.symm, g5, gprs_get_set_ne _ hc.symm, g4, gprs_get_set_ne _ hd.symm,
      g3, gprs_get_set_ne _ hd.symm, g2, g1, gprs_get_set_ne _ ha.symm]

#trjitt_verify_axioms decode_leaRip_rdx
#trjitt_verify_axioms next_leaRip_rdx
#trjitt_verify_axioms next_mov32rm
#trjitt_verify_axioms next_movzx16rm
#trjitt_verify_axioms next_movzx8rm
#trjitt_verify_axioms next_alu32ri32
#trjitt_verify_axioms next_shift32imm
#trjitt_verify_axioms next_mov32ri
#trjitt_verify_axioms next_jmpRel32
#trjitt_verify_axioms lea_desc
#trjitt_verify_axioms faultShared_head

end Trjitt.Backend.X64OpSimFault
