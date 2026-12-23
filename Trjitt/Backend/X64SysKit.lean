import Trjitt.Backend.X64CallKit
import Trjitt.Backend.X64LazyWidthSteps

/-!
# Tracked steps of the syscall trampoline

`mov dword [m], imm32`, the null-table probe `cmp qword [rdx + 0x108], -1`, the call out of the
image, and `jcc rel32` on a 32-bit test or compare.
-/

namespace Trjitt.Backend.X64CallKit

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64HostOracle (rd64 rd32 rd64_congr rd32_congr span_add_toNat)
open Trjitt.Backend.X64StoreFault
open Trjitt.Backend.X64Adequacy

namespace KY

variable {prof : Profile} {pk : BitVec 32} {df : Bool} {s : State} {e : Addr} {k : Nat}
  {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}

/-- `MOV dword [base + disp], imm32`. -/
theorem mov32mi (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (base : X64Reg)
    (disp : Int32) (imm : UInt32) (sp : HostSpan) (off : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (Trjitt.Emit.X64Encoder.mov32mi base disp imm))
    (hperm : X86SpanPerm prof.feat s sp .write) (hin : off + 4 ≤ sp.len)
    (hea : g.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e (k + (Trjitt.Emit.X64Encoder.mov32mi base disp imm).length), g,
        wr32 mem (Addr.add sp.base off) imm.toBitVec, vec, cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc
    (fun f => X64Lazy.decode_mov32mi prof.feat f base disp imm) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.mov, readOp, writeOp, memRef, effOffset, Prog.write]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) = Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (32 / 8 : Nat) = 4 by decide,
      X64OpSimFault.checkAccess_rip_rf prof.feat s sp .write _ off 4 _ false hac hperm hin]
  trjitt_x86_req
  have himm : BitVec.ofNat 32 imm.toNat = imm.toBitVec := by
    apply BitVec.eq_of_toNat_eq; simp
  refine ⟨_, rfl, ⟨rip_step hrip rfl, rfl, by simp [State.withMem, wr32, himm], rfl, rfl, rfl, htf,
    hac, rfl, rfl, hss⟩⟩

theorem sub_beq_zero (x y : BitVec 64) : (x - y == 0#64) = (x == y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro h
    have := congrArg (· + y) h
    simpa [BitVec.sub_add_cancel] using this
  · rintro rfl
    simp

/-- `cmp qword [rdx + 0x108], -1`. -/
def probeBytes : List Byte := [0x48#8, 0x83#8, 0xBA#8, 0x08#8, 0x01#8, 0x00#8, 0x00#8, 0xFF#8]

theorem decode_probe (feat : Features) (fetch : Nat → Option Byte)
    (hf : FetchMatches fetch probeBytes) :
    Decode.decode feat fetch =
      .ok ⟨.cmp, 64,
           [.mem ⟨none, some 2, none, 1, 0x108, false, false, 64⟩, .imm 64 (2 ^ 64 - 1)],
           8, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by decide)
  have hb1 := hf 1 (by decide)
  have hb2 := hf 2 (by decide)
  have hb3 := hf 3 (by decide)
  have hb4 := hf 4 (by decide)
  have hb5 := hf 5 (by decide)
  have hb6 := hf 6 (by decide)
  have hb7 := hf 7 (by decide)
  simp only [probeBytes, List.getElem_cons_zero, List.getElem_cons_succ]
    at hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (by decide) (by decide)
  have hle := readLE4_u32 fetch 3 (by omega) 0x108 hb3 hb4 hb5 hb6
  trjitt_x86_decode

theorem decode_probe_rdx (feat : Features) (fetch : Nat → Option Byte)
    (hf : FetchMatches fetch probeBytes) :
    Decode.decode feat fetch =
      .ok ⟨.cmp, 64,
           [.mem ⟨none, some rdx.val, none, 1, 0x108, false, false, 64⟩, .imm 64 (2 ^ 64 - 1)],
           8, none, false, none, false, 0⟩ := decode_probe feat fetch hf

theorem probe (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (sp : HostSpan) (off : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) probeBytes)
    (hperm : X86SpanPerm prof.feat s sp .read) (hin : off + 8 ≤ sp.len)
    (hea : g.get rdx + BitVec.ofNat 64 0x108 = Addr.add sp.base off) :
    ExecSteps prof 1 s (fun s' => ∃ cf', Is pk df s'
      ⟨Addr.add e (k + 8), g, mem, vec, cf',
        rd64 mem (Addr.add sp.base off) == BitVec.allOnes 64⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_probe_rdx prof.feat f) ?_
  dsimp only [exec, Sem.cmp, alu, readOp, memRef, effOffset, Prog.read]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get rdx + 0 * BitVec.ofNat 64 1 + BitVec.ofNat 64 0x108 =
      Addr.add sp.base off := by simpa using hea
  rw [haddr, show (64 / 8 : Nat) = 8 by decide,
      X64OpSimFault.checkAccess_rip_rf prof.feat s sp .read _ off 8 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, _, ⟨rip_step hrip rfl, rfl, rfl, rfl, rfl, ?_, by simp [Rflags.arith, htf],
    by simp [Rflags.arith, hac], by simp [Rflags.arith], rfl, hss⟩⟩
  simp [Rflags.arith, rd64]
  exact sub_beq_zero _ _

end KY

section Kit

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {lo hi : Nat} {c : Bool} {s0 s : State}
  {k : Nat} {g : Gprs} {F : List Fact}

theorem CS.storeI (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (base : X64Reg)
    (disp : Int32) (imm : UInt32) (l : Loc) (hf : l.Fits a 4) (hin : l.In lo hi c 4)
    (hcl : Clear 4 l F) (hea : g.get base + disp.toBitVec.signExtend 64 = l.addr a)
    (hc : CodeBuf.SliceAt img k ((mov32mi base disp imm).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + (mov32mi base disp imm).length) g
      (.w32 l imm.toBitVec :: F)) := by
  obtain ⟨sp, o, h1, h2, -, h4⟩ := spanPerm_loc (h.env z) hf
  refine h.wrW z l _ hf hin hcl fun mem _ _ _ is => ?_
  have := KY.mov32mi is base disp imm sp o (h.code z hc) h4 h1 (hea.trans h2)
  rwa [← h2] at this

/-- The probe of the external-region table, then `jne +20`: taken unless the table pointer is
    all ones. -/
theorem CS.probeJne (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (v : BitVec 64)
    (hm : Fact.w64 (.ctx 0x108) v ∈ F) (hv : v ≠ BitVec.allOnes 64) (hb : g.get rdx = a.ctx)
    (ht : k + 8 + 2 + 20 < img.size)
    (hc1 : CodeBuf.SliceAt img k (KY.probeBytes.map byteToU8))
    (hc2 : CodeBuf.SliceAt img (k + 8) ((jccRel8 .ne (Int8.ofInt ((20 : Nat) : Int))).map byteToU8)) :
    ExecSteps prof 2 s (CS a lo hi c s0 (k + 8 + 2 + 20) g F) := by
  have he := h.env z
  have hr := (h.held _ hm).2
  have hc1' := h.code z hc1
  obtain ⟨mem, vec, cf, zf, is, fr, hF⟩ := h
  have e : rd64 mem (Addr.add a.ctxSpan.base 0x108) = v := by rw [is.mem] at hr; exact hr
  refine ExecSteps.step (KY.probe is a.ctxSpan 0x108 hc1' he.ctxR (show 0x108 + 8 ≤ 2328 by decide) (by rw [hb]; rfl))
    fun s1 ⟨x, is1⟩ => ?_
  have h1 : CS a lo hi c s0 (k + 8) g F s1 := ⟨mem, vec, x, _, is1, fr, hF⟩
  exact (K.jcc8_taken is1 .ne _ _ _ (h1.code z hc2) rfl (cc_ne_t (by rw [e]; simpa using hv))
    (rel8_exact _ _ 20 (by decide)) (code_canon z ht) rfl).mono
      fun _ h' => ⟨_, _, _, _, h', fr, hF⟩

/-- `call r64` to any canonical address. -/
theorem CS.callOut (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (r : X64Reg)
    (o : Nat) (hcan : Addr.canonical prof.feat.la57 (g.get r) = true)
    (hsp : g.get rsp = a.stackBase.add (o + 8)) (hlo : lo ≤ o) (ho : o + 8 ≤ hi)
    (hcl : Clear 8 (.stk o) F)
    (hc : CodeBuf.SliceAt img k ((Trjitt.Emit.X64Encoder.callReg r).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 ((g.get r) - a.codeBase).toNat
      (g.set rsp (a.stackBase.add o))
      (.w64 (.stk o) (a.codeBase.add (k + (Trjitt.Emit.X64Encoder.callReg r).length)) :: F)) := by
  have hz := z.hi
  have e : a.codeBase.add ((g.get r) - a.codeBase).toNat = g.get r := by
    show a.codeBase + BitVec.ofNat 64 ((g.get r) - a.codeBase).toNat = _
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  refine h.wr z (.stk o) _ (show o + 8 ≤ a.stackDepth + 8 by omega) ⟨hlo, ho⟩ hcl
    fun _ _ _ _ is => ?_
  rw [e]
  exact K.callReg is r _ a.stackSpan o (h.code z hc) (h.env z).stackW
    (show o + 8 ≤ a.stackDepth + 8 by omega) hsp hcan rfl

/-- `test r32, r32; jne tgt`. -/
theorem CS.testJne32 (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (r : X64Reg)
    (tgt : Nat) (ht : tgt < img.size)
    (hc1 : CodeBuf.SliceAt img k ((test32rr r r).map byteToU8))
    (hc2 : CodeBuf.SliceAt img (k + (test32rr r r).length)
      ((jccRel32 .ne (rel32Disp (k + (test32rr r r).length + 6) tgt)).map byteToU8)) :
    ExecSteps prof 2 s (CS a lo hi c s0
      (if (g.get r).setWidth 32 = 0#32 then k + (test32rr r r).length + 6 else tgt) g F) := by
  have := h.flagJcc z (test32rr r r) .ne tgt _ _ rfl ht
    (fun _ _ _ _ is => K.test32rr is r r _ (h.code z hc1) rfl) hc2
  refine this.mono fun s' h' => h'.cast ?_ rfl (fun _ hf => hf)
  rw [BitVec.and_self]
  by_cases h0 : (g.get r).setWidth 32 = 0#32 <;> simp [ccVal, h0]

/-- `cmp r32, imm; jne tgt`. -/
theorem CS.cmpJne32 (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (r : X64Reg)
    (imm : Int32) (tgt : Nat) (ht : tgt < img.size)
    (hc1 : CodeBuf.SliceAt img k ((alu32ri32 .cmp r imm).map byteToU8))
    (hc2 : CodeBuf.SliceAt img (k + (alu32ri32 .cmp r imm).length)
      ((jccRel32 .ne (rel32Disp (k + (alu32ri32 .cmp r imm).length + 6) tgt)).map byteToU8)) :
    ExecSteps prof 2 s (CS a lo hi c s0
      (if (g.get r).setWidth 32 = imm.toBitVec then k + (alu32ri32 .cmp r imm).length + 6 else tgt)
      g F) := by
  have := h.flagJcc z (alu32ri32 .cmp r imm) .ne tgt _ _ rfl ht
    (fun _ _ _ _ is => K.cmp32ri is r imm _ (h.code z hc1) rfl) hc2
  refine this.mono fun s' h' => h'.cast ?_ rfl (fun _ hf => hf)
  by_cases h0 : (g.get r).setWidth 32 = imm.toBitVec <;> simp [ccVal, h0]

end Kit

#trjitt_verify_axioms KY.probe
#trjitt_verify_axioms CS.storeI
#trjitt_verify_axioms CS.probeJne
#trjitt_verify_axioms CS.callOut
#trjitt_verify_axioms CS.testJne32
#trjitt_verify_axioms CS.cmpJne32

end Trjitt.Backend.X64CallKit
