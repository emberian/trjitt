import Trjitt.Backend.X64ExitPaths
import Trjitt.Backend.X64OpSimFault

/-!
# Tracked runs over the host stack and the native context

`CS` follows a run of emitted code by image offset, general registers and a list of known words
of the host stack and of `TrjittNativeCtx`. A run may write one window `[lo, hi)` of the host
stack and, when `c` is set, the scratch fields of the context; everything else in memory is as at
its start.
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

/-! ## More tracked single steps -/

namespace KY

variable {prof : Profile} {pk : BitVec 32} {df : Bool} {s : State} {e : Addr} {k : Nat}
  {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}

/-- Decoding of `lea rcx, [rip + disp32]`. -/
theorem decode_leaRip_rcx (feat : Features) (fetch : Nat → Option Byte) (disp : Int32)
    (hf : FetchMatches fetch (leaRipRel rcx disp)) :
    Decode.decode feat fetch =
      .ok ⟨.lea, 64,
           [.reg ⟨64, 1, false⟩,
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
  have hr : rexByte true (decide (rcx.val ≥ 8)) false false = 0x48#8 := by decide
  have hm : modrmByte 0 rcx.val 5 = 0x0D#8 := by decide
  rw [hr] at hb0
  rw [hm] at hb2
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (by decide) (by decide)
  have hle := readLE4_u32 fetch 3 (by omega) disp.toUInt32 hb3 hb4 hb5 hb6
  trjitt_x86_decode

/-- `LEA r64, [rip + disp32]` for `rdx` and `rcx`. -/
theorem leaRip (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst : X64Reg)
    (hd : dst = rdx ∨ dst = rcx) (disp : Int32) (kt : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (leaRipRel dst disp))
    (hkt : Addr.add e (k + 7) + disp.toBitVec.signExtend 64 = Addr.add e kt) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e (k + 7), g.set dst (Addr.add e kt), mem, vec, cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  have hn : Addr.add s.cpu.rip 7 = Addr.add e (k + 7) := rip_step hrip rfl
  rw [← hn] at hkt
  rcases hd with rfl | rfl
  · refine ExecSteps.one_of_bytesAt htf hc
      (fun f => X64OpSimFault.decode_leaRip_rdx prof.feat f disp) ?_
    dsimp only [exec, Sem.lea, effOffset]
    trjitt_x86_req
    refine ⟨_, rfl, ⟨hn, ?_, rfl, rfl, rfl, rfl, by simp [htf], by simp [hac], rfl, rfl, hss⟩⟩
    rw [← hkt]
    simp [hsext, rdx]
  · refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_leaRip_rcx prof.feat f disp) ?_
    dsimp only [exec, Sem.lea, effOffset]
    trjitt_x86_req
    refine ⟨_, rfl, ⟨hn, ?_, rfl, rfl, rfl, rfl, by simp [htf], by simp [hac], rfl, rfl, hss⟩⟩
    rw [← hkt]
    simp [hsext, rcx]

/-- `JMP r64` to an image offset. -/
theorem jmpReg (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (r : X64Reg) (kt : Nat)
    (hr : g.get r = Addr.add e kt) (hcan : Addr.canonical prof.feat.la57 (Addr.add e kt) = true)
    (hc : BytesAt prof.feat s (Addr.add e k) (Trjitt.Emit.X64Encoder.jmpReg r)) :
    ExecSteps prof 1 s (fun s' => Is pk df s' ⟨Addr.add e kt, g, mem, vec, cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_jmpReg prof.feat f r) ?_
  dsimp only [exec, Sem.jmp, jumpTo]
  trjitt_x86_req
  simp only [BitVec.setWidth_eq, hr, hcan, ↓reduceIte]
  trjitt_x86_req
  exact ⟨_, rfl, ⟨(BitVec.setWidth_eq _).trans hr, rfl, rfl, rfl, rfl, rfl, by simp [htf], by simp [hac], rfl, rfl, hss⟩⟩

/-- `MOVZX r32, word [base + disp]`. -/
theorem movzx16rm (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst base : X64Reg)
    (disp : Int32) (sp : HostSpan) (off : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (Trjitt.Emit.X64Encoder.movzx16rm dst base disp))
    (hperm : X86SpanPerm prof.feat s sp .read) (hin : off + 2 ≤ sp.len)
    (hea : g.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e (k + (Trjitt.Emit.X64Encoder.movzx16rm dst base disp).length),
        g.set dst ((ofBytesLE 16 (readBytes mem (Addr.add sp.base off) 2)).setWidth 64), mem, vec,
        cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_movzx16rm prof.feat f dst base disp) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.movzx, readOp, memRef, effOffset, Prog.read]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) = Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (16 / 8 : Nat) = 2 by decide,
      X64OpSimFault.checkAccess_rip_rf prof.feat s sp .read _ off 2 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip rfl, ?_, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  simp

/-- `MOVZX r32, byte [base + disp]`. -/
theorem movzx8rm (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst base : X64Reg)
    (disp : Int32) (sp : HostSpan) (off : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (Trjitt.Emit.X64Encoder.movzx8rm dst base disp))
    (hperm : X86SpanPerm prof.feat s sp .read) (hin : off + 1 ≤ sp.len)
    (hea : g.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e (k + (Trjitt.Emit.X64Encoder.movzx8rm dst base disp).length),
        g.set dst ((ofBytesLE 8 (readBytes mem (Addr.add sp.base off) 1)).setWidth 64), mem, vec,
        cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_movzx8rm prof.feat f dst base disp) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.movzx, readOp, memRef, effOffset, Prog.read]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) = Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (8 / 8 : Nat) = 1 by decide,
      X64OpSimFault.checkAccess_rip_rf prof.feat s sp .read _ off 1 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip rfl, ?_, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  simp

/-- `MOVSXD r64, r32`. -/
theorem movsxd (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst src : X64Reg)
    (hc : BytesAt prof.feat s (Addr.add e k) (Trjitt.Emit.X64Encoder.movsxd dst src)) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e (k + 3), g.set dst (((g.get src).setWidth 32).signExtend 64), mem, vec,
        cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_movsxd prof.feat f dst src) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip rfl, ?_, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  simp

/-- `MOVSX r64, r16`. -/
theorem movsx16_64 (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst src : X64Reg)
    (hc : BytesAt prof.feat s (Addr.add e k) (Trjitt.Emit.X64Encoder.movsx16_64 dst src)) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e (k + 4), g.set dst (((g.get src).setWidth 16).signExtend 64), mem, vec,
        cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_movsx16_64 prof.feat f dst src) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip rfl, ?_, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  simp

/-- `SHR r32, imm8` by 1 to 31. -/
theorem shr32 (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst : X64Reg) (imm : UInt8)
    (h0 : imm.toNat ≠ 0) (h1 : imm.toNat < 32)
    (hc : BytesAt prof.feat s (Addr.add e k) (shift32imm .shr dst imm)) :
    ExecSteps prof 1 s (fun s' => ∃ cf' zf', Is pk df s'
      ⟨Addr.add e (k + (shift32imm .shr dst imm).length),
        g.set dst (((g.get dst).setWidth 32 >>> imm.toNat).setWidth 64), mem, vec, cf', zf'⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_shift32imm prof.feat f .shr dst imm) ?_
  have himm : (BitVec.ofNat 8 imm.toNat).toNat = imm.toNat := by
    have hlt : imm.toNat < 2 ^ 8 := imm.toBitVec.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hmod : imm.toNat % 32 = imm.toNat := Nat.mod_eq_of_lt h1
  simp only [X64ShiftOp.toMn]
  trjitt_x86_req
  by_cases hc1 : imm.toNat = 1
  · simp only [himm, hmod, hc1, ↓reduceIte]
    trjitt_x86_req
    refine ⟨_, rfl, _, _, ⟨rip_step hrip rfl, ?_, rfl, rfl, rfl, rfl, by simp [Rflags.arith, htf],
      by simp [Rflags.arith, hac], by simp [Rflags.arith], rfl, hss⟩⟩
    simp [hc1]
  · simp only [himm, hmod, h0, hc1, h1, ↓reduceIte]
    trjitt_x86_req
    refine ⟨_, rfl, _, _, ⟨rip_step hrip rfl, ?_, rfl, rfl, rfl, rfl, by simp [Rflags.arith, htf],
      by simp [Rflags.arith, hac], by simp [Rflags.arith], rfl, hss⟩⟩
    simp [hmod]

/-- `TEST r64, r64; JS rel8`: the branch is taken when bit 63 is set. -/
theorem testJs8 (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (r : X64Reg) (off : Int8)
    (kt : Nat)
    (hc1 : BytesAt prof.feat s (Addr.add e k) (Trjitt.Emit.X64Encoder.test64rr r r))
    (hc2 : ∀ s1 : State, s1.proc.mm.mem = s.proc.mm.mem → s1.cpu.pkru = s.cpu.pkru →
      BytesAt prof.feat s1 (Addr.add e (k + (Trjitt.Emit.X64Encoder.test64rr r r).length))
        (jccRel8 .s off))
    (hkt : Addr.add e (k + (Trjitt.Emit.X64Encoder.test64rr r r).length + 2) +
      off.toBitVec.signExtend 64 = Addr.add e kt)
    (hcan : Addr.canonical prof.feat.la57 (Addr.add e kt) = true) :
    ExecSteps prof 2 s (fun s' => ∃ cf' zf', Is pk df s'
      ⟨if (g.get r).msb then Addr.add e kt
        else Addr.add e (k + (Trjitt.Emit.X64Encoder.test64rr r r).length + 2),
        g, mem, vec, cf', zf'⟩) := by
  have step1 : ExecSteps prof 1 s (fun s' => (∃ cf' zf', Is pk df s'
      ⟨Addr.add e (k + (Trjitt.Emit.X64Encoder.test64rr r r).length), g, mem, vec, cf', zf'⟩) ∧
      s'.cpu.rflags.sf = (g.get r).msb) := by
    kit_open h
    rw [← hrip] at hc1
    refine ExecSteps.one_of_bytesAt htf hc1 (fun f => decode_test64rr prof.feat f r r) ?_
    trjitt_x86_req
    refine ⟨_, rfl, ⟨_, _, rip_step hrip rfl, rfl, rfl, rfl, rfl, rfl, by simp [Rflags.arith, htf],
      by simp [Rflags.arith, hac], by simp [Rflags.arith], rfl, hss⟩, ?_⟩
    simp [Rflags.arith]
  refine ExecSteps.trans (n1 := 1) (n2 := 1) step1 fun s1 ⟨⟨c1, z1, h1⟩, hsf⟩ => ?_
  have hc := hc2 s1 (h1.mem.trans h.mem.symm) (h1.pkru.trans h.pkru.symm)
  clear hc1 hc2 h step1
  generalize hb : (g.get r).msb = b at hsf ⊢
  clear hb
  kit_open h1
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_jccRel8 prof.feat f .s off) ?_
  have hsext : BitVec.ofNat 64 (Decode.sext 8 64 off.toUInt8.toNat) = off.toBitVec.signExtend 64 :=
    decode_sext8_64_toNat off.toBitVec
  have hcond : ({ s1.cpu.rflags with rf := false } : Rflags).cond X64Cond.s.code = b := by
    show s1.cpu.rflags.sf = b
    rw [hsf]
  have hnext := rip_step hrip (rfl : _ + 2 = _)
  cases b with
  | false =>
    trjitt_x86_req
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    trjitt_x86_req
    exact ⟨_, rfl, _, _, ⟨hnext, rfl, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  | true =>
    have hcan' : Addr.canonical prof.feat.la57
        (Addr.add s1.cpu.rip 2 + off.toBitVec.signExtend 64) = true := by
      rw [hnext, hkt]; exact hcan
    trjitt_x86_req
    simp only [hcond, hsext, hcan', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    trjitt_x86_req
    refine ⟨_, rfl, _, _, ⟨?_, rfl, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
    simp only [hsext]
    rw [← hkt, ← hnext]

/-- `TEST r64, r64; JGE rel32`: the branch is taken when bit 63 is clear. -/
theorem testJge32 (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (r : X64Reg) (off : Int32)
    (kt : Nat)
    (hc1 : BytesAt prof.feat s (Addr.add e k) (Trjitt.Emit.X64Encoder.test64rr r r))
    (hc2 : ∀ s1 : State, s1.proc.mm.mem = s.proc.mm.mem → s1.cpu.pkru = s.cpu.pkru →
      BytesAt prof.feat s1 (Addr.add e (k + (Trjitt.Emit.X64Encoder.test64rr r r).length))
        (jccRel32 .ge off))
    (hkt : Addr.add e (k + (Trjitt.Emit.X64Encoder.test64rr r r).length + 6) +
      off.toBitVec.signExtend 64 = Addr.add e kt)
    (hcan : Addr.canonical prof.feat.la57 (Addr.add e kt) = true) :
    ExecSteps prof 2 s (fun s' => ∃ cf' zf', Is pk df s'
      ⟨if (g.get r).msb then Addr.add e (k + (Trjitt.Emit.X64Encoder.test64rr r r).length + 6)
        else Addr.add e kt,
        g, mem, vec, cf', zf'⟩) := by
  have step1 : ExecSteps prof 1 s (fun s' => (∃ cf' zf', Is pk df s'
      ⟨Addr.add e (k + (Trjitt.Emit.X64Encoder.test64rr r r).length), g, mem, vec, cf', zf'⟩) ∧
      s'.cpu.rflags.sf = (g.get r).msb ∧ s'.cpu.rflags.of = false) := by
    kit_open h
    rw [← hrip] at hc1
    refine ExecSteps.one_of_bytesAt htf hc1 (fun f => decode_test64rr prof.feat f r r) ?_
    trjitt_x86_req
    refine ⟨_, rfl, ⟨_, _, rip_step hrip rfl, rfl, rfl, rfl, rfl, rfl, by simp [Rflags.arith, htf],
      by simp [Rflags.arith, hac], by simp [Rflags.arith], rfl, hss⟩, ?_, ?_⟩ <;> simp [Rflags.arith]
  refine ExecSteps.trans (n1 := 1) (n2 := 1) step1 fun s1 ⟨⟨c1, z1, h1⟩, hsf, hof⟩ => ?_
  have hc := hc2 s1 (h1.mem.trans h.mem.symm) (h1.pkru.trans h.pkru.symm)
  clear hc1 hc2 h step1
  generalize hb : (g.get r).msb = b at hsf ⊢
  clear hb
  kit_open h1
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_jccRel32 prof.feat f .ge off) ?_
  have hsext : BitVec.ofNat 64 (Decode.sext 32 64 off.toUInt32.toNat) = off.toBitVec.signExtend 64 := by
    simpa using decode_sext32_64_toNat off.toUInt32
  have hcond : ({ s1.cpu.rflags with rf := false } : Rflags).cond X64Cond.ge.code = !b := by
    show (s1.cpu.rflags.sf == s1.cpu.rflags.of) = !b
    rw [hsf, hof]; cases b <;> rfl
  have hnext := rip_step hrip (rfl : _ + 6 = _)
  cases b with
  | false =>
    have hcan' : Addr.canonical prof.feat.la57
        (Addr.add s1.cpu.rip 6 + off.toBitVec.signExtend 64) = true := by
      rw [hnext, hkt]; exact hcan
    trjitt_x86_req
    simp only [hcond, hsext, hcan', Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    trjitt_x86_req
    refine ⟨_, rfl, _, _, ⟨?_, rfl, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
    simp only [hsext]
    rw [← hkt, ← hnext]
  | true =>
    trjitt_x86_req
    simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    trjitt_x86_req
    exact ⟨_, rfl, _, _, ⟨hnext, rfl, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩

end KY

/-! ## Known words -/

/-- A place in the host stack (offset from `stackBase`) or in the context. -/
inductive Loc where
  | stk (o : Nat)
  | ctx (o : Nat)

namespace Loc

def addr (a : X64Abi) : Loc → Addr
  | stk o => a.stackBase.add o
  | ctx o => a.ctx.add o

/-- The `n` bytes at the place lie in its span. -/
def Fits (a : X64Abi) (n : Nat) : Loc → Prop
  | stk o => o + n ≤ a.stackDepth + 8
  | ctx o => o + n ≤ 2328

/-- `n` bytes at one place and `n'` at the other do not overlap. -/
def Apart (n n' : Nat) : Loc → Loc → Prop
  | stk o, stk o' => o + n ≤ o' ∨ o' + n' ≤ o
  | ctx o, ctx o' => o + n ≤ o' ∨ o' + n' ≤ o
  | _, _ => True

end Loc

/-- A known 64-bit or 32-bit word. -/
inductive Fact where
  | w64 (l : Loc) (v : BitVec 64)
  | w32 (l : Loc) (v : BitVec 32)

namespace Fact

def loc : Fact → Loc
  | w64 l _ => l
  | w32 l _ => l

def len : Fact → Nat
  | w64 _ _ => 8
  | w32 _ _ => 4

def Holds (a : X64Abi) (m : ZellicX86.Memory) : Fact → Prop
  | w64 l v => rd64 m (l.addr a) = v
  | w32 l v => rd32 m (l.addr a) = v

end Fact

/-- Every fact of the list holds and names a place inside its span. -/
def Held (a : X64Abi) (m : ZellicX86.Memory) (F : List Fact) : Prop :=
  ∀ f ∈ F, f.loc.Fits a f.len ∧ f.Holds a m

theorem Held.sub {a : X64Abi} {m : ZellicX86.Memory} {F F' : List Fact} (h : Held a m F)
    (hs : ∀ f ∈ F', f ∈ F) : Held a m F' := fun f hf => h f (hs f hf)

/-- A write of `n` bytes at `l` keeps every fact of `F`. -/
def Clear (n : Nat) (l : Loc) (F : List Fact) : Prop := ∀ f ∈ F, f.loc.Apart f.len n l

theorem sep_of_apart {a : X64Abi} (hwf : AbiWf a) {l l' : Loc} {n n' : Nat}
    (h1 : l.Fits a n) (h2 : l'.Fits a n') (h : l.Apart n n' l') :
    Sep (l.addr a) n (l'.addr a) n' := by
  cases l <;> cases l'
  · exact sep_span (sp := a.stackSpan) hwf.stackCanon h h1 h2
  · exact (sep_spans (sp1 := a.ctxSpan) (sp2 := a.stackSpan) hwf.ctxCanon hwf.stackCanon
      hwf.ctx_stack h2 h1).symm
  · exact sep_spans (sp1 := a.ctxSpan) (sp2 := a.stackSpan) hwf.ctxCanon hwf.stackCanon
      hwf.ctx_stack h1 h2
  · exact sep_span (sp := a.ctxSpan) hwf.ctxCanon h h1 h2

theorem loc_toNat {a : X64Abi} (hwf : AbiWf a) {l : Loc} {n i : Nat} (h : l.Fits a n)
    (hi : i ≤ n) : ((l.addr a).add i).toNat = (l.addr a).toNat + i ∧
      (l.addr a).toNat + n < 2 ^ 47 := by
  have hs := hwf.stack_lt
  have hc := hwf.ctx_lt
  cases l with
  | stk o =>
    have h' : o + n ≤ a.stackDepth + 8 := h
    show ((a.stackBase.add o).add i).toNat = (a.stackBase.add o).toNat + i ∧ _
    show _ ∧ (a.stackBase.add o).toNat + n < 2 ^ 47
    rw [addr_add_add, addr_add_toNat _ _ (by omega), addr_add_toNat _ _ (by omega)]
    omega
  | ctx o =>
    have h' : o + n ≤ 2328 := h
    show ((a.ctx.add o).add i).toNat = (a.ctx.add o).toNat + i ∧ _
    show _ ∧ (a.ctx.add o).toNat + n < 2 ^ 47
    rw [addr_add_add, addr_add_toNat _ _ (by omega), addr_add_toNat _ _ (by omega)]
    omega

/-! ## The zone a run may write -/

/-- Bytes `[lo, hi)` of the host stack and, when `c` is set, the scratch fields of the context:
    registers, meter, exit code and syscall id at `[0, 0x68)`, fault fields at `[0xF8, 0x108)`.
    The region pointers and lengths between and above them are never in it. -/
def Zone (a : X64Abi) (lo hi : Nat) (c : Bool) : Addr → Prop := fun x =>
  (a.stackBase.toNat + lo ≤ x.toNat ∧ x.toNat < a.stackBase.toNat + hi) ∨
  (c = true ∧ ((a.ctx.toNat ≤ x.toNat ∧ x.toNat < a.ctx.toNat + 0x68) ∨
    (a.ctx.toNat + 0xF8 ≤ x.toNat ∧ x.toNat < a.ctx.toNat + 0x108)))

/-- The place may be written: `n` bytes of it lie in the zone. -/
def Loc.In (lo hi : Nat) (c : Bool) (n : Nat) : Loc → Prop
  | .stk o => lo ≤ o ∧ o + n ≤ hi
  | .ctx o => c = true ∧ (o + n ≤ 0x68 ∨ (0xF8 ≤ o ∧ o + n ≤ 0x108))

/-- The fixed data of a run: a well-formed placement, an activation state it starts from, and a
    stack window inside the host stack. -/
structure RunIn (prof : Profile) (a : X64Abi) (img : ByteArray) (hi : Nat) (s0 : State) :
    Prop where
  wf  : AbiWf a
  env : HostEnv prof a img s0
  hi  : hi ≤ a.stackDepth + 8

theorem zone_outside_code {prof : Profile} {a : X64Abi} {img : ByteArray} {lo hi : Nat} {c : Bool}
    {s0 : State} (z : RunIn prof a img hi s0) {i : Nat} (hi' : i < img.size) :
    ¬ Zone a lo hi c (a.codeBase.add i) := by
  intro hx
  have h2 := z.env.imgFits
  have hn : (a.codeBase.add i).toNat = a.codeBase.toNat + i :=
    span_add_toNat (sp := a.codeSpan) z.wf.codeCanon (show i ≤ a.codeLen by omega)
  have d1 : a.stackSpan.disjoint a.codeSpan := z.wf.stack_code
  have d2 : a.ctxSpan.disjoint a.codeSpan := z.wf.ctx_code
  have hh := z.hi
  unfold Zone at hx
  rw [hn] at hx
  unfold HostSpan.disjoint at d1 d2
  dsimp only [X64Abi.stackSpan, X64Abi.codeSpan, X64Abi.ctxSpan] at d1 d2
  omega

/-- **The tracked state of a run.** From `s0` the host reached `s` at image offset `k` with
    general registers `g`, the words of `F` known, and only the zone written. -/
def CS (a : X64Abi) (lo hi : Nat) (c : Bool) (s0 : State) (k : Nat) (g : Gprs) (F : List Fact)
    (s : State) : Prop :=
  ∃ mem vec cf zf, Is s0.cpu.pkru s0.cpu.rflags.df s ⟨a.codeBase.add k, g, mem, vec, cf, zf⟩ ∧
    MemFrame (Zone a lo hi c) s0.proc.mm.mem mem ∧ Held a mem F

section Kit

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {lo hi : Nat} {c : Bool} {s0 s : State}
  {k : Nat} {g : Gprs} {F : List Fact}

theorem CS.start (z : RunIn prof a img hi s0) (hrip : s0.cpu.rip = a.codeBase.add k)
    (hF : Held a s0.proc.mm.mem F) : CS a lo hi c s0 k s0.cpu.gpr F s0 :=
  ⟨_, _, _, _, ⟨hrip, rfl, rfl, rfl, rfl, rfl, z.env.tf, z.env.ac, rfl, rfl, z.env.shstk⟩,
    MemFrame.refl z.env.noAlias, hF⟩

theorem CS.wrote (h : CS a lo hi c s0 k g F s) : Wrote (Zone a lo hi c) s0 s := by
  obtain ⟨mem, vec, cf, zf, is, fr, -⟩ := h
  exact ⟨is.pkru, by rw [is.mem]; exact fr⟩

theorem CS.gpr (h : CS a lo hi c s0 k g F s) : s.cpu.gpr = g := by
  obtain ⟨_, _, _, _, is, -, -⟩ := h
  exact is.gpr

theorem CS.rip (h : CS a lo hi c s0 k g F s) : s.cpu.rip = a.codeBase.add k := by
  obtain ⟨_, _, _, _, is, -, -⟩ := h
  exact is.rip

theorem CS.df (h : CS a lo hi c s0 k g F s) : s.cpu.rflags.df = s0.cpu.rflags.df := by
  obtain ⟨_, _, _, _, is, -, -⟩ := h
  exact is.df

theorem CS.held (h : CS a lo hi c s0 k g F s) : Held a s.proc.mm.mem F := by
  obtain ⟨_, _, _, _, is, -, hF⟩ := h
  rw [is.mem]; exact hF

theorem CS.cast (h : CS a lo hi c s0 k g F s) {k' : Nat} {g' : Gprs} {F' : List Fact}
    (hk : k = k') (hg : g = g') (hF : ∀ f ∈ F', f ∈ F) : CS a lo hi c s0 k' g' F' s := by
  subst hk hg
  obtain ⟨mem, vec, cf, zf, is, fr, hh⟩ := h
  exact ⟨mem, vec, cf, zf, is, fr, hh.sub hF⟩

/-- The activation invariant holds all along a run. -/
theorem CS.env (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) :
    HostEnv prof a img s := by
  have hw := h.wrote
  obtain ⟨mem, vec, cf, zf, is, fr, -⟩ := h
  exact {
    imgFits := z.env.imgFits
    loaded := fun i hi => by
      obtain ⟨hcan, hchk, hrd⟩ := z.env.loaded i hi
      refine ⟨hcan, ?_, ?_⟩
      · rw [is.mem, is.pkru, fr.check]; exact hchk
      · rw [is.mem, fr.read _ (zone_outside_code z hi)]; exact hrd
    noAlias := by rw [is.mem]; exact fr.noalias
    ctxR := hw.perm z.env.ctxR
    ctxW := hw.perm z.env.ctxW
    stackR := hw.perm z.env.stackR
    stackW := hw.perm z.env.stackW
    tf := is.tf
    ac := is.ac
    shstk := is.shstk }

theorem CS.code (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) {off : Nat}
    {bs : List Byte} (hc : CodeBuf.SliceAt img off (bs.map byteToU8)) :
    BytesAt prof.feat s (a.codeBase.add off) bs :=
  bytesAt_of_sliceAt_x64 (h.env z).loaded hc

/-- An instruction that leaves memory alone. -/
theorem CS.reg (h : CS a lo hi c s0 k g F s) {k' : Nat} {g' : Gprs}
    (hst : ∀ mem vec cf zf,
      Is s0.cpu.pkru s0.cpu.rflags.df s ⟨a.codeBase.add k, g, mem, vec, cf, zf⟩ →
      ExecSteps prof 1 s (fun s' => ∃ vec' cf' zf', Is s0.cpu.pkru s0.cpu.rflags.df s'
        ⟨a.codeBase.add k', g', mem, vec', cf', zf'⟩)) :
    ExecSteps prof 1 s (CS a lo hi c s0 k' g' F) := by
  obtain ⟨mem, vec, cf, zf, is, fr, hF⟩ := h
  exact (hst mem vec cf zf is).mono fun s' ⟨v, x, y, h'⟩ => ⟨mem, v, x, y, h', fr, hF⟩

theorem spanPerm_loc (he : HostEnv prof a img s) {l : Loc} {n : Nat} (hf : l.Fits a n) :
    ∃ sp o, o + n ≤ sp.len ∧ l.addr a = Addr.add sp.base o ∧
      X86SpanPerm prof.feat s sp .read ∧ X86SpanPerm prof.feat s sp .write := by
  cases l with
  | stk o => exact ⟨a.stackSpan, o, hf, rfl, he.stackR, he.stackW⟩
  | ctx o => exact ⟨a.ctxSpan, o, hf, rfl, he.ctxR, he.ctxW⟩

theorem loc_mapped (he : HostEnv prof a img s) {l : Loc} {n : Nat} (hf : l.Fits a n) :
    ∀ j, j < n → (s.proc.mm.mem.map (pageOf (Addr.add (l.addr a) j))).isSome = true := by
  obtain ⟨sp, o, h1, h2, -, h4⟩ := spanPerm_loc he hf
  rw [h2]
  exact mapped_of_spanPerm h4 h1

theorem in_zone (hwf : AbiWf a) {l : Loc} {n i : Nat} (hf : l.Fits a n)
    (hin : l.In lo hi c n) (hi' : i < n) : Zone a lo hi c ((l.addr a).add i) := by
  have hs := hwf.stack_lt
  have hc := hwf.ctx_lt
  cases l with
  | stk o =>
    obtain ⟨h1, h2⟩ := hin
    have h' : o + n ≤ a.stackDepth + 8 := hf
    left
    show a.stackBase.toNat + lo ≤ ((a.stackBase.add o).add i).toNat ∧
      ((a.stackBase.add o).add i).toNat < _
    rw [addr_add_add, addr_add_toNat _ _ (by omega)]
    omega
  | ctx o =>
    obtain ⟨h1, h2⟩ := hin
    right
    refine ⟨h1, ?_⟩
    show (a.ctx.toNat ≤ ((a.ctx.add o).add i).toNat ∧ ((a.ctx.add o).add i).toNat < _) ∨
      (_ ≤ ((a.ctx.add o).add i).toNat ∧ ((a.ctx.add o).add i).toNat < _)
    rw [addr_add_add, addr_add_toNat _ _ (by omega)]
    omega

theorem held_wr64 (hwf : AbiWf a) {m : ZellicX86.Memory} (hna : X86PrivNoAlias m)
    (hF : Held a m F) {l : Loc} (hf : l.Fits a 8) (hcl : Clear 8 l F)
    (hmap : ∀ j, j < 8 → (m.map (pageOf (Addr.add (l.addr a) j))).isSome = true)
    (v : BitVec 64) : Held a (wr64 m (l.addr a) v) (.w64 l v :: F) := by
  intro f hfm
  rcases List.mem_cons.mp hfm with rfl | hfm
  · exact ⟨hf, rd64_wr64_same hna (by have := (loc_toNat hwf hf (Nat.le_refl 8)).2; omega) hmap⟩
  · obtain ⟨h1, h2⟩ := hF f hfm
    refine ⟨h1, ?_⟩
    have hs := sep_of_apart hwf h1 hf (hcl f hfm)
    cases f with
    | w64 l' v' => exact (rd64_wr64_other hna hs).trans h2
    | w32 l' v' => exact (rd32_wr64_other hna hs).trans h2

theorem held_wr32 (hwf : AbiWf a) {m : ZellicX86.Memory} (hna : X86PrivNoAlias m)
    (hF : Held a m F) {l : Loc} (hf : l.Fits a 4) (hcl : Clear 4 l F)
    (hmap : ∀ j, j < 4 → (m.map (pageOf (Addr.add (l.addr a) j))).isSome = true)
    (v : BitVec 32) : Held a (wr32 m (l.addr a) v) (.w32 l v :: F) := by
  intro f hfm
  rcases List.mem_cons.mp hfm with rfl | hfm
  · exact ⟨hf, rd32_wr32_same hna (by have := (loc_toNat hwf hf (Nat.le_refl 4)).2; omega) hmap⟩
  · obtain ⟨h1, h2⟩ := hF f hfm
    refine ⟨h1, ?_⟩
    have hs := sep_of_apart hwf h1 hf (hcl f hfm)
    cases f with
    | w64 l' v' => exact (rd64_wr32_other hna hs).trans h2
    | w32 l' v' => exact (rd32_wr32_other hna hs).trans h2

/-- An instruction that stores a 64-bit word in the zone. -/
theorem CS.wr (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) {rip' : Nat} {g' : Gprs}
    (l : Loc) (v : BitVec 64) (hf : l.Fits a 8) (hin : l.In lo hi c 8) (hcl : Clear 8 l F)
    (hst : ∀ mem vec cf zf,
      Is s0.cpu.pkru s0.cpu.rflags.df s ⟨a.codeBase.add k, g, mem, vec, cf, zf⟩ →
      ExecSteps prof 1 s (fun s' => Is s0.cpu.pkru s0.cpu.rflags.df s'
        ⟨a.codeBase.add rip', g', wr64 mem (l.addr a) v, vec, cf, zf⟩)) :
    ExecSteps prof 1 s (CS a lo hi c s0 rip' g' (.w64 l v :: F)) := by
  have he := h.env z
  obtain ⟨mem, vec, cf, zf, is, fr, hF⟩ := h
  refine (hst mem vec cf zf is).mono fun s' h' => ⟨_, vec, cf, zf, h', ?_, ?_⟩
  · exact fr.wr64 _ _ fun i hi => in_zone z.wf hf hin hi
  · exact held_wr64 z.wf fr.noalias hF hf hcl
      (by have hj := loc_mapped he hf; rwa [is.mem] at hj) v

/-- An instruction that stores a 32-bit word in the zone. -/
theorem CS.wrW (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) {rip' : Nat} {g' : Gprs}
    (l : Loc) (v : BitVec 32) (hf : l.Fits a 4) (hin : l.In lo hi c 4) (hcl : Clear 4 l F)
    (hst : ∀ mem vec cf zf,
      Is s0.cpu.pkru s0.cpu.rflags.df s ⟨a.codeBase.add k, g, mem, vec, cf, zf⟩ →
      ExecSteps prof 1 s (fun s' => Is s0.cpu.pkru s0.cpu.rflags.df s'
        ⟨a.codeBase.add rip', g', wr32 mem (l.addr a) v, vec, cf, zf⟩)) :
    ExecSteps prof 1 s (CS a lo hi c s0 rip' g' (.w32 l v :: F)) := by
  have he := h.env z
  obtain ⟨mem, vec, cf, zf, is, fr, hF⟩ := h
  refine (hst mem vec cf zf is).mono fun s' h' => ⟨_, vec, cf, zf, h', ?_, ?_⟩
  · exact fr.wr32 _ _ fun i hi => in_zone z.wf hf hin hi
  · exact held_wr32 z.wf fr.noalias hF hf hcl
      (by have hj := loc_mapped he hf; rwa [is.mem] at hj) v

/-! ### Instructions -/

theorem CS.mov32ri (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (dst : X64Reg)
    (imm : UInt32)
    (hc : CodeBuf.SliceAt img k ((Trjitt.Emit.X64Encoder.mov32ri dst imm).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + (Trjitt.Emit.X64Encoder.mov32ri dst imm).length)
      (g.set dst (imm.toBitVec.setWidth 64)) F) :=
  h.reg fun _ _ _ _ is => (KX.mov32ri is dst imm _ (h.code z hc) rfl).mono fun _ h' => ⟨_, _, _, h'⟩

theorem CS.movabs (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (dst : X64Reg)
    (imm : UInt64)
    (hc : CodeBuf.SliceAt img k ((Trjitt.Emit.X64Encoder.mov64ri dst imm).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + (Trjitt.Emit.X64Encoder.mov64ri dst imm).length)
      (g.set dst imm.toBitVec) F) :=
  h.reg fun _ _ _ _ is => (KX.mov64ri is dst imm _ (h.code z hc) rfl).mono fun _ h' => ⟨_, _, _, h'⟩

theorem CS.mov64rr (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (dst src : X64Reg)
    (hc : CodeBuf.SliceAt img k ((Trjitt.Emit.X64Encoder.mov64rr dst src).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + (Trjitt.Emit.X64Encoder.mov64rr dst src).length)
      (g.set dst (g.get src)) F) :=
  h.reg fun _ _ _ _ is => (K.mov64rr is dst src _ (h.code z hc) rfl).mono fun _ h' => ⟨_, _, _, h'⟩

theorem CS.mov32rr (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (dst src : X64Reg)
    (hc : CodeBuf.SliceAt img k ((Trjitt.Emit.X64Encoder.mov32rr dst src).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + (Trjitt.Emit.X64Encoder.mov32rr dst src).length)
      (g.set dst (((g.get src).setWidth 32).setWidth 64)) F) :=
  h.reg fun _ _ _ _ is => (K.mov32rr is dst src _ (h.code z hc) rfl).mono fun _ h' => ⟨_, _, _, h'⟩

theorem CS.addri (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (dst : X64Reg)
    (imm : Int32) (hc : CodeBuf.SliceAt img k ((alu64ri32 .add dst imm).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + (alu64ri32 .add dst imm).length)
      (g.set dst (g.get dst + imm.toBitVec.signExtend 64)) F) :=
  h.reg fun _ _ _ _ is => (K.add64ri is dst imm _ (h.code z hc) rfl).mono fun _ h' => ⟨_, _, _, h'⟩

theorem CS.subri (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (dst : X64Reg)
    (imm : Int32) (hc : CodeBuf.SliceAt img k ((alu64ri32 .sub dst imm).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + (alu64ri32 .sub dst imm).length)
      (g.set dst (g.get dst - imm.toBitVec.signExtend 64)) F) :=
  h.reg fun _ _ _ _ is => (K.sub64ri is dst imm _ (h.code z hc) rfl).mono fun _ h' => ⟨_, _, _, h'⟩

theorem CS.addrr (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (dst src : X64Reg)
    (hc : CodeBuf.SliceAt img k ((alu64rr .add dst src).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + (alu64rr .add dst src).length)
      (g.set dst (g.get dst + g.get src)) F) :=
  h.reg fun _ _ _ _ is => (K.add64rr is dst src _ (h.code z hc) rfl).mono fun _ h' => ⟨_, _, _, h'⟩

theorem CS.xorSelf (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (dst : X64Reg)
    (hc : CodeBuf.SliceAt img k ((alu32rr .xor dst dst).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + (alu32rr .xor dst dst).length) (g.set dst 0#64) F) :=
  h.reg fun _ _ _ _ is => (K.xor32rr is dst dst _ (h.code z hc) rfl).mono fun _ h' =>
    ⟨_, _, _, by
      have e : (((g.get dst).setWidth 32 ^^^ (g.get dst).setWidth 32).setWidth 64) = 0#64 := by simp
      rw [e] at h'; exact h'⟩

/-- `mov dst, [base + disp]` of a known word. -/
theorem CS.load (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (dst base : X64Reg)
    (disp : Int32) (l : Loc) (v : BitVec 64) (hm : Fact.w64 l v ∈ F)
    (hea : g.get base + disp.toBitVec.signExtend 64 = l.addr a)
    (hc : CodeBuf.SliceAt img k ((mov64rm dst base disp).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + (mov64rm dst base disp).length) (g.set dst v) F) := by
  have he := h.env z
  have hv := (h.held _ hm).2
  obtain ⟨sp, o, h1, h2, h3, -⟩ := spanPerm_loc he (h.held _ hm).1
  refine h.reg fun mem _ _ _ is => (K.mov64rm is dst base disp _ sp o (h.code z hc) h3 h1
    (hea.trans h2) rfl).mono fun _ h' => ?_
  have e : rd64 mem (Addr.add sp.base o) = v := by rw [← h2]; rw [is.mem] at hv; exact hv
  rw [e] at h'; exact ⟨_, _, _, h'⟩

/-- `mov r32, [base + disp]` of a known 32-bit word. -/
theorem CS.loadW (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (dst base : X64Reg)
    (disp : Int32) (l : Loc) (v : BitVec 32) (hm : Fact.w32 l v ∈ F)
    (hea : g.get base + disp.toBitVec.signExtend 64 = l.addr a)
    (hc : CodeBuf.SliceAt img k ((mov32rm dst base disp).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + (mov32rm dst base disp).length)
      (g.set dst (v.setWidth 64)) F) := by
  have he := h.env z
  have hv := (h.held _ hm).2
  obtain ⟨sp, o, h1, h2, h3, -⟩ := spanPerm_loc he (h.held _ hm).1
  refine h.reg fun mem _ _ _ is => (K.mov32rm is dst base disp _ sp o (h.code z hc) h3 h1
    (hea.trans h2) rfl).mono fun _ h' => ?_
  have e : rd32 mem (Addr.add sp.base o) = v := by rw [← h2]; rw [is.mem] at hv; exact hv
  rw [e] at h'; exact ⟨_, _, _, h'⟩

/-- `mov [base + disp], src`. -/
theorem CS.store (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (base : X64Reg)
    (disp : Int32) (src : X64Reg) (l : Loc) (hf : l.Fits a 8) (hin : l.In lo hi c 8)
    (hcl : Clear 8 l F) (hea : g.get base + disp.toBitVec.signExtend 64 = l.addr a)
    (hc : CodeBuf.SliceAt img k ((mov64mr base disp src).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + (mov64mr base disp src).length) g
      (.w64 l (g.get src) :: F)) := by
  obtain ⟨sp, o, h1, h2, -, h4⟩ := spanPerm_loc (h.env z) hf
  refine h.wr z l _ hf hin hcl fun mem _ _ _ is => ?_
  have := K.mov64mr is base disp src _ sp o (h.code z hc) h4 h1 (hea.trans h2) rfl
  rwa [← h2] at this

/-- `mov [base + disp], r32`. -/
theorem CS.storeW (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (base : X64Reg)
    (disp : Int32) (src : X64Reg) (l : Loc) (hf : l.Fits a 4) (hin : l.In lo hi c 4)
    (hcl : Clear 4 l F) (hea : g.get base + disp.toBitVec.signExtend 64 = l.addr a)
    (hc : CodeBuf.SliceAt img k ((mov32mr base disp src).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + (mov32mr base disp src).length) g
      (.w32 l ((g.get src).setWidth 32) :: F)) := by
  obtain ⟨sp, o, h1, h2, -, h4⟩ := spanPerm_loc (h.env z) hf
  refine h.wrW z l _ hf hin hcl fun mem _ _ _ is => ?_
  have := K.mov32mr is base disp src _ sp o (h.code z hc) h4 h1 (hea.trans h2) rfl
  rwa [← h2] at this

theorem CS.push (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (r : X64Reg) (o : Nat)
    (hsp : g.get rsp = a.stackBase.add (o + 8)) (hlo : lo ≤ o) (ho : o + 8 ≤ hi)
    (hcl : Clear 8 (.stk o) F)
    (hc : CodeBuf.SliceAt img k ((Trjitt.Emit.X64Encoder.push64 r).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + (Trjitt.Emit.X64Encoder.push64 r).length) (g.set rsp (a.stackBase.add o))
      (.w64 (.stk o) (g.get r) :: F)) := by
  have hz := z.hi
  exact h.wr z (.stk o) _ (show o + 8 ≤ a.stackDepth + 8 by omega) ⟨hlo, ho⟩ hcl fun _ _ _ _ is =>
    K.push64 is r _ a.stackSpan o (h.code z hc) (h.env z).stackW
      (show o + 8 ≤ a.stackDepth + 8 by omega) hsp rfl

theorem CS.pop (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (r : X64Reg) (o : Nat)
    (v : BitVec 64) (hm : Fact.w64 (.stk o) v ∈ F) (hsp : g.get rsp = a.stackBase.add o)
    (hc : CodeBuf.SliceAt img k ((Trjitt.Emit.X64Encoder.pop64 r).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + (Trjitt.Emit.X64Encoder.pop64 r).length)
      ((g.set rsp (a.stackBase.add (o + 8))).set r v) F) := by
  have hf := (h.held _ hm).1
  have hv := (h.held _ hm).2
  refine h.reg fun mem _ _ _ is => (K.pop64 is r _ a.stackSpan o (h.code z hc) (h.env z).stackR
    hf hsp rfl).mono fun _ h' => ?_
  have e : rd64 mem (Addr.add a.stackSpan.base o) = v := by rw [is.mem] at hv; exact hv
  rw [e] at h'; exact ⟨_, _, _, h'⟩

theorem code_canon (z : RunIn prof a img hi s0) {tgt : Nat} (ht : tgt < img.size) :
    Addr.canonical prof.feat.la57 (a.codeBase.add tgt) = true :=
  HostSpan.canonicalLa48_implies_x86_canonical z.wf.codeCanon prof.feat.la57
    (show tgt < a.codeLen by have := z.env.imgFits; omega)

theorem rel_exact (z : RunIn prof a img hi s0) {fall tgt : Nat} (hf : fall ≤ img.size)
    (ht : tgt < img.size) :
    a.codeBase.add fall + (rel32Disp fall tgt).toBitVec.signExtend 64 = a.codeBase.add tgt := by
  have := z.env.imgFits
  have := z.wf.codeReach
  exact rel32_target_exact _ _ _ (by omega) (by omega)

/-- `call rel32` to image offset `tgt`. -/
theorem CS.call (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (tgt o : Nat)
    (hsp : g.get rsp = a.stackBase.add (o + 8)) (hlo : lo ≤ o) (ho : o + 8 ≤ hi)
    (hcl : Clear 8 (.stk o) F) (ht : tgt < img.size)
    (hc : CodeBuf.SliceAt img k ((callRel32 (rel32Disp (k + 5) tgt)).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 tgt (g.set rsp (a.stackBase.add o))
      (.w64 (.stk o) (a.codeBase.add (k + 5)) :: F)) := by
  have hz := z.hi
  have h5 : k + 5 ≤ img.size := hc.1
  exact h.wr z (.stk o) _ (show o + 8 ≤ a.stackDepth + 8 by omega) ⟨hlo, ho⟩ hcl fun _ _ _ _ is =>
    K.callRel32 is _ _ tgt a.stackSpan o (h.code z hc) (h.env z).stackW
      (show o + 8 ≤ a.stackDepth + 8 by omega) hsp (rel_exact z h5 ht) (code_canon z ht) rfl

/-- `jmp rel32` to image offset `tgt`. -/
theorem CS.jmp (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (tgt : Nat)
    (ht : tgt < img.size)
    (hc : CodeBuf.SliceAt img k ((jmpRel32 (rel32Disp (k + 5) tgt)).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 tgt g F) :=
  h.reg fun _ _ _ _ is => (K.jmp32 is _ _ tgt (h.code z hc) (rel_exact z hc.1 ht)
    (code_canon z ht) rfl).mono fun _ h' => ⟨_, _, _, h'⟩

/-- `ret` to image offset `tgt`. -/
theorem CS.ret (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (o tgt : Nat)
    (hm : Fact.w64 (.stk o) (a.codeBase.add tgt) ∈ F) (hsp : g.get rsp = a.stackBase.add o)
    (ht : tgt < img.size)
    (hc : CodeBuf.SliceAt img k (Trjitt.Emit.X64Encoder.ret.map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 tgt (g.set rsp (a.stackBase.add (o + 8))) F) := by
  have hf := (h.held _ hm).1
  have hv := (h.held _ hm).2
  refine h.reg fun mem _ _ _ is => ?_
  have e : rd64 mem (Addr.add a.stackSpan.base o) = a.codeBase.add tgt := by
    rw [is.mem] at hv; exact hv
  have := K.ret is a.stackSpan o (h.code z hc) (h.env z).stackR hf hsp
    (by rw [e]; exact code_canon z ht)
  rw [e] at this
  exact this.mono fun _ h' => ⟨_, _, _, h'⟩

/-- A flag-setting instruction, then `jcc rel32` to image offset `tgt`. -/
theorem CS.flagJcc (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (bs : List Byte)
    (cc : X64Cond) (tgt : Nat) (x y : Bool) (hcc : ccTracked cc = true) (ht : tgt < img.size)
    (hst : ∀ mem vec cf zf,
      Is s0.cpu.pkru s0.cpu.rflags.df s ⟨a.codeBase.add k, g, mem, vec, cf, zf⟩ →
      ExecSteps prof 1 s (fun s' => Is s0.cpu.pkru s0.cpu.rflags.df s'
        ⟨a.codeBase.add (k + bs.length), g, mem, vec, x, y⟩))
    (hc : CodeBuf.SliceAt img (k + bs.length)
      ((jccRel32 cc (rel32Disp (k + bs.length + 6) tgt)).map byteToU8)) :
    ExecSteps prof 2 s
      (CS a lo hi c s0 (if ccVal cc x y then tgt else k + bs.length + 6) g F) := by
  obtain ⟨mem, vec, cf, zf, is, fr, hF⟩ := h
  refine ExecSteps.step (hst mem vec cf zf is) fun s1 is1 => ?_
  have h1 : CS a lo hi c s0 (k + bs.length) g F s1 := ⟨mem, vec, x, y, is1, fr, hF⟩
  by_cases hv : ccVal cc x y = true
  · rw [ite_eq_left hv]
    exact (K.jcc32_taken is1 cc _ _ tgt (h1.code z hc) hcc hv (rel_exact z hc.1 ht)
      (code_canon z ht) rfl).mono fun _ h' => ⟨_, _, _, _, h', fr, hF⟩
  · rw [ite_eq_right hv]
    exact (K.jcc32_fall is1 cc _ _ (h1.code z hc) hcc (by simpa using hv) rfl).mono
      fun _ h' => ⟨_, _, _, _, h', fr, hF⟩

/-- `cmp r, imm; jae tgt` (unsigned). -/
theorem CS.cmpJae (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (r : X64Reg)
    (imm : Int32) (tgt : Nat) (ht : tgt < img.size)
    (hc1 : CodeBuf.SliceAt img k ((alu64ri32 .cmp r imm).map byteToU8))
    (hc2 : CodeBuf.SliceAt img (k + (alu64ri32 .cmp r imm).length)
      ((jccRel32 .ae (rel32Disp (k + (alu64ri32 .cmp r imm).length + 6) tgt)).map byteToU8)) :
    ExecSteps prof 2 s (CS a lo hi c s0
      (if (imm.toBitVec.signExtend 64).toNat ≤ (g.get r).toNat then tgt
        else k + (alu64ri32 .cmp r imm).length + 6) g F) := by
  have := h.flagJcc z (alu64ri32 .cmp r imm) .ae tgt _ _ rfl ht
    (fun _ _ _ _ is => K.cmp64ri is r imm _ (h.code z hc1) rfl) hc2
  refine this.mono fun s' h' => h'.cast ?_ rfl (fun _ hf => hf)
  simp only [ccVal, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]

/-- `test r, r; je tgt`. -/
theorem CS.testJe (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (r : X64Reg)
    (tgt : Nat) (ht : tgt < img.size)
    (hc1 : CodeBuf.SliceAt img k ((test64rr r r).map byteToU8))
    (hc2 : CodeBuf.SliceAt img (k + (test64rr r r).length)
      ((jccRel32 .e (rel32Disp (k + (test64rr r r).length + 6) tgt)).map byteToU8)) :
    ExecSteps prof 2 s (CS a lo hi c s0
      (if g.get r = 0#64 then tgt else k + (test64rr r r).length + 6) g F) := by
  have := h.flagJcc z (test64rr r r) .e tgt _ _ rfl ht
    (fun _ _ _ _ is => K.test64rr is r r _ (h.code z hc1) rfl) hc2
  refine this.mono fun s' h' => h'.cast ?_ rfl (fun _ hf => hf)
  rw [BitVec.and_self]
  by_cases h0 : g.get r = 0#64 <;> simp [ccVal, h0]

theorem CS.cmpJae_t (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (r : X64Reg)
    (imm : Int32) (tgt : Nat) (ht : tgt < img.size)
    (hc1 : CodeBuf.SliceAt img k ((alu64ri32 .cmp r imm).map byteToU8))
    (hc2 : CodeBuf.SliceAt img (k + (alu64ri32 .cmp r imm).length)
      ((jccRel32 .ae (rel32Disp (k + (alu64ri32 .cmp r imm).length + 6) tgt)).map byteToU8))
    (hx : (imm.toBitVec.signExtend 64).toNat ≤ (g.get r).toNat) :
    ExecSteps prof 2 s (CS a lo hi c s0 (tgt) g F) := by
  have := h.cmpJae z r imm tgt ht hc1 hc2
  rwa [ite_eq_left hx] at this

theorem CS.cmpJae_f (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (r : X64Reg)
    (imm : Int32) (tgt : Nat) (ht : tgt < img.size)
    (hc1 : CodeBuf.SliceAt img k ((alu64ri32 .cmp r imm).map byteToU8))
    (hc2 : CodeBuf.SliceAt img (k + (alu64ri32 .cmp r imm).length)
      ((jccRel32 .ae (rel32Disp (k + (alu64ri32 .cmp r imm).length + 6) tgt)).map byteToU8))
    (hx : (g.get r).toNat < (imm.toBitVec.signExtend 64).toNat) :
    ExecSteps prof 2 s (CS a lo hi c s0 (k + (alu64ri32 .cmp r imm).length + 6) g F) := by
  have := h.cmpJae z r imm tgt ht hc1 hc2
  rwa [ite_eq_right (Nat.not_le.mpr hx)] at this

theorem CS.testJe_t (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (r : X64Reg)
    (tgt : Nat) (ht : tgt < img.size)
    (hc1 : CodeBuf.SliceAt img k ((test64rr r r).map byteToU8))
    (hc2 : CodeBuf.SliceAt img (k + (test64rr r r).length)
      ((jccRel32 .e (rel32Disp (k + (test64rr r r).length + 6) tgt)).map byteToU8))
    (hx : g.get r = 0#64) :
    ExecSteps prof 2 s (CS a lo hi c s0 (tgt) g F) := by
  have := h.testJe z r tgt ht hc1 hc2
  rwa [ite_eq_left hx] at this

/-- `test r, r; jge tgt`: taken when `r` is nonnegative as a signed 64-bit integer. -/
theorem CS.testJge (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (r : X64Reg)
    (tgt : Nat) (ht : tgt < img.size)
    (hc1 : CodeBuf.SliceAt img k ((test64rr r r).map byteToU8))
    (hc2 : CodeBuf.SliceAt img (k + (test64rr r r).length)
      ((jccRel32 .ge (rel32Disp (k + (test64rr r r).length + 6) tgt)).map byteToU8)) :
    ExecSteps prof 2 s (CS a lo hi c s0
      (if (g.get r).msb then k + (test64rr r r).length + 6 else tgt) g F) := by
  have hc1' := h.code z hc1
  have he := (h.env z).loaded
  obtain ⟨mem, vec, cf, zf, is, fr, hF⟩ := h
  refine (KY.testJge32 is r _ tgt hc1' (fun s1 hm hp => bytesAt_of_sliceAt_x64
    (loadedX64_of_same_mem_pkru he hm hp) hc2) (rel_exact z hc2.1 ht) (code_canon z ht)).mono
      fun s' ⟨c', z', h'⟩ => ⟨mem, vec, c', z', ?_, fr, hF⟩
  cases hb : (g.get r).msb <;> rw [hb] at h' <;> exact h'

theorem CS.testJge_t (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (r : X64Reg)
    (tgt : Nat) (ht : tgt < img.size)
    (hc1 : CodeBuf.SliceAt img k ((test64rr r r).map byteToU8))
    (hc2 : CodeBuf.SliceAt img (k + (test64rr r r).length)
      ((jccRel32 .ge (rel32Disp (k + (test64rr r r).length + 6) tgt)).map byteToU8))
    (hx : (g.get r).msb = false) :
    ExecSteps prof 2 s (CS a lo hi c s0 tgt g F) := by
  have := h.testJge z r tgt ht hc1 hc2
  rw [hx] at this; simpa only [Bool.false_eq_true, ↓reduceIte] using this

theorem CS.testJge_f (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (r : X64Reg)
    (tgt : Nat) (ht : tgt < img.size)
    (hc1 : CodeBuf.SliceAt img k ((test64rr r r).map byteToU8))
    (hc2 : CodeBuf.SliceAt img (k + (test64rr r r).length)
      ((jccRel32 .ge (rel32Disp (k + (test64rr r r).length + 6) tgt)).map byteToU8))
    (hx : (g.get r).msb = true) :
    ExecSteps prof 2 s (CS a lo hi c s0 (k + (test64rr r r).length + 6) g F) := by
  have := h.testJge z r tgt ht hc1 hc2
  rw [hx] at this; simpa only [↓reduceIte] using this

theorem CS.testJe_f (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (r : X64Reg)
    (tgt : Nat) (ht : tgt < img.size)
    (hc1 : CodeBuf.SliceAt img k ((test64rr r r).map byteToU8))
    (hc2 : CodeBuf.SliceAt img (k + (test64rr r r).length)
      ((jccRel32 .e (rel32Disp (k + (test64rr r r).length + 6) tgt)).map byteToU8))
    (hx : ¬ g.get r = 0#64) :
    ExecSteps prof 2 s (CS a lo hi c s0 (k + (test64rr r r).length + 6) g F) := by
  have := h.testJe z r tgt ht hc1 hc2
  rwa [ite_eq_right hx] at this

theorem clear_nil {n : Nat} {l : Loc} : Clear n l [] := fun _ h => nomatch h

theorem clear_cons {n : Nat} {l : Loc} {f : Fact} {F : List Fact}
    (h1 : f.loc.Apart f.len n l) (h2 : Clear n l F) : Clear n l (f :: F) := fun f' h => by
  rcases List.mem_cons.mp h with rfl | h
  · exact h1
  · exact h2 f' h

theorem clear_ss {n o o' : Nat} {v : BitVec 64} {F : List Fact} (h2 : Clear n (.stk o) F)
    (h1 : o' + 8 ≤ o ∨ o + n ≤ o') : Clear n (.stk o) (.w64 (.stk o') v :: F) := clear_cons h1 h2

theorem clear_cc {n o o' : Nat} {v : BitVec 64} {F : List Fact} (h2 : Clear n (.ctx o) F)
    (h1 : o' + 8 ≤ o ∨ o + n ≤ o') : Clear n (.ctx o) (.w64 (.ctx o') v :: F) := clear_cons h1 h2

theorem clear_ssW {n o o' : Nat} {v : BitVec 32} {F : List Fact} (h2 : Clear n (.stk o) F)
    (h1 : o' + 4 ≤ o ∨ o + n ≤ o') : Clear n (.stk o) (.w32 (.stk o') v :: F) := clear_cons h1 h2

theorem clear_ccW {n o o' : Nat} {v : BitVec 32} {F : List Fact} (h2 : Clear n (.ctx o) F)
    (h1 : o' + 4 ≤ o ∨ o + n ≤ o') : Clear n (.ctx o) (.w32 (.ctx o') v :: F) := clear_cons h1 h2

theorem ea_stk {b : X64Reg} {disp : Int32} {o d i : Nat} (hb : g.get b = a.stackBase.add o)
    (hd : disp.toBitVec.signExtend 64 = BitVec.ofNat 64 d) (hi : o + d = i) :
    g.get b + disp.toBitVec.signExtend 64 = (Loc.stk i).addr a := by
  rw [hb, hd, ← hi]
  exact addr_add_add _ _ _

theorem ea_ctxt {b : X64Reg} {disp : Int32} {d : Nat} (hb : g.get b = a.ctx)
    (hd : disp.toBitVec.signExtend 64 = BitVec.ofNat 64 d) :
    g.get b + disp.toBitVec.signExtend 64 = (Loc.ctx d).addr a := by
  rw [hb, hd]; rfl

theorem gprs_set_get (g : Gprs) (r : X64Reg) : g.set r (g.get r) = g := by
  apply gprs_ext
  intro r'
  by_cases h : r' = r
  · subst h; rw [gprs_get_set_self]
  · rw [gprs_get_set_ne _ (Ne.symm h)]

/-! ### Reading the image -/

/-- Bytes of the image, read as data. -/
theorem readBytes_image (he : HostEnv prof a img s) {o : Nat} {bs : List Byte}
    (hs : CodeBuf.SliceAt img o (bs.map byteToU8)) :
    readBytes s.proc.mm.mem (a.codeBase.add o) bs.length = bs := by
  have hb : BytesAt prof.feat s (a.codeBase.add o) bs := bytesAt_of_sliceAt_x64 he.loaded hs
  apply List.ext_getElem
  · simp [readBytes, byteAddrs]
  · intro i h1 h2
    simp only [readBytes, byteAddrs, List.getElem_map, List.getElem_range]
    exact (hb i h2).2.2

theorem codeR_run (hR : X86SpanPerm prof.feat s0 a.codeSpan .read)
    (h : CS a lo hi c s0 k g F s) : X86SpanPerm prof.feat s a.codeSpan .read := h.wrote.perm hR

/-- `lea rdx/rcx, [rip + ..]` of image offset `tgt`. -/
theorem CS.leaRip (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (dst : X64Reg)
    (hd : dst = rdx ∨ dst = rcx) (tgt : Nat) (ht : tgt < img.size)
    (hc : CodeBuf.SliceAt img k ((leaRipRel dst (rel32Disp (k + 7) tgt)).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + 7) (g.set dst (a.codeBase.add tgt)) F) :=
  h.reg fun _ _ _ _ is => (KY.leaRip is dst hd _ tgt (h.code z hc)
    (rel_exact z (by have := hc.1; rw [List.length_map] at this; exact this) ht)).mono
      fun _ h' => ⟨_, _, _, h'⟩

/-- `lea rdx/rcx, [rip + disp]` with a fixed displacement. -/
theorem CS.leaRipDisp (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (dst : X64Reg)
    (hd : dst = rdx ∨ dst = rcx) (disp : Int32) (kt : Nat)
    (hkt : a.codeBase.add (k + 7) + disp.toBitVec.signExtend 64 = a.codeBase.add kt)
    (hc : CodeBuf.SliceAt img k ((leaRipRel dst disp).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + 7) (g.set dst (a.codeBase.add kt)) F) :=
  h.reg fun _ _ _ _ is => (KY.leaRip is dst hd disp kt (h.code z hc) hkt).mono
    fun _ h' => ⟨_, _, _, h'⟩

theorem CS.leaSib (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (dst base idx : X64Reg)
    (sc : Fin 4) (disp : Int32) (hi' : idx ≠ rsp)
    (hc : CodeBuf.SliceAt img k ((lea64Sib dst base idx sc disp).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + (lea64Sib dst base idx sc disp).length)
      (g.set dst (g.get base + g.get idx * BitVec.ofNat 64 (2 ^ sc.val) +
        disp.toBitVec.signExtend 64)) F) :=
  h.reg fun _ _ _ _ is => (KX.lea64Sib is dst base idx sc disp hi' _ (h.code z hc) rfl).mono
    fun _ h' => ⟨_, _, _, h'⟩

theorem CS.and32 (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (dst : X64Reg)
    (imm : Int32) (hc : CodeBuf.SliceAt img k ((alu32ri32 .and dst imm).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + (alu32ri32 .and dst imm).length)
      (g.set dst (((g.get dst).setWidth 32 &&& imm.toBitVec).setWidth 64)) F) :=
  h.reg fun _ _ _ _ is => (K.and32ri is dst imm _ (h.code z hc) rfl).mono fun _ h' => ⟨_, _, _, h'⟩

theorem CS.shr32 (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (dst : X64Reg)
    (imm : UInt8) (h0 : imm.toNat ≠ 0) (h1 : imm.toNat < 32)
    (hc : CodeBuf.SliceAt img k ((shift32imm .shr dst imm).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + (shift32imm .shr dst imm).length)
      (g.set dst (((g.get dst).setWidth 32 >>> imm.toNat).setWidth 64)) F) :=
  h.reg fun _ _ _ _ is => (KY.shr32 is dst imm h0 h1 (h.code z hc)).mono
    fun _ ⟨_, _, h'⟩ => ⟨_, _, _, h'⟩

theorem CS.movsxd (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (dst src : X64Reg)
    (hc : CodeBuf.SliceAt img k ((Trjitt.Emit.X64Encoder.movsxd dst src).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + 3)
      (g.set dst (((g.get src).setWidth 32).signExtend 64)) F) :=
  h.reg fun _ _ _ _ is => (KY.movsxd is dst src (h.code z hc)).mono fun _ h' => ⟨_, _, _, h'⟩

theorem CS.movsx16_64 (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (dst src : X64Reg)
    (hc : CodeBuf.SliceAt img k ((Trjitt.Emit.X64Encoder.movsx16_64 dst src).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + 4)
      (g.set dst (((g.get src).setWidth 16).signExtend 64)) F) :=
  h.reg fun _ _ _ _ is => (KY.movsx16_64 is dst src (h.code z hc)).mono fun _ h' => ⟨_, _, _, h'⟩

/-- `mov r32, [base + disp]` of four image bytes. -/
theorem CS.loadImg32 (z : RunIn prof a img hi s0) (hR : X86SpanPerm prof.feat s0 a.codeSpan .read)
    (h : CS a lo hi c s0 k g F s) (dst base : X64Reg) (disp : Int32) (o : Nat) (v : BitVec 32)
    (hv : CodeBuf.SliceAt img o ((toBytesLE v 4).map byteToU8))
    (hea : g.get base + disp.toBitVec.signExtend 64 = a.codeBase.add o)
    (hc : CodeBuf.SliceAt img k ((mov32rm dst base disp).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + (mov32rm dst base disp).length)
      (g.set dst (v.setWidth 64)) F) := by
  have hb := readBytes_image (h.env z) hv
  rw [zellicX86_toBytesLE_length] at hb
  have hin : o + 4 ≤ a.codeLen := by
    have := hv.1; have := z.env.imgFits
    rw [List.length_map, zellicX86_toBytesLE_length] at *; omega
  refine h.reg fun mem _ _ _ is => (K.mov32rm is dst base disp _ a.codeSpan o (h.code z hc)
    (codeR_run hR h) hin hea rfl).mono fun _ h' => ?_
  have e : rd32 mem (Addr.add a.codeSpan.base o) = v := by
    show ofBytesLE 32 (readBytes mem (a.codeBase.add o) 4) = v
    rw [is.mem] at hb
    rw [hb]; exact X64StoreFault.ofBytesLE_toBytesLE_32 v
  rw [e] at h'; exact ⟨_, _, _, h'⟩

theorem ofBytesLE_toBytesLE_16 (x : BitVec 16) : ofBytesLE 16 (toBytesLE x 2) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [zellicX86_ofBytesLE_getLsbD 16 _ i hi]
  have hlen : (toBytesLE x 2).length = 2 := by simp [toBytesLE]
  have hlt : i / 8 < (toBytesLE x 2).length := by omega
  simp only [hlt, ↓reduceDIte]
  have hget : (toBytesLE x 2)[i / 8] = (x >>> (8 * (i / 8))).setWidth 8 := by
    simp [toBytesLE]
  rw [hget, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  have hmod8 : i % 8 < 8 := Nat.mod_lt i (by decide)
  have hrec : 8 * (i / 8) + i % 8 = i := by omega
  simp [hmod8, hrec]

/-- `movzx r32, word [base + disp]` of two image bytes. -/
theorem CS.loadImg16 (z : RunIn prof a img hi s0) (hR : X86SpanPerm prof.feat s0 a.codeSpan .read)
    (h : CS a lo hi c s0 k g F s) (dst base : X64Reg) (disp : Int32) (o : Nat) (v : BitVec 16)
    (hv : CodeBuf.SliceAt img o ((toBytesLE v 2).map byteToU8))
    (hea : g.get base + disp.toBitVec.signExtend 64 = a.codeBase.add o)
    (hc : CodeBuf.SliceAt img k ((movzx16rm dst base disp).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + (movzx16rm dst base disp).length)
      (g.set dst (v.setWidth 64)) F) := by
  have hb := readBytes_image (h.env z) hv
  rw [zellicX86_toBytesLE_length] at hb
  have hin : o + 2 ≤ a.codeLen := by
    have := hv.1; have := z.env.imgFits
    rw [List.length_map, zellicX86_toBytesLE_length] at *; omega
  refine h.reg fun mem _ _ _ is => (KY.movzx16rm is dst base disp a.codeSpan o (h.code z hc)
    (codeR_run hR h) hin hea).mono fun _ h' => ?_
  have e : ofBytesLE 16 (readBytes mem (Addr.add a.codeSpan.base o) 2) = v := by
    show ofBytesLE 16 (readBytes mem (a.codeBase.add o) 2) = v
    rw [is.mem] at hb
    rw [hb]; exact ofBytesLE_toBytesLE_16 v
  rw [e] at h'; exact ⟨_, _, _, h'⟩

/-- `movzx r32, byte [base + disp]` of one image byte. -/
theorem CS.loadImg8 (z : RunIn prof a img hi s0) (hR : X86SpanPerm prof.feat s0 a.codeSpan .read)
    (h : CS a lo hi c s0 k g F s) (dst base : X64Reg) (disp : Int32) (o : Nat) (v : BitVec 8)
    (hv : CodeBuf.SliceAt img o ([v].map byteToU8))
    (hea : g.get base + disp.toBitVec.signExtend 64 = a.codeBase.add o)
    (hc : CodeBuf.SliceAt img k ((movzx8rm dst base disp).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + (movzx8rm dst base disp).length)
      (g.set dst (v.setWidth 64)) F) := by
  have hb := readBytes_image (h.env z) hv
  have hin : o + 1 ≤ a.codeLen := by
    have h1 := hv.1; have := z.env.imgFits
    rw [List.length_map, List.length_singleton] at h1; omega
  refine h.reg fun mem _ _ _ is => (KY.movzx8rm is dst base disp a.codeSpan o (h.code z hc)
    (codeR_run hR h) hin hea).mono fun _ h' => ?_
  have e : ofBytesLE 8 (readBytes mem (Addr.add a.codeSpan.base o) 1) = v := by
    show ofBytesLE 8 (readBytes mem (a.codeBase.add o) 1) = v
    rw [is.mem] at hb
    rw [show (1 : Nat) = [v].length from rfl, hb]
    simp [ofBytesLE]
  rw [e] at h'; exact ⟨_, _, _, h'⟩

/-! ### Emitted pieces with resolved branches -/

/-- The items sit in the image from offset `k` on, each `rel32` field holding the displacement
    to `off` of its target. -/
def ItemsAt (img : ByteArray) (off : UInt32 → Nat) : Nat → List Item → Prop
  | _, [] => True
  | k, .ins bs :: is => CodeBuf.SliceAt img k (bs.map byteToU8) ∧ ItemsAt img off (k + bs.length) is
  | k, .rel opc t :: is =>
    CodeBuf.SliceAt img k ((opc ++ le32i (rel32Disp (k + opc.length + 4) (off t))).map byteToU8) ∧
      ItemsAt img off (k + opc.length + 4) is

theorem itemsAt_append {off : UInt32 → Nat} {xs ys : List Item} {k : Nat} :
    ItemsAt img off k (xs ++ ys) ↔ ItemsAt img off k xs ∧ ItemsAt img off (k + itemsLen xs) ys := by
  induction xs generalizing k with
  | nil => simp [ItemsAt, itemsLen]
  | cons x xs ih =>
    cases x with
    | ins bs =>
      simp only [List.cons_append, ItemsAt, ih, itemsLen, List.map_cons, List.sum_cons, Item.len,
        _root_.and_assoc, Nat.add_assoc]
    | rel opc t =>
      simp only [List.cons_append, ItemsAt, ih, itemsLen, List.map_cons, List.sum_cons, Item.len,
        _root_.and_assoc, Nat.add_assoc]

/-- An instruction the emitter leaves out when its immediate is zero. -/
def optIns (skip : Bool) (bs : List Byte) : List Item := if skip then [] else [.ins bs]

/-- `add r, imm`, left out when it would add zero. -/
theorem CS.optAdd (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) {off : UInt32 → Nat}
    (skip : Bool) (r : X64Reg) (imm : Int32)
    (h0 : skip = true → imm.toBitVec.signExtend 64 = 0#64)
    (hc : ItemsAt img off k (optIns skip (alu64ri32 .add r imm))) :
    ExecReach prof s (CS a lo hi c s0 (k + itemsLen (optIns skip (alu64ri32 .add r imm)))
      (g.set r (g.get r + imm.toBitVec.signExtend 64)) F) := by
  cases skip with
  | true =>
    refine ExecReach.refl (h.cast rfl ?_ fun _ hf => hf)
    rw [h0 rfl, BitVec.add_zero, gprs_set_get]
  | false => exact ExecReach.of_steps (h.addri z r imm hc.1)

/-- `sub r, imm`, left out when it would subtract zero. -/
theorem CS.optSub (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) {off : UInt32 → Nat}
    (skip : Bool) (r : X64Reg) (imm : Int32)
    (h0 : skip = true → imm.toBitVec.signExtend 64 = 0#64)
    (hc : ItemsAt img off k (optIns skip (alu64ri32 .sub r imm))) :
    ExecReach prof s (CS a lo hi c s0 (k + itemsLen (optIns skip (alu64ri32 .sub r imm)))
      (g.set r (g.get r - imm.toBitVec.signExtend 64)) F) := by
  cases skip with
  | true =>
    refine ExecReach.refl (h.cast rfl ?_ fun _ hf => hf)
    rw [h0 rfl, BitVec.sub_zero, gprs_set_get]
  | false => exact ExecReach.of_steps (h.subri z r imm hc.1)

end Kit

/-- Find a fact in an explicit list. -/
macro "kmem" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | refine List.mem_cons_of_mem _ ?_))

/-- A write misses every fact of an explicit list. -/
macro "kclear" : tactic =>
  `(tactic| (repeat (first
               | exact clear_nil | refine clear_ss ?_ ?_ | refine clear_cc ?_ ?_
               | refine clear_ssW ?_ ?_ | refine clear_ccW ?_ ?_
               | refine clear_cons trivial ?_)
             all_goals omega))

/-- Two ways of adding up the instruction lengths of a sequence agree. -/
macro "klen" : tactic =>
  `(tactic| (simp only [itemsLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.map_append, List.sum_append, Item.len, List.length_cons, List.length_nil]; omega))

/-- The effective address of a stack access: `rsp` is known, the displacement is a literal. -/
macro "eas " d:num : term => `(ea_stk (d := $d) rfl (by decide +kernel) (by omega))

/-- One instruction of a run; registers are kept in field form. -/
macro "krun " t:term " => " s:ident h:ident : tactic =>
  `(tactic| (have krun_aux := $t; refine ExecReach.step krun_aux ?_
             clear krun_aux; intro $s $h; kit_norm at $h))

/-- Several instructions of a run. -/
macro "kruns " t:term " => " s:ident h:ident : tactic =>
  `(tactic| (have krun_aux := $t; refine ExecReach.trans krun_aux ?_
             clear krun_aux; intro $s $h; kit_norm at $h))

namespace KY

variable {prof : Profile} {pk : BitVec 32} {df : Bool} {s : State} {e : Addr} {k : Nat}
  {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}

/-- `MOV r64, imm32` (sign-extended). -/
theorem mov64ri32 (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst : X64Reg)
    (imm : Int32)
    (hc : BytesAt prof.feat s (Addr.add e k) (Trjitt.Emit.X64Encoder.mov64ri32 dst imm)) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e (k + (Trjitt.Emit.X64Encoder.mov64ri32 dst imm).length),
        g.set dst (imm.toBitVec.signExtend 64), mem, vec, cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_mov64ri32 prof.feat f dst imm) ?_
  have hsext := decode_sext32_64_toNat imm.toUInt32
  have heq : imm.toUInt32.toBitVec = imm.toBitVec := rfl
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip rfl, ?_, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  simp [hsext, setWidth_64_self]

/-- `TEST r32, r32; JNS rel8`: the branch is taken when bit 31 is clear. -/
theorem testJns8 (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (r : X64Reg) (off : Int8)
    (kt : Nat)
    (hc1 : BytesAt prof.feat s (Addr.add e k) (Trjitt.Emit.X64Encoder.test32rr r r))
    (hc2 : ∀ s1 : State, s1.proc.mm.mem = s.proc.mm.mem → s1.cpu.pkru = s.cpu.pkru →
      BytesAt prof.feat s1 (Addr.add e (k + (Trjitt.Emit.X64Encoder.test32rr r r).length))
        (jccRel8 .ns off))
    (hkt : Addr.add e (k + (Trjitt.Emit.X64Encoder.test32rr r r).length + 2) +
      off.toBitVec.signExtend 64 = Addr.add e kt)
    (hcan : Addr.canonical prof.feat.la57 (Addr.add e kt) = true) :
    ExecSteps prof 2 s (fun s' => ∃ cf' zf', Is pk df s'
      ⟨if ((g.get r).setWidth 32).msb then
          Addr.add e (k + (Trjitt.Emit.X64Encoder.test32rr r r).length + 2) else Addr.add e kt,
        g, mem, vec, cf', zf'⟩) := by
  have step1 : ExecSteps prof 1 s (fun s' => (∃ cf' zf', Is pk df s'
      ⟨Addr.add e (k + (Trjitt.Emit.X64Encoder.test32rr r r).length), g, mem, vec, cf', zf'⟩) ∧
      s'.cpu.rflags.sf = ((g.get r).setWidth 32).msb) := by
    kit_open h
    rw [← hrip] at hc1
    refine ExecSteps.one_of_bytesAt htf hc1 (fun f => decode_test32rr prof.feat f r r) ?_
    trjitt_x86_req
    refine ⟨_, rfl, ⟨_, _, rip_step hrip rfl, rfl, rfl, rfl, rfl, rfl, by simp [Rflags.arith, htf],
      by simp [Rflags.arith, hac], by simp [Rflags.arith], rfl, hss⟩, ?_⟩
    simp [Rflags.arith]
  refine ExecSteps.trans (n1 := 1) (n2 := 1) step1 fun s1 ⟨⟨c1, z1, h1⟩, hsf⟩ => ?_
  have hc := hc2 s1 (h1.mem.trans h.mem.symm) (h1.pkru.trans h.pkru.symm)
  clear hc1 hc2 h step1
  generalize hb : ((g.get r).setWidth 32).msb = b at hsf ⊢
  clear hb
  kit_open h1
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_jccRel8 prof.feat f .ns off) ?_
  have hsext : BitVec.ofNat 64 (Decode.sext 8 64 off.toUInt8.toNat) = off.toBitVec.signExtend 64 :=
    decode_sext8_64_toNat off.toBitVec
  have hcond : ({ s1.cpu.rflags with rf := false } : Rflags).cond X64Cond.ns.code = !b := by
    show (!s1.cpu.rflags.sf) = !b
    rw [hsf]
  have hnext := rip_step hrip (rfl : _ + 2 = _)
  cases b with
  | true =>
    trjitt_x86_req
    simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    trjitt_x86_req
    exact ⟨_, rfl, _, _, ⟨hnext, rfl, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  | false =>
    have hcan' : Addr.canonical prof.feat.la57
        (Addr.add s1.cpu.rip 2 + off.toBitVec.signExtend 64) = true := by
      rw [hnext, hkt]; exact hcan
    trjitt_x86_req
    simp only [hcond, hsext, hcan', Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    trjitt_x86_req
    refine ⟨_, rfl, _, _, ⟨?_, rfl, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
    simp only [hsext]
    rw [← hkt, ← hnext]

end KY

section Kit

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {lo hi : Nat} {c : Bool} {s0 s : State}
  {k : Nat} {g : Gprs} {F : List Fact}

theorem rel8_small (n : Nat) (h : n < 128) :
    (Int8.ofInt (n : Int)).toBitVec.signExtend 64 = BitVec.ofNat 64 n := by
  have h8 : (Int8.ofInt (n : Int)).toBitVec.toInt = (n : Int) := by
    change (BitVec.ofInt 8 (n : Int)).toInt = _
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [← BitVec.ofInt_toInt (x := (Int8.ofInt (n : Int)).toBitVec.signExtend 64),
    BitVec.toInt_signExtend_of_le (by omega), h8, BitVec.ofInt_natCast]

theorem rel8_exact (b : Addr) (fall n : Nat) (h : n < 128) :
    b.add fall + (Int8.ofInt (n : Int)).toBitVec.signExtend 64 = b.add (fall + n) := by
  rw [rel8_small n h]; exact addr_add_add _ _ _

/-- An instruction that sets flags and possibly one register, then `jcc rel32`. -/
theorem CS.aluJcc (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) {g' : Gprs}
    (bs : List Byte) (cc : X64Cond) (tgt : Nat) (x y : Bool) (hcc : ccTracked cc = true)
    (ht : tgt < img.size)
    (hst : ∀ mem vec cf zf,
      Is s0.cpu.pkru s0.cpu.rflags.df s ⟨a.codeBase.add k, g, mem, vec, cf, zf⟩ →
      ExecSteps prof 1 s (fun s' => Is s0.cpu.pkru s0.cpu.rflags.df s'
        ⟨a.codeBase.add (k + bs.length), g', mem, vec, x, y⟩))
    (hc : CodeBuf.SliceAt img (k + bs.length)
      ((jccRel32 cc (rel32Disp (k + bs.length + 6) tgt)).map byteToU8)) :
    ExecSteps prof 2 s
      (CS a lo hi c s0 (if ccVal cc x y then tgt else k + bs.length + 6) g' F) := by
  obtain ⟨mem, vec, cf, zf, is, fr, hF⟩ := h
  refine ExecSteps.step (hst mem vec cf zf is) fun s1 is1 => ?_
  have h1 : CS a lo hi c s0 (k + bs.length) g' F s1 := ⟨mem, vec, x, y, is1, fr, hF⟩
  by_cases hv : ccVal cc x y = true
  · rw [ite_eq_left hv]
    exact (K.jcc32_taken is1 cc _ _ tgt (h1.code z hc) hcc hv (rel_exact z hc.1 ht)
      (code_canon z ht) rfl).mono fun _ h' => ⟨_, _, _, _, h', fr, hF⟩
  · rw [ite_eq_right hv]
    exact (K.jcc32_fall is1 cc _ _ (h1.code z hc) hcc (by simpa using hv) rfl).mono
      fun _ h' => ⟨_, _, _, _, h', fr, hF⟩

/-- An instruction that sets flags and possibly one register, then `jcc +n`. -/
theorem CS.aluJcc8 (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) {g' : Gprs}
    (bs : List Byte) (cc : X64Cond) (n : Nat) (x y : Bool) (hcc : ccTracked cc = true) (hn : n < 128)
    (ht : k + bs.length + 2 + n < img.size)
    (hst : ∀ mem vec cf zf,
      Is s0.cpu.pkru s0.cpu.rflags.df s ⟨a.codeBase.add k, g, mem, vec, cf, zf⟩ →
      ExecSteps prof 1 s (fun s' => Is s0.cpu.pkru s0.cpu.rflags.df s'
        ⟨a.codeBase.add (k + bs.length), g', mem, vec, x, y⟩))
    (hc : CodeBuf.SliceAt img (k + bs.length) ((jccRel8 cc (Int8.ofInt (n : Int))).map byteToU8)) :
    ExecSteps prof 2 s
      (CS a lo hi c s0 (if ccVal cc x y then k + bs.length + 2 + n else k + bs.length + 2) g' F) := by
  obtain ⟨mem, vec, cf, zf, is, fr, hF⟩ := h
  refine ExecSteps.step (hst mem vec cf zf is) fun s1 is1 => ?_
  have h1 : CS a lo hi c s0 (k + bs.length) g' F s1 := ⟨mem, vec, x, y, is1, fr, hF⟩
  by_cases hv : ccVal cc x y = true
  · rw [ite_eq_left hv]
    exact (K.jcc8_taken is1 cc _ _ _ (h1.code z hc) hcc hv (rel8_exact _ _ n hn)
      (code_canon z ht) rfl).mono fun _ h' => ⟨_, _, _, _, h', fr, hF⟩
  · rw [ite_eq_right hv]
    exact (K.jcc8_fall is1 cc _ _ (h1.code z hc) hcc (by simpa using hv) rfl).mono
      fun _ h' => ⟨_, _, _, _, h', fr, hF⟩

/-- `cmp r32, imm; jb +n`. -/
theorem CS.cmpJb8 (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (r : X64Reg)
    (imm : Int32) (n : Nat) (hn : n < 128)
    (ht : k + (alu32ri32 .cmp r imm).length + 2 + n < img.size)
    (hc1 : CodeBuf.SliceAt img k ((alu32ri32 .cmp r imm).map byteToU8))
    (hc2 : CodeBuf.SliceAt img (k + (alu32ri32 .cmp r imm).length)
      ((jccRel8 .b (Int8.ofInt (n : Int))).map byteToU8)) :
    ExecSteps prof 2 s (CS a lo hi c s0
      (if ((g.get r).setWidth 32).toNat < imm.toBitVec.toNat then
        k + (alu32ri32 .cmp r imm).length + 2 + n else k + (alu32ri32 .cmp r imm).length + 2)
      g F) := by
  have hcode : ∀ s1, CS a lo hi c s0 (k + (alu32ri32 .cmp r imm).length) g F s1 →
      BytesAt prof.feat s1 (a.codeBase.add (k + (alu32ri32 .cmp r imm).length))
        (jccRel8 .b (Int8.ofInt (n : Int))) := fun s1 h1 => h1.code z hc2
  have hc1' := h.code z hc1
  obtain ⟨mem, vec, cf, zf, is, fr, hF⟩ := h
  refine ExecSteps.step (K.cmp32ri is r imm _ hc1' rfl) fun s1 is1 => ?_
  have hc3 := hcode s1 ⟨mem, vec, _, _, is1, fr, hF⟩
  by_cases hv : ((g.get r).setWidth 32).toNat < imm.toBitVec.toNat
  · rw [ite_eq_left hv]
    exact (K.jcc8_taken is1 .b _ _ _ hc3 rfl (decide_eq_true hv) (rel8_exact _ _ n hn)
      (code_canon z ht) rfl).mono fun _ h' => ⟨_, _, _, _, h', fr, hF⟩
  · rw [ite_eq_right hv]
    exact (K.jcc8_fall is1 .b _ _ hc3 rfl (decide_eq_false hv) rfl).mono
      fun _ h' => ⟨_, _, _, _, h', fr, hF⟩

/-- `test r32, r32; jns +n`. -/
theorem CS.testJns8 (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (r : X64Reg)
    (n : Nat) (hn : n < 128) (ht : k + (test32rr r r).length + 2 + n < img.size)
    (hc1 : CodeBuf.SliceAt img k ((test32rr r r).map byteToU8))
    (hc2 : CodeBuf.SliceAt img (k + (test32rr r r).length)
      ((jccRel8 .ns (Int8.ofInt (n : Int))).map byteToU8)) :
    ExecSteps prof 2 s (CS a lo hi c s0
      (if ((g.get r).setWidth 32).msb then k + (test32rr r r).length + 2
        else k + (test32rr r r).length + 2 + n) g F) := by
  have hc1' := h.code z hc1
  have he := (h.env z).loaded
  obtain ⟨mem, vec, cf, zf, is, fr, hF⟩ := h
  refine (KY.testJns8 is r _ _ hc1' (fun s1 hm hp => bytesAt_of_sliceAt_x64
    (loadedX64_of_same_mem_pkru he hm hp) hc2) (rel8_exact _ _ n hn) (code_canon z ht)).mono
      fun s' ⟨c', z', h'⟩ => ⟨mem, vec, c', z', ?_, fr, hF⟩
  cases hb : ((g.get r).setWidth 32).msb <;> rw [hb] at h' <;> exact h'

theorem CS.cmpJb8_t (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (r : X64Reg)
    (imm : Int32) (n : Nat) (hn : n < 128)
    (ht : k + (alu32ri32 .cmp r imm).length + 2 + n < img.size)
    (hc1 : CodeBuf.SliceAt img k ((alu32ri32 .cmp r imm).map byteToU8))
    (hc2 : CodeBuf.SliceAt img (k + (alu32ri32 .cmp r imm).length)
      ((jccRel8 .b (Int8.ofInt (n : Int))).map byteToU8))
    (hx : ((g.get r).setWidth 32).toNat < imm.toBitVec.toNat) :
    ExecSteps prof 2 s (CS a lo hi c s0 (k + (alu32ri32 .cmp r imm).length + 2 + n) g F) := by
  have := h.cmpJb8 z r imm n hn ht hc1 hc2
  rwa [ite_eq_left hx] at this

theorem CS.cmpJb8_f (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (r : X64Reg)
    (imm : Int32) (n : Nat) (hn : n < 128)
    (ht : k + (alu32ri32 .cmp r imm).length + 2 + n < img.size)
    (hc1 : CodeBuf.SliceAt img k ((alu32ri32 .cmp r imm).map byteToU8))
    (hc2 : CodeBuf.SliceAt img (k + (alu32ri32 .cmp r imm).length)
      ((jccRel8 .b (Int8.ofInt (n : Int))).map byteToU8))
    (hx : ¬ ((g.get r).setWidth 32).toNat < imm.toBitVec.toNat) :
    ExecSteps prof 2 s (CS a lo hi c s0 (k + (alu32ri32 .cmp r imm).length + 2) g F) := by
  have := h.cmpJb8 z r imm n hn ht hc1 hc2
  rwa [ite_eq_right hx] at this

theorem CS.testJns8_neg (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (r : X64Reg)
    (n : Nat) (hn : n < 128) (ht : k + (test32rr r r).length + 2 + n < img.size)
    (hc1 : CodeBuf.SliceAt img k ((test32rr r r).map byteToU8))
    (hc2 : CodeBuf.SliceAt img (k + (test32rr r r).length)
      ((jccRel8 .ns (Int8.ofInt (n : Int))).map byteToU8))
    (hx : ((g.get r).setWidth 32).msb = true) :
    ExecSteps prof 2 s (CS a lo hi c s0 (k + (test32rr r r).length + 2) g F) := by
  have := h.testJns8 z r n hn ht hc1 hc2
  rwa [ite_eq_left hx] at this

theorem rel8_neg (b : Addr) (fall m : Nat) (hm : m ≤ 128) (hmk : m ≤ fall) :
    b.add fall + (Int8.ofInt (-(m : Int))).toBitVec.signExtend 64 = b.add (fall - m) := by
  have h8 : (Int8.ofInt (-(m : Int))).toBitVec.toInt = -(m : Int) := by
    change (BitVec.ofInt 8 (-(m : Int))).toInt = _
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hs : (Int8.ofInt (-(m : Int))).toBitVec.signExtend 64 = -BitVec.ofNat 64 m := by
    rw [← BitVec.ofInt_toInt (x := (Int8.ofInt (-(m : Int))).toBitVec.signExtend 64),
      BitVec.toInt_signExtend_of_le (by omega), h8, BitVec.ofInt_neg, BitVec.ofInt_natCast]
  rw [hs, ← BitVec.sub_eq_add_neg]
  exact addr_add_sub b fall m hmk

/-- `test r64, r64; js -m`. -/
theorem CS.testJs8_back (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (r : X64Reg)
    (m : Nat) (hm : m ≤ 128) (hmk : m ≤ k + (test64rr r r).length + 2)
    (ht : k + (test64rr r r).length + 2 - m < img.size)
    (hc1 : CodeBuf.SliceAt img k ((test64rr r r).map byteToU8))
    (hc2 : CodeBuf.SliceAt img (k + (test64rr r r).length)
      ((jccRel8 .s (Int8.ofInt (-(m : Int)))).map byteToU8)) :
    ExecSteps prof 2 s (CS a lo hi c s0
      (if (g.get r).msb then k + (test64rr r r).length + 2 - m
        else k + (test64rr r r).length + 2) g F) := by
  have hc1' := h.code z hc1
  have he := (h.env z).loaded
  obtain ⟨mem, vec, cf, zf, is, fr, hF⟩ := h
  refine (KY.testJs8 is r _ _ hc1' (fun s1 hm' hp => bytesAt_of_sliceAt_x64
    (loadedX64_of_same_mem_pkru he hm' hp) hc2) (rel8_neg _ _ m hm hmk) (code_canon z ht)).mono
      fun s' ⟨c', z', h'⟩ => ⟨mem, vec, c', z', ?_, fr, hF⟩
  cases hb : (g.get r).msb <;> rw [hb] at h' <;> exact h'

theorem CS.testJns8_pos (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (r : X64Reg)
    (n : Nat) (hn : n < 128) (ht : k + (test32rr r r).length + 2 + n < img.size)
    (hc1 : CodeBuf.SliceAt img k ((test32rr r r).map byteToU8))
    (hc2 : CodeBuf.SliceAt img (k + (test32rr r r).length)
      ((jccRel8 .ns (Int8.ofInt (n : Int))).map byteToU8))
    (hx : ¬ ((g.get r).setWidth 32).msb = true) :
    ExecSteps prof 2 s (CS a lo hi c s0 (k + (test32rr r r).length + 2 + n) g F) := by
  have := h.testJns8 z r n hn ht hc1 hc2
  rwa [ite_eq_right hx] at this

theorem CS.jmp8 (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (n : Nat)
    (hn : n < 128) (ht : k + 2 + n < img.size)
    (hc : CodeBuf.SliceAt img k ((jmpRel8 (Int8.ofInt (n : Int))).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + 2 + n) g F) :=
  h.reg fun _ _ _ _ is => (KX.jmp8 is _ _ _ (h.code z hc) (rel8_exact _ _ n hn)
    (code_canon z ht) rfl).mono fun _ h' => ⟨_, _, _, h'⟩

theorem CS.shift64 (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (op : X64ShiftOp)
    (dst : X64Reg) (imm : UInt8)
    (hc : CodeBuf.SliceAt img k ((shift64imm op dst imm).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + (shift64imm op dst imm).length)
      (g.set dst (evalX64Shift op (g.get dst) (imm.toNat % 64))) F) :=
  h.reg fun _ _ _ _ is => (K.shift64imm is op dst imm _ (h.code z hc) rfl).mono
    fun _ ⟨_, _, h'⟩ => ⟨_, _, _, h'⟩

/-- `call r64` to an image offset. -/
theorem CS.callReg (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (r : X64Reg)
    (tgt o : Nat) (hr : g.get r = a.codeBase.add tgt)
    (hsp : g.get rsp = a.stackBase.add (o + 8)) (hlo : lo ≤ o) (ho : o + 8 ≤ hi)
    (hcl : Clear 8 (.stk o) F) (ht : tgt < img.size)
    (hc : CodeBuf.SliceAt img k ((Trjitt.Emit.X64Encoder.callReg r).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 tgt (g.set rsp (a.stackBase.add o))
      (.w64 (.stk o) (a.codeBase.add (k + (Trjitt.Emit.X64Encoder.callReg r).length)) :: F)) := by
  have hz := z.hi
  refine h.wr z (.stk o) _ (show o + 8 ≤ a.stackDepth + 8 by omega) ⟨hlo, ho⟩ hcl
    fun _ _ _ _ is => ?_
  have := K.callReg is r _ a.stackSpan o (h.code z hc) (h.env z).stackW
    (show o + 8 ≤ a.stackDepth + 8 by omega) hsp (by rw [hr]; exact code_canon z ht) rfl
  rw [hr] at this
  exact this

/-- `jmp r64` to an image offset. -/
theorem CS.jmpReg (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (r : X64Reg)
    (tgt : Nat) (hr : g.get r = a.codeBase.add tgt) (ht : tgt < img.size)
    (hc : CodeBuf.SliceAt img k ((Trjitt.Emit.X64Encoder.jmpReg r).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 tgt g F) :=
  h.reg fun _ _ _ _ is => (KY.jmpReg is r tgt hr (code_canon z ht) (h.code z hc)).mono
    fun _ h' => ⟨_, _, _, h'⟩

/-- The instruction `emitImm64Compact` picks for `v`. -/
def immInsn (dst : X64Reg) (v : UInt64) : List Byte :=
  if v == 0 then alu32rr .xor dst dst
  else if v < 0x100000000 then mov32ri dst v.toUInt32
  else if v ≥ 0xFFFFFFFF80000000 then mov64ri32 dst (Int32.ofUInt32 v.toUInt32)
  else mov64ri dst v

theorem CS.imm64 (z : RunIn prof a img hi s0) (h : CS a lo hi c s0 k g F s) (dst : X64Reg)
    (v : UInt64) (hc : CodeBuf.SliceAt img k ((immInsn dst v).map byteToU8)) :
    ExecSteps prof 1 s (CS a lo hi c s0 (k + (immInsn dst v).length) (g.set dst v.toBitVec) F) := by
  unfold immInsn at hc ⊢
  have h32 : v.toUInt32.toBitVec = v.toBitVec.setWidth 32 := rfl
  by_cases h0 : (v == 0) = true
  · rw [ite_eq_left h0] at hc ⊢
    have : v = 0 := by simpa using h0
    subst this
    exact h.xorSelf z dst hc
  rw [ite_eq_right h0] at hc ⊢
  by_cases h1 : v < 0x100000000
  · rw [ite_eq_left h1] at hc ⊢
    have hv : v.toBitVec.toNat < 2 ^ 32 := h1
    refine (h.mov32ri z dst _ hc).mono fun s' h' => h'.cast rfl ?_ (fun _ hf => hf)
    congr 1
    rw [h32]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    omega
  rw [ite_eq_right h1] at hc ⊢
  by_cases h2 : v ≥ 0xFFFFFFFF80000000
  · rw [ite_eq_left h2] at hc ⊢
    have hv : 0xFFFFFFFF80000000 ≤ v.toBitVec.toNat := h2
    refine (h.reg fun _ _ _ _ is => (KY.mov64ri32 is dst _ (h.code z hc)).mono
      fun _ h' => ⟨_, _, _, h'⟩).mono fun s' h' => h'.cast rfl ?_ (fun _ hf => hf)
    congr 1
    show (v.toBitVec.setWidth 32).signExtend 64 = v.toBitVec
    generalize v.toBitVec = w at hv
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth, BitVec.msb_eq_decide,
      BitVec.toNat_setWidth]
    have hw := w.isLt
    rw [decide_eq_true (by omega)]
    simp only [↓reduceIte]
    omega
  · rw [ite_eq_right h2] at hc ⊢
    exact h.reg fun _ _ _ _ is => (KX.mov64ri is dst v _ (h.code z hc) rfl).mono
      fun _ h' => ⟨_, _, _, h'⟩

end Kit

#trjitt_verify_axioms CS.env
#trjitt_verify_axioms CS.load
#trjitt_verify_axioms CS.store
#trjitt_verify_axioms CS.push
#trjitt_verify_axioms CS.pop
#trjitt_verify_axioms CS.call
#trjitt_verify_axioms CS.ret
#trjitt_verify_axioms CS.cmpJae
#trjitt_verify_axioms CS.testJe
#trjitt_verify_axioms CS.optAdd
#trjitt_verify_axioms CS.optSub
#trjitt_verify_axioms itemsAt_append
#trjitt_verify_axioms CS.leaRip
#trjitt_verify_axioms CS.shr32
#trjitt_verify_axioms CS.movsxd
#trjitt_verify_axioms CS.loadImg32
#trjitt_verify_axioms CS.loadImg16
#trjitt_verify_axioms CS.loadImg8
#trjitt_verify_axioms CS.aluJcc
#trjitt_verify_axioms CS.cmpJb8
#trjitt_verify_axioms CS.testJns8
#trjitt_verify_axioms CS.jmp8
#trjitt_verify_axioms CS.shift64
#trjitt_verify_axioms CS.callReg
#trjitt_verify_axioms CS.imm64

end Trjitt.Backend.X64CallKit
