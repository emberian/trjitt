-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64MemCallEmit
import Trjitt.Backend.X64MemServe
import Trjitt.Backend.X64SysKit

/-!
# Compositional Assembly Placement & Step Lemmas (`Trjitt.Backend.X64MemCallAsm`)

Provides the compositional x86-64 proof foundation for `X64MemCall`:
1. **`AsmAt` & label laws**: compositional placement of arbitrary `List Asm` fragments at offset
   `J + k` in the linked image, with automatic exactness of `toward` displacements (`< 2^30`).
2. **Generalized x86-64 & SSE2 single-step lemmas**: `cmpRsp8`, `pcmpeqb`, `pand`, `pmovmskb`,
   `punpcklqdq`, `xorps`, `shl32`, `mov32ri`, `cmp32ri`, `sub32ri`, `and32ri`, `sub32rr`.
3. **Compositional prefix & lookup runs**: `gate_run`, `depth_run`, `budget_run`, `cmpAlign_run`,
   `overlap_run`, and `find_run` (`.frame`, `.region i`, and `.any` with inline `region_guess`).
-/

namespace Trjitt.Backend.X64MemCall

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64HostOracle
open Trjitt.Backend.X64StoreFault Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64SsePubkey (getX setX getX_setX_self getX_setX_ne rd128 step_movups byteMask
  byteMask_bit ofBytes_bit fetch4)
open Trjitt.Backend.X64MemFill (step_movupsMr InBuf FillOk Fill)
open Trjitt.Backend.X64MemRoutine (Asm resolve labelAt toward At memLeave)
open Trjitt.Backend.X64OpSimMem (WinPtr)
open Trjitt.Backend.X64OpSimWinGuard (table_hit entryWord entryLen_le)
open Trjitt.Backend.X64Adequacy (tblWords)
open Trjitt.Backend.X64Lazy (prefixes_66_opc)

/-! ## 1. Compositional `AsmAt` & Label Arithmetic -/

/-- Whether label `x` occurs in `cs`. -/
def hasLbl (x : Nat) : List Asm → Bool
  | [] => false
  | .lbl l :: cs => (l == x) || hasLbl x cs
  | _ :: cs => hasLbl x cs

theorem labelAt_append (x : Nat) : ∀ (k : Nat) (a b : List Asm),
    labelAt x k (a ++ b) = if hasLbl x a then labelAt x k a else labelAt x (k + asmLen a) b
  | k, [], b => by simp [hasLbl, asmLen]
  | k, .lbl l :: a, b => by
    simp only [List.cons_append, labelAt, hasLbl, asmLen_cons, Asm.len, Nat.zero_add]
    by_cases h : l = x
    · subst h; simp
    · have hne : (l == x) = false := beq_eq_false_iff_ne.mpr h
      simp only [h, hne, Bool.false_or, ↓reduceIte]
      exact labelAt_append x k a b
  | k, .ins bs :: a, b => by
    simp only [List.cons_append, labelAt, hasLbl, asmLen_cons, Asm.len]
    rw [show k + (bs.length + asmLen a) = k + bs.length + asmLen a by omega]
    exact labelAt_append x (k + bs.length) a b
  | k, .jmp _ :: a, b => by
    simp only [List.cons_append, labelAt, hasLbl, asmLen_cons, Asm.len]
    rw [show k + (5 + asmLen a) = k + 5 + asmLen a by omega]
    exact labelAt_append x (k + 5) a b
  | k, .jcc _ _ :: a, b => by
    simp only [List.cons_append, labelAt, hasLbl, asmLen_cons, Asm.len]
    rw [show k + (6 + asmLen a) = k + 6 + asmLen a by omega]
    exact labelAt_append x (k + 6) a b
  | k, .call _ :: a, b => by
    simp only [List.cons_append, labelAt, hasLbl, asmLen_cons, Asm.len]
    rw [show k + (5 + asmLen a) = k + 5 + asmLen a by omega]
    exact labelAt_append x (k + 5) a b

theorem labelAt_shift (x : Nat) : ∀ (k d : Nat) (a : List Asm),
    hasLbl x a = true → labelAt x (k + d) a = labelAt x k a + d
  | k, d, [], h => by simp [hasLbl] at h
  | k, d, .lbl l :: a, h => by
    simp only [labelAt, hasLbl, Bool.or_eq_true, beq_iff_eq] at h ⊢
    by_cases he : l = x
    · simp [he]
    · simp only [he, ↓reduceIte]
      exact labelAt_shift x k d a (h.resolve_left he)
  | k, d, .ins bs :: a, h => by
    simp only [labelAt, hasLbl, Asm.len] at h ⊢
    rw [show k + d + bs.length = (k + bs.length) + d by omega]
    exact labelAt_shift x (k + bs.length) d a h
  | k, d, .jmp _ :: a, h => by
    simp only [labelAt, hasLbl, Asm.len] at h ⊢
    rw [show k + d + 5 = (k + 5) + d by omega]
    exact labelAt_shift x (k + 5) d a h
  | k, d, .jcc _ _ :: a, h => by
    simp only [labelAt, hasLbl, Asm.len] at h ⊢
    rw [show k + d + 6 = (k + 6) + d by omega]
    exact labelAt_shift x (k + 6) d a h
  | k, d, .call _ :: a, h => by
    simp only [labelAt, hasLbl, Asm.len] at h ⊢
    rw [show k + d + 5 = (k + 5) + d by omega]
    exact labelAt_shift x (k + 5) d a h

theorem resolve_append (L : Nat → Nat) : ∀ (k : Nat) (a b : List Asm),
    resolve L k (a ++ b) = resolve L k a ++ resolve L (k + asmLen a) b
  | k, [], b => by simp [resolve, asmLen]
  | k, .lbl _ :: a, b => by
    simp only [List.cons_append, resolve, asmLen_cons, Asm.len, Nat.zero_add]
    exact resolve_append L k a b
  | k, .ins bs :: a, b => by
    simp only [List.cons_append, resolve, asmLen_cons, Asm.len]
    rw [show k + (bs.length + asmLen a) = k + bs.length + asmLen a by omega]
    exact congrArg (.ins bs :: ·) (resolve_append L (k + bs.length) a b)
  | k, .jmp l :: a, b => by
    simp only [List.cons_append, resolve, asmLen_cons, Asm.len]
    rw [show k + (5 + asmLen a) = k + 5 + asmLen a by omega]
    exact congrArg (.ins (jmpRel32 (toward (k + 5) (L l))) :: ·) (resolve_append L (k + 5) a b)
  | k, .jcc c l :: a, b => by
    simp only [List.cons_append, resolve, asmLen_cons, Asm.len]
    rw [show k + (6 + asmLen a) = k + 6 + asmLen a by omega]
    exact congrArg (.ins (jccRel32 c (toward (k + 6) (L l))) :: ·) (resolve_append L (k + 6) a b)
  | k, .call t :: a, b => by
    simp only [List.cons_append, resolve, asmLen_cons, Asm.len]
    rw [show k + (5 + asmLen a) = k + 5 + asmLen a by omega]
    exact congrArg (.rel [0xE8#8] t :: ·) (resolve_append L (k + 5) a b)

/-- Assembly sequence `cs` is placed at image offset `J + k` under label map `L`. -/
def AsmAt (img : ByteArray) (off : UInt32 → Nat) (L : Nat → Nat) (J k : Nat) (cs : List Asm) : Prop :=
  ItemsAt img off (J + k) (resolve L k cs)

theorem asmAt_append {img : ByteArray} {off : UInt32 → Nat} {L : Nat → Nat} {J k : Nat} {a b : List Asm} :
    AsmAt img off L J k (a ++ b) ↔ AsmAt img off L J k a ∧ AsmAt img off L J (k + asmLen a) b := by
  unfold AsmAt
  rw [resolve_append, itemsAt_append, itemsLen_resolve, Nat.add_assoc]

theorem asmAt_cons_ins {img : ByteArray} {off : UInt32 → Nat} {L : Nat → Nat} {J k : Nat} {bs : List Byte} {cs : List Asm} :
    AsmAt img off L J k (.ins bs :: cs) ↔
      CodeBuf.SliceAt img (J + k) (bs.map byteToU8) ∧ AsmAt img off L J (k + bs.length) cs := by
  simp only [AsmAt, resolve, ItemsAt, Nat.add_assoc]

theorem asmAt_cons_lbl {img : ByteArray} {off : UInt32 → Nat} {L : Nat → Nat} {J k l : Nat} {cs : List Asm} :
    AsmAt img off L J k (.lbl l :: cs) ↔ AsmAt img off L J k cs := by
  simp only [AsmAt, resolve]

theorem asmAt_cons_jmp {img : ByteArray} {off : UInt32 → Nat} {L : Nat → Nat} {J k l : Nat} {cs : List Asm} :
    AsmAt img off L J k (.jmp l :: cs) ↔
      CodeBuf.SliceAt img (J + k) ((jmpRel32 (toward (k + 5) (L l))).map byteToU8) ∧ AsmAt img off L J (k + 5) cs := by
  have h5 : (jmpRel32 (toward (k + 5) (L l))).length = 5 := by simp [jmpRel32, le32i, le32]
  simp only [AsmAt, resolve, ItemsAt, h5, Nat.add_assoc]

theorem asmAt_cons_jcc {img : ByteArray} {off : UInt32 → Nat} {L : Nat → Nat} {J k l : Nat} {cc : X64Cond} {cs : List Asm} :
    AsmAt img off L J k (.jcc cc l :: cs) ↔
      CodeBuf.SliceAt img (J + k) ((jccRel32 cc (toward (k + 6) (L l))).map byteToU8) ∧ AsmAt img off L J (k + 6) cs := by
  have h6 : (jccRel32 cc (toward (k + 6) (L l))).length = 6 := by simp [jccRel32, le32i, le32]
  simp only [AsmAt, resolve, ItemsAt, h6, Nat.add_assoc]

/-- Exact 64-bit target arithmetic for any internal `toward` jump within `< 2^30` bytes. -/
theorem toward_exact (e : Addr) {J a b : Nat} (ha : a < 2 ^ 30) (hb : b < 2 ^ 30) :
    Addr.add e (J + a) + (toward a b).toBitVec.signExtend 64 = Addr.add e (J + b) := by
  have hd : BitVec.ofNat 64 (J + a) + (toward a b).toBitVec.signExtend 64 = BitVec.ofNat 64 (J + b) := by
    have hsext : (toward a b).toBitVec.signExtend 64 = BitVec.ofInt 64 ((b : Int) - (a : Int)) := by
      unfold toward
      have h1 : ((Int32.ofInt ((b : Int) - (a : Int))).toBitVec.signExtend 64).toInt =
          (Int32.ofInt ((b : Int) - (a : Int))).toInt := by
        rw [BitVec.toInt_signExtend_of_le (by decide)]; rfl
      rw [← BitVec.ofInt_toInt (x := (Int32.ofInt ((b : Int) - (a : Int))).toBitVec.signExtend 64), h1]
      congr 1
      rw [Int32.toInt_ofInt]
      have hsz : Int32.size = 2 ^ 32 := rfl
      rw [hsz, Int.bmod_eq_of_le (by omega) (by omega)]
    rw [hsext]
    apply BitVec.eq_of_toNat_eq
    have hof : (BitVec.ofInt 64 ((b : Int) - (a : Int))).toNat =
        (((b : Int) - (a : Int)) % (2 ^ 64 : Int)).toNat := by
      rw [BitVec.toNat_ofInt]; rfl
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hof]
    omega
  unfold Addr.add
  rw [BitVec.add_assoc, hd]

/-! ## 2. Generalized x86-64 & SSE2 Decode + Step Lemmas -/

section DecodeSteps

attribute [local trjitt_x86_decode_simp] ZellicX86.Decode.sse

private theorem modrmByte_reg_rm (a b : Fin 8) :
    modrmByte 3 a.val b.val = BitVec.ofNat 8 (192 + 8 * a.val + b.val) := by
  unfold modrmByte
  have ha := a.isLt; have hb := b.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

private theorem sext8_small {n : Nat} (h : n < 128) : Decode.sext 8 64 n = n := by
  unfold Decode.sext
  simp [Nat.mod_eq_of_lt (by omega : n < 2 ^ 8), show ¬ (2 ^ 7 ≤ n) by omega]

/-- Decode `CMP qword [rsp + d], imm8` for `d < 128`, `i < 128`. -/
theorem decode_cmpRsp8 (feat : Features) (fetch : Nat → Option Byte) (d i : UInt8)
    (hd : d.toNat < 128) (hi : i.toNat < 128) (hf : FetchMatches fetch (cmpRsp8 d i)) :
    Decode.decode feat fetch =
      .ok ⟨.cmp, 64,
           [.mem ⟨none, some 4, none, 1, Decode.sext 8 64 d.toNat, false, false, 64⟩,
            .imm 64 (Decode.sext 8 64 i.toNat)],
           6, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [cmpRsp8])
  have hb1 := hf 1 (by simp [cmpRsp8])
  have hb2 := hf 2 (by simp [cmpRsp8])
  have hb3 := hf 3 (by simp [cmpRsp8])
  have hb4 := hf 4 (by simp [cmpRsp8])
  have hb5 := hf 5 (by simp [cmpRsp8])
  simp only [cmpRsp8, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3 hb4 hb5
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (by decide) (by decide)
  trjitt_x86_decode
  simp [Pfx.b, sext8_small hd, Nat.mod_eq_of_lt (by omega : d.toNat < 18446744073709551616)]
  rfl

theorem decode_pcmpeqb (feat : Features) (fetch : Nat → Option Byte) (a b : Fin 8)
    (hf : FetchMatches fetch (pcmpeqb a b)) :
    Decode.decode feat fetch =
      .ok ⟨.sse .pcmpeqb, 16, [.xmm a.val, .xmm b.val], 4, none, false, none, false, 0⟩ := by
  obtain ⟨hb0, hb1, hb2, hb3⟩ := fetch4 hf
  have hp := prefixes_66_opc fetch _ hb0 hb1 (by decide)
  rw [modrmByte_reg_rm] at hb3
  rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := by omega
  rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    trjitt_x86_decode

theorem decode_pand (feat : Features) (fetch : Nat → Option Byte) (a b : Fin 8)
    (hf : FetchMatches fetch (pand a b)) :
    Decode.decode feat fetch =
      .ok ⟨.sse .pand, 16, [.xmm a.val, .xmm b.val], 4, none, false, none, false, 0⟩ := by
  obtain ⟨hb0, hb1, hb2, hb3⟩ := fetch4 hf
  have hp := prefixes_66_opc fetch _ hb0 hb1 (by decide)
  rw [modrmByte_reg_rm] at hb3
  rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := by omega
  rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    trjitt_x86_decode

theorem decode_pmovmskb (feat : Features) (fetch : Nat → Option Byte) (a : Fin 8)
    (hf : FetchMatches fetch (pmovmskb a)) :
    Decode.decode feat fetch =
      .ok ⟨.sse .pmovmskb, 16, [.reg ⟨32, 0, false⟩, .xmm a.val], 4, none, false, none, false, 0⟩ := by
  obtain ⟨hb0, hb1, hb2, hb3⟩ := fetch4 hf
  have hp := prefixes_66_opc fetch _ hb0 hb1 (by decide)
  have hm : modrmByte 3 0 a.val = BitVec.ofNat 8 (192 + 8 * 0 + a.val) := modrmByte_reg_rm 0 a
  rw [hm] at hb3
  rcases a with ⟨a, ha⟩
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
  rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    trjitt_x86_decode

theorem decode_punpcklqdq (feat : Features) (fetch : Nat → Option Byte) (a b : Fin 8)
    (hf : FetchMatches fetch (punpcklqdq a b)) :
    Decode.decode feat fetch =
      .ok ⟨.sse .punpcklqdq, 16, [.xmm a.val, .xmm b.val], 4, none, false, none, false, 0⟩ := by
  obtain ⟨hb0, hb1, hb2, hb3⟩ := fetch4 hf
  have hp := prefixes_66_opc fetch _ hb0 hb1 (by decide)
  rw [modrmByte_reg_rm] at hb3
  rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := by omega
  rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    trjitt_x86_decode

theorem decode_xorps (feat : Features) (fetch : Nat → Option Byte) (a b : Fin 8)
    (hf : FetchMatches fetch (xorps a b)) :
    Decode.decode feat fetch =
      .ok ⟨.sse .xorps, 32, [.xmm a.val, .xmm b.val], 3, none, false, none, false, 0⟩ := by
  have hb0 := hf 0 (by simp [xorps])
  have hb1 := hf 1 (by simp [xorps])
  have hb2 := hf 2 (by simp [xorps])
  simp only [xorps, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
  have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
  rw [modrmByte_reg_rm] at hb2
  rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := by omega
  rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    trjitt_x86_decode

attribute [local trjitt_x86_simp] ZellicX86.execSse ZellicX86.Sem.pcmpeqb ZellicX86.Sem.pand
  ZellicX86.Sem.pmovmskb ZellicX86.Sem.punpcklqdq ZellicX86.Sem.xorps
  ZellicX86.packedOp ZellicX86.packed ZellicX86.aligned16
  ZellicX86.Prog.readZmm ZellicX86.Prog.writeZmm

variable {prof : Profile} {pk : BitVec 32} {df : Bool} {s : State} {e : Addr} {k : Nat}
  {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}

/-- `CMP qword [rsp + d], imm8` for `d < 128`, `i < 128`. -/
theorem step_cmpRsp8 (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (d i : UInt8)
    (hd : d.toNat < 128) (hi : i.toNat < 128) (sp : HostSpan) (off : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (cmpRsp8 d i))
    (hperm : X86SpanPerm prof.feat s sp .read) (hin : off + 8 ≤ sp.len)
    (hea : g.get rsp + BitVec.ofNat 64 d.toNat = Addr.add sp.base off) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e (k + 6), g, mem, vec,
        decide ((rd64 mem (Addr.add sp.base off)).toNat < i.toNat),
        rd64 mem (Addr.add sp.base off) == BitVec.ofNat 64 i.toNat⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_cmpRsp8 prof.feat f d i hd hi) ?_
  dsimp only [exec, Sem.cmp, alu, readOp, memRef, effOffset, Prog.read]
  trjitt_x86_req
  have hsd := sext8_small hd
  have hsi := sext8_small hi
  have haddr : s.cpu.gpr.get (regOf 4) + 0 * BitVec.ofNat 64 1 + BitVec.ofNat 64 (Decode.sext 8 64 d.toNat) =
      Addr.add sp.base off := by
    rw [hsd]; simpa [regOf, rsp] using hea
  rw [haddr, show (64 / 8 : Nat) = 8 by decide,
      X64OpSimFault.checkAccess_rip_rf prof.feat s sp .read _ off 8 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip rfl, rfl, rfl, rfl, ?_, ?_, by simp [Rflags.arith, htf],
    by simp [Rflags.arith, hac], by simp [Rflags.arith], rfl, hss⟩⟩
  · simp only [Rflags.arith, borrowSub, rd64, hsi, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i.toNat < 2 ^ 64), Bool.toNat_false, Nat.add_zero]
    exact decide_eq_decide.mpr Iff.rfl
  · simp only [Rflags.arith, rd64, hsi]
    rw [show (BitVec.ofBool false).setWidth 64 = 0#64 from rfl, BitVec.sub_zero]
    exact KY.sub_beq_zero _ _

theorem step_pcmpeqb (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (a b : Fin 8)
    (hc : BytesAt prof.feat s (Addr.add e k) (pcmpeqb a b)) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e (k + 4), g, mem, setX vec a.val (ofBytes fun j =>
        if lane 8 (getX vec a.val) j = lane 8 (getX vec b.val) j then BitVec.allOnes 8 else 0), cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_pcmpeqb prof.feat f a b) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip rfl, rfl, rfl, ?_, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  simp [setX, getX]; rfl

theorem step_pand (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (a b : Fin 8)
    (hc : BytesAt prof.feat s (Addr.add e k) (pand a b)) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e (k + 4), g, mem, setX vec a.val (getX vec a.val &&& getX vec b.val), cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_pand prof.feat f a b) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip rfl, rfl, rfl, ?_, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  simp [setX, getX]

theorem step_pmovmskb (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (a : Fin 8)
    (hc : BytesAt prof.feat s (Addr.add e k) (pmovmskb a)) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e (k + 4), g.set rax ((byteMask (getX vec a.val)).setWidth 64), mem, vec, cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_pmovmskb prof.feat f a) ?_
  trjitt_x86_req
  exact ⟨_, rfl, ⟨rip_step hrip rfl, rfl, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩

theorem step_punpcklqdq (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (a b : Fin 8)
    (hc : BytesAt prof.feat s (Addr.add e k) (punpcklqdq a b)) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e (k + 4), g, mem, setX vec a.val (ofQwords (interleave 64 0 (getX vec a.val) (getX vec b.val))), cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_punpcklqdq prof.feat f a b) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip rfl, rfl, rfl, ?_, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  simp [setX, getX]

theorem step_xorps (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (a b : Fin 8)
    (hc : BytesAt prof.feat s (Addr.add e k) (xorps a b)) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e (k + 3), g, mem, setX vec a.val (getX vec a.val ^^^ getX vec b.val), cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_xorps prof.feat f a b) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip rfl, rfl, rfl, ?_, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  simp [setX, getX]

/-- `SHL r32, imm8` by 1 to 31. -/
theorem step_shl32 (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst : X64Reg) (imm : UInt8)
    (h0 : imm.toNat ≠ 0) (h1 : imm.toNat < 32)
    (hc : BytesAt prof.feat s (Addr.add e k) (shift32imm .shl dst imm)) :
    ExecSteps prof 1 s (fun s' => ∃ cf' zf', Is pk df s'
      ⟨Addr.add e (k + (shift32imm .shl dst imm).length),
        g.set dst (((g.get dst).setWidth 32 <<< imm.toNat).setWidth 64), mem, vec, cf', zf'⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_shift32imm prof.feat f .shl dst imm) ?_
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

/-- `MOV r32, imm32` (zero-extended to 64 bits). -/
theorem step_mov32ri (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst : X64Reg) (imm : UInt32)
    (hc : BytesAt prof.feat s (Addr.add e k) (mov32ri dst imm)) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e (k + (mov32ri dst imm).length), g.set dst (imm.toBitVec.setWidth 64), mem, vec, cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_mov32ri prof.feat f dst imm) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip rfl, ?_, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  have himm : BitVec.ofNat 32 imm.toNat = imm.toBitVec := by apply BitVec.eq_of_toNat_eq; simp
  simp [himm]

/-- `CMP r32, imm32`. -/
theorem step_cmp32ri (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst : X64Reg) (imm : Int32)
    (hc : BytesAt prof.feat s (Addr.add e k) (alu32ri32 .cmp dst imm)) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e (k + (alu32ri32 .cmp dst imm).length), g, mem, vec,
        decide (((g.get dst).setWidth 32).toNat < imm.toBitVec.toNat),
        (g.get dst).setWidth 32 == imm.toBitVec⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_alu32ri32 prof.feat f .cmp dst imm) ?_
  have himm : BitVec.ofNat 32 imm.toUInt32.toNat = imm.toBitVec := by apply BitVec.eq_of_toNat_eq; simp
  simp only [X64AluOp.toMn]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip rfl, rfl, rfl, rfl, ?_, ?_, by simp [Rflags.arith, htf],
    by simp [Rflags.arith, hac], by simp [Rflags.arith], rfl, hss⟩⟩
  · simp [Rflags.arith, borrowSub, himm]
  · simp only [Rflags.arith, himm]
    rw [show (BitVec.ofBool false).setWidth 32 = 0#32 from rfl, BitVec.sub_zero]
    exact X64SsePubkey.sub_beq_zero _ _

/-- `SUB r32, imm32`. -/
theorem step_sub32ri (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst : X64Reg) (imm : Int32)
    (hc : BytesAt prof.feat s (Addr.add e k) (alu32ri32 .sub dst imm)) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e (k + (alu32ri32 .sub dst imm).length),
        g.set dst (((g.get dst).setWidth 32 - imm.toBitVec).setWidth 64), mem, vec,
        decide (((g.get dst).setWidth 32).toNat < imm.toBitVec.toNat),
        (g.get dst).setWidth 32 == imm.toBitVec⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_alu32ri32 prof.feat f .sub dst imm) ?_
  have himm : BitVec.ofNat 32 imm.toUInt32.toNat = imm.toBitVec := by apply BitVec.eq_of_toNat_eq; simp
  simp only [X64AluOp.toMn]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip rfl, ?_, rfl, rfl, ?_, ?_, by simp [Rflags.arith, htf],
    by simp [Rflags.arith, hac], by simp [Rflags.arith], rfl, hss⟩⟩
  · simp [himm]
  · simp [Rflags.arith, borrowSub, himm]
  · simp only [Rflags.arith, himm]
    rw [show (BitVec.ofBool false).setWidth 32 = 0#32 from rfl, BitVec.sub_zero]
    exact X64SsePubkey.sub_beq_zero _ _

/-- `AND r32, imm32`. -/
theorem step_and32ri (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst : X64Reg) (imm : Int32)
    (hc : BytesAt prof.feat s (Addr.add e k) (alu32ri32 .and dst imm)) :
    ExecSteps prof 1 s (fun s' => ∃ cf' zf', Is pk df s'
      ⟨Addr.add e (k + (alu32ri32 .and dst imm).length),
        g.set dst (((g.get dst).setWidth 32 &&& imm.toBitVec).setWidth 64), mem, vec, cf', zf'⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_alu32ri32 prof.feat f .and dst imm) ?_
  have himm : BitVec.ofNat 32 imm.toUInt32.toNat = imm.toBitVec := by apply BitVec.eq_of_toNat_eq; simp
  simp only [X64AluOp.toMn]
  trjitt_x86_req
  refine ⟨_, rfl, _, _, ⟨rip_step hrip rfl, ?_, rfl, rfl, rfl, rfl, by simp [Rflags.arith, htf],
    by simp [Rflags.arith, hac], by simp [Rflags.arith], rfl, hss⟩⟩
  simp [himm]

/-- `SUB r32, r32`. -/
theorem step_sub32rr (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst src : X64Reg)
    (hc : BytesAt prof.feat s (Addr.add e k) (alu32rr .sub dst src)) :
    ExecSteps prof 1 s (fun s' => ∃ cf' zf', Is pk df s'
      ⟨Addr.add e (k + (alu32rr .sub dst src).length),
        g.set dst (((g.get dst).setWidth 32 - (g.get src).setWidth 32).setWidth 64), mem, vec, cf', zf'⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_alu32rr prof.feat f .sub dst src) ?_
  simp only [X64AluOp.toMn]
  trjitt_x86_req
  refine ⟨_, rfl, _, _, ⟨rip_step hrip rfl, ?_, rfl, rfl, rfl, rfl, by simp [Rflags.arith, htf],
    by simp [Rflags.arith, hac], by simp [Rflags.arith], rfl, hss⟩⟩
  simp

/-- `punpcklqdq 0 0` duplicates the low 64 bits of `xmm0` to both halves. -/
theorem punpcklqdq_dup64 (v : BitVec 128) {k : Nat} (hk : k < 16) :
    (ofQwords (interleave 64 0 v v) >>> (8 * k)).setWidth 8 = (v >>> (8 * (k % 8))).setWidth 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  have h1 : 8 * k + i < 128 := by omega
  have hq : ∀ j, j < 128 → (ofQwords (interleave 64 0 v v)).getLsbD j = v.getLsbD (j % 64) := by
    intro j hj
    simp only [ofQwords, interleave, lane, BitVec.getLsbD_append]
    by_cases h64 : j < 64
    · simp [h64, Nat.mod_eq_of_lt h64, BitVec.getLsbD_extractLsb']
    · have hsub : j - 64 < 64 := by omega
      have hmod : j % 64 = j - 64 := by omega
      simp [h64, hsub, hmod, BitVec.getLsbD_extractLsb']
  rw [hq (8 * k + i) h1]
  have heq : (8 * k + i) % 64 = 8 * (k % 8) + i := by omega
  rw [heq]

/-- Every byte of `0x0101010101010101 * c.toUInt64` equals `c`. -/
theorem splat64_byte (c : UInt8) {k : Nat} (hk : k < 8) :
    ((0x0101010101010101 * c.toUInt64).toBitVec >>> (8 * k)).setWidth 8 = c.toBitVec := by
  have h : ∀ (b : BitVec 8) (j : Fin 8),
      (((0x0101010101010101 : UInt64).toBitVec * b.setWidth 64) >>> (8 * j.val)).setWidth 8 = b := by
    decide +kernel
  exact h c.toBitVec ⟨k, hk⟩

end DecodeSteps

/-! ## 3. Image-Offset Code Helpers on `At` -/

/-- The linked image is mapped in memory at `env.code.base` in every state tracked by `M`. -/
def ImgCode (prof : Profile) (s0 : State) (img : ByteArray) (e : Addr)
    (M : ZellicX86.Memory → VecRegs → Prop) : Prop :=
  ∀ {s k g o bs}, At s0 e M k g s → CodeBuf.SliceAt img o (bs.map byteToU8) →
    BytesAt prof.feat s (e.add o) bs

section AsmSteps

variable {prof : Profile} {s0 s : State} {img : ByteArray} {off : UInt32 → Nat} {L : Nat → Nat}
  {e : Addr} {M : ZellicX86.Memory → VecRegs → Prop} {J k : Nat} {g : Gprs}

theorem at_jcc_step (C : ImgCode prof s0 img e M) (h : At s0 e M (J + k) g s)
    (cc : X64Cond) (l : Nat) {k1 : Nat} {g' : Gprs} {x y : Bool}
    (hst : ∀ mem vec cf zf, Is s0.cpu.pkru s0.cpu.rflags.df s ⟨e.add (J + k), g, mem, vec, cf, zf⟩ → M mem vec →
      ExecSteps prof 1 s (fun s' => Is s0.cpu.pkru s0.cpu.rflags.df s' ⟨e.add (J + k1), g', mem, vec, x, y⟩))
    (cj : CodeBuf.SliceAt img (J + k1) ((jccRel32 cc (toward (k1 + 6) (L l))).map byteToU8))
    (hk1 : k1 + 6 < 2 ^ 30) (hl : L l < 2 ^ 30)
    (hcan : Addr.canonical prof.feat.la57 (e.add (J + L l)) = true) (hcc : ccTracked cc = true) :
    ExecSteps prof 2 s (At s0 e M (J + if ccVal cc x y then L l else k1 + 6) g') := by
  obtain ⟨mem, vec, cf, zf, is, hM⟩ := h
  refine ExecSteps.step (hst mem vec cf zf is hM) fun s1 is1 => ?_
  have h1 : At s0 e M (J + k1) g' s1 := ⟨mem, vec, x, y, is1, hM⟩
  by_cases hv : ccVal cc x y = true
  · rw [ite_eq_left hv]
    exact (K.jcc32_taken is1 cc _ _ (J + L l) (C h1 cj) hcc hv (toward_exact e hk1 hl) hcan rfl).mono
      fun _ h' => ⟨_, _, _, _, h', hM⟩
  · rw [ite_eq_right hv]
    have hfall := K.jcc32_fall is1 cc _ _ (C h1 cj) hcc (by simpa using hv) rfl
    rw [show J + k1 + 6 = J + (k1 + 6) by omega] at hfall
    exact hfall.mono fun _ h' => ⟨_, _, _, _, h', hM⟩

theorem at_jmp_step (C : ImgCode prof s0 img e M) (h : At s0 e M (J + k) g s) (l : Nat)
    (cj : CodeBuf.SliceAt img (J + k) ((jmpRel32 (toward (k + 5) (L l))).map byteToU8))
    (hk : k + 5 < 2 ^ 30) (hl : L l < 2 ^ 30)
    (hcan : Addr.canonical prof.feat.la57 (e.add (J + L l)) = true) :
    ExecSteps prof 1 s (At s0 e M (J + L l) g) :=
  h.reg fun _ _ _ _ is _ =>
    (K.jmp32 is _ _ (J + L l) (C h cj) (toward_exact e hk hl) hcan rfl).mono fun _ h' => ⟨_, _, h'⟩

end AsmSteps

/-! ## 4. Compositional Prefix Guards (`gate`, `depth`, `budget`, `cmpAlign`, `overlap`) -/

section Guards

variable {prof : Profile} {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {HL : HostLayout} {m : GuestMem}
  {img : ByteArray} {off : UInt32 → Nat} {L : Nat → Nat} {s0 s : State} {J k hp top : Nat} {g : Gprs}
  {M : ZellicX86.Memory → VecRegs → Prop}

private theorem addr_add_disp (b : Addr) (hp c : Nat) (d : Int32)
    (hd : d.toBitVec.signExtend 64 = BitVec.ofNat 64 c) :
    Addr.add b hp + d.toBitVec.signExtend 64 = Addr.add b (hp + c) := by
  rw [hd]; unfold Addr.add; rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]

/-- **Host-leave gate**: reads `ctx` at `[rsp + 16]` and `ctx.halt_pc` at `[ctx + 0xC0]`,
    falling through if `ctx.halt_pc == -2` (`memLeaveWord`), else branching to `lOut`. -/
theorem gate_run (C : ImgCode prof s0 img env.code.base M)
    (hM_mem : ∀ {mem vec}, M mem vec → mem = s0.proc.mm.mem)
    (henv : EnvOk prof.feat env s0) (hp1 : hp + 24 ≤ env.stack.len)
    {w : BitVec 64}
    (hctx : rd64 s0.proc.mm.mem (Addr.add env.stack.base (hp + 16)) = env.ctx)
    (hlv : rd64 s0.proc.mm.mem (Addr.add env.ctx 0xC0) = w)
    (hc : AsmAt img off L J k gate) (hk : k + asmLen gate < 2 ^ 30) (hl : L lOut < 2 ^ 30)
    (hcan : Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + L lOut)) = true)
    (h0 : At s0 env.code.base M (J + k) g s) (hsp : g.get rsp = Addr.add env.stack.base hp) :
    ExecReach prof s (At s0 env.code.base M
      (J + if w = memLeaveWord then k + asmLen gate else L lOut) (g.set rdx w)) := by
  unfold gate at hc
  rw [asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_jcc] at hc
  obtain ⟨c1, c2, c3, c4, -⟩ := hc
  have l1 : (mov64rm rdx rsp 16).length = 5 := by decide +kernel
  have l2 : (mov64rm rdx rdx memLeave).length = 7 := by decide +kernel
  have l3 : (alu64ri32 .cmp rdx (-2)).length = 4 := by decide +kernel
  have hlen : asmLen gate = 22 := by decide +kernel
  have permOf : ∀ (t : State) (k' : Nat) (g' : Gprs), At s0 env.code.base M k' g' t →
      ∀ (sp : HostSpan) (acc : Access), X86SpanPerm prof.feat s0 sp acc → X86SpanPerm prof.feat t sp acc :=
    fun _ _ _ ht _ _ hspP i hi => by
      obtain ⟨mem, vec, cf, zf, is, hM⟩ := ht
      obtain ⟨hc', hk'⟩ := hspP i hi
      exact ⟨hc', by rw [is.mem, is.pkru, hM_mem hM]; exact hk'⟩
  refine ExecReach.trans (ExecReach.of_steps (h0.reg (k' := J + (k + (mov64rm rdx rsp 16).length)) (g' := g.set rdx env.ctx) fun mem vec cf zf is hM => ?_)) fun s1 h1 => ?_
  · have t1 := K.mov64rm is rdx rsp 16 _ env.stack (hp + 16) (C h0 c1) (permOf _ _ _ h0 _ _ henv.stack_read) (by omega)
      (by rw [hsp]; exact addr_add_disp env.stack.base hp 16 16 (by decide)) rfl
    have hctx' : rd64 mem (Addr.add env.stack.base (hp + 16)) = env.ctx := by rw [hM_mem hM]; exact hctx
    rw [hctx', Nat.add_assoc] at t1
    exact t1.mono fun _ h' => ⟨cf, zf, h'⟩
  refine ExecReach.trans (ExecReach.of_steps (h1.reg (k' := J + (k + (mov64rm rdx rsp 16).length + (mov64rm rdx rdx memLeave).length)) (g' := (g.set rdx env.ctx).set rdx w) fun mem vec cf zf is hM => ?_)) fun s2 h2 => ?_
  · have t2 := K.mov64rm is rdx rdx memLeave _ env.ctxSpan 0xC0 (C h1 c2) (permOf _ _ _ h1 _ _ henv.ctx_read)
      (show 0xC0 + 8 ≤ 0x918 by decide)
      (by rw [gprs_get_set_self]; exact congrArg (env.ctx + ·) (by decide)) rfl
    have hlv' : rd64 mem (Addr.add env.ctxSpan.base 0xC0) = w := by rw [hM_mem hM]; exact hlv
    rw [hlv', Nat.add_assoc] at t2
    exact t2.mono fun _ h' => ⟨cf, zf, h'⟩
  have h2' : At s0 env.code.base M (J + (k + (mov64rm rdx rsp 16).length + (mov64rm rdx rdx memLeave).length))
      (g.set rdx w) s2 := by
    have hrr : (g.set rdx env.ctx).set rdx w = g.set rdx w := by cases g; rfl
    rwa [hrr] at h2
  have t3 := at_jcc_step C h2' .ne lOut (k1 := k + (mov64rm rdx rsp 16).length + (mov64rm rdx rdx memLeave).length + (alu64ri32 .cmp rdx (-2)).length)
    (fun _ _ _ _ is _ => by
      have t := K.cmp64ri is rdx (-2) _ (C h2' c3) rfl
      rw [Nat.add_assoc] at t; exact t)
    c4 (by rw [l1, l2, l3]; omega) hl hcan rfl
  refine ExecReach.of_steps (t3.mono fun s3 h3 => ?_)
  rw [gprs_get_set_self, show (-2 : Int32).toBitVec.signExtend 64 = memLeaveWord by decide +kernel] at h3
  refine h3.cast ?_ rfl
  by_cases hw : w = memLeaveWord
  · subst hw; simp [ccVal, hlen, l1, l2, l3]
  · simp [ccVal, hw]

/-- **Call-depth guard**: checks `[rsp + 48] < deepest`, branching to `lOut` if `≥ deepest`.
    Leaves every general register (including `rcx`!) completely untouched. -/
theorem depth_run (C : ImgCode prof s0 img env.code.base M)
    (hM_mem : ∀ {mem vec}, M mem vec → mem = s0.proc.mm.mem)
    (henv : EnvOk prof.feat env s0) (hp1 : hp + 56 ≤ env.stack.len)
    {deepest : UInt8} (hdeep : deepest.toNat < 128) {dep : Nat} (hdep64 : dep < 2 ^ 64)
    (hdp : rd64 s0.proc.mm.mem (Addr.add env.stack.base (hp + 48)) = BitVec.ofNat 64 dep)
    (hc : AsmAt img off L J k (depth deepest)) (hk : k + asmLen (depth deepest) < 2 ^ 30) (hl : L lOut < 2 ^ 30)
    (hcan : Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + L lOut)) = true)
    (h0 : At s0 env.code.base M (J + k) g s) (hsp : g.get rsp = Addr.add env.stack.base hp) :
    ExecReach prof s (At s0 env.code.base M
      (J + if dep < deepest.toNat then k + asmLen (depth deepest) else L lOut) g) := by
  unfold depth at hc
  rw [asmAt_cons_ins, asmAt_cons_jcc] at hc
  obtain ⟨c1, c2, -⟩ := hc
  have l1 : (cmpRsp8 48 deepest).length = 6 := rfl
  have hlen : asmLen (depth deepest) = 12 := by simp [depth, asmLen, Asm.len, cmpRsp8]
  have perm : X86SpanPerm prof.feat s env.stack .read := fun i hi => by
    obtain ⟨mem, vec, cf, zf, is, hM⟩ := h0
    obtain ⟨hc', hk'⟩ := henv.stack_read i hi
    exact ⟨hc', by rw [is.mem, is.pkru, hM_mem hM]; exact hk'⟩
  have t := at_jcc_step C h0 .ae lOut (k1 := k + 6)
    (fun mem vec cf zf is hM => by
      have hea : g.get rsp + BitVec.ofNat 64 (48 : UInt8).toNat = Addr.add env.stack.base (hp + 48) := by
        rw [hsp]; unfold Addr.add; rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      have st := step_cmpRsp8 is 48 deepest (by decide) hdeep env.stack (hp + 48) (C h0 c1) perm (by omega) hea
      have hdp' : rd64 mem (Addr.add env.stack.base (hp + 48)) = BitVec.ofNat 64 dep := by rw [hM_mem hM]; exact hdp
      rw [hdp', Nat.add_assoc] at st
      exact st)
    (by rwa [l1] at c2) (by omega) hl hcan rfl
  refine ExecReach.of_steps (t.mono fun s1 h1 => ?_)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdep64] at h1
  refine h1.cast ?_ rfl
  by_cases hlt : dep < deepest.toNat
  · simp [ccVal, hlt, hlen]
  · simp [ccVal, hlt]

/-- The unsigned comparison branches to `lOut` for `cu < units`, preserving the
    general registers on either path. A high-bit-set value of `r15` passes this guard. -/
theorem budget_run (C : ImgCode prof s0 img env.code.base M)
    {units cu : Nat} (hu : units < 128) (hcu64 : cu < 2 ^ 64)
    (hc : AsmAt img off L J k (budget units)) (hk : k + asmLen (budget units) < 2 ^ 30) (hl : L lOut < 2 ^ 30)
    (hcan : Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + L lOut)) = true)
    (h0 : At s0 env.code.base M (J + k) g s) (h15 : g.get r15 = BitVec.ofNat 64 cu) :
    ExecReach prof s (At s0 env.code.base M
      (J + if units ≤ cu then k + asmLen (budget units) else L lOut) g) := by
  unfold budget at hc
  rw [asmAt_cons_ins, asmAt_cons_jcc] at hc
  obtain ⟨c1, c2, -⟩ := hc
  have hlen : asmLen (budget units) = (alu64ri32 .cmp r15 (Int32.ofNat units)).length + 6 := by
    simp [budget, asmLen, Asm.len]
  have hsext : ((Int32.ofNat units).toBitVec.signExtend 64).toNat = units := by
    have h1 : ((Int32.ofNat units).toBitVec.signExtend 64).toInt = (Int32.ofNat units).toInt := by
      rw [BitVec.toInt_signExtend_of_le (by decide)]; rfl
    have h2 : (Int32.ofNat units).toInt = (units : Int) := by
      show (BitVec.ofNat 32 units).toInt = (units : Int)
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp [show 2 * units < 2 ^ 32 by omega]
    have h3 : ((Int32.ofNat units).toBitVec.signExtend 64).toInt = (units : Int) := h1.trans h2
    have hlt := ((Int32.ofNat units).toBitVec.signExtend 64).isLt
    rw [BitVec.toInt_eq_toNat_cond] at h3
    split at h3 <;> omega
  have t := at_jcc_step C h0 .b lOut (k1 := k + (alu64ri32 .cmp r15 (Int32.ofNat units)).length)
    (fun _ _ _ _ is _ => by
      have st := K.cmp64ri is r15 (Int32.ofNat units) _ (C h0 c1) rfl
      rw [Nat.add_assoc] at st; exact st)
    c2 (by omega) hl hcan rfl
  refine ExecReach.of_steps (t.mono fun s1 h1 => ?_)
  rw [h15, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcu64, hsext] at h1
  refine h1.cast ?_ rfl
  by_cases hge : units ≤ cu
  · simp only [ccVal, hge, show ¬ (cu < units) by omega, decide_false, Bool.false_eq_true, ↓reduceIte, hlen, Nat.add_assoc]
  · simp only [ccVal, hge, show cu < units by omega, decide_true, ↓reduceIte]

/-- **`memcmp` alignment guard**: checks `(r10 & 3) == 0`, branching to `lOut` otherwise. -/
theorem cmpAlign_run (C : ImgCode prof s0 img env.code.base M)
    (hM_mem : ∀ {mem vec}, M mem vec → mem = s0.proc.mm.mem)
    (henv : EnvOk prof.feat env s0) (hp1 : hp + 48 ≤ env.stack.len)
    {r10 : UInt64} (hr10 : rd64 s0.proc.mm.mem (Addr.add env.stack.base (hp + 40)) = r10.toBitVec)
    (hc : AsmAt img off L J k cmpAlign) (hk : k + asmLen cmpAlign < 2 ^ 30) (hl : L lOut < 2 ^ 30)
    (hcan : Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + L lOut)) = true)
    (h0 : At s0 env.code.base M (J + k) g s) (hsp : g.get rsp = Addr.add env.stack.base hp) :
    ExecReach prof s (At s0 env.code.base M
      (J + if r10.toNat % 4 = 0 then k + asmLen cmpAlign else L lOut) (g.set rax r10.toBitVec)) := by
  unfold cmpAlign at hc
  rw [asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_jcc] at hc
  obtain ⟨c1, c2, c3, -⟩ := hc
  have l1 : (mov64rm rax rsp 40).length = 5 := by decide +kernel
  have l2 : (test64ri32 rax 3).length = 7 := by decide +kernel
  have hlen : asmLen cmpAlign = 18 := by decide +kernel
  have perm : X86SpanPerm prof.feat s env.stack .read := fun i hi => by
    obtain ⟨mem, vec, cf, zf, is, hM⟩ := h0
    obtain ⟨hc', hk'⟩ := henv.stack_read i hi
    exact ⟨hc', by rw [is.mem, is.pkru, hM_mem hM]; exact hk'⟩
  refine ExecReach.trans (ExecReach.of_steps (h0.reg (k' := J + (k + (mov64rm rax rsp 40).length)) (g' := g.set rax r10.toBitVec) fun mem vec cf zf is hM => ?_)) fun s1 h1 => ?_
  · have st := K.mov64rm is rax rsp 40 _ env.stack (hp + 40) (C h0 c1) perm (by omega)
      (by rw [hsp]; exact addr_add_disp env.stack.base hp 40 40 (by decide)) rfl
    have hr10' : rd64 mem (Addr.add env.stack.base (hp + 40)) = r10.toBitVec := by rw [hM_mem hM]; exact hr10
    rw [hr10', Nat.add_assoc] at st
    exact st.mono fun _ h' => ⟨cf, zf, h'⟩
  have t := at_jcc_step C h1 .ne lOut (k1 := k + (mov64rm rax rsp 40).length + (test64ri32 rax 3).length)
    (fun _ _ _ _ is _ => by
      have st := K.test64ri is rax 3 _ (C h1 c2) rfl
      rw [Nat.add_assoc] at st; exact st)
    c3 (by rw [l1, l2]; omega) hl hcan rfl
  refine ExecReach.of_steps (t.mono fun s2 h2 => ?_)
  rw [gprs_get_set_self] at h2
  have hmod : (r10.toBitVec &&& (3 : Int32).toBitVec.signExtend 64).toNat = r10.toNat % 4 := by
    rw [BitVec.toNat_and, show ((3 : Int32).toBitVec.signExtend 64).toNat = 2 ^ 2 - 1 by decide +kernel,
      Nat.and_two_pow_sub_one_eq_mod]
    rfl
  refine h2.cast ?_ rfl
  by_cases ha : r10.toNat % 4 = 0
  · have hz : (r10.toBitVec &&& (3 : Int32).toBitVec.signExtend 64 == 0) = true :=
      beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by rw [hmod, ha]; rfl))
    simp only [ccVal, ha, hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlen, l1, l2]
  · have hnz : (r10.toBitVec &&& (3 : Int32).toBitVec.signExtend 64 == 0) = false :=
      beq_eq_false_iff_ne.mpr fun e => ha (by rw [← hmod, e]; rfl)
    simp only [ccVal, ha, hnz, Bool.not_false, ↓reduceIte]

/-- Passing the constant-length guard implies the two natural-number byte intervals
    are disjoint. The result leaves the exact branch condition and rejection of wrapping
    intervals unspecified. Only `rax` may change among the general registers. -/
theorem overlap_run (C : ImgCode prof s0 img env.code.base M)
    {a b : UInt64} {n : Nat} (hn1 : 1 ≤ n) (hn2 : n < 2750)
    (hc : AsmAt img off L J k (overlap (Int32.ofNat n)))
    (hk : k + asmLen (overlap (Int32.ofNat n)) < 2 ^ 30) (hl : L lOut < 2 ^ 30)
    (hcan : Addr.canonical prof.feat.la57 (Addr.add env.code.base (J + L lOut)) = true)
    (h0 : At s0 env.code.base M (J + k) g s)
    (ha : g.get rdi = a.toBitVec) (hb : g.get rsi = b.toBitVec) :
    ExecReach prof s (fun s' => ∃ (v : BitVec 64) (ok : Bool),
      (ok = true → a.toNat + n ≤ b.toNat ∨ b.toNat + n ≤ a.toNat) ∧
      At s0 env.code.base M (J + if ok then k + asmLen (overlap (Int32.ofNat n)) else L lOut) (g.set rax v) s') := by
  unfold overlap at hc
  rw [asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_ins, asmAt_cons_jcc] at hc
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := hc
  have l1 : (mov64rr rax rdi).length = 3 := rfl
  have l2 : (alu64rr .sub rax rsi).length = 3 := rfl
  have hlen : asmLen (overlap (Int32.ofNat n)) =
      3 + 3 + (alu64ri32 .add rax (Int32.ofNat n - 1)).length +
      (alu64ri32 .cmp rax (2 * Int32.ofNat n - 2)).length + 6 := by
    simp [overlap, asmLen, Asm.len, l1, l2]; omega
  refine ExecReach.trans (ExecReach.of_steps (h0.reg fun _ _ _ _ is _ => by
    have st := K.mov64rr is rax rdi _ (C h0 c1) rfl
    rw [ha, Nat.add_assoc] at st; exact st.mono fun _ h' => ⟨_, _, h'⟩)) fun s1 h1 => ?_
  rw [l1] at c2 c3 c4 c5
  refine ExecReach.trans (ExecReach.of_steps (h1.reg fun _ _ _ _ is _ => by
    have st := K.sub64rr is rax rsi _ (C h1 c2) rfl
    rw [gprs_get_set_self, gprs_get_set_ne _ (by decide), hb, Nat.add_assoc] at st
    exact st.mono fun _ h' => ⟨_, _, h'⟩)) fun s2 h2 => ?_
  rw [l2] at c3 c4 c5
  have hrr : ∀ v1 v2, (g.set rax v1).set rax v2 = g.set rax v2 := fun v1 v2 => by cases g; rfl
  have h2' : At s0 env.code.base M (J + (k + 3 + 3)) (g.set rax (a.toBitVec - b.toBitVec)) s2 := by
    rwa [hrr] at h2
  refine ExecReach.trans (ExecReach.of_steps (h2'.reg fun _ _ _ _ is _ => by
    have st := K.add64ri is rax (Int32.ofNat n - 1) _ (C h2' c3) rfl
    rw [gprs_get_set_self, Nat.add_assoc] at st
    exact st.mono fun _ h' => ⟨_, _, h'⟩)) fun s3 h3 => ?_
  let v := a.toBitVec - b.toBitVec + (Int32.ofNat n - 1).toBitVec.signExtend 64
  have h3' : At s0 env.code.base M (J + (k + 3 + 3 + (alu64ri32 .add rax (Int32.ofNat n - 1)).length)) (g.set rax v) s3 := by
    rwa [hrr] at h3
  have t4 := at_jcc_step C h3' .be lOut
    (k1 := k + 3 + 3 + (alu64ri32 .add rax (Int32.ofNat n - 1)).length + (alu64ri32 .cmp rax (2 * Int32.ofNat n - 2)).length)
    (fun _ _ _ _ is _ => by
      have st := K.cmp64ri is rax (2 * Int32.ofNat n - 2) _ (C h3' c4) rfl
      rw [Nat.add_assoc] at st; exact st)
    c5 (by omega) hl hcan rfl
  refine ExecReach.of_steps (t4.mono fun s4 h4 => ⟨v, decide (2 * n - 2 < v.toNat), ?_, ?_⟩)
  · intro hok
    have hgt : 2 * n - 2 < v.toNat := of_decide_eq_true hok
    have hofNat32 : (Int32.ofNat n).toInt = (n : Int) := by
      show (BitVec.ofNat 32 n).toInt = (n : Int)
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp [show 2 * n < 2 ^ 32 by omega]
    have hs1 : ((Int32.ofNat n - 1).toBitVec.signExtend 64).toNat = n - 1 := by
      have hi : (Int32.ofNat n - 1).toInt = ((n - 1 : Nat) : Int) := by
        rw [Int32.toInt_sub, hofNat32, show (1 : Int32).toInt = 1 from rfl,
          Int.bmod_eq_of_le (m := 2 ^ 32) (by omega) (by omega)]; omega
      have hse : ((Int32.ofNat n - 1).toBitVec.signExtend 64).toInt = ((n - 1 : Nat) : Int) := by
        rw [BitVec.toInt_signExtend_of_le (by decide)]; exact hi
      have hlt := ((Int32.ofNat n - 1).toBitVec.signExtend 64).isLt
      rw [BitVec.toInt_eq_toNat_cond] at hse; split at hse <;> omega
    have hv_nat : v.toNat = (a.toNat + 2 ^ 64 - b.toNat + (n - 1)) % 2 ^ 64 := by
      dsimp only [v]
      rw [BitVec.toNat_add, BitVec.toNat_sub, hs1]
      have ha64 := a.toNat_lt; have hb64 := b.toNat_lt
      have ha' : a.toBitVec.toNat = a.toNat := rfl
      have hb' : b.toBitVec.toNat = b.toNat := rfl
      rw [ha', hb']; omega
    rw [hv_nat] at hgt
    have ha64 := a.toNat_lt; have hb64 := b.toNat_lt
    by_cases hnot : a.toNat + n ≤ b.toNat ∨ b.toNat + n ≤ a.toNat
    · exact hnot
    · exfalso
      have h1 : b.toNat < a.toNat + n := by omega
      have h2 : a.toNat < b.toNat + n := by omega
      have hmod : (a.toNat + 2 ^ 64 - b.toNat + (n - 1)) % 2 ^ 64 = a.toNat + (n - 1) - b.toNat := by
        have heq : a.toNat + 2 ^ 64 - b.toNat + (n - 1) = 2 ^ 64 + (a.toNat + (n - 1) - b.toNat) := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
  · rw [gprs_get_set_self] at h4
    have hofNat32 : (Int32.ofNat n).toInt = (n : Int) := by
      show (BitVec.ofNat 32 n).toInt = (n : Int)
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp [show 2 * n < 2 ^ 32 by omega]
    have hs2 : ((2 * Int32.ofNat n - 2).toBitVec.signExtend 64).toNat = 2 * n - 2 := by
      have hmul : (2 * Int32.ofNat n).toInt = (2 * n : Int) := by
        rw [Int32.toInt_mul, show (2 : Int32).toInt = 2 from rfl, hofNat32,
          Int.bmod_eq_of_le (m := 2 ^ 32) (by omega) (by omega)]
      have hi : (2 * Int32.ofNat n - 2).toInt = ((2 * n - 2 : Nat) : Int) := by
        rw [Int32.toInt_sub, hmul, show (2 : Int32).toInt = 2 from rfl,
          Int.bmod_eq_of_le (m := 2 ^ 32) (by omega) (by omega)]; omega
      have hse : ((2 * Int32.ofNat n - 2).toBitVec.signExtend 64).toInt = ((2 * n - 2 : Nat) : Int) := by
        rw [BitVec.toInt_signExtend_of_le (by decide)]; exact hi
      have hlt := ((2 * Int32.ofNat n - 2).toBitVec.signExtend 64).isLt
      rw [BitVec.toInt_eq_toNat_cond] at hse; split at hse <;> omega
    have hcond : ccVal .be (decide (v.toNat < ((2 * Int32.ofNat n - 2).toBitVec.signExtend 64).toNat))
        (v == (2 * Int32.ofNat n - 2).toBitVec.signExtend 64) = decide (v.toNat ≤ 2 * n - 2) := by
      let rhs := (2 * Int32.ofNat n - 2).toBitVec.signExtend 64
      change ccVal .be (decide (v.toNat < rhs.toNat)) (v == rhs) = decide (v.toNat ≤ 2 * n - 2)
      have hrhs : rhs.toNat = 2 * n - 2 := hs2
      rw [hrhs]; unfold ccVal
      by_cases hlt : v.toNat < 2 * n - 2
      · simp only [hlt, decide_true, Bool.true_or, show v.toNat ≤ 2 * n - 2 by omega]
      · by_cases heq : v.toNat = 2 * n - 2
        · have hveq : (v == rhs) = true := beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by rw [hrhs]; exact heq))
          simp only [hlt, decide_false, hveq, Bool.false_or, show v.toNat ≤ 2 * n - 2 by omega, decide_true]
        · have hvne : (v == rhs) = false := beq_eq_false_iff_ne.mpr fun e => heq (by rw [e, hrhs])
          simp only [hlt, decide_false, hvne, Bool.false_or, show ¬ (v.toNat ≤ 2 * n - 2) by omega]
    rw [hcond] at h4
    refine h4.cast ?_ rfl
    by_cases hgt : 2 * n - 2 < v.toNat
    · simp only [hgt, decide_true, show ¬ (v.toNat ≤ 2 * n - 2) by omega, decide_false, Bool.false_eq_true, ↓reduceIte, hlen]
      omega
    · simp only [hgt, decide_false, Bool.false_eq_true, show v.toNat ≤ 2 * n - 2 by omega, decide_true, ↓reduceIte]

end Guards

#trjitt_verify_axioms asmAt_append
#trjitt_verify_axioms toward_exact
#trjitt_verify_axioms step_cmpRsp8
#trjitt_verify_axioms step_pcmpeqb
#trjitt_verify_axioms step_pand
#trjitt_verify_axioms step_pmovmskb
#trjitt_verify_axioms step_punpcklqdq
#trjitt_verify_axioms step_xorps
#trjitt_verify_axioms gate_run
#trjitt_verify_axioms depth_run
#trjitt_verify_axioms budget_run
#trjitt_verify_axioms cmpAlign_run
#trjitt_verify_axioms overlap_run

end Trjitt.Backend.X64MemCall
