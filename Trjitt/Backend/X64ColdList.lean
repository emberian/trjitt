import Trjitt.Backend.X64ColdProg
import Trjitt.Backend.X64IndexedWinGuard
import Trjitt.Backend.X64OpSimDivMacro
import Trjitt.Backend.X64LazyResolverProofs

/-!
# The shared cold stepper as a list

`EL` reads the emission of code with labels structurally, as `Em` does for plain code. The segments
below list `emitX64ColdStepperCore`; `core_emits` says the emitter writes them.
-/

namespace Trjitt.Backend.X64ColdSim

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64ColdStepper Trjitt.Backend.ColdOp
open Trjitt.Backend.X64CallKit Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites Trjitt.Backend.X64OpSimTrap

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-! ## Reading an emission -/

/-- One emitter call: `b'` is `b` with `ys` appended. -/
class EN (b : outParam CodeBuf) (b' : CodeBuf) (ys : outParam (List Item)) : Prop where
  out : Emits b b' ys

/-- `EmL` with the list and the number of allocated ids computed from the emission. -/
class EL (n : Nat) (p q : CodeBuf × Array UInt32) (xs : outParam (List L)) (c : outParam Nat) : Prop where
  out  : EmL n p q xs
  size : q.2.size = n + c

/-- `add rbp, idx` with the frame bias folded in. -/
def pinInsn (idx : X64Reg) (bias : Nat) : List Byte :=
  if bias == 0 then alu64rr .add rbp idx else lea64Sib rbp rbp idx 0 (Int32.ofInt (-(bias : Int)))

theorem ins_emits {b b' : CodeBuf} {bs : List Byte}
    (hb : b'.bytes = CodeBuf.pushBytes b.bytes (bs.map byteToU8)) (hf : b'.fixups = b.fixups) :
    Emits b b' [.ins bs] := (Emits.refl b).ins hb hf

instance en_emitMov64rm (b : CodeBuf) (d s : X64Reg) (o : Int32) :
    EN b (emitMov64rm b d s o) [.ins (mov64rm d s o)] := ⟨ins_emits (emitMov64rm_bytes b d s o) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance en_emitMov64mr (b : CodeBuf) (s : X64Reg) (o : Int32) (r : X64Reg) :
    EN b (emitMov64mr b s o r) [.ins (mov64mr s o r)] := ⟨ins_emits (emitMov64mr_bytes b s o r) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance en_emitPush64 (b : CodeBuf) (r : X64Reg) :
    EN b (emitPush64 b r) [.ins (Trjitt.Emit.X64Encoder.push64 r)] := ⟨ins_emits (emitPush64_bytes b r) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance en_emitPop64 (b : CodeBuf) (r : X64Reg) :
    EN b (emitPop64 b r) [.ins (Trjitt.Emit.X64Encoder.pop64 r)] := ⟨ins_emits (emitPop64_bytes b r) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance en_emitAlu64ri32 (b : CodeBuf) (op : X64AluOp) (r : X64Reg) (i : Int32) :
    EN b (emitAlu64ri32 b op r i) [.ins (alu64ri32 op r i)] := ⟨ins_emits (emitAlu64ri32_bytes b op r i) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance en_emitAlu64rr (b : CodeBuf) (op : X64AluOp) (r s : X64Reg) :
    EN b (emitAlu64rr b op r s) [.ins (alu64rr op r s)] := ⟨ins_emits (emitAlu64rr_bytes b op r s) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance en_emitAlu32rr (b : CodeBuf) (op : X64AluOp) (r s : X64Reg) :
    EN b (emitAlu32rr b op r s) [.ins (alu32rr op r s)] := ⟨ins_emits (emitAlu32rr_bytes b op r s) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance en_emitAlu32ri32 (b : CodeBuf) (op : X64AluOp) (r : X64Reg) (i : Int32) :
    EN b (emitAlu32ri32 b op r i) [.ins (alu32ri32 op r i)] := ⟨ins_emits (emitAlu32ri32_bytes b op r i) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance en_emitMov32ri (b : CodeBuf) (r : X64Reg) (i : UInt32) :
    EN b (emitMov32ri b r i) [.ins (mov32ri r i)] := ⟨ins_emits (emitMov32ri_bytes b r i) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance en_emitMov64rr (b : CodeBuf) (r s : X64Reg) :
    EN b (emitMov64rr b r s) [.ins (mov64rr r s)] := ⟨ins_emits (emitMov64rr_bytes b r s) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance en_emitMov32rr (b : CodeBuf) (r s : X64Reg) :
    EN b (emitMov32rr b r s) [.ins (mov32rr r s)] := ⟨ins_emits (emitMov32rr_bytes b r s) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance en_emitTest64rr (b : CodeBuf) (r s : X64Reg) :
    EN b (emitTest64rr b r s) [.ins (test64rr r s)] := ⟨ins_emits (emitTest64rr_bytes b r s) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance en_emitTest32rr (b : CodeBuf) (r s : X64Reg) :
    EN b (emitTest32rr b r s) [.ins (test32rr r s)] := ⟨ins_emits (X64OpSim.emitTest32rr_bytes b r s) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance en_emitShift32imm (b : CodeBuf) (op : X64ShiftOp) (r : X64Reg) (i : UInt8) :
    EN b (emitShift32imm b op r i) [.ins (shift32imm op r i)] := ⟨ins_emits (emitShift32imm_bytes b op r i) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance en_emitShift64imm (b : CodeBuf) (op : X64ShiftOp) (r : X64Reg) (i : UInt8) :
    EN b (emitShift64imm b op r i) [.ins (shift64imm op r i)] := ⟨ins_emits (emitShift64imm_bytes b op r i) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance en_emitLea64Sib (b : CodeBuf) (d s i : X64Reg) (k : Fin 4) (o : Int32) :
    EN b (emitLea64Sib b d s i k o) [.ins (lea64Sib d s i k o)] := ⟨ins_emits (emitLea64Sib_bytes b d s i k o) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance en_emitRet (b : CodeBuf)  :
    EN b (emitRet b) [.ins (Trjitt.Emit.X64Encoder.ret)] := ⟨ins_emits (emitRet_bytes b) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance en_emitX64ExitPopRet (b : CodeBuf) :
    EN b (emitX64ExitPopRet 5 0 b) exitFullItems := ⟨exitPopRetItems_five 0 ▸ exitPopRet_emits 5 0 b⟩
instance en_emitMovsxd (b : CodeBuf) (r s : X64Reg) :
    EN b (emitMovsxd b r s) [.ins (movsxd r s)] := ⟨ins_emits (emitMovsxd_bytes b r s) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance en_emitMov32rm (b : CodeBuf) (d s : X64Reg) (o : Int32) :
    EN b (emitMov32rm b d s o) [.ins (mov32rm d s o)] := ⟨ins_emits (X64Lazy.emitMov32rm_bytes b d s o) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance en_emitMovzx8rm (b : CodeBuf) (d s : X64Reg) (o : Int32) :
    EN b (emitMovzx8rm b d s o) [.ins (movzx8rm d s o)] := ⟨ins_emits (X64Lazy.emitMovzx8rm_bytes b d s o) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance en_emitMovzx16rm (b : CodeBuf) (d s : X64Reg) (o : Int32) :
    EN b (emitMovzx16rm b d s o) [.ins (movzx16rm d s o)] := ⟨ins_emits (X64Lazy.emitMovzx16rm_bytes b d s o) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance en_emitMov32mr (b : CodeBuf) (s : X64Reg) (o : Int32) (r : X64Reg) :
    EN b (emitMov32mr b s o r) [.ins (mov32mr s o r)] := ⟨ins_emits (X64Lazy.emitMov32mr_bytes b s o r) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance en_emitMov32mi (b : CodeBuf) (s : X64Reg) (o : Int32) (i : UInt32) :
    EN b (emitMov32mi b s o i) [.ins (mov32mi s o i)] := ⟨ins_emits (X64Lazy.emitMov32mi_bytes b s o i) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance en_emitImm64Compact (b : CodeBuf) (r : X64Reg) (v : UInt64) :
    EN b (emitImm64Compact b r v) [.ins (immInsn r v)] := ⟨(inferInstance : Em b (emitImm64Compact b r v) ([] ++ [.ins (immInsn r v)])).out⟩
instance en_emitLea64Disp (b : CodeBuf) (d s : X64Reg) (o : Int32) :
    EN b (emitLea64Disp b d s o) [.ins (lea64Disp d s o)] := ⟨ins_emits (emitLea64Disp_bytes b d s o) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance em_emitLea64Disp {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (d s : X64Reg) (o : Int32) :
    Em b (emitLea64Disp b1 d s o) (xs ++ [.ins (lea64Disp d s o)]) := ⟨h.out.trans (EN.out (b' := emitLea64Disp b1 d s o))⟩
instance en_emitMov64rmSib (b : CodeBuf) (d s i : X64Reg) (k : Fin 4) (o : Int32) :
    EN b (emitMov64rmSib b d s i k o) [.ins (mov64rmSib d s i k o)] := ⟨ins_emits (IndexedWinGuard.emitMov64rmSib_bytes b d s i k o) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance em_emitMov64rmSib {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (d s i : X64Reg) (k : Fin 4) (o : Int32) :
    Em b (emitMov64rmSib b1 d s i k o) (xs ++ [.ins (mov64rmSib d s i k o)]) := ⟨h.out.trans (EN.out (b' := emitMov64rmSib b1 d s i k o))⟩
instance en_emitTest32ri32 (b : CodeBuf) (r : X64Reg) (i : UInt32) :
    EN b (emitTest32ri32 b r i) [.ins (test32ri32 r i)] := ⟨ins_emits (X64OpSim.emitTest32ri32_bytes b r i) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance em_emitTest32ri32 {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r : X64Reg) (i : UInt32) :
    Em b (emitTest32ri32 b1 r i) (xs ++ [.ins (test32ri32 r i)]) := ⟨h.out.trans (EN.out (b' := emitTest32ri32 b1 r i))⟩
instance en_emitCmovcc64rr (b : CodeBuf) (cc : X64Cond) (r s : X64Reg) :
    EN b (emitCmovcc64rr b cc r s) [.ins (cmovcc64rr cc r s)] := ⟨ins_emits (emitCmovcc64rr_bytes b cc r s) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance em_emitCmovcc64rr {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (cc : X64Cond) (r s : X64Reg) :
    Em b (emitCmovcc64rr b1 cc r s) (xs ++ [.ins (cmovcc64rr cc r s)]) := ⟨h.out.trans (EN.out (b' := emitCmovcc64rr b1 cc r s))⟩
instance en_emitDiv64 (b : CodeBuf) (r : X64Reg) :
    EN b (emitDiv64 b r) [.ins (div64 r)] := ⟨ins_emits (emitDiv64_bytes b r) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance em_emitDiv64 {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r : X64Reg) :
    Em b (emitDiv64 b1 r) (xs ++ [.ins (div64 r)]) := ⟨h.out.trans (EN.out (b' := emitDiv64 b1 r))⟩
instance en_emitDiv32 (b : CodeBuf) (r : X64Reg) :
    EN b (emitDiv32 b r) [.ins (div32 r)] := ⟨ins_emits (by
      simp only [emitDiv32, div32, pushRexOpt_eq, ← pushByteList_eq_pushBytes, pushByteList_append,
        pushByteList, byteToU8]; rfl) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance em_emitDiv32 {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r : X64Reg) :
    Em b (emitDiv32 b1 r) (xs ++ [.ins (div32 r)]) := ⟨h.out.trans (EN.out (b' := emitDiv32 b1 r))⟩
instance en_emitIdiv64 (b : CodeBuf) (r : X64Reg) :
    EN b (emitIdiv64 b r) [.ins (idiv64 r)] := ⟨ins_emits rfl (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance em_emitIdiv64 {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r : X64Reg) :
    Em b (emitIdiv64 b1 r) (xs ++ [.ins (idiv64 r)]) := ⟨h.out.trans (EN.out (b' := emitIdiv64 b1 r))⟩
instance en_emitIdiv32 (b : CodeBuf) (r : X64Reg) :
    EN b (emitIdiv32 b r) [.ins (idiv32 r)] := ⟨ins_emits (by
      simp only [emitIdiv32, idiv32, pushRexOpt_eq, ← pushByteList_eq_pushBytes, pushByteList_append,
        pushByteList, byteToU8]; rfl) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance em_emitIdiv32 {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r : X64Reg) :
    Em b (emitIdiv32 b1 r) (xs ++ [.ins (idiv32 r)]) := ⟨h.out.trans (EN.out (b' := emitIdiv32 b1 r))⟩
instance en_emitMul64 (b : CodeBuf) (r : X64Reg) :
    EN b (emitMul64 b r) [.ins (mul64 r)] := ⟨ins_emits (emitMul64_bytes b r) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance em_emitMul64 {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r : X64Reg) :
    Em b (emitMul64 b1 r) (xs ++ [.ins (mul64 r)]) := ⟨h.out.trans (EN.out (b' := emitMul64 b1 r))⟩
instance en_emitImul64Wide (b : CodeBuf) (r : X64Reg) :
    EN b (emitImul64Wide b r) [.ins (imul64Wide r)] := ⟨ins_emits (emitImul64Wide_bytes b r) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance em_emitImul64Wide {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r : X64Reg) :
    Em b (emitImul64Wide b1 r) (xs ++ [.ins (imul64Wide r)]) := ⟨h.out.trans (EN.out (b' := emitImul64Wide b1 r))⟩
instance en_emitImul64rr (b : CodeBuf) (r s : X64Reg) :
    EN b (emitImul64rr b r s) [.ins (imul64rr r s)] := ⟨ins_emits (emitImul64rr_bytes b r s) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance em_emitImul64rr {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r s : X64Reg) :
    Em b (emitImul64rr b1 r s) (xs ++ [.ins (imul64rr r s)]) := ⟨h.out.trans (EN.out (b' := emitImul64rr b1 r s))⟩
instance en_emitImul32rr (b : CodeBuf) (r s : X64Reg) :
    EN b (emitImul32rr b r s) [.ins (imul32rr r s)] := ⟨ins_emits (X64OpSimAlu32.bytes_imul32rr b r s) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance em_emitImul32rr {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r s : X64Reg) :
    Em b (emitImul32rr b1 r s) (xs ++ [.ins (imul32rr r s)]) := ⟨h.out.trans (EN.out (b' := emitImul32rr b1 r s))⟩
instance en_emitNeg64 (b : CodeBuf) (r : X64Reg) :
    EN b (emitNeg64 b r) [.ins (neg64 r)] := ⟨ins_emits (emitNeg64_bytes b r) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance em_emitNeg64 {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r : X64Reg) :
    Em b (emitNeg64 b1 r) (xs ++ [.ins (neg64 r)]) := ⟨h.out.trans (EN.out (b' := emitNeg64 b1 r))⟩
instance en_emitNeg32 (b : CodeBuf) (r : X64Reg) :
    EN b (emitNeg32 b r) [.ins (neg32 r)] := ⟨ins_emits (X64OpSimAlu32.bytes_neg32 b r) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance em_emitNeg32 {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r : X64Reg) :
    Em b (emitNeg32 b1 r) (xs ++ [.ins (neg32 r)]) := ⟨h.out.trans (EN.out (b' := emitNeg32 b1 r))⟩
instance en_emitShift64cl (b : CodeBuf) (op : X64ShiftOp) (r : X64Reg) :
    EN b (emitShift64cl b op r) [.ins (shift64cl op r)] := ⟨ins_emits (emitShift64cl_bytes b op r) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance em_emitShift64cl {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (op : X64ShiftOp) (r : X64Reg) :
    Em b (emitShift64cl b1 op r) (xs ++ [.ins (shift64cl op r)]) := ⟨h.out.trans (EN.out (b' := emitShift64cl b1 op r))⟩
instance en_emitShift32cl (b : CodeBuf) (op : X64ShiftOp) (r : X64Reg) :
    EN b (emitShift32cl b op r) [.ins (shift32cl op r)] := ⟨ins_emits (X64OpSimAlu32.bytes_shift32cl b op r) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance em_emitShift32cl {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (op : X64ShiftOp) (r : X64Reg) :
    Em b (emitShift32cl b1 op r) (xs ++ [.ins (shift32cl op r)]) := ⟨h.out.trans (EN.out (b' := emitShift32cl b1 op r))⟩
instance en_emitCqo (b : CodeBuf)  :
    EN b (emitCqo b) [.ins (cqo)] := ⟨ins_emits rfl (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance em_emitCqo {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs]  :
    Em b (emitCqo b1) (xs ++ [.ins (cqo)]) := ⟨h.out.trans (EN.out (b' := emitCqo b1))⟩
instance en_emitCdq (b : CodeBuf)  :
    EN b (emitCdq b) [.ins (cdq)] := ⟨ins_emits rfl (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance em_emitCdq {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs]  :
    Em b (emitCdq b1) (xs ++ [.ins (cdq)]) := ⟨h.out.trans (EN.out (b' := emitCdq b1))⟩
instance en_emitMov64ri (b : CodeBuf) (r : X64Reg) (i : UInt64) :
    EN b (emitMov64ri b r i) [.ins (mov64ri r i)] := ⟨ins_emits (emitMov64ri_bytes b r i) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance em_emitMov64ri {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r : X64Reg) (i : UInt64) :
    Em b (emitMov64ri b1 r i) (xs ++ [.ins (mov64ri r i)]) := ⟨h.out.trans (EN.out (b' := emitMov64ri b1 r i))⟩
instance en_emitMovsx16_64 (b : CodeBuf) (r s : X64Reg) :
    EN b (emitMovsx16_64 b r s) [.ins (movsx16_64 r s)] := ⟨ins_emits (emitMovsx16_64_bytes b r s) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance em_emitMovsx16_64 {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r s : X64Reg) :
    Em b (emitMovsx16_64 b1 r s) (xs ++ [.ins (movsx16_64 r s)]) := ⟨h.out.trans (EN.out (b' := emitMovsx16_64 b1 r s))⟩
instance en_emitMovzx16_64 (b : CodeBuf) (r s : X64Reg) :
    EN b (emitMovzx16_64 b r s) [.ins (movzx16_64 r s)] := ⟨ins_emits (emitMovzx16_64_bytes b r s) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance em_emitMovzx16_64 {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r s : X64Reg) :
    Em b (emitMovzx16_64 b1 r s) (xs ++ [.ins (movzx16_64 r s)]) := ⟨h.out.trans (EN.out (b' := emitMovzx16_64 b1 r s))⟩
instance en_emitBswap32 (b : CodeBuf) (r : X64Reg) :
    EN b (emitBswap32 b r) [.ins (bswap32 r)] := ⟨ins_emits (emitBswap32_bytes b r) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance em_emitBswap32 {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r : X64Reg) :
    Em b (emitBswap32 b1 r) (xs ++ [.ins (bswap32 r)]) := ⟨h.out.trans (EN.out (b' := emitBswap32 b1 r))⟩
instance en_emitBswap64 (b : CodeBuf) (r : X64Reg) :
    EN b (emitBswap64 b r) [.ins (bswap64 r)] := ⟨ins_emits (emitBswap64_bytes b r) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance em_emitBswap64 {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r : X64Reg) :
    Em b (emitBswap64 b1 r) (xs ++ [.ins (bswap64 r)]) := ⟨h.out.trans (EN.out (b' := emitBswap64 b1 r))⟩
instance en_emitRor16imm (b : CodeBuf) (r : X64Reg) (i : UInt8) :
    EN b (emitRor16imm b r i) [.ins (ror16imm r i)] := ⟨ins_emits (emitRor16imm_bytes b r i) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance em_emitRor16imm {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r : X64Reg) (i : UInt8) :
    Em b (emitRor16imm b1 r i) (xs ++ [.ins (ror16imm r i)]) := ⟨h.out.trans (EN.out (b' := emitRor16imm b1 r i))⟩
instance en_emitMov8mr (b : CodeBuf) (s : X64Reg) (o : Int32) (r : X64Reg) :
    EN b (emitMov8mr b s o r) [.ins (mov8mrCompact s o r)] := ⟨ins_emits (X64Lazy.emitMov8mr_bytes b s o r) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance em_emitMov8mr {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (s : X64Reg) (o : Int32) (r : X64Reg) :
    Em b (emitMov8mr b1 s o r) (xs ++ [.ins (mov8mrCompact s o r)]) := ⟨h.out.trans (EN.out (b' := emitMov8mr b1 s o r))⟩
instance en_emitMov16mr (b : CodeBuf) (s : X64Reg) (o : Int32) (r : X64Reg) :
    EN b (emitMov16mr b s o r) [.ins (mov16mr s o r)] := ⟨ins_emits (X64Lazy.emitMov16mr_bytes b s o r) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance em_emitMov16mr {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (s : X64Reg) (o : Int32) (r : X64Reg) :
    Em b (emitMov16mr b1 s o r) (xs ++ [.ins (mov16mr s o r)]) := ⟨h.out.trans (EN.out (b' := emitMov16mr b1 s o r))⟩
instance en_emitJmpReg (b : CodeBuf) (r : X64Reg) :
    EN b (emitJmpReg b r) [.ins (jmpReg r)] := ⟨ins_emits (X64Lazy.emitJmpReg_bytes b r) (by rcases b with ⟨_, _, _⟩; rfl)⟩
instance em_emitJmpReg {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (r : X64Reg) :
    Em b (emitJmpReg b1 r) (xs ++ [.ins (jmpReg r)]) := ⟨h.out.trans (EN.out (b' := emitJmpReg b1 r))⟩

instance en_call (b : CodeBuf) (t : UInt32) : EN b (emitCallFixup b t) [.rel [0xE8#8] t] :=
  ⟨Emits.rel (bo := b.emitU8 0xE8) (Emits.refl b) rfl rfl⟩
instance en_jmp (b : CodeBuf) (t : UInt32) : EN b (emitJmpFixup b t) [.rel [0xE9#8] t] :=
  ⟨Emits.rel (bo := b.emitU8 0xE9) (Emits.refl b) rfl rfl⟩
instance en_jcc (b : CodeBuf) (cc : X64Cond) (t : UInt32) :
    EN b (emitJccFixup b cc t) [.rel [0x0F#8, BitVec.ofNat 8 (0x80 + cc.code)] t] :=
  ⟨Emits.rel (bo := (b.emitU8 0x0F).emitU8 ((0x80 + cc.code).toUInt8)) (Emits.refl b) rfl rfl⟩
instance en_leaRax (b : CodeBuf) (t : UInt32) :
    EN b (emitLeaRipFixup b rax t) [.rel [0x48#8, 0x8D#8, 0x05#8] t] :=
  ⟨Emits.rel (bo := ((b.emitU8 0x48).emitU8 0x8D).emitU8 0x05) (Emits.refl b) rfl rfl⟩
instance en_leaRdx (b : CodeBuf) (t : UInt32) :
    EN b (emitLeaRipFixup b rdx t) [.rel [0x48#8, 0x8D#8, 0x15#8] t] :=
  ⟨Emits.rel (bo := ((b.emitU8 0x48).emitU8 0x8D).emitU8 0x15) (Emits.refl b) rfl rfl⟩

theorem pin_bytes (b : CodeBuf) (idx : X64Reg) (bias : Nat) :
    Emits b (emitX64PinFrame b idx bias) [.ins (pinInsn idx bias)] := by
  unfold emitX64PinFrame pinInsn
  split
  · exact EN.out
  · exact EN.out

/-! ## Segments -/

abbrev jc (cc : X64Cond) (t : UInt32) : Item := .rel [0x0F#8, BitVec.ofNat 8 (0x80 + cc.code)] t
abbrev jm (t : UInt32) : Item := .rel [0xE9#8] t

/-- Reload `r0..r9` from the context at `rbx`, put `r10` back in the frame header and pin `rbp`. -/
def reloadItems (bias : Nat) : List Item :=
  [.ins (mov64rm rdx rbx 80), .ins (mov64mr rsp (frameOffGuestR10 + 8) rdx),
   .ins (mov64ri r12 0x200000000), .ins (alu64rr .sub rdx r12), .ins (mov64rm rbp rbx ctxOffStackPtr),
   .ins (pinInsn rdx bias), .ins (mov64rm rdi rbx 8), .ins (mov64rm rsi rbx 16), .ins (mov64rm r8 rbx 24),
   .ins (mov64rm r9 rbx 32), .ins (mov64rm r10 rbx 40), .ins (mov64rm r11 rbx 48), .ins (mov64rm r12 rbx 56),
   .ins (mov64rm r13 rbx 64), .ins (mov64rm r14 rbx 72), .ins (mov64rm rbx rbx 0)]

theorem reload_emits (b : CodeBuf) (bias : Nat) : Emits b (emitX64ReloadGuestRegs bias b) (reloadItems bias) := by
  unfold emitX64ReloadGuestRegs
  dsimp only
  have h1 : Emits b (emitMov64rm (emitAlu64rr (emitMov64ri (emitMov64mr (emitMov64rm b rdx rbx 80) rsp
      (frameOffGuestR10 + 8) rdx) r12 0x200000000) .sub rdx r12) rbp rbx ctxOffStackPtr) _ := Em.out
  have h2 := h1.trans (pin_bytes _ rdx bias)
  generalize emitX64PinFrame _ rdx bias = c at h2 ⊢
  exact h2.trans Em.out

instance en_reload (b : CodeBuf) (bias : Nat) : EN b (emitX64ReloadGuestRegs bias b) (reloadItems bias) :=
  ⟨reload_emits b bias⟩
instance em_reload {b b1 : CodeBuf} {xs : List Item} [h : Em b b1 xs] (bias : Nat) :
    Em b (emitX64ReloadGuestRegs bias b1) (xs ++ reloadItems bias) := ⟨h.out.trans (reload_emits b1 bias)⟩

/-- One dispatch case: `cmp eax, tag; jne next; body; jmp done; next:`. -/
def caseL (n c : Nat) (tag : UInt8) (ys : List Item) (done : UInt32) : List L :=
  .al :: .i (.ins (alu32ri32 .cmp rax (Int32.ofInt tag.toNat))) :: .i (jc .ne (lid n c)) ::
    (ys.map .i ++ [.i (jm done), .lab c])

def casesL (n : Nat) (done : UInt32) : Nat → List (UInt8 × List Item) → List L
  | _, [] => []
  | c, x :: r => caseL n c x.1 x.2 done ++ casesL n done (c + 1) r

/-- A signed division with its overflow check and one more label. -/
def sdivL (n c : Nat) (tag : UInt8) (w32 isMod : Bool) (divZ divOvf done : UInt32) : List L :=
  [.al, .al, .i (.ins (alu32ri32 .cmp rax (Int32.ofInt tag.toNat))), .i (jc .ne (lid n c)),
   .i (.ins (if w32 then test32rr r13 r13 else test64rr r13 r13)), .i (jc .e divZ),
   .i (.ins (if w32 then alu32ri32 .cmp r13 (-1) else alu64ri32 .cmp r13 (-1))), .i (jc .ne (lid n (c + 1)))] ++
  (if w32 then [.i (.ins (alu32ri32 .cmp r12 (Int32.ofUInt32 0x80000000)))]
    else [.i (.ins (mov64ri rax 0x8000000000000000)), .i (.ins (alu64rr .cmp r12 rax))]) ++
  [.i (jc .e divOvf), .lab (c + 1),
   .i (.ins (if w32 then mov32rr rax r12 else mov64rr rax r12)), .i (.ins (if w32 then cdq else cqo)),
   .i (.ins (if w32 then idiv32 r13 else idiv64 r13)),
   .i (.ins (if w32 then mov32rr r12 (if isMod then rdx else rax) else mov64rr r12 (if isMod then rdx else rax))),
   .i (jm done), .lab c]

def udiv64 (src out : X64Reg) (divZ : UInt32) : List Item :=
  [.ins (test64rr src src), jc .e divZ, .ins (mov64rr rax r12), .ins (alu32rr .xor rdx rdx), .ins (div64 src),
   .ins (mov64rr r12 out)]

def udiv32 (out : X64Reg) (divZ : UInt32) : List Item :=
  [.ins (test32rr r13 r13), jc .e divZ, .ins (mov32rr rax r12), .ins (alu32rr .xor rdx rdx), .ins (div32 r13),
   .ins (mov32rr r12 out)]

def tab64a (divZ : UInt32) : List (UInt8 × List Item) :=
  [(coldOpcAdd64, [.ins (alu64rr .add r12 r13)]), (coldOpcSub64, [.ins (alu64rr .sub r12 r13)]),
   (coldOpcSub64Rev, [.ins (mov64rr rdx r13), .ins (alu64rr .sub rdx r12), .ins (mov64rr r12 rdx)]),
   (coldOpcMul64, [.ins (imul64rr r12 r13)]), (coldOpcDiv64, udiv64 r13 rax divZ),
   (coldOpcDiv64Zext, udiv64 r14 rax divZ), (coldOpcOr64, [.ins (alu64rr .or r12 r13)]),
   (coldOpcAnd64, [.ins (alu64rr .and r12 r13)]),
   (coldOpcLsh64, [.ins (mov32rr rcx r13), .ins (shift64cl .shl r12)]),
   (coldOpcRsh64, [.ins (mov32rr rcx r13), .ins (shift64cl .shr r12)]), (coldOpcNeg64, [.ins (neg64 r12)]),
   (coldOpcMod64, udiv64 r13 rdx divZ), (coldOpcMod64Zext, udiv64 r14 rdx divZ),
   (coldOpcXor64, [.ins (alu64rr .xor r12 r13)]), (coldOpcMov64, [.ins (mov64rr r12 r13)]),
   (coldOpcArsh64, [.ins (mov32rr rcx r13), .ins (shift64cl .sar r12)])]

def tab64b : List (UInt8 × List Item) :=
  [(coldOpcHor64, [.ins (mov64rr rdx r14), .ins (shift64imm .shl rdx 32), .ins (alu64rr .or r12 rdx)]),
   (coldOpcUhmul64, [.ins (mov64rr rax r12), .ins (mov64rr rcx r13), .ins (test32ri32 r10 0x80),
     .ins (cmovcc64rr .e rcx r14), .ins (mul64 rcx), .ins (mov64rr r12 rdx)]),
   (coldOpcShmul64, [.ins (mov64rr rax r12), .ins (imul64Wide r13), .ins (mov64rr r12 rdx)])]

def alu64L (n c : Nat) (store divZ divOvf : UInt32) : List L :=
  casesL n store c (tab64a divZ) ++ sdivL n (c + 16) coldOpcSdiv64 false false divZ divOvf store ++
    sdivL n (c + 18) coldOpcSmod64 false true divZ divOvf store ++ casesL n store (c + 20) tab64b

def tab32 (divZ : UInt32) : List (UInt8 × List Item) :=
  [(coldOpcAdd32, [.ins (alu32rr .add r12 r13)]), (coldOpcSub32, [.ins (alu32rr .sub r12 r13)]),
   (coldOpcSub32Rev, [.ins (mov32rr rdx r13), .ins (alu32rr .sub rdx r12), .ins (mov32rr r12 rdx)]),
   (coldOpcMul32, [.ins (imul32rr r12 r13)]), (coldOpcDiv32, udiv32 rax divZ),
   (coldOpcOr32, [.ins (alu32rr .or r12 r13)]), (coldOpcAnd32, [.ins (alu32rr .and r12 r13)]),
   (coldOpcLsh32, [.ins (mov32rr rcx r13), .ins (shift32cl .shl r12)]),
   (coldOpcRsh32, [.ins (mov32rr rcx r13), .ins (shift32cl .shr r12)]), (coldOpcNeg32, [.ins (neg32 r12)]),
   (coldOpcMod32, udiv32 rdx divZ), (coldOpcXor32, [.ins (alu32rr .xor r12 r13)]),
   (coldOpcMov32, [.ins (mov32rr r12 r13)]), (coldOpcArsh32, [.ins (mov32rr rcx r13), .ins (shift32cl .sar r12)])]

def alu32L (n c : Nat) (fin divZ divOvf : UInt32) : List L :=
  casesL n fin c (tab32 divZ) ++ sdivL n (c + 14) coldOpcSdiv32 true false divZ divOvf fin ++
    sdivL n (c + 16) coldOpcSmod32 true true divZ divOvf fin

instance el_step {n c : Nat} {p : CodeBuf × Array UInt32} {b b' : CodeBuf} {o : Array UInt32} {xs : List L}
    {ys : List Item} [e : EN b b' ys] [h : EL n p (b, o) xs c] : EL n p (b', o) (xs ++ ys.map .i) c :=
  ⟨h.out.items e.out, h.size⟩

theorem el_mark {n c : Nat} {p : CodeBuf × Array UInt32} {b : CodeBuf} {o : Array UInt32} {xs : List L}
    (h : EL n p (b, o) xs c) (k : Nat) : EL n p (b.recordTarget o (lid n k)) (xs ++ [.lab k]) c :=
  ⟨h.out.mark k, by rw [CodeBuf.recordTarget_eq, Array.set!_eq_setIfInBounds]
                    exact Array.size_setIfInBounds.trans h.size⟩

theorem el_alloc {n c : Nat} {p : CodeBuf × Array UInt32} {b : CodeBuf} {o : Array UInt32} {xs : List L}
    (h : EL n p (b, o) xs c) : EL n p (b, o.push 0) (xs ++ [.al]) (c + 1) :=
  ⟨h.out.alloc, by show (o.push 0).size = _; rw [Array.size_push, show o.size = _ from h.size, Nat.add_assoc]⟩

instance el_case {n c : Nat} {p q : CodeBuf × Array UInt32} {xs : List L} [h : EL n p q xs c] (tag : UInt8)
    (body : CodeBuf → CodeBuf) (done : UInt32) {ys : List Item} [hb : ∀ b, Em b (body b) ys] :
    EL n p (emitX64ColdCase q tag body done) (xs ++ caseL n c tag ys done) (c + 1) := by
  obtain ⟨b, o⟩ := q
  have hs : o.size = n + c := h.size
  have h1 := el_alloc h
  have e : emitX64ColdCase (b, o) tag body done = (emitJmpFixup (body (emitJccFixup (emitAlu32ri32 b .cmp rax
      (Int32.ofInt tag.toNat)) .ne (lid n c))) done).recordTarget (o.push 0) (lid n c) := by
    unfold emitX64ColdCase allocLbl; dsimp only; rw [hs]
  rw [e]
  have h2 : EL n p (emitJccFixup (emitAlu32ri32 b .cmp rax (Int32.ofInt tag.toNat)) .ne (lid n c), o.push 0) _
      (c + 1) := inferInstance
  have h3 : EL n p (body (emitJccFixup (emitAlu32ri32 b .cmp rax (Int32.ofInt tag.toNat)) .ne (lid n c)),
      o.push 0) _ (c + 1) := ⟨h2.out.items (hb _).out, h2.size⟩
  have h4 : EL n p (emitJmpFixup (body (emitJccFixup (emitAlu32ri32 b .cmp rax (Int32.ofInt tag.toNat)) .ne
      (lid n c))) done, o.push 0) _ (c + 1) := inferInstance
  have h5 := el_mark h4 c
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.map_cons, List.map_nil] at h5
  exact h5

/-! ### Memory and byte order -/

/-- Compute the address, put the width in `ecx` and `r14d`, call the load helper, access. -/
def ldxItems (w : MemWidth) (av tl : UInt32) : List Item :=
  [.ins (mov64rr rax r13), .ins (alu64rr .add rax rbp), .ins (mov64rr rdx rax), .ins (mov32ri rcx w.bytes.toUInt32),
   .ins (mov32ri r14 w.bytes.toUInt32), .ins (alu64ri32 .cmp r8 1), .ins (jccRel8 .be (Int8.ofInt ((3 : Nat) : Int))),
   .ins (alu64rr .add x64Cu r9), .rel [0xE8#8] tl, .ins (alu64ri32 .cmp r8 1),
   .ins (jccRel8 .be (Int8.ofInt ((3 : Nat) : Int))), .ins (alu64rr .sub x64Cu r9), .ins (test64rr rax rax),
   jc .e av, .ins (X64Lazy.memLoadWidth w r12 rax 0)]

/-- The store helper sees the whole meter: in deopt mode the refund is added around the call. -/
def stItems (w : MemWidth) (av ts : UInt32) : List Item :=
  [.ins (mov64rr rax r12), .ins (alu64rr .add rax rbp), .ins (mov64rr rdx rax), .ins (mov32ri rcx w.bytes.toUInt32),
   .ins (mov32ri r14 w.bytes.toUInt32), .ins (alu64ri32 .cmp r8 1), .ins (jccRel8 .be (Int8.ofInt ((3 : Nat) : Int))),
   .ins (alu64rr .add x64Cu r9), .rel [0xE8#8] ts, .ins (alu64ri32 .cmp r8 1),
   .ins (jccRel8 .be (Int8.ofInt ((3 : Nat) : Int))), .ins (alu64rr .sub x64Cu r9), .ins (test64rr rax rax),
   jc .e av, .ins (X64Lazy.memStoreWidth w rax 0 r13)]

def tabMemA : List (UInt8 × List Item) := [(coldOpcNop, [])]
def tabMemB : List (UInt8 × List Item) :=
  [(coldOpcLddw, [.ins (mov64rm r12 rdx 8), .ins (lea64Sib rdx rbx r11 ⟨3, by decide⟩ 0), .ins (mov64mr rdx 0 r12),
     .ins (alu64ri32 .add rsi 2)])]
def tabEnd1 : List (UInt8 × List Item) :=
  [(coldOpcLe16, [.ins (movzx16_64 r12 r12)]), (coldOpcLe32, [.ins (mov32rr r12 r12)])]
def tabEnd2 : List (UInt8 × List Item) :=
  [(coldOpcBe16, [.ins (ror16imm r12 8), .ins (movzx16_64 r12 r12)]), (coldOpcBe32, [.ins (bswap32 r12)]),
   (coldOpcBe64, [.ins (bswap64 r12)])]
def tabLd (av tl : UInt32) : List (UInt8 × List Item) :=
  [(coldOpcLdx1, ldxItems .b1 av tl), (coldOpcLdx2, ldxItems .b2 av tl), (coldOpcLdx4, ldxItems .b4 av tl),
   (coldOpcLdx8, ldxItems .b8 av tl)]
def tabSt (av ts : UInt32) : List (UInt8 × List Item) :=
  [(coldOpcSt1, stItems .b1 av ts), (coldOpcSt2, stItems .b2 av ts), (coldOpcSt4, stItems .b4 av ts),
   (coldOpcSt8, stItems .b8 av ts)]

def memL (n c : Nat) (loop store next avL avS tl ts : UInt32) : List L :=
  casesL n next c tabMemA ++ casesL n loop (c + 1) tabMemB ++ casesL n store (c + 2) tabEnd1 ++
    casesL n next (c + 4) [(coldOpcLe64, [])] ++ casesL n store (c + 5) tabEnd2 ++
    casesL n store (c + 8) (tabLd avL tl) ++ casesL n next (c + 12) (tabSt avS ts)

/-- The store body as the emitter writes it, before its two short branches are patched. -/
def stCall (ts : UInt32) (op : X64AluOp) (call : Bool) (b : CodeBuf) : CodeBuf :=
  let b := emitAlu64ri32 b .cmp r8 1
  let off := b.bytes.size
  let b := emitJccRel8 b .be 0
  let b := emitAlu64rr b op x64Cu r9
  let after := b.bytes.size
  let d : Int := (after : Int) - ((off + 2 : Nat) : Int)
  let b := b.withBytes fun bytes => bytes.set! (off + 1) (Int8.ofInt d).toUInt8
  if call then emitCallFixup b ts else b

theorem stCall_emits (ts : UInt32) (op : X64AluOp) (hop : (alu64rr op x64Cu r9).length = 3) (call : Bool) (b : CodeBuf) :
    Emits b (stCall ts op call b) ([.ins (alu64ri32 .cmp r8 1), .ins (jccRel8 .be (Int8.ofInt ((3 : Nat) : Int))),
      .ins (alu64rr op x64Cu r9)] ++ (if call then [.rel [0xE8#8] ts] else [])) := by
  unfold stCall
  dsimp only
  have e1 : Emits b (emitAlu64ri32 b .cmp r8 1) [.ins (alu64ri32 .cmp r8 1)] := EN.out
  have s1 := e1.size
  generalize emitAlu64ri32 b .cmp r8 1 = b1 at e1 s1 ⊢
  have e2 : Emits b1 (emitAlu64rr (emitJccRel8 b1 .be 0) op x64Cu r9) [.ins [0x76#8, 0#8], .ins (alu64rr op x64Cu r9)] :=
    Emits.via (ys := [.ins [0x76#8, 0#8], .ins (alu64rr op x64Cu r9)]) (by eitems)
  have s2 := e2.size
  have hl : itemsLen [.ins [0x76#8, 0#8], .ins (alu64rr op x64Cu r9)] = 5 := by
    simp only [itemsLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Item.len, hop]; rfl
  rw [hl] at s2
  generalize emitAlu64rr (emitJccRel8 b1 .be 0) op x64Cu r9 = b2 at e2 s2 ⊢
  have hd : ((b2.bytes.size : Nat) : Int) - ((b1.bytes.size + 2 : Nat) : Int) = 3 := by omega
  rw [hd]
  have e3 := (e1.trans e2).patch8 (xs := [.ins (alu64ri32 .cmp r8 1)]) (o := 0x76#8) (z := 0#8) (v := 3#8)
    (pos := b1.bytes.size + 1) (by rw [s1])
  have hv : byteToU8 3#8 = (Int8.ofInt 3).toUInt8 := by decide
  rw [hv] at e3
  cases call with
  | false => exact e3
  | true => exact e3.trans (en_call _ ts).out

def ldBody (w : MemWidth) (av tl : UInt32) (b : CodeBuf) : CodeBuf :=
  let b := emitMov64rr b rax r13
  let b := emitAlu64rr b .add rax rbp
  let b := emitMov64rr b rdx rax
  let b := emitMov32ri b rcx w.bytes.toUInt32
  let b := emitMov32ri b r14 w.bytes.toUInt32
  let b := stCall tl .add true b
  let b := stCall tl .sub false b
  let b := emitTest64rr b rax rax
  let b := emitJccFixup b .e av
  match w with
  | .b1 => emitMovzx8rm b r12 rax 0
  | .b2 => emitMovzx16rm b r12 rax 0
  | .b4 => emitMov32rm b r12 rax 0
  | .b8 => emitMov64rm b r12 rax 0

instance em_ld (w : MemWidth) (av tl : UInt32) (b : CodeBuf) : Em b (ldBody w av tl b) (ldxItems w av tl) := by
  refine ⟨?_⟩
  unfold ldBody
  dsimp only
  have h0 : Emits b (emitMov32ri (emitMov32ri (emitMov64rr (emitAlu64rr (emitMov64rr b rax r13) .add rax rbp) rdx rax)
    rcx w.bytes.toUInt32) r14 w.bytes.toUInt32) _ := Em.out
  have h1 := (h0.trans (stCall_emits tl .add rfl true _)).trans (stCall_emits tl .sub rfl false _)
  generalize stCall tl .sub false _ = c at h1 ⊢
  cases w <;> exact h1.trans Em.out

def stBody (w : MemWidth) (av ts : UInt32) (b : CodeBuf) : CodeBuf :=
  let b := emitMov64rr b rax r12
  let b := emitAlu64rr b .add rax rbp
  let b := emitMov64rr b rdx rax
  let b := emitMov32ri b rcx w.bytes.toUInt32
  let b := emitMov32ri b r14 w.bytes.toUInt32
  let b := stCall ts .sub false (stCall ts .add true b)
  let b := emitTest64rr b rax rax
  let b := emitJccFixup b .e av
  match w with
  | .b1 => emitMov8mr b rax 0 r13
  | .b2 => emitMov16mr b rax 0 r13
  | .b4 => emitMov32mr b rax 0 r13
  | .b8 => emitMov64mr b rax 0 r13

instance em_st (w : MemWidth) (av ts : UInt32) (b : CodeBuf) : Em b (stBody w av ts b) (stItems w av ts) := by
  refine ⟨?_⟩
  unfold stBody
  dsimp only
  have h0 : Emits b (emitMov32ri (emitMov32ri (emitMov64rr (emitAlu64rr (emitMov64rr b rax r12) .add rax rbp) rdx rax)
    rcx w.bytes.toUInt32) r14 w.bytes.toUInt32) _ := Em.out
  have h1 := (h0.trans (stCall_emits ts .add rfl true _)).trans (stCall_emits ts .sub rfl false _)
  generalize stCall ts .sub false _ = c at h1 ⊢
  cases w <;> exact h1.trans Em.out

/-! ### Control transfers of a mid-block entry -/

/-- The conditions tested by `cmp r12, r13`. -/
def condTab (w32 : Bool) (taken : UInt32) : List (UInt8 × List Item) :=
  (3, [.ins (if w32 then test32rr r12 r13 else test64rr r12 r13), jc .ne taken]) ::
  ([(0, X64Cond.e), (1, .a), (2, .ae), (4, .ne), (5, .g), (6, .ge), (7, .b), (8, .be), (9, .l), (10, .le)].map
    fun x : UInt8 × X64Cond => (x.1, [.ins (if w32 then alu32rr .cmp r12 r13 else alu64rr .cmp r12 r13), jc x.2 taken]))

def jccHead : List Item := [.ins (mov32rr rax rcx), .ins (test32ri32 r10 0x80), .ins (cmovcc64rr .ne rax r14)]

def jccL (n c : Nat) (w32 : Bool) (taken nottaken : UInt32) : List L :=
  jccHead.map .i ++ casesL n nottaken c (condTab w32 taken) ++ [.i (jm nottaken)]

/-- A conditional branch as a case of the dispatch. -/
def jccCaseL (n c : Nat) (tag : UInt8) (w32 : Bool) (taken nottaken : UInt32) : List L :=
  [.al, .i (.ins (alu32ri32 .cmp rax (Int32.ofInt tag.toNat))), .i (jc .ne (lid n c))] ++
    jccL n (c + 1) w32 taken nottaken ++ [.lab c]

/-- The largest call depth that may still call. -/
def maxDepth (mc : X64ColdMidConfig) : Int32 := Int32.ofInt (if mc.cfg.maxCallDepth > 0 then mc.cfg.maxCallDepth - 1 else 0)

def callImmItems (bias : Nat) (mc : X64ColdMidConfig) (empty depth : UInt32) : List Item :=
  [.ins (immInsn rdx mc.numSlots.toUInt64), .ins (alu64rr .cmp r14 rdx), jc .ae empty,
   .ins (mov64rm rax rsp (frameOffCallDepth + 8)), .ins (alu64ri32 .cmp rax (maxDepth mc)), jc .ae depth,
   .ins (lea64Disp rax rsi 1), .ins (mov64mr rsp (frameOffWin0Spill + 8) rax),
   .ins (mov64mr rsp (frameOffWin1Spill + 8) r14)] ++ reloadItems bias ++ [.ins (alu64ri32 .add rsp 8)]

def callSysItems (bias : Nat) (tramp : UInt32) : List Item :=
  [.ins (lea64Disp rax rsi 1), .ins (mov64mr rsp (frameOffWin0Spill + 8) rax), .ins (mov32rr rax r14),
   .ins (mov32rr rcx rsi)] ++ reloadItems bias ++ [.ins (alu64ri32 .add rsp 8), .rel [0xE8#8] tramp,
   .ins (mov64rm rdx rsp frameOffWin0Spill)]

def callRegItems (bias : Nat) (mc : X64ColdMidConfig) (depth inv : UInt32) : List Item :=
  [.ins (mov64rm rax rsp (frameOffCallDepth + 8)), .ins (alu64ri32 .cmp rax (maxDepth mc)), jc .ae depth,
   .ins (mov64rr rax r12), .ins (immInsn rdx mc.cfg.textVaddr), .ins (alu64rr .sub rax rdx), jc .b inv,
   .ins (shift64imm .shr rax 3), .ins (immInsn rdx mc.numSlots.toUInt64), .ins (alu64rr .cmp rax rdx), jc .ae inv,
   .ins (lea64Disp rdx rsi 1), .ins (mov64mr rsp (frameOffWin0Spill + 8) rdx),
   .ins (mov64mr rsp (frameOffWin1Spill + 8) rax)] ++ reloadItems bias ++ [.ins (alu64ri32 .add rsp 8)]

/-- `exit`: at depth 0 the run is over, else the reloaded state unwinds 112B and returns to its caller. -/
def exitCaseL (n c bias : Nat) (top : UInt32) : List L :=
  [.al, .i (.ins (alu32ri32 .cmp rax (Int32.ofInt coldOpcExit.toNat))), .i (jc .ne (lid n c)),
   .i (.ins (mov64rm rax rsp (frameOffCallDepth + 8))), .i (.ins (test64rr rax rax)), .i (jc .e top)] ++
  (reloadItems bias).map .i ++ [.i (.ins (alu64ri32 .add rsp 8))] ++ exitFullItems.map .i ++ [.lab c]

def sysN (mc : X64ColdMidConfig) : Nat := if mc.hasSyscalls then 1 else 0

def midL (n c bias : Nat) (mc : X64ColdMidConfig) (taken nottaken docall hot top empty depth inv : UInt32) : List L :=
  casesL n empty c [(coldOpcEmpty, [])] ++ casesL n taken (c + 1) [(coldOpcJa, [])] ++
    jccCaseL n (c + 2) coldOpcJcc64 false taken nottaken ++ jccCaseL n (c + 14) coldOpcJcc32 true taken nottaken ++
    casesL n docall (c + 26) [(coldOpcCallImm, callImmItems bias mc empty depth)] ++
    (if mc.hasSyscalls then casesL n hot (c + 27) [(coldOpcCallSys, callSysItems bias mc.syscallTrampTgt)] else []) ++
    casesL n docall (c + 27 + sysN mc) [(coldOpcCallReg, callRegItems bias mc depth inv)] ++
    exitCaseL n (c + 28 + sysN mc) bias top

/-! ### Around the dispatch -/

/-- Spill the guest registers and set up the stepper's own. -/
def spillItems (pool : UInt32) : List Item :=
  [.ins (Trjitt.Emit.X64Encoder.push64 rax), .ins (mov64rm rax rsp (frameOffCtx + 16)), .ins (mov64mr rax 0 rbx),
   .ins (mov64mr rax 8 rdi), .ins (mov64mr rax 16 rsi), .ins (mov64mr rax 24 r8), .ins (mov64mr rax 32 r9),
   .ins (mov64mr rax 40 r10), .ins (mov64mr rax 48 r11), .ins (mov64mr rax 56 r12), .ins (mov64mr rax 64 r13),
   .ins (mov64mr rax 72 r14), .ins (mov64rm r8 rsp (frameOffGuestR10 + 16)), .ins (mov64mr rax 80 r8),
   .ins (mov64rr rbx rax), .ins (Trjitt.Emit.X64Encoder.pop64 rdi), .rel [0x48#8, 0x8D#8, 0x05#8] pool,
   .ins (alu64rr .add rdi rax), .ins (mov64rr rsi rdx), .ins (mov64rr r9 rcx), .ins (mov64rm r8 rsp 0)]

/-- Mid-block entries hold a word address, the others an offset into the reference stream. -/
def entryItems (n dict : Nat) : List Item :=
  [.ins (mov64rr rdx rdi), .ins (alu64ri32 .cmp r8 1), jc .e (lid n 26), .ins (mov32ri rax dict.toUInt32),
   .ins (alu64rr .add rdi rax)]

/-- Read a 16-bit reference, or the escape and a 32-bit one. -/
def fetchItems (n : Nat) : List Item :=
  [.ins (movzx16rm rax rdi 0), .ins (alu64ri32 .add rdi 2), .ins (alu32ri32 .cmp rax 65535), jc .ne (lid n 27),
   .ins (mov32rm rax rdi 0), .ins (alu64ri32 .add rdi 4)]

def indexItems (pool : UInt32) : List Item :=
  [.rel [0x48#8, 0x8D#8, 0x15#8] pool, .ins (lea64Sib rdx rdx rax ⟨3, by decide⟩ 0)]

def meterItems (n : Nat) (mid : Bool) : List Item :=
  [.ins (movzx8rm r10 rdx 0), .ins (alu64ri32 .cmp r8 1), jc .a (lid n 2), .ins (test64rr x64Cu x64Cu),
   jc .le (lid n 10), .ins (test32rr r10 r10), jc .ne (lid n 1)] ++
  (if mid then [.ins (test64rr r8 r8), jc .e (lid n 10), jm (lid n 17)] else [jm (lid n 10)])

def chargeItems (n : Nat) : List Item := [.ins (alu64ri32 .sub x64Cu 1), jm (lid n 3)]

def deoptItems (n : Nat) : List Item := [.ins (test32rr r10 r10), jc .e (lid n 9), .ins (alu64ri32 .sub r9 1)]

def decodeItems (n : Nat) : List Item :=
  [.ins (movzx8rm r11 rdx 1), .ins (mov32rr rcx r11), .ins (alu32ri32 .and r11 0x0F), .ins (shift32imm .shr rcx 4),
   .ins (movzx16rm rax rdx 2), .ins (movsx16_64 rbp rax), .ins (mov32rm r14 rdx 4),
   .ins (mov64rmSib r12 rbx r11 ⟨3, by decide⟩ 0), .ins (test32ri32 r10 0x80), jc .e (lid n 4),
   .ins (mov64rmSib r13 rbx rcx ⟨3, by decide⟩ 0), jm (lid n 5)]

def headL (n : Nat) (pool : UInt32) (dict : Nat) (mid : Bool) : List L :=
  List.replicate 29 .al ++ (spillItems pool).map .i ++ (entryItems n dict).map .i ++
    [.lab 0] ++ (fetchItems n).map .i ++ [.lab 27] ++ (indexItems pool).map .i ++ [.lab 26] ++
    (meterItems n mid).map .i ++ [.lab 1] ++ (chargeItems n).map .i ++ [.lab 2] ++ (deoptItems n).map .i ++
    [.lab 3] ++ (decodeItems n).map .i ++ [.lab 4, .i (.ins (movsxd r13 r14)), .lab 5,
      .i (.ins (mov32rr rax r10)), .i (.ins (alu32ri32 .and rax 0x3F))]

/-- Sign extension, store-back and the step to the next slot. -/
def nextL (n : Nat) (mid : Bool) : List L :=
  [.i (jm (lid n 10)), .lab 6, .i (.ins (test32ri32 r10 0x40)), .i (jc .e (lid n 7)), .i (.ins (movsxd r12 r12)), .lab 7,
   .i (.ins (lea64Sib rdx rbx r11 ⟨3, by decide⟩ 0)), .i (.ins (mov64mr rdx 0 r12)), .lab 8,
   .i (.ins (alu64ri32 .add rsi 1)), .lab 28] ++
  (if mid then [.i (.ins (alu64ri32 .cmp r8 1)), .i (jc .e (lid n 17))] else []) ++ [.i (jm (lid n 0))]

/-- Leave for the epilogue: halt pc, exit code, reload, drop the mode word. -/
def leaveItems (bias : Nat) (epi : UInt32) (ec : UInt32) : List Item :=
  [.ins (mov64rr rcx rsi), .ins (mov32ri rax ec)] ++ reloadItems bias ++ [.ins (alu64ri32 .add rsp 8), jm epi]

/-- Return the refund in deopt mode. -/
def refundL (n k : Nat) : List L :=
  [.i (.ins (alu64ri32 .cmp r8 1)), .i (jc .be (lid n k)), .i (.ins (alu64rr .add x64Cu r9)), .lab k]

def haltL (n c bias : Nat) (epi : UInt32) : List L :=
  [.lab 9] ++ (reloadItems bias).map .i ++ [.i (.ins Trjitt.Emit.X64Encoder.ret), .lab 10] ++
    (leaveItems bias epi ExitCode.outOfCompute.toUInt32).map .i ++
  [.lab 11, .i (.ins (mov32ri rax faultKindDivZero.toUInt32)), .i (jm (lid n 13)), .lab 12,
   .i (.ins (mov32ri rax faultKindDivOverflow.toUInt32)), .lab 13, .al, .i (.ins (mov32mr rbx ctxOffFaultKind rax)),
   .i (.ins (mov32mi rbx ctxOffFaultLen 0))] ++ refundL n c ++
    (leaveItems bias epi ExitCode.divByZeroOrOverflow.toUInt32).map .i ++
  [.lab 14, .i (.ins (mov32ri rax faultKindLoadAv.toUInt32)), .i (jm (lid n 16)), .lab 15,
   .i (.ins (mov32ri rax faultKindStoreAv.toUInt32)), .lab 16, .al, .i (.ins (mov64mr rbx ctxOffFaultVaddr rdx)),
   .i (.ins (mov32mr rbx ctxOffFaultLen r14)), .i (.ins (mov32mr rbx ctxOffFaultKind rax))] ++ refundL n (c + 1) ++
    (leaveItems bias epi ExitCode.accessViolation.toUInt32).map .i

/-! ### The tails of a mid-block entry -/

/-- Go on at slot `rsi`: past the last slot, in the stepper, or in compiled code. -/
def jumpL (n c bias : Nat) (pool : UInt32) (mc : X64ColdMidConfig) : List L :=
  [.lab 18, .i (.ins (alu64ri32 .add rsi 1)), .i (.ins (alu64rr .add rsi rbp)), .i (jm (lid n 17)), .lab 19,
   .i (.ins (alu64ri32 .add rsi 1)), .lab 17, .al, .al, .i (.ins (immInsn rax mc.numSlots.toUInt64)),
   .i (.ins (alu64rr .cmp rsi rax)), .i (jc .b (lid n c)), .i (.ins (test64rr x64Cu x64Cu)), .i (jc .le (lid n 10))] ++
  (reloadItems bias).map .i ++ [.i (.ins (alu64ri32 .add rsp 8)), .i (jm mc.overrunStubTgt), .lab c] ++
  (lookupItems mc.pcTableTgt rsi).map .i ++
  [.i (.ins (test32rr rax rax)), .i (jc .s (lid n (c + 1))), .i (.ins (alu32ri32 .and rax 0x3FFFFFFF)),
   .i (.ins (shift64imm .shl rax 3)), .i (.rel [0x48#8, 0x8D#8, 0x15#8] pool), .i (.ins (alu64rr .add rdx rax)),
   .i (jm (lid n 26)), .lab (c + 1), .i (.ins (movsxd rax rax)), .i (.ins (alu64rr .add rax rcx))] ++
  (reloadItems bias).map .i ++ [.i (.ins (alu64ri32 .add rsp 8)), .i (.ins (jmpReg rax))]

/-- The call out of a mid-block entry, and the dispatch on its return slot in `rdx`. -/
def dispatchL (n c : Nat) (epi : UInt32) (mc : X64ColdMidConfig) : List L :=
  [.lab 20, .i (.ins (mov64rm rdx rsp frameOffWin1Spill)), .i (.ins (mov64rm rax rsp frameOffCallDepth))] ++
  (indirectFrameItems (x64CallFrameStep mc.ver mc.cfg) ++ (lookupItems mc.pcTableTgt ++
    (dispatchItems mc.coldMidTgt ++ popItems .indirect))).map .i ++
  [.i (.ins (mov64rm rdx rsp frameOffWin0Spill)), .lab 21, .al, .al, .al,
   .i (.ins (immInsn rax mc.numSlots.toUInt64)), .i (.ins (alu64rr .cmp rdx rax)), .i (jc .b (lid n c)),
   .i (.ins (test64rr x64Cu x64Cu)), .i (jc .le (lid n (c + 1))), .i (jm mc.overrunStubTgt), .lab (c + 1),
   .i (.ins (mov64rr rcx rdx)), .i (.ins (mov32ri rax ExitCode.outOfCompute.toUInt32)), .i (jm epi), .lab c] ++
  (lookupItems mc.pcTableTgt).map .i ++
  [.i (.ins (test32rr rax rax)), .i (jc .s (lid n (c + 2))), .i (.ins (alu32ri32 .and rax 0x3FFFFFFF)),
   .i (.ins (shift64imm .shl rax 3)), .i (.ins (mov32ri rcx 1)), .i (.ins (Trjitt.Emit.X64Encoder.push64 rcx)),
   .i (.ins (alu32rr .xor rcx rcx)), .i (jm mc.coldStepCoreTgt), .lab (c + 2), .i (.ins (movsxd rax rax)),
   .i (.ins (alu64rr .add rax rcx)), .i (.ins (jmpReg rax))]

/-- A trap that reports `kind` and no address. -/
def trapItems (bias : Nat) (epi kind ec : UInt32) : List Item :=
  [.ins (mov32mi rbx ctxOffFaultKind kind), .ins (mov32mi rbx ctxOffFaultLen 0)] ++ leaveItems bias epi ec

def midHaltL (bias : Nat) (epi : UInt32) : List L :=
  [.lab 22, .i (.ins (mov64rr rcx rsi)), .i (.ins (alu32rr .xor rax rax))] ++ (reloadItems bias).map .i ++
  [.i (.ins (alu64ri32 .add rsp 8)), .i (jm epi), .lab 23] ++
  (trapItems bias epi faultKindUnsupported.toUInt32 ExitCode.invalidCallTarget.toUInt32).map .i ++ [.lab 24] ++
  (trapItems bias epi 0 ExitCode.callDepthExceeded.toUInt32).map .i ++ [.lab 25] ++
  (trapItems bias epi 0 ExitCode.invalidCallTarget.toUInt32).map .i

/-! ### The whole stepper -/

/-- First id behind the dispatch cases. -/
def midEnd : Option X64ColdMidConfig → Nat
  | none => 86
  | some mc => 115 + sysN mc

def coreL (n : Nat) (pool tl ts epi : UInt32) (mid : Option X64ColdMidConfig) (dict bias : Nat) : List L :=
  headL n pool dict mid.isSome ++ alu64L n 29 (lid n 7) (lid n 11) (lid n 12) ++
    alu32L n 52 (lid n 6) (lid n 11) (lid n 12) ++
    memL n 70 (lid n 28) (lid n 7) (lid n 8) (lid n 14) (lid n 15) tl ts ++
    (match mid with
     | none => []
     | some mc => midL n 86 bias mc (lid n 18) (lid n 19) (lid n 20) (lid n 21) (lid n 22) (lid n 23) (lid n 24)
         (lid n 25)) ++
    nextL n mid.isSome ++ haltL n (midEnd mid) bias epi ++
    (match mid with
     | none => []
     | some mc => jumpL n (midEnd mid + 2) bias pool mc ++ dispatchL n (midEnd mid + 4) epi mc ++ midHaltL bias epi)

end Trjitt.Backend.X64ColdSim
