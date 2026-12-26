import Trjitt.Backend.X64XmmProofs

/-!
# Byte layout of the store slow-path translate helper

`emitX64TranslateHelper ver cfg true b (some refTgt)` appends a fixed byte string to any prefix
`b`, records one `rel32` fixup for its call to the window-table refresh helper, and leaves
`pcOffs` alone (`storeHelper_eq`). The string is `storeHelperBytes`.

`StoreHelperAt buf off disp` places that string at offset `off` of a final image `buf`, with the
four fixup bytes holding the resolved displacement `disp`. From it and `CodeBuf.LoadedX64`,
`StoreHelperAt.bytesAt` gives the `BytesAt` fact for any instruction encoding found in the
string, and the `*Code` structures list every instruction of the helper block by block.
`StoreHelperAt.of_applyX64Rel32Fixups` derives the placement from the emission.
-/

namespace Trjitt.Backend.X64StoreFaultLayout

open ZellicX86
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.X64Encoder
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64XmmProofs Trjitt.Backend.X64Proofs Trjitt.Backend.X64IsaLemmas
open Trjitt.Emit.X64Stepper

/-! ## 1. Kernel evaluation of byte lists -/

section Eval
open Lean Meta Simp

/-- Value of a `Nat` term, by kernel weak-head reduction. -/
partial def evalNatK (env : Environment) (lctx : LocalContext) (e : Expr) : Option Nat :=
  match Kernel.whnf env lctx e with
  | .ok (.lit (.natVal n)) => some n
  | .ok e' =>
    if e'.isConstOf ``Nat.zero then some 0
    else if e'.isAppOfArity ``Nat.succ 1 then (evalNatK env lctx e'.appArg!).map (· + 1)
    else none
  | .error _ => none

/-- Elements of a `List UInt8` term whose spine reduces to a list, by kernel weak-head
    reduction. An element that has a value becomes its literal; any other is kept as it is. -/
partial def evalByteListK (env : Environment) (lctx : LocalContext) (e : Expr)
    (acc : Array Expr) : Option (Array Expr) :=
  match Kernel.whnf env lctx e with
  | .error _ => none
  | .ok e' =>
    if e'.isAppOfArity ``List.nil 1 then some acc
    else if e'.isAppOfArity ``List.cons 3 then
      let h := e'.getArg! 1
      let h' := match evalNatK env lctx (mkApp (mkConst ``UInt8.toNat) h) with
        | some n => toExpr n.toUInt8
        | none => h
      evalByteListK env lctx (e'.getArg! 2) (acc.push h')
    else none

def groundExpr (e : Expr) : Bool := !e.hasMVar && !e.hasLooseBVars

/-- Replace a `List UInt8` term by the list of its elements; the kernel checks the step by
    `Eq.refl`. -/
def evalByteListSimproc : Simproc := fun e => do
  unless groundExpr e do return .continue
  let some bs := evalByteListK (← getEnv) (← getLCtx) e #[] | return .continue
  let lit ← mkListLit (mkConst ``UInt8) bs.toList
  if lit == e then return .continue
  let prf ← mkExpectedTypeHint (← mkEqRefl lit) (← mkEq e lit)
  return .done { expr := lit, proof? := some prf }

/-- Replace a `Nat` term by its literal; the kernel checks the step by `Eq.refl`. -/
def evalNatSimproc : Simproc := fun e => do
  unless groundExpr e do return .continue
  let some n := evalNatK (← getEnv) (← getLCtx) e | return .continue
  let lit := toExpr n
  if lit == e then return .continue
  let prf ← mkExpectedTypeHint (← mkEqRefl lit) (← mkEq e lit)
  return .done { expr := lit, proof? := some prf }

end Eval

/-- Little-endian 32-bit overwrite at index `j` of a byte list. -/
def setLE32 (L : List UInt8) (j : Nat) (w : UInt32) : List UInt8 :=
  (((L.set j w.toUInt8).set (j + 1) (w >>> 8).toUInt8).set (j + 2) (w >>> 16).toUInt8).set
    (j + 3) (w >>> 24).toUInt8

simproc_decl evalMapBytes (List.map byteToU8 _) := evalByteListSimproc
simproc_decl evalAppendBytes ((_ : List UInt8) ++ _) := evalByteListSimproc
simproc_decl evalSetBytes (List.set (α := UInt8) _ _ _) := evalByteListSimproc
simproc_decl evalSetLE32 (setLE32 _ _ _) := evalByteListSimproc
simproc_decl evalLengthBytes (List.length (α := UInt8) _) := evalNatSimproc

/-! ## 2. `pushBytes` under `set!` and `patchRel32At` -/

theorem pushBytes_toList (buf : ByteArray) (L : List UInt8) :
    (CodeBuf.pushBytes buf L).data.toList = buf.data.toList ++ L := by
  induction L generalizing buf with
  | nil => simp [CodeBuf.pushBytes]
  | cons x xs ih => simp [CodeBuf.pushBytes, ih, ByteArray.push]

theorem pushBytes_pushBytes (buf : ByteArray) (xs ys : List UInt8) :
    CodeBuf.pushBytes (CodeBuf.pushBytes buf xs) ys = CodeBuf.pushBytes buf (xs ++ ys) :=
  (CodeBuf.pushBytes_append buf xs ys).symm

theorem set!_pushBytes (buf : ByteArray) (L : List UInt8) (j : Nat) (v : UInt8) :
    (CodeBuf.pushBytes buf L).set! (buf.size + j) v = CodeBuf.pushBytes buf (L.set j v) := by
  apply ByteArray.ext
  apply Array.ext'
  show ((CodeBuf.pushBytes buf L).data.setIfInBounds (buf.size + j) v).toList = _
  rw [Array.toList_setIfInBounds, pushBytes_toList, pushBytes_toList]
  show (buf.data.toList ++ L).set (buf.data.toList.length + j) v = _
  rw [List.set_append_right _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem patchRel32At_pushBytes (buf : ByteArray) (L : List UInt8) (j t : Nat) :
    patchRel32At (CodeBuf.pushBytes buf L) (buf.size + j) (buf.size + t) =
      CodeBuf.pushBytes buf
        (setLE32 L j (Int32.ofInt ((t : Int) - ((j + 4 : Nat) : Int))).toUInt32) := by
  have hd : ((buf.size + t : Nat) : Int) - ((buf.size + j + 4 : Nat) : Int) =
      (t : Int) - ((j + 4 : Nat) : Int) := by omega
  unfold patchRel32At CodeBuf.patchI32LE CodeBuf.patchU32LE setLE32
  rw [hd]
  simp only [Nat.add_assoc, set!_pushBytes]

theorem patchRel32At_pushBytes_base (buf : ByteArray) (L : List UInt8) (j : Nat) :
    patchRel32At (CodeBuf.pushBytes buf L) (buf.size + j) buf.size =
      CodeBuf.pushBytes buf
        (setLE32 L j (Int32.ofInt ((0 : Int) - ((j + 4 : Nat) : Int))).toUInt32) := by
  have h := patchRel32At_pushBytes buf L j 0
  simpa using h

theorem natCast_add_sub (a t j : Nat) :
    ((a + t : Nat) : Int) - ((a + j : Nat) : Int) = (t : Int) - (j : Int) := by omega

/-! ## 3. Each emitter as a buffer triple -/

theorem mk_of_bytes {b b' : CodeBuf} {B : ByteArray} (hb : b'.bytes = B)
    (hp : b'.pcOffs = b.pcOffs) (hf : b'.fixupData = b.fixupData) :
    b' = ⟨B, b.pcOffs, b.fixupData⟩ := by
  cases b'; cases b; simp only at hb hp hf; subst hb; subst hp; subst hf; rfl

theorem emitMov32rm_bytes (b : CodeBuf) (dst base : X64Reg) (disp : Int32) :
    (emitMov32rm b dst base disp).bytes =
      CodeBuf.pushBytes b.bytes ((mov32rm dst base disp).map byteToU8) := by
  simp only [emitMov32rm, mov32rm, pushRexOpt_eq, pushMemRM_eq, ← pushByteList_eq_pushBytes,
    pushByteList_append, pushByteList, byteToU8]; rfl

theorem emitMov32mr_bytes (b : CodeBuf) (base : X64Reg) (disp : Int32) (src : X64Reg) :
    (emitMov32mr b base disp src).bytes =
      CodeBuf.pushBytes b.bytes ((mov32mr base disp src).map byteToU8) := by
  simp only [emitMov32mr, mov32mr, pushRexOpt_eq, pushMemRM_eq, ← pushByteList_eq_pushBytes,
    pushByteList_append, pushByteList, byteToU8]; rfl

theorem emitMov32mi_bytes (b : CodeBuf) (base : X64Reg) (disp : Int32) (imm : UInt32) :
    (emitMov32mi b base disp imm).bytes =
      CodeBuf.pushBytes b.bytes ((mov32mi base disp imm).map byteToU8) := by
  simp only [emitMov32mi, mov32mi, pushRexOpt_eq, pushMemRM_eq, pushLe32_eq,
    ← pushByteList_eq_pushBytes, pushByteList_append, pushByteList, byteToU8]; rfl

theorem emitTest32rr_bytes (b : CodeBuf) (x y : X64Reg) :
    (emitTest32rr b x y).bytes = CodeBuf.pushBytes b.bytes ((test32rr x y).map byteToU8) := by
  simp only [emitTest32rr, test32rr, pushRexOpt_eq, ← pushByteList_eq_pushBytes,
    pushByteList_append, pushByteList, byteToU8]; rfl

/-- `emitCallFixup` appends `E8` and four zero bytes, and records the fixup one byte in. -/
theorem emitCallFixup_eq (b : CodeBuf) (t : UInt32) :
    emitCallFixup b t =
      ⟨CodeBuf.pushBytes b.bytes [0xE8, 0, 0, 0, 0], b.pcOffs,
        CodeBuf.pushFixup b.fixupData (b.bytes.size + 1).toUInt32 t fixupKindRel32⟩ := by
  cases b
  simp only [emitCallFixup, CodeBuf.emitU8, CodeBuf.emitRel32Fixup, CodeBuf.emitU32LE,
    CodeBuf.appendWord_eq_pushWord, ByteArray.size_push]
  rfl

theorem emitPush64_eq (b : CodeBuf) (r : X64Reg) :
    emitPush64 b r =
      ⟨CodeBuf.pushBytes b.bytes ((Trjitt.Emit.X64Encoder.push64 r).map byteToU8), b.pcOffs, b.fixupData⟩ :=
  mk_of_bytes (emitPush64_bytes b r) (by cases b; rfl) (by cases b; rfl)

theorem emitPop64_eq (b : CodeBuf) (r : X64Reg) :
    emitPop64 b r =
      ⟨CodeBuf.pushBytes b.bytes ((Trjitt.Emit.X64Encoder.pop64 r).map byteToU8), b.pcOffs, b.fixupData⟩ :=
  mk_of_bytes (emitPop64_bytes b r) (by cases b; rfl) (by cases b; rfl)

theorem emitTest64rr_eq (b : CodeBuf) (x y : X64Reg) :
    emitTest64rr b x y =
      ⟨CodeBuf.pushBytes b.bytes ((test64rr x y).map byteToU8), b.pcOffs, b.fixupData⟩ :=
  mk_of_bytes (emitTest64rr_bytes b x y) (by cases b; rfl) (by cases b; rfl)

theorem emitTest32rr_eq (b : CodeBuf) (x y : X64Reg) :
    emitTest32rr b x y =
      ⟨CodeBuf.pushBytes b.bytes ((test32rr x y).map byteToU8), b.pcOffs, b.fixupData⟩ :=
  mk_of_bytes (emitTest32rr_bytes b x y) (by cases b; rfl) (by cases b; rfl)

theorem emitJccRel8_eq (b : CodeBuf) (cc : X64Cond) (off : Int8) :
    emitJccRel8 b cc off =
      ⟨CodeBuf.pushBytes b.bytes ((jccRel8 cc off).map byteToU8), b.pcOffs, b.fixupData⟩ :=
  mk_of_bytes (emitJccRel8_bytes b cc off) (by cases b; rfl) (by cases b; rfl)

theorem emitJccRel32_eq (b : CodeBuf) (cc : X64Cond) (off : Int32) :
    emitJccRel32 b cc off =
      ⟨CodeBuf.pushBytes b.bytes ((jccRel32 cc off).map byteToU8), b.pcOffs, b.fixupData⟩ :=
  mk_of_bytes (emitJccRel32_bytes b cc off) (by cases b; rfl) (by cases b; rfl)

theorem emitJmpRel32_eq (b : CodeBuf) (off : Int32) :
    emitJmpRel32 b off =
      ⟨CodeBuf.pushBytes b.bytes ((jmpRel32 off).map byteToU8), b.pcOffs, b.fixupData⟩ :=
  mk_of_bytes (emitJmpRel32_bytes b off) (by cases b; rfl) (by cases b; rfl)

theorem emitLea64Disp_eq (b : CodeBuf) (dst base : X64Reg) (disp : Int32) :
    emitLea64Disp b dst base disp =
      ⟨CodeBuf.pushBytes b.bytes ((lea64Disp dst base disp).map byteToU8), b.pcOffs, b.fixupData⟩ :=
  mk_of_bytes (emitLea64Disp_bytes b dst base disp) (by cases b; rfl) (by cases b; rfl)

theorem emitAlu64rr_eq (b : CodeBuf) (op : X64AluOp) (dst src : X64Reg) :
    emitAlu64rr b op dst src =
      ⟨CodeBuf.pushBytes b.bytes ((alu64rr op dst src).map byteToU8), b.pcOffs, b.fixupData⟩ :=
  mk_of_bytes (emitAlu64rr_bytes b op dst src) (by cases b; rfl) (by cases b; rfl)

theorem emitAlu32rr_eq (b : CodeBuf) (op : X64AluOp) (dst src : X64Reg) :
    emitAlu32rr b op dst src =
      ⟨CodeBuf.pushBytes b.bytes ((alu32rr op dst src).map byteToU8), b.pcOffs, b.fixupData⟩ :=
  mk_of_bytes (emitAlu32rr_bytes b op dst src) (by cases b; rfl) (by cases b; rfl)

theorem emitAlu64ri32_eq (b : CodeBuf) (op : X64AluOp) (dst : X64Reg) (imm : Int32) :
    emitAlu64ri32 b op dst imm =
      ⟨CodeBuf.pushBytes b.bytes ((alu64ri32 op dst imm).map byteToU8), b.pcOffs, b.fixupData⟩ :=
  mk_of_bytes (emitAlu64ri32_bytes b op dst imm) (by cases b; rfl) (by cases b; rfl)

theorem emitAlu32ri32_eq (b : CodeBuf) (op : X64AluOp) (dst : X64Reg) (imm : Int32) :
    emitAlu32ri32 b op dst imm =
      ⟨CodeBuf.pushBytes b.bytes ((alu32ri32 op dst imm).map byteToU8), b.pcOffs, b.fixupData⟩ :=
  mk_of_bytes (emitAlu32ri32_bytes b op dst imm) (by cases b; rfl) (by cases b; rfl)

theorem emitTest64ri32_eq (b : CodeBuf) (x : X64Reg) (imm : Int32) :
    emitTest64ri32 b x imm =
      ⟨CodeBuf.pushBytes b.bytes ((test64ri32 x imm).map byteToU8), b.pcOffs, b.fixupData⟩ :=
  mk_of_bytes (emitTest64ri32_bytes b x imm) (by cases b; rfl) (by cases b; rfl)

theorem emitRet_eq (b : CodeBuf) :
    emitRet b =
      ⟨CodeBuf.pushBytes b.bytes ((ret).map byteToU8), b.pcOffs, b.fixupData⟩ :=
  mk_of_bytes (emitRet_bytes b) (by cases b; rfl) (by cases b; rfl)

theorem emitMov64rm_eq (b : CodeBuf) (dst base : X64Reg) (disp : Int32) :
    emitMov64rm b dst base disp =
      ⟨CodeBuf.pushBytes b.bytes ((mov64rm dst base disp).map byteToU8), b.pcOffs, b.fixupData⟩ :=
  mk_of_bytes (emitMov64rm_bytes b dst base disp) (by cases b; rfl) (by cases b; rfl)

theorem emitMov32rm_eq (b : CodeBuf) (dst base : X64Reg) (disp : Int32) :
    emitMov32rm b dst base disp =
      ⟨CodeBuf.pushBytes b.bytes ((mov32rm dst base disp).map byteToU8), b.pcOffs, b.fixupData⟩ :=
  mk_of_bytes (emitMov32rm_bytes b dst base disp) (by cases b; rfl) (by cases b; rfl)

theorem emitMov64mr_eq (b : CodeBuf) (base : X64Reg) (disp : Int32) (src : X64Reg) :
    emitMov64mr b base disp src =
      ⟨CodeBuf.pushBytes b.bytes ((mov64mr base disp src).map byteToU8), b.pcOffs, b.fixupData⟩ :=
  mk_of_bytes (emitMov64mr_bytes b base disp src) (by cases b; rfl) (by cases b; rfl)

theorem emitMov32mr_eq (b : CodeBuf) (base : X64Reg) (disp : Int32) (src : X64Reg) :
    emitMov32mr b base disp src =
      ⟨CodeBuf.pushBytes b.bytes ((mov32mr base disp src).map byteToU8), b.pcOffs, b.fixupData⟩ :=
  mk_of_bytes (emitMov32mr_bytes b base disp src) (by cases b; rfl) (by cases b; rfl)

theorem emitMov32mi_eq (b : CodeBuf) (base : X64Reg) (disp : Int32) (imm : UInt32) :
    emitMov32mi b base disp imm =
      ⟨CodeBuf.pushBytes b.bytes ((mov32mi base disp imm).map byteToU8), b.pcOffs, b.fixupData⟩ :=
  mk_of_bytes (emitMov32mi_bytes b base disp imm) (by cases b; rfl) (by cases b; rfl)

theorem emitMov64rr_eq (b : CodeBuf) (dst src : X64Reg) :
    emitMov64rr b dst src =
      ⟨CodeBuf.pushBytes b.bytes ((mov64rr dst src).map byteToU8), b.pcOffs, b.fixupData⟩ :=
  mk_of_bytes (emitMov64rr_bytes b dst src) (by cases b; rfl) (by cases b; rfl)

theorem emitMov32rr_eq (b : CodeBuf) (dst src : X64Reg) :
    emitMov32rr b dst src =
      ⟨CodeBuf.pushBytes b.bytes ((mov32rr dst src).map byteToU8), b.pcOffs, b.fixupData⟩ :=
  mk_of_bytes (emitMov32rr_bytes b dst src) (by cases b; rfl) (by cases b; rfl)

theorem emitShift64imm_eq (b : CodeBuf) (op : X64ShiftOp) (dst : X64Reg) (imm : UInt8) :
    emitShift64imm b op dst imm =
      ⟨CodeBuf.pushBytes b.bytes ((shift64imm op dst imm).map byteToU8), b.pcOffs, b.fixupData⟩ :=
  mk_of_bytes (emitShift64imm_bytes b op dst imm) (by cases b; rfl) (by cases b; rfl)

theorem emitCmovcc64rr_eq (b : CodeBuf) (cc : X64Cond) (dst src : X64Reg) :
    emitCmovcc64rr b cc dst src =
      ⟨CodeBuf.pushBytes b.bytes ((cmovcc64rr cc dst src).map byteToU8), b.pcOffs, b.fixupData⟩ :=
  mk_of_bytes (emitCmovcc64rr_bytes b cc dst src) (by cases b; rfl) (by cases b; rfl)

theorem emitCallReg_eq (b : CodeBuf) (tgt : X64Reg) :
    emitCallReg b tgt =
      ⟨CodeBuf.pushBytes b.bytes ((callReg tgt).map byteToU8), b.pcOffs, b.fixupData⟩ :=
  mk_of_bytes (emitCallReg_bytes b tgt) (by cases b; rfl) (by cases b; rfl)

theorem emitMovqGprFromXmm_eq (b : CodeBuf) (gpr : X64Reg) (x : UInt8) (hx : x.toNat < 16) :
    emitMovqGprFromXmm b gpr x =
      ⟨CodeBuf.pushBytes b.bytes ((movqGprFromXmmBytes gpr ⟨x.toNat, hx⟩).map byteToU8), b.pcOffs,
        b.fixupData⟩ :=
  mk_of_bytes (emitMovqGprFromXmm_bytes b gpr x hx) (by cases b; rfl) (by cases b; rfl)

theorem emitMovqXmmFromGpr_eq (b : CodeBuf) (x : UInt8) (gpr : X64Reg) (hx : x.toNat < 16) :
    emitMovqXmmFromGpr b x gpr =
      ⟨CodeBuf.pushBytes b.bytes ((movqXmmFromGprBytes ⟨x.toNat, hx⟩ gpr).map byteToU8), b.pcOffs,
        b.fixupData⟩ :=
  mk_of_bytes (emitMovqXmmFromGpr_bytes b x gpr hx) (by cases b; rfl) (by cases b; rfl)

/-! ## 4. The store helper -/

/-- Unfold the helper and normalise every buffer to `pushBytes b.bytes <literal>`. -/
local macro "store_helper_norm " h:ident : tactic =>
  `(tactic| (
    unfold emitX64TranslateHelper
    simp only [
      emitPush64_eq, emitPop64_eq, emitTest64rr_eq, emitTest32rr_eq, emitJccRel8_eq,
      emitJccRel32_eq, emitJmpRel32_eq, emitLea64Disp_eq, emitAlu64rr_eq, emitAlu32rr_eq,
      emitAlu64ri32_eq, emitAlu32ri32_eq, emitRet_eq, emitMov64rm_eq, emitMov32rm_eq,
      emitMov64mr_eq, emitMov32mr_eq, emitMov32mi_eq, emitMov64rr_eq, emitMov32rr_eq,
      emitShift64imm_eq, emitCmovcc64rr_eq, emitCallReg_eq,
      emitTest64ri32_eq,
      emitMovqGprFromXmm_eq _ _ 5 (by decide), emitMovqGprFromXmm_eq _ _ 6 (by decide),
      emitMovqXmmFromGpr_eq _ 5 _ (by decide), emitMovqXmmFromGpr_eq _ 6 _ (by decide),
      emitCallFixup_eq, CodeBuf.withBytes, pushBytes_pushBytes, CodeBuf.pushBytes_size,
      Nat.add_assoc, set!_pushBytes, patchRel32At_pushBytes, patchRel32At_pushBytes_base,
      natCast_add_sub, evalMapBytes, evalAppendBytes, evalSetBytes, evalLengthBytes,
      evalSetLE32, Nat.reduceAdd, $h:ident, Bool.false_and, Bool.false_eq_true, eq_self,
      ↓reduceIte, (by decide : ((2 : Int32) == 0) = false),
      (by decide : ((4 : Int32) == 0) = false), (by decide : ((3 : Int32) == 0) = false)]))

/-- The bytes `emitX64TranslateHelper ver cfg true b (some refTgt)` appends when the stack-gap
    check is off. Bytes `575 .. 578` are the unresolved `rel32` of the refresh call. -/
def storeHelperBytes : List UInt8 := [
    0x41, 0x53, 0x48, 0x85, 0xC9, 0x74, 0x0E, 0x4C, 0x8D, 0x59, 0xFF, 0x49, 0x01, 0xC3, 0x73, 0x05,
    0x41, 0x5B, 0x31, 0xC0, 0xC3, 0x4C, 0x8B, 0x5C, 0x24, 0x20, 0x50, 0x48, 0xC1, 0xE8, 0x20, 0x48,
    0x83, 0xF8, 0x02, 0x58, 0x75, 0x35, 0x50, 0x89, 0xC0, 0x4C, 0x8B, 0x5C, 0x24, 0x28, 0x4D, 0x8B,
    0x9B, 0xD0, 0x00, 0x00, 0x00, 0x49, 0x29, 0xCB, 0x72, 0x1B, 0x4C, 0x39, 0xD8, 0x77, 0x16, 0x4C,
    0x8B, 0x5C, 0x24, 0x28, 0x4D, 0x8B, 0x9B, 0xC8, 0x00, 0x00, 0x00, 0x4C, 0x01, 0xD8, 0x48, 0x83,
    0xC4, 0x08, 0x41, 0x5B, 0xC3, 0x58, 0x4C, 0x8B, 0x5C, 0x24, 0x20, 0x50, 0x48, 0xC1, 0xE8, 0x20,
    0x48, 0x83, 0xF8, 0x04, 0x58, 0x75, 0x35, 0x50, 0x89, 0xC0, 0x4C, 0x8B, 0x5C, 0x24, 0x28, 0x4D,
    0x8B, 0x9B, 0xF0, 0x00, 0x00, 0x00, 0x49, 0x29, 0xCB, 0x72, 0x1B, 0x4C, 0x39, 0xD8, 0x77, 0x16,
    0x4C, 0x8B, 0x5C, 0x24, 0x28, 0x4D, 0x8B, 0x9B, 0xE8, 0x00, 0x00, 0x00, 0x4C, 0x01, 0xD8, 0x48,
    0x83, 0xC4, 0x08, 0x41, 0x5B, 0xC3, 0x58, 0x4C, 0x8B, 0x5C, 0x24, 0x20, 0x50, 0x48, 0xC1, 0xE8,
    0x20, 0x48, 0x83, 0xF8, 0x03, 0x58, 0x75, 0x35, 0x50, 0x89, 0xC0, 0x4C, 0x8B, 0x5C, 0x24, 0x28,
    0x4D, 0x8B, 0x9B, 0xE0, 0x00, 0x00, 0x00, 0x49, 0x29, 0xCB, 0x72, 0x1B, 0x4C, 0x39, 0xD8, 0x77,
    0x16, 0x4C, 0x8B, 0x5C, 0x24, 0x28, 0x4D, 0x8B, 0x9B, 0xD8, 0x00, 0x00, 0x00, 0x4C, 0x01, 0xD8,
    0x48, 0x83, 0xC4, 0x08, 0x41, 0x5B, 0xC3, 0x58, 0x4C, 0x8B, 0x5C, 0x24, 0x20, 0x41, 0x52, 0x41,
    0x54, 0x41, 0x55, 0x41, 0x56, 0x4C, 0x8B, 0x5C, 0x24, 0x40, 0x4D, 0x8B, 0xA3, 0x10, 0x01, 0x00,
    0x00, 0x4D, 0x85, 0xE4, 0x0F, 0x84, 0xB6, 0x00, 0x00, 0x00, 0x4D, 0x8B, 0x9B, 0x08, 0x01, 0x00,
    0x00, 0x4D, 0x85, 0xDB, 0x0F, 0x84, 0xA6, 0x00, 0x00, 0x00, 0x45, 0x31, 0xED, 0x4D, 0x39, 0xE5,
    0x0F, 0x83, 0x2E, 0x00, 0x00, 0x00, 0x4D, 0x89, 0xE6, 0x4D, 0x29, 0xEE, 0x49, 0xC1, 0xEE, 0x01,
    0x4D, 0x01, 0xEE, 0x4D, 0x89, 0xF2, 0x49, 0xC1, 0xE2, 0x05, 0x4D, 0x01, 0xDA, 0x4D, 0x8B, 0x12,
    0x4C, 0x39, 0xD0, 0x4D, 0x0F, 0x42, 0xE6, 0x4D, 0x8D, 0x76, 0x01, 0x4D, 0x0F, 0x43, 0xEE, 0xE9,
    0xC9, 0xFF, 0xFF, 0xFF, 0x4D, 0x85, 0xED, 0x0F, 0x84, 0x63, 0x00, 0x00, 0x00, 0x49, 0x83, 0xED,
    0x01, 0x49, 0xC1, 0xE5, 0x05, 0x4D, 0x01, 0xEB, 0x49, 0x89, 0xC4, 0x4D, 0x8B, 0x2B, 0x4D, 0x29,
    0xEC, 0x0F, 0x82, 0x49, 0x00, 0x00, 0x00, 0x4D, 0x8B, 0x6B, 0x08, 0x49, 0x29, 0xCD, 0x0F, 0x82,
    0xF5, 0x00, 0x00, 0x00, 0x4D, 0x39, 0xEC, 0x0F, 0x87, 0xEC, 0x00, 0x00, 0x00, 0x45, 0x8B, 0x6B,
    0x18, 0x41, 0x83, 0xE5, 0x03, 0x41, 0x83, 0xFD, 0x01, 0x0F, 0x84, 0x0F, 0x00, 0x00, 0x00, 0x41,
    0x83, 0xFD, 0x02, 0x0F, 0x84, 0x24, 0x00, 0x00, 0x00, 0xE9, 0x12, 0x00, 0x00, 0x00, 0x49, 0x8B,
    0x43, 0x10, 0x4C, 0x01, 0xE0, 0x41, 0x5E, 0x41, 0x5D, 0x41, 0x5C, 0x41, 0x5A, 0x41, 0x5B, 0xC3,
    0x41, 0x5E, 0x41, 0x5D, 0x41, 0x5C, 0x41, 0x5A, 0x41, 0x5B, 0x31, 0xC0, 0xC3, 0x4C, 0x8B, 0x6C,
    0x24, 0x40, 0x4D, 0x8B, 0xB5, 0xB0, 0x00, 0x00, 0x00, 0x4D, 0x85, 0xFF, 0x7D, 0x03, 0x45, 0x31,
    0xF6, 0x4D, 0x85, 0xF6, 0x0F, 0x84, 0xD6, 0xFF, 0xFF, 0xFF, 0x50, 0x51, 0x52, 0x56, 0x57, 0x41,
    0x50, 0x41, 0x51, 0x4C, 0x89, 0xEF, 0x4C, 0x89, 0x7F, 0x58, 0x48, 0x89, 0x87, 0xF8, 0x00, 0x00,
    0x00, 0x89, 0x8F, 0x00, 0x01, 0x00, 0x00, 0xC7, 0x87, 0x04, 0x01, 0x00, 0x00, 0x02, 0x00, 0x00,
    0x00, 0xC7, 0x47, 0x60, 0x00, 0x00, 0x00, 0x00, 0x66, 0x48, 0x0F, 0x7E, 0xE8, 0x50, 0x66, 0x48,
    0x0F, 0x7E, 0xF0, 0x50, 0x41, 0xFF, 0xD6, 0x58, 0x66, 0x48, 0x0F, 0x6E, 0xF0, 0x58, 0x66, 0x48,
    0x0F, 0x6E, 0xE8, 0x4D, 0x8B, 0x7D, 0x58, 0x41, 0x8B, 0x45, 0x60, 0x85, 0xC0, 0x0F, 0x85, 0x28,
    0x00, 0x00, 0x00, 0x4C, 0x89, 0xEF, 0x48, 0x8B, 0xB4, 0x24, 0xA0, 0x00, 0x00, 0x00, 0xE8, 0x00,
    0x00, 0x00, 0x00, 0x41, 0x59, 0x41, 0x58, 0x5F, 0x5E, 0x5A, 0x59, 0x58, 0x41, 0x5E, 0x41, 0x5D,
    0x41, 0x5C, 0x41, 0x5A, 0x41, 0x5B, 0xE9, 0xA5, 0xFD, 0xFF, 0xFF, 0x41, 0x59, 0x41, 0x58, 0x5F,
    0x5E, 0x5A, 0x59, 0x58, 0xE9, 0x47, 0xFF, 0xFF, 0xFF, 0x45, 0x8B, 0x6B, 0x18, 0x41, 0x83, 0xE5,
    0x06, 0x0F, 0x85, 0x46, 0xFF, 0xFF, 0xFF, 0xE9, 0x34, 0xFF, 0xFF, 0xFF]

/-- Offset in the helper of the `rel32` field of `call refreshWinTables`. -/
def storeHelperCallSlot : Nat := 575

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The store helper as a buffer triple: `storeHelperBytes` appended, `pcOffs` unchanged, and
    one fixup for target `refTgt` at `storeHelperCallSlot`. -/
theorem storeHelper_eq (ver : Version) (cfg : AgaveConfig) (b : CodeBuf) (refTgt : UInt32)
    (hgap : (cfg.enableStackFrameGaps && decide (cfg.stackFrameSize > 0)) = false) :
    emitX64TranslateHelper ver cfg true b (some refTgt) =
      ⟨CodeBuf.pushBytes b.bytes storeHelperBytes, b.pcOffs,
        CodeBuf.pushFixup b.fixupData (b.bytes.size + storeHelperCallSlot).toUInt32 refTgt
          fixupKindRel32⟩ := by
  store_helper_norm hgap
  rfl

#trjitt_verify_axioms storeHelper_eq

theorem storeHelperBytes_length : storeHelperBytes.length = 636 := by decide +kernel

theorem storeHelper_bytes (ver : Version) (cfg : AgaveConfig) (b : CodeBuf) (refTgt : UInt32)
    (hgap : (cfg.enableStackFrameGaps && decide (cfg.stackFrameSize > 0)) = false) :
    (emitX64TranslateHelper ver cfg true b (some refTgt)).bytes =
      CodeBuf.pushBytes b.bytes storeHelperBytes := by
  rw [storeHelper_eq ver cfg b refTgt hgap]

theorem storeHelper_size (ver : Version) (cfg : AgaveConfig) (b : CodeBuf) (refTgt : UInt32)
    (hgap : (cfg.enableStackFrameGaps && decide (cfg.stackFrameSize > 0)) = false) :
    (emitX64TranslateHelper ver cfg true b (some refTgt)).bytes.size = b.bytes.size + 636 := by
  rw [storeHelper_bytes ver cfg b refTgt hgap, CodeBuf.pushBytes_size, storeHelperBytes_length]

theorem storeHelper_pcOffs (ver : Version) (cfg : AgaveConfig) (b : CodeBuf) (refTgt : UInt32)
    (hgap : (cfg.enableStackFrameGaps && decide (cfg.stackFrameSize > 0)) = false) :
    (emitX64TranslateHelper ver cfg true b (some refTgt)).pcOffs = b.pcOffs := by
  rw [storeHelper_eq ver cfg b refTgt hgap]

/-- The helper records exactly one fixup: target `refTgt`, kind `rel32`, at byte
    `b.bytes.size + 575` of the buffer. -/
theorem storeHelper_fixups (ver : Version) (cfg : AgaveConfig) (b : CodeBuf) (refTgt : UInt32)
    (hgap : (cfg.enableStackFrameGaps && decide (cfg.stackFrameSize > 0)) = false) :
    (emitX64TranslateHelper ver cfg true b (some refTgt)).fixups =
      b.fixups.push ((b.bytes.size + storeHelperCallSlot).toUInt32, refTgt, fixupKindRel32) := by
  rw [storeHelper_eq ver cfg b refTgt hgap]
  exact CodeBuf.toArray_pushFixup _ _ _ _

#trjitt_verify_axioms storeHelper_bytes
#trjitt_verify_axioms storeHelper_size
#trjitt_verify_axioms storeHelper_pcOffs
#trjitt_verify_axioms storeHelper_fixups

/-! ### Variants: stack-gap check on, and no refresh target -/

theorem byteToU8_ofNat_toNat (x : UInt8) : byteToU8 (BitVec.ofNat 8 x.toNat) = x := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [byteToU8]

/-- The bytes appended when the stack-gap check is on, with `sh` the shift amount
    `log2 cfg.stackFrameSize`. The first region try is 15 bytes longer; the `rel32` of the
    refresh call is at `590 .. 593`. -/
def storeHelperGapBytes (sh : UInt8) : List UInt8 := [
    0x41, 0x53, 0x48, 0x85, 0xC9, 0x74, 0x0E, 0x4C, 0x8D, 0x59, 0xFF, 0x49, 0x01, 0xC3, 0x73, 0x05,
    0x41, 0x5B, 0x31, 0xC0, 0xC3, 0x4C, 0x8B, 0x5C, 0x24, 0x20, 0x50, 0x48, 0xC1, 0xE8, 0x20, 0x48,
    0x83, 0xF8, 0x02, 0x58, 0x75, 0x44, 0x50, 0x89, 0xC0, 0x4C, 0x8B, 0x5C, 0x24, 0x28, 0x4D, 0x8B,
    0x9B, 0xD0, 0x00, 0x00, 0x00, 0x49, 0x29, 0xCB, 0x72, 0x2A, 0x4C, 0x39, 0xD8, 0x77, 0x25, 0x50,
    0x48, 0xC1, 0xE8, sh, 0x48, 0xF7, 0xC0, 0x01, 0x00, 0x00, 0x00, 0x58, 0x75, 0x16, 0x4C, 0x8B,
    0x5C, 0x24, 0x28, 0x4D, 0x8B, 0x9B, 0xC8, 0x00, 0x00, 0x00, 0x4C, 0x01, 0xD8, 0x48, 0x83, 0xC4,
    0x08, 0x41, 0x5B, 0xC3, 0x58, 0x4C, 0x8B, 0x5C, 0x24, 0x20, 0x50, 0x48, 0xC1, 0xE8, 0x20, 0x48,
    0x83, 0xF8, 0x04, 0x58, 0x75, 0x35, 0x50, 0x89, 0xC0, 0x4C, 0x8B, 0x5C, 0x24, 0x28, 0x4D, 0x8B,
    0x9B, 0xF0, 0x00, 0x00, 0x00, 0x49, 0x29, 0xCB, 0x72, 0x1B, 0x4C, 0x39, 0xD8, 0x77, 0x16, 0x4C,
    0x8B, 0x5C, 0x24, 0x28, 0x4D, 0x8B, 0x9B, 0xE8, 0x00, 0x00, 0x00, 0x4C, 0x01, 0xD8, 0x48, 0x83,
    0xC4, 0x08, 0x41, 0x5B, 0xC3, 0x58, 0x4C, 0x8B, 0x5C, 0x24, 0x20, 0x50, 0x48, 0xC1, 0xE8, 0x20,
    0x48, 0x83, 0xF8, 0x03, 0x58, 0x75, 0x35, 0x50, 0x89, 0xC0, 0x4C, 0x8B, 0x5C, 0x24, 0x28, 0x4D,
    0x8B, 0x9B, 0xE0, 0x00, 0x00, 0x00, 0x49, 0x29, 0xCB, 0x72, 0x1B, 0x4C, 0x39, 0xD8, 0x77, 0x16,
    0x4C, 0x8B, 0x5C, 0x24, 0x28, 0x4D, 0x8B, 0x9B, 0xD8, 0x00, 0x00, 0x00, 0x4C, 0x01, 0xD8, 0x48,
    0x83, 0xC4, 0x08, 0x41, 0x5B, 0xC3, 0x58, 0x4C, 0x8B, 0x5C, 0x24, 0x20, 0x41, 0x52, 0x41, 0x54,
    0x41, 0x55, 0x41, 0x56, 0x4C, 0x8B, 0x5C, 0x24, 0x40, 0x4D, 0x8B, 0xA3, 0x10, 0x01, 0x00, 0x00,
    0x4D, 0x85, 0xE4, 0x0F, 0x84, 0xB6, 0x00, 0x00, 0x00, 0x4D, 0x8B, 0x9B, 0x08, 0x01, 0x00, 0x00,
    0x4D, 0x85, 0xDB, 0x0F, 0x84, 0xA6, 0x00, 0x00, 0x00, 0x45, 0x31, 0xED, 0x4D, 0x39, 0xE5, 0x0F,
    0x83, 0x2E, 0x00, 0x00, 0x00, 0x4D, 0x89, 0xE6, 0x4D, 0x29, 0xEE, 0x49, 0xC1, 0xEE, 0x01, 0x4D,
    0x01, 0xEE, 0x4D, 0x89, 0xF2, 0x49, 0xC1, 0xE2, 0x05, 0x4D, 0x01, 0xDA, 0x4D, 0x8B, 0x12, 0x4C,
    0x39, 0xD0, 0x4D, 0x0F, 0x42, 0xE6, 0x4D, 0x8D, 0x76, 0x01, 0x4D, 0x0F, 0x43, 0xEE, 0xE9, 0xC9,
    0xFF, 0xFF, 0xFF, 0x4D, 0x85, 0xED, 0x0F, 0x84, 0x63, 0x00, 0x00, 0x00, 0x49, 0x83, 0xED, 0x01,
    0x49, 0xC1, 0xE5, 0x05, 0x4D, 0x01, 0xEB, 0x49, 0x89, 0xC4, 0x4D, 0x8B, 0x2B, 0x4D, 0x29, 0xEC,
    0x0F, 0x82, 0x49, 0x00, 0x00, 0x00, 0x4D, 0x8B, 0x6B, 0x08, 0x49, 0x29, 0xCD, 0x0F, 0x82, 0xF5,
    0x00, 0x00, 0x00, 0x4D, 0x39, 0xEC, 0x0F, 0x87, 0xEC, 0x00, 0x00, 0x00, 0x45, 0x8B, 0x6B, 0x18,
    0x41, 0x83, 0xE5, 0x03, 0x41, 0x83, 0xFD, 0x01, 0x0F, 0x84, 0x0F, 0x00, 0x00, 0x00, 0x41, 0x83,
    0xFD, 0x02, 0x0F, 0x84, 0x24, 0x00, 0x00, 0x00, 0xE9, 0x12, 0x00, 0x00, 0x00, 0x49, 0x8B, 0x43,
    0x10, 0x4C, 0x01, 0xE0, 0x41, 0x5E, 0x41, 0x5D, 0x41, 0x5C, 0x41, 0x5A, 0x41, 0x5B, 0xC3, 0x41,
    0x5E, 0x41, 0x5D, 0x41, 0x5C, 0x41, 0x5A, 0x41, 0x5B, 0x31, 0xC0, 0xC3, 0x4C, 0x8B, 0x6C, 0x24,
    0x40, 0x4D, 0x8B, 0xB5, 0xB0, 0x00, 0x00, 0x00, 0x4D, 0x85, 0xFF, 0x7D, 0x03, 0x45, 0x31, 0xF6,
    0x4D, 0x85, 0xF6, 0x0F, 0x84, 0xD6, 0xFF, 0xFF, 0xFF, 0x50, 0x51, 0x52, 0x56, 0x57, 0x41, 0x50,
    0x41, 0x51, 0x4C, 0x89, 0xEF, 0x4C, 0x89, 0x7F, 0x58, 0x48, 0x89, 0x87, 0xF8, 0x00, 0x00, 0x00,
    0x89, 0x8F, 0x00, 0x01, 0x00, 0x00, 0xC7, 0x87, 0x04, 0x01, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00,
    0xC7, 0x47, 0x60, 0x00, 0x00, 0x00, 0x00, 0x66, 0x48, 0x0F, 0x7E, 0xE8, 0x50, 0x66, 0x48, 0x0F,
    0x7E, 0xF0, 0x50, 0x41, 0xFF, 0xD6, 0x58, 0x66, 0x48, 0x0F, 0x6E, 0xF0, 0x58, 0x66, 0x48, 0x0F,
    0x6E, 0xE8, 0x4D, 0x8B, 0x7D, 0x58, 0x41, 0x8B, 0x45, 0x60, 0x85, 0xC0, 0x0F, 0x85, 0x28, 0x00,
    0x00, 0x00, 0x4C, 0x89, 0xEF, 0x48, 0x8B, 0xB4, 0x24, 0xA0, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0x41, 0x59, 0x41, 0x58, 0x5F, 0x5E, 0x5A, 0x59, 0x58, 0x41, 0x5E, 0x41, 0x5D, 0x41,
    0x5C, 0x41, 0x5A, 0x41, 0x5B, 0xE9, 0x96, 0xFD, 0xFF, 0xFF, 0x41, 0x59, 0x41, 0x58, 0x5F, 0x5E,
    0x5A, 0x59, 0x58, 0xE9, 0x47, 0xFF, 0xFF, 0xFF, 0x45, 0x8B, 0x6B, 0x18, 0x41, 0x83, 0xE5, 0x06,
    0x0F, 0x85, 0x46, 0xFF, 0xFF, 0xFF, 0xE9, 0x34, 0xFF, 0xFF, 0xFF]

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem storeHelper_eq_gap (ver : Version) (cfg : AgaveConfig) (b : CodeBuf) (refTgt : UInt32)
    (hgap : (cfg.enableStackFrameGaps && decide (cfg.stackFrameSize > 0)) = true) :
    emitX64TranslateHelper ver cfg true b (some refTgt) =
      ⟨CodeBuf.pushBytes b.bytes (storeHelperGapBytes (Nat.log2 cfg.stackFrameSize).toUInt8),
        b.pcOffs,
        CodeBuf.pushFixup b.fixupData (b.bytes.size + 590).toUInt32 refTgt fixupKindRel32⟩ := by
  store_helper_norm hgap
  rw [byteToU8_ofNat_toNat]
  rfl

theorem storeHelper_bytes_gap (ver : Version) (cfg : AgaveConfig) (b : CodeBuf) (refTgt : UInt32)
    (hgap : (cfg.enableStackFrameGaps && decide (cfg.stackFrameSize > 0)) = true) :
    (emitX64TranslateHelper ver cfg true b (some refTgt)).bytes =
      CodeBuf.pushBytes b.bytes (storeHelperGapBytes (Nat.log2 cfg.stackFrameSize).toUInt8) := by
  rw [storeHelper_eq_gap ver cfg b refTgt hgap]

/-- The bytes appended without a refresh target and with the stack-gap check off: no fixup. -/
def storeHelperNoRefreshBytes : List UInt8 := [
    0x41, 0x53, 0x48, 0x85, 0xC9, 0x74, 0x0E, 0x4C, 0x8D, 0x59, 0xFF, 0x49, 0x01, 0xC3, 0x73, 0x05,
    0x41, 0x5B, 0x31, 0xC0, 0xC3, 0x4C, 0x8B, 0x5C, 0x24, 0x20, 0x50, 0x48, 0xC1, 0xE8, 0x20, 0x48,
    0x83, 0xF8, 0x02, 0x58, 0x75, 0x35, 0x50, 0x89, 0xC0, 0x4C, 0x8B, 0x5C, 0x24, 0x28, 0x4D, 0x8B,
    0x9B, 0xD0, 0x00, 0x00, 0x00, 0x49, 0x29, 0xCB, 0x72, 0x1B, 0x4C, 0x39, 0xD8, 0x77, 0x16, 0x4C,
    0x8B, 0x5C, 0x24, 0x28, 0x4D, 0x8B, 0x9B, 0xC8, 0x00, 0x00, 0x00, 0x4C, 0x01, 0xD8, 0x48, 0x83,
    0xC4, 0x08, 0x41, 0x5B, 0xC3, 0x58, 0x4C, 0x8B, 0x5C, 0x24, 0x20, 0x50, 0x48, 0xC1, 0xE8, 0x20,
    0x48, 0x83, 0xF8, 0x04, 0x58, 0x75, 0x35, 0x50, 0x89, 0xC0, 0x4C, 0x8B, 0x5C, 0x24, 0x28, 0x4D,
    0x8B, 0x9B, 0xF0, 0x00, 0x00, 0x00, 0x49, 0x29, 0xCB, 0x72, 0x1B, 0x4C, 0x39, 0xD8, 0x77, 0x16,
    0x4C, 0x8B, 0x5C, 0x24, 0x28, 0x4D, 0x8B, 0x9B, 0xE8, 0x00, 0x00, 0x00, 0x4C, 0x01, 0xD8, 0x48,
    0x83, 0xC4, 0x08, 0x41, 0x5B, 0xC3, 0x58, 0x4C, 0x8B, 0x5C, 0x24, 0x20, 0x50, 0x48, 0xC1, 0xE8,
    0x20, 0x48, 0x83, 0xF8, 0x03, 0x58, 0x75, 0x35, 0x50, 0x89, 0xC0, 0x4C, 0x8B, 0x5C, 0x24, 0x28,
    0x4D, 0x8B, 0x9B, 0xE0, 0x00, 0x00, 0x00, 0x49, 0x29, 0xCB, 0x72, 0x1B, 0x4C, 0x39, 0xD8, 0x77,
    0x16, 0x4C, 0x8B, 0x5C, 0x24, 0x28, 0x4D, 0x8B, 0x9B, 0xD8, 0x00, 0x00, 0x00, 0x4C, 0x01, 0xD8,
    0x48, 0x83, 0xC4, 0x08, 0x41, 0x5B, 0xC3, 0x58, 0x4C, 0x8B, 0x5C, 0x24, 0x20, 0x41, 0x52, 0x41,
    0x54, 0x41, 0x55, 0x41, 0x56, 0x4C, 0x8B, 0x5C, 0x24, 0x40, 0x4D, 0x8B, 0xA3, 0x10, 0x01, 0x00,
    0x00, 0x4D, 0x85, 0xE4, 0x0F, 0x84, 0xB6, 0x00, 0x00, 0x00, 0x4D, 0x8B, 0x9B, 0x08, 0x01, 0x00,
    0x00, 0x4D, 0x85, 0xDB, 0x0F, 0x84, 0xA6, 0x00, 0x00, 0x00, 0x45, 0x31, 0xED, 0x4D, 0x39, 0xE5,
    0x0F, 0x83, 0x2E, 0x00, 0x00, 0x00, 0x4D, 0x89, 0xE6, 0x4D, 0x29, 0xEE, 0x49, 0xC1, 0xEE, 0x01,
    0x4D, 0x01, 0xEE, 0x4D, 0x89, 0xF2, 0x49, 0xC1, 0xE2, 0x05, 0x4D, 0x01, 0xDA, 0x4D, 0x8B, 0x12,
    0x4C, 0x39, 0xD0, 0x4D, 0x0F, 0x42, 0xE6, 0x4D, 0x8D, 0x76, 0x01, 0x4D, 0x0F, 0x43, 0xEE, 0xE9,
    0xC9, 0xFF, 0xFF, 0xFF, 0x4D, 0x85, 0xED, 0x0F, 0x84, 0x63, 0x00, 0x00, 0x00, 0x49, 0x83, 0xED,
    0x01, 0x49, 0xC1, 0xE5, 0x05, 0x4D, 0x01, 0xEB, 0x49, 0x89, 0xC4, 0x4D, 0x8B, 0x2B, 0x4D, 0x29,
    0xEC, 0x0F, 0x82, 0x49, 0x00, 0x00, 0x00, 0x4D, 0x8B, 0x6B, 0x08, 0x49, 0x29, 0xCD, 0x0F, 0x82,
    0xE5, 0x00, 0x00, 0x00, 0x4D, 0x39, 0xEC, 0x0F, 0x87, 0xDC, 0x00, 0x00, 0x00, 0x45, 0x8B, 0x6B,
    0x18, 0x41, 0x83, 0xE5, 0x03, 0x41, 0x83, 0xFD, 0x01, 0x0F, 0x84, 0x0F, 0x00, 0x00, 0x00, 0x41,
    0x83, 0xFD, 0x02, 0x0F, 0x84, 0x24, 0x00, 0x00, 0x00, 0xE9, 0x12, 0x00, 0x00, 0x00, 0x49, 0x8B,
    0x43, 0x10, 0x4C, 0x01, 0xE0, 0x41, 0x5E, 0x41, 0x5D, 0x41, 0x5C, 0x41, 0x5A, 0x41, 0x5B, 0xC3,
    0x41, 0x5E, 0x41, 0x5D, 0x41, 0x5C, 0x41, 0x5A, 0x41, 0x5B, 0x31, 0xC0, 0xC3, 0x4C, 0x8B, 0x6C,
    0x24, 0x40, 0x4D, 0x8B, 0xB5, 0xB0, 0x00, 0x00, 0x00, 0x4D, 0x85, 0xFF, 0x7D, 0x03, 0x45, 0x31,
    0xF6, 0x4D, 0x85, 0xF6, 0x0F, 0x84, 0xD6, 0xFF, 0xFF, 0xFF, 0x50, 0x51, 0x52, 0x56, 0x57, 0x41,
    0x50, 0x41, 0x51, 0x4C, 0x89, 0xEF, 0x4C, 0x89, 0x7F, 0x58, 0x48, 0x89, 0x87, 0xF8, 0x00, 0x00,
    0x00, 0x89, 0x8F, 0x00, 0x01, 0x00, 0x00, 0xC7, 0x87, 0x04, 0x01, 0x00, 0x00, 0x02, 0x00, 0x00,
    0x00, 0xC7, 0x47, 0x60, 0x00, 0x00, 0x00, 0x00, 0x66, 0x48, 0x0F, 0x7E, 0xE8, 0x50, 0x66, 0x48,
    0x0F, 0x7E, 0xF0, 0x50, 0x41, 0xFF, 0xD6, 0x58, 0x66, 0x48, 0x0F, 0x6E, 0xF0, 0x58, 0x66, 0x48,
    0x0F, 0x6E, 0xE8, 0x4D, 0x8B, 0x7D, 0x58, 0x41, 0x8B, 0x45, 0x60, 0x85, 0xC0, 0x0F, 0x85, 0x18,
    0x00, 0x00, 0x00, 0x41, 0x59, 0x41, 0x58, 0x5F, 0x5E, 0x5A, 0x59, 0x58, 0x41, 0x5E, 0x41, 0x5D,
    0x41, 0x5C, 0x41, 0x5A, 0x41, 0x5B, 0xE9, 0xB5, 0xFD, 0xFF, 0xFF, 0x41, 0x59, 0x41, 0x58, 0x5F,
    0x5E, 0x5A, 0x59, 0x58, 0xE9, 0x57, 0xFF, 0xFF, 0xFF, 0x45, 0x8B, 0x6B, 0x18, 0x41, 0x83, 0xE5,
    0x06, 0x0F, 0x85, 0x56, 0xFF, 0xFF, 0xFF, 0xE9, 0x44, 0xFF, 0xFF, 0xFF]

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem storeHelper_eq_noRefresh (ver : Version) (cfg : AgaveConfig) (b : CodeBuf)
    (hgap : (cfg.enableStackFrameGaps && decide (cfg.stackFrameSize > 0)) = false) :
    emitX64TranslateHelper ver cfg true b none =
      ⟨CodeBuf.pushBytes b.bytes storeHelperNoRefreshBytes, b.pcOffs, b.fixupData⟩ := by
  store_helper_norm hgap
  rfl

theorem storeHelper_bytes_noRefresh (ver : Version) (cfg : AgaveConfig) (b : CodeBuf)
    (hgap : (cfg.enableStackFrameGaps && decide (cfg.stackFrameSize > 0)) = false) :
    (emitX64TranslateHelper ver cfg true b none).bytes =
      CodeBuf.pushBytes b.bytes storeHelperNoRefreshBytes := by
  rw [storeHelper_eq_noRefresh ver cfg b hgap]

#trjitt_verify_axioms storeHelper_eq_gap
#trjitt_verify_axioms storeHelper_bytes_gap
#trjitt_verify_axioms storeHelper_eq_noRefresh
#trjitt_verify_axioms storeHelper_bytes_noRefresh

/-! ## 5. Placement in a final image -/

/-- The store helper sits at offset `off` of the final image `buf`: every byte outside the
    fixup slot is the emitted one, and the slot holds the resolved displacement `disp` of the
    refresh call. -/
structure StoreHelperAt (buf : ByteArray) (off : Nat) (disp : Int32) : Prop where
  bound : off + storeHelperBytes.length ≤ buf.size
  bytes : ∀ (k : Nat) (hk : k < storeHelperBytes.length),
            (k < storeHelperCallSlot ∨ storeHelperCallSlot + 4 ≤ k) →
            buf.get! (off + k) = storeHelperBytes[k]
  slot  : CodeBuf.SliceAt buf (off + storeHelperCallSlot) (CodeBuf.i32LEBytes disp)

/-- Any instruction encoding found in `storeHelperBytes` at index `k`, clear of the fixup slot,
    is loaded at `base + off + k`. -/
theorem StoreHelperAt.bytesAt {feat : Features} {s : State} {base : Addr} {buf : ByteArray}
    {off : Nat} {disp : Int32} (hload : CodeBuf.LoadedX64 feat s base buf)
    (h : StoreHelperAt buf off disp) (k : Nat) (enc : List Byte)
    (henc : (storeHelperBytes.drop k).take enc.length = enc.map byteToU8)
    (hfix : k + enc.length ≤ storeHelperCallSlot ∨ storeHelperCallSlot + 4 ≤ k) :
    BytesAt feat s (base.add (off + k)) enc := by
  intro i hi
  have hi' : i < ((storeHelperBytes.drop k).take enc.length).length := by
    rw [henc, List.length_map]; exact hi
  have hlen : k + i < storeHelperBytes.length := by
    rw [List.length_take, List.length_drop] at hi'; omega
  have hel : storeHelperBytes[k + i] = byteToU8 enc[i] := by
    have h1 := List.getElem_of_eq henc hi'
    rw [List.getElem_take, List.getElem_drop, List.getElem_map] at h1
    exact h1
  obtain ⟨hcan, hchk, hrd⟩ := hload (off + k + i) (by have := h.bound; omega)
  rw [addr_add_add]
  refine ⟨hcan, hchk, ?_⟩
  rw [hrd, Nat.add_assoc, h.bytes (k + i) hlen (by omega), hel, byteToU8_toBitVec]

/-- `StoreHelperAt.bytesAt` with the address written from the helper entry. -/
theorem StoreHelperAt.bytesAt_entry {feat : Features} {s : State} {base : Addr} {buf : ByteArray}
    {off : Nat} {disp : Int32} (hload : CodeBuf.LoadedX64 feat s base buf)
    (h : StoreHelperAt buf off disp) (k : Nat) (enc : List Byte)
    (henc : (storeHelperBytes.drop k).take enc.length = enc.map byteToU8)
    (hfix : k + enc.length ≤ storeHelperCallSlot ∨ storeHelperCallSlot + 4 ≤ k) :
    BytesAt feat s ((base.add off).add k) enc := by
  rw [addr_add_add]; exact h.bytesAt hload k enc henc hfix

/-- `StoreHelperAt.bytesAt` with the address written from a block start `r` inside the helper. -/
theorem StoreHelperAt.bytesAt_rel {feat : Features} {s : State} {base : Addr} {buf : ByteArray}
    {off : Nat} {disp : Int32} (hload : CodeBuf.LoadedX64 feat s base buf)
    (h : StoreHelperAt buf off disp) (r k : Nat) (enc : List Byte)
    (henc : (storeHelperBytes.drop (r + k)).take enc.length = enc.map byteToU8)
    (hfix : r + k + enc.length ≤ storeHelperCallSlot ∨ storeHelperCallSlot + 4 ≤ r + k) :
    BytesAt feat s (((base.add off).add r).add k) enc := by
  rw [addr_add_add]; exact h.bytesAt_entry hload (r + k) enc henc hfix

/-- The refresh call at offset `574`, with its resolved displacement. -/
theorem StoreHelperAt.bytesAt_call {feat : Features} {s : State} {base : Addr} {buf : ByteArray}
    {off : Nat} {disp : Int32} (hload : CodeBuf.LoadedX64 feat s base buf)
    (h : StoreHelperAt buf off disp) :
    BytesAt feat s ((base.add off).add 574) (callRel32 disp) := by
  rw [addr_add_add]
  apply bytesAt_of_sliceAt_x64 hload
  show CodeBuf.SliceAt buf (off + 574) (0xE8 :: CodeBuf.i32LEBytes disp)
  have hs := h.slot
  have hb := h.bound
  rw [storeHelperBytes_length] at hb
  refine ⟨by simp only [List.length_cons, CodeBuf.i32LEBytes, CodeBuf.u32LEBytes, List.length_nil]; omega, ?_⟩
  intro i hi
  cases i with
  | zero =>
    have h0 := h.bytes 574 (by rw [storeHelperBytes_length]; omega) (Or.inl (by decide))
    have h1 : storeHelperBytes[574]'(by decide +kernel) = 0xE8 := by decide +kernel
    rw [Nat.add_zero, h0, List.getElem_cons_zero]
    exact h1
  | succ j =>
    have hj := hs.2 j (by simpa using hi)
    rw [List.getElem_cons_succ, ← hj]
    congr 1
    show off + 574 + (j + 1) = off + 575 + j
    omega

#trjitt_verify_axioms StoreHelperAt.bytesAt
#trjitt_verify_axioms StoreHelperAt.bytesAt_call

/-! ## 6. The instructions of the helper, block by block

Offsets are relative to the helper entry `a = base.add off`; a `RegionTryCode` is relative to
the start of its own block. Every displacement is the patched one. -/

/-- One flat-region try starting at `a`, for region tag `tag` and context offsets `wptrOff`,
    `wlenOff`. `jneAfter` goes to the end of the block (`a + 65`), `jbMiss` and `jaMiss` to
    `missPopRax` (`a + 59`). -/
structure RegionTryCode (feat : Features) (s : State) (a : Addr) (tag wptrOff wlenOff : Int32) : Prop where
  pushRax     : BytesAt feat s a (push64 rax)
  shrTag      : BytesAt feat s (a.add 1) (shift64imm .shr rax 32)
  cmpTag      : BytesAt feat s (a.add 5) (alu64ri32 .cmp rax tag)
  popRax      : BytesAt feat s (a.add 9) (pop64 rax)
  jneAfter    : BytesAt feat s (a.add 10) (jccRel8 .ne 53)
  pushVaddr   : BytesAt feat s (a.add 12) (push64 rax)
  zext        : BytesAt feat s (a.add 13) (mov32rr rax rax)
  loadCtxLen  : BytesAt feat s (a.add 15) (mov64rm r11 rsp 40)
  loadLen     : BytesAt feat s (a.add 20) (mov64rm r11 r11 wlenOff)
  subWidth    : BytesAt feat s (a.add 27) (alu64rr .sub r11 rcx)
  jbMiss      : BytesAt feat s (a.add 30) (jccRel8 .b 27)
  cmpOff      : BytesAt feat s (a.add 32) (alu64rr .cmp rax r11)
  jaMiss      : BytesAt feat s (a.add 35) (jccRel8 .a 22)
  loadCtxPtr  : BytesAt feat s (a.add 37) (mov64rm r11 rsp 40)
  loadPtr     : BytesAt feat s (a.add 42) (mov64rm r11 r11 wptrOff)
  addPtr      : BytesAt feat s (a.add 49) (alu64rr .add rax r11)
  dropVaddr   : BytesAt feat s (a.add 52) (alu64ri32 .add rsp 8)
  popR11      : BytesAt feat s (a.add 56) (pop64 r11)
  ret         : BytesAt feat s (a.add 58) (ret)
  missPopRax  : BytesAt feat s (a.add 59) (pop64 rax)
  missLoadCtx : BytesAt feat s (a.add 60) (mov64rm r11 rsp 32)

/-- The 64-bit wrap guard at the helper entry (`retryTop`, offset `0`), up to and including the
    reload of `ctx` at `wrapDone` (offset `21`). The flat-region tries start at offset `26`. -/
structure WrapGuardCode (feat : Features) (s : State) (a : Addr) : Prop where
  pushR11   : BytesAt feat s a (push64 r11)
  testWidth : BytesAt feat s (a.add 2) (test64rr rcx rcx)
  jeDone    : BytesAt feat s (a.add 5) (jccRel8 .e 14)
  leaLast   : BytesAt feat s (a.add 7) (lea64Disp r11 rcx (-1))
  addLast   : BytesAt feat s (a.add 11) (alu64rr .add r11 rax)
  jaeDone   : BytesAt feat s (a.add 14) (jccRel8 .ae 5)
  popR11    : BytesAt feat s (a.add 16) (pop64 r11)
  xorRax    : BytesAt feat s (a.add 18) (alu32rr .xor rax rax)
  ret       : BytesAt feat s (a.add 20) (ret)
  loadCtx   : BytesAt feat s (a.add 21) (mov64rm r11 rsp 32)

/-- Prologue of the ext-region search (offset `221`): save `r10`, `r12`, `r13`, `r14`, load the
    count and the table pointer, and clear `lo`. Both `je` go to `fail` (offset `432`). -/
structure ExtPrologueCode (feat : Features) (s : State) (a : Addr) : Prop where
  pushR10     : BytesAt feat s (a.add 221) (push64 r10)
  pushR12     : BytesAt feat s (a.add 223) (push64 r12)
  pushR13     : BytesAt feat s (a.add 225) (push64 r13)
  pushR14     : BytesAt feat s (a.add 227) (push64 r14)
  loadCtx     : BytesAt feat s (a.add 229) (mov64rm r11 rsp 64)
  loadCount   : BytesAt feat s (a.add 234) (mov64rm r12 r11 0x110)
  testCount   : BytesAt feat s (a.add 241) (test64rr r12 r12)
  jeFailEmpty : BytesAt feat s (a.add 244) (jccRel32 .e 182)
  loadTable   : BytesAt feat s (a.add 250) (mov64rm r11 r11 0x108)
  testTable   : BytesAt feat s (a.add 257) (test64rr r11 r11)
  jeFailNull  : BytesAt feat s (a.add 260) (jccRel32 .e 166)
  zeroLo      : BytesAt feat s (a.add 266) (alu32rr .xor r13 r13)

/-- One iteration of the binary search (`bsLoop`, offset `269`). `jaeDone` leaves to `bsDone`
    (offset `324`); `jmpLoop` returns to offset `269`. -/
structure SearchLoopCode (feat : Features) (s : State) (a : Addr) : Prop where
  cmpLoHi  : BytesAt feat s (a.add 269) (alu64rr .cmp r13 r12)
  jaeDone  : BytesAt feat s (a.add 272) (jccRel32 .ae 46)
  movHi    : BytesAt feat s (a.add 278) (mov64rr r14 r12)
  subLo    : BytesAt feat s (a.add 281) (alu64rr .sub r14 r13)
  halve    : BytesAt feat s (a.add 284) (shift64imm .shr r14 1)
  addLo    : BytesAt feat s (a.add 288) (alu64rr .add r14 r13)
  movMid   : BytesAt feat s (a.add 291) (mov64rr r10 r14)
  scale    : BytesAt feat s (a.add 294) (shift64imm .shl r10 5)
  addTable : BytesAt feat s (a.add 298) (alu64rr .add r10 r11)
  loadKey  : BytesAt feat s (a.add 301) (mov64rm r10 r10 0)
  cmpKey   : BytesAt feat s (a.add 304) (alu64rr .cmp rax r10)
  cmovbHi  : BytesAt feat s (a.add 307) (cmovcc64rr .b r12 r14)
  leaMid1  : BytesAt feat s (a.add 311) (lea64Disp r14 r14 1)
  cmovaeLo : BytesAt feat s (a.add 315) (cmovcc64rr .ae r13 r14)
  jmpLoop  : BytesAt feat s (a.add 319) (jmpRel32 (-55))

/-- Check of the candidate entry `lo - 1` (`bsDone`, offset `324`). Targets: `fail` `432`,
    `growCheck` `617`, `hit` `414`, `cow` `445`. -/
structure CandidateCode (feat : Features) (s : State) (a : Addr) : Prop where
  testLo      : BytesAt feat s (a.add 324) (test64rr r13 r13)
  jeFail      : BytesAt feat s (a.add 327) (jccRel32 .e 99)
  decLo       : BytesAt feat s (a.add 333) (alu64ri32 .sub r13 1)
  scale       : BytesAt feat s (a.add 337) (shift64imm .shl r13 5)
  addEntry    : BytesAt feat s (a.add 341) (alu64rr .add r11 r13)
  movVaddr    : BytesAt feat s (a.add 344) (mov64rr r12 rax)
  loadVmAddr  : BytesAt feat s (a.add 347) (mov64rm r13 r11 0)
  subVmAddr   : BytesAt feat s (a.add 350) (alu64rr .sub r12 r13)
  jbFail      : BytesAt feat s (a.add 353) (jccRel32 .b 73)
  loadLen     : BytesAt feat s (a.add 359) (mov64rm r13 r11 8)
  subWidth    : BytesAt feat s (a.add 363) (alu64rr .sub r13 rcx)
  jbGrow      : BytesAt feat s (a.add 366) (jccRel32 .b 245)
  cmpOff      : BytesAt feat s (a.add 372) (alu64rr .cmp r12 r13)
  jaGrow      : BytesAt feat s (a.add 375) (jccRel32 .a 236)
  loadFlags   : BytesAt feat s (a.add 381) (mov32rm r13 r11 24)
  andFlags    : BytesAt feat s (a.add 385) (alu32ri32 .and r13 3)
  cmpWritable : BytesAt feat s (a.add 389) (alu32ri32 .cmp r13 1)
  jeHit       : BytesAt feat s (a.add 393) (jccRel32 .e 15)
  cmpCow      : BytesAt feat s (a.add 399) (alu32ri32 .cmp r13 2)
  jeCow       : BytesAt feat s (a.add 403) (jccRel32 .e 36)
  jmpFail     : BytesAt feat s (a.add 409) (jmpRel32 18)

/-- Writable hit (`hit`, offset `414`): `rax := host_ptr + off`, restore, return. -/
structure HitCode (feat : Features) (s : State) (a : Addr) : Prop where
  loadHostPtr : BytesAt feat s (a.add 414) (mov64rm rax r11 16)
  addOff      : BytesAt feat s (a.add 418) (alu64rr .add rax r12)
  popR14      : BytesAt feat s (a.add 421) (pop64 r14)
  popR13      : BytesAt feat s (a.add 423) (pop64 r13)
  popR12      : BytesAt feat s (a.add 425) (pop64 r12)
  popR10      : BytesAt feat s (a.add 427) (pop64 r10)
  popR11      : BytesAt feat s (a.add 429) (pop64 r11)
  ret         : BytesAt feat s (a.add 431) (ret)

/-- Access violation (`fail`, offset `432`): restore, `rax := 0`, return. -/
structure FailCode (feat : Features) (s : State) (a : Addr) : Prop where
  popR14 : BytesAt feat s (a.add 432) (pop64 r14)
  popR13 : BytesAt feat s (a.add 434) (pop64 r13)
  popR12 : BytesAt feat s (a.add 436) (pop64 r12)
  popR10 : BytesAt feat s (a.add 438) (pop64 r10)
  popR11 : BytesAt feat s (a.add 440) (pop64 r11)
  xorRax : BytesAt feat s (a.add 442) (alu32rr .xor rax rax)
  ret    : BytesAt feat s (a.add 444) (ret)

/-- Host callback path (`cow`, offset `445`), without the `call rel32` at offset `574`, which
    `StoreHelperAt.bytesAt_call` gives. `jeFail` goes to `fail` (`432`), `jneFailPop` to
    `cowFailPop` (`603`), `jmpRetry` to the helper entry (`0`). -/
structure CowCode (feat : Features) (s : State) (a : Addr) : Prop where
  loadCtx         : BytesAt feat s (a.add 445) (mov64rm r13 rsp 64)
  loadTramp       : BytesAt feat s (a.add 450) (mov64rm r14 r13 0xB0)
  testCu          : BytesAt feat s (a.add 457) (test64rr r15 r15)
  jgeKeep         : BytesAt feat s (a.add 460) (jccRel8 .ge 3)
  dropTramp       : BytesAt feat s (a.add 462) (alu32rr .xor r14 r14)
  testTramp       : BytesAt feat s (a.add 465) (test64rr r14 r14)
  jeFail          : BytesAt feat s (a.add 468) (jccRel32 .e (-42))
  pushRax         : BytesAt feat s (a.add 474) (push64 rax)
  pushRcx         : BytesAt feat s (a.add 475) (push64 rcx)
  pushRdx         : BytesAt feat s (a.add 476) (push64 rdx)
  pushRsi         : BytesAt feat s (a.add 477) (push64 rsi)
  pushRdi         : BytesAt feat s (a.add 478) (push64 rdi)
  pushR8          : BytesAt feat s (a.add 479) (push64 r8)
  pushR9          : BytesAt feat s (a.add 481) (push64 r9)
  movArg          : BytesAt feat s (a.add 483) (mov64rr rdi r13)
  storeCu         : BytesAt feat s (a.add 486) (mov64mr rdi 0x58 r15)
  storeFaultVaddr : BytesAt feat s (a.add 490) (mov64mr rdi 0xF8 rax)
  storeFaultLen   : BytesAt feat s (a.add 497) (mov32mr rdi 0x100 rcx)
  storeFaultKind  : BytesAt feat s (a.add 503) (mov32mi rdi 0x104 2)
  clearExit       : BytesAt feat s (a.add 513) (mov32mi rdi 0x60 0)
  saveXmm5        : BytesAt feat s (a.add 520) (movqGprFromXmmBytes rax 5)
  pushXmm5        : BytesAt feat s (a.add 525) (push64 rax)
  saveXmm6        : BytesAt feat s (a.add 526) (movqGprFromXmmBytes rax 6)
  pushXmm6        : BytesAt feat s (a.add 531) (push64 rax)
  callTramp       : BytesAt feat s (a.add 532) (callReg r14)
  popXmm6         : BytesAt feat s (a.add 535) (pop64 rax)
  restoreXmm6     : BytesAt feat s (a.add 536) (movqXmmFromGprBytes 6 rax)
  popXmm5         : BytesAt feat s (a.add 541) (pop64 rax)
  restoreXmm5     : BytesAt feat s (a.add 542) (movqXmmFromGprBytes 5 rax)
  loadCu          : BytesAt feat s (a.add 547) (mov64rm r15 r13 0x58)
  loadExit        : BytesAt feat s (a.add 551) (mov32rm rax r13 0x60)
  testExit        : BytesAt feat s (a.add 555) (test32rr rax rax)
  jneFailPop      : BytesAt feat s (a.add 557) (jccRel32 .ne 40)
  movArgRefresh   : BytesAt feat s (a.add 563) (mov64rr rdi r13)
  loadEntryRsp    : BytesAt feat s (a.add 566) (mov64rm rsi rsp 160)
  popR9           : BytesAt feat s (a.add 579) (pop64 r9)
  popR8           : BytesAt feat s (a.add 581) (pop64 r8)
  popRdi          : BytesAt feat s (a.add 583) (pop64 rdi)
  popRsi          : BytesAt feat s (a.add 584) (pop64 rsi)
  popRdx          : BytesAt feat s (a.add 585) (pop64 rdx)
  popRcx          : BytesAt feat s (a.add 586) (pop64 rcx)
  popRax          : BytesAt feat s (a.add 587) (pop64 rax)
  popR14          : BytesAt feat s (a.add 588) (pop64 r14)
  popR13          : BytesAt feat s (a.add 590) (pop64 r13)
  popR12          : BytesAt feat s (a.add 592) (pop64 r12)
  popR10          : BytesAt feat s (a.add 594) (pop64 r10)
  popR11          : BytesAt feat s (a.add 596) (pop64 r11)
  jmpRetry        : BytesAt feat s (a.add 598) (jmpRel32 (-603))

/-- Failed callback (`cowFailPop`, offset `603`): drop the seven saved registers, go to `fail`. -/
structure CowFailCode (feat : Features) (s : State) (a : Addr) : Prop where
  popR9   : BytesAt feat s (a.add 603) (pop64 r9)
  popR8   : BytesAt feat s (a.add 605) (pop64 r8)
  popRdi  : BytesAt feat s (a.add 607) (pop64 rdi)
  popRsi  : BytesAt feat s (a.add 608) (pop64 rsi)
  popRdx  : BytesAt feat s (a.add 609) (pop64 rdx)
  popRcx  : BytesAt feat s (a.add 610) (pop64 rcx)
  popRax  : BytesAt feat s (a.add 611) (pop64 rax)
  jmpFail : BytesAt feat s (a.add 612) (jmpRel32 (-185))

/-- Out of host bounds (`growCheck`, offset `617`): `flags &&& 6 ≠ 0` goes to `cow` (`445`),
    otherwise to `fail` (`432`). -/
structure GrowCheckCode (feat : Features) (s : State) (a : Addr) : Prop where
  loadFlags : BytesAt feat s (a.add 617) (mov32rm r13 r11 24)
  andFlags  : BytesAt feat s (a.add 621) (alu32ri32 .and r13 6)
  jneCow    : BytesAt feat s (a.add 625) (jccRel32 .ne (-186))
  jmpFail   : BytesAt feat s (a.add 631) (jmpRel32 (-204))

theorem StoreHelperAt.regionStack {feat : Features} {s : State} {base : Addr}
    {buf : ByteArray} {off : Nat} {disp : Int32} (hload : CodeBuf.LoadedX64 feat s base buf)
    (h : StoreHelperAt buf off disp) :
    RegionTryCode feat s ((base.add off).add 26) 2 0xC8 0xD0 where
  pushRax := h.bytesAt_entry hload 26 (push64 rax) (by decide +kernel) (by decide +kernel)
  shrTag := h.bytesAt_rel hload 26 1 (shift64imm .shr rax 32) (by decide +kernel) (by decide +kernel)
  cmpTag := h.bytesAt_rel hload 26 5 (alu64ri32 .cmp rax 2) (by decide +kernel) (by decide +kernel)
  popRax := h.bytesAt_rel hload 26 9 (pop64 rax) (by decide +kernel) (by decide +kernel)
  jneAfter := h.bytesAt_rel hload 26 10 (jccRel8 .ne 53) (by decide +kernel) (by decide +kernel)
  pushVaddr := h.bytesAt_rel hload 26 12 (push64 rax) (by decide +kernel) (by decide +kernel)
  zext := h.bytesAt_rel hload 26 13 (mov32rr rax rax) (by decide +kernel) (by decide +kernel)
  loadCtxLen := h.bytesAt_rel hload 26 15 (mov64rm r11 rsp 40) (by decide +kernel) (by decide +kernel)
  loadLen := h.bytesAt_rel hload 26 20 (mov64rm r11 r11 0xD0) (by decide +kernel) (by decide +kernel)
  subWidth := h.bytesAt_rel hload 26 27 (alu64rr .sub r11 rcx) (by decide +kernel) (by decide +kernel)
  jbMiss := h.bytesAt_rel hload 26 30 (jccRel8 .b 27) (by decide +kernel) (by decide +kernel)
  cmpOff := h.bytesAt_rel hload 26 32 (alu64rr .cmp rax r11) (by decide +kernel) (by decide +kernel)
  jaMiss := h.bytesAt_rel hload 26 35 (jccRel8 .a 22) (by decide +kernel) (by decide +kernel)
  loadCtxPtr := h.bytesAt_rel hload 26 37 (mov64rm r11 rsp 40) (by decide +kernel) (by decide +kernel)
  loadPtr := h.bytesAt_rel hload 26 42 (mov64rm r11 r11 0xC8) (by decide +kernel) (by decide +kernel)
  addPtr := h.bytesAt_rel hload 26 49 (alu64rr .add rax r11) (by decide +kernel) (by decide +kernel)
  dropVaddr := h.bytesAt_rel hload 26 52 (alu64ri32 .add rsp 8) (by decide +kernel) (by decide +kernel)
  popR11 := h.bytesAt_rel hload 26 56 (pop64 r11) (by decide +kernel) (by decide +kernel)
  ret := h.bytesAt_rel hload 26 58 (ret) (by decide +kernel) (by decide +kernel)
  missPopRax := h.bytesAt_rel hload 26 59 (pop64 rax) (by decide +kernel) (by decide +kernel)
  missLoadCtx := h.bytesAt_rel hload 26 60 (mov64rm r11 rsp 32) (by decide +kernel) (by decide +kernel)

theorem StoreHelperAt.regionInput {feat : Features} {s : State} {base : Addr}
    {buf : ByteArray} {off : Nat} {disp : Int32} (hload : CodeBuf.LoadedX64 feat s base buf)
    (h : StoreHelperAt buf off disp) :
    RegionTryCode feat s ((base.add off).add 91) 4 0xE8 0xF0 where
  pushRax := h.bytesAt_entry hload 91 (push64 rax) (by decide +kernel) (by decide +kernel)
  shrTag := h.bytesAt_rel hload 91 1 (shift64imm .shr rax 32) (by decide +kernel) (by decide +kernel)
  cmpTag := h.bytesAt_rel hload 91 5 (alu64ri32 .cmp rax 4) (by decide +kernel) (by decide +kernel)
  popRax := h.bytesAt_rel hload 91 9 (pop64 rax) (by decide +kernel) (by decide +kernel)
  jneAfter := h.bytesAt_rel hload 91 10 (jccRel8 .ne 53) (by decide +kernel) (by decide +kernel)
  pushVaddr := h.bytesAt_rel hload 91 12 (push64 rax) (by decide +kernel) (by decide +kernel)
  zext := h.bytesAt_rel hload 91 13 (mov32rr rax rax) (by decide +kernel) (by decide +kernel)
  loadCtxLen := h.bytesAt_rel hload 91 15 (mov64rm r11 rsp 40) (by decide +kernel) (by decide +kernel)
  loadLen := h.bytesAt_rel hload 91 20 (mov64rm r11 r11 0xF0) (by decide +kernel) (by decide +kernel)
  subWidth := h.bytesAt_rel hload 91 27 (alu64rr .sub r11 rcx) (by decide +kernel) (by decide +kernel)
  jbMiss := h.bytesAt_rel hload 91 30 (jccRel8 .b 27) (by decide +kernel) (by decide +kernel)
  cmpOff := h.bytesAt_rel hload 91 32 (alu64rr .cmp rax r11) (by decide +kernel) (by decide +kernel)
  jaMiss := h.bytesAt_rel hload 91 35 (jccRel8 .a 22) (by decide +kernel) (by decide +kernel)
  loadCtxPtr := h.bytesAt_rel hload 91 37 (mov64rm r11 rsp 40) (by decide +kernel) (by decide +kernel)
  loadPtr := h.bytesAt_rel hload 91 42 (mov64rm r11 r11 0xE8) (by decide +kernel) (by decide +kernel)
  addPtr := h.bytesAt_rel hload 91 49 (alu64rr .add rax r11) (by decide +kernel) (by decide +kernel)
  dropVaddr := h.bytesAt_rel hload 91 52 (alu64ri32 .add rsp 8) (by decide +kernel) (by decide +kernel)
  popR11 := h.bytesAt_rel hload 91 56 (pop64 r11) (by decide +kernel) (by decide +kernel)
  ret := h.bytesAt_rel hload 91 58 (ret) (by decide +kernel) (by decide +kernel)
  missPopRax := h.bytesAt_rel hload 91 59 (pop64 rax) (by decide +kernel) (by decide +kernel)
  missLoadCtx := h.bytesAt_rel hload 91 60 (mov64rm r11 rsp 32) (by decide +kernel) (by decide +kernel)

theorem StoreHelperAt.regionHeap {feat : Features} {s : State} {base : Addr}
    {buf : ByteArray} {off : Nat} {disp : Int32} (hload : CodeBuf.LoadedX64 feat s base buf)
    (h : StoreHelperAt buf off disp) :
    RegionTryCode feat s ((base.add off).add 156) 3 0xD8 0xE0 where
  pushRax := h.bytesAt_entry hload 156 (push64 rax) (by decide +kernel) (by decide +kernel)
  shrTag := h.bytesAt_rel hload 156 1 (shift64imm .shr rax 32) (by decide +kernel) (by decide +kernel)
  cmpTag := h.bytesAt_rel hload 156 5 (alu64ri32 .cmp rax 3) (by decide +kernel) (by decide +kernel)
  popRax := h.bytesAt_rel hload 156 9 (pop64 rax) (by decide +kernel) (by decide +kernel)
  jneAfter := h.bytesAt_rel hload 156 10 (jccRel8 .ne 53) (by decide +kernel) (by decide +kernel)
  pushVaddr := h.bytesAt_rel hload 156 12 (push64 rax) (by decide +kernel) (by decide +kernel)
  zext := h.bytesAt_rel hload 156 13 (mov32rr rax rax) (by decide +kernel) (by decide +kernel)
  loadCtxLen := h.bytesAt_rel hload 156 15 (mov64rm r11 rsp 40) (by decide +kernel) (by decide +kernel)
  loadLen := h.bytesAt_rel hload 156 20 (mov64rm r11 r11 0xE0) (by decide +kernel) (by decide +kernel)
  subWidth := h.bytesAt_rel hload 156 27 (alu64rr .sub r11 rcx) (by decide +kernel) (by decide +kernel)
  jbMiss := h.bytesAt_rel hload 156 30 (jccRel8 .b 27) (by decide +kernel) (by decide +kernel)
  cmpOff := h.bytesAt_rel hload 156 32 (alu64rr .cmp rax r11) (by decide +kernel) (by decide +kernel)
  jaMiss := h.bytesAt_rel hload 156 35 (jccRel8 .a 22) (by decide +kernel) (by decide +kernel)
  loadCtxPtr := h.bytesAt_rel hload 156 37 (mov64rm r11 rsp 40) (by decide +kernel) (by decide +kernel)
  loadPtr := h.bytesAt_rel hload 156 42 (mov64rm r11 r11 0xD8) (by decide +kernel) (by decide +kernel)
  addPtr := h.bytesAt_rel hload 156 49 (alu64rr .add rax r11) (by decide +kernel) (by decide +kernel)
  dropVaddr := h.bytesAt_rel hload 156 52 (alu64ri32 .add rsp 8) (by decide +kernel) (by decide +kernel)
  popR11 := h.bytesAt_rel hload 156 56 (pop64 r11) (by decide +kernel) (by decide +kernel)
  ret := h.bytesAt_rel hload 156 58 (ret) (by decide +kernel) (by decide +kernel)
  missPopRax := h.bytesAt_rel hload 156 59 (pop64 rax) (by decide +kernel) (by decide +kernel)
  missLoadCtx := h.bytesAt_rel hload 156 60 (mov64rm r11 rsp 32) (by decide +kernel) (by decide +kernel)

theorem StoreHelperAt.wrapGuard {feat : Features} {s : State} {base : Addr}
    {buf : ByteArray} {off : Nat} {disp : Int32} (hload : CodeBuf.LoadedX64 feat s base buf)
    (h : StoreHelperAt buf off disp) :
    WrapGuardCode feat s (base.add off) where
  pushR11 := by
    have h0 := h.bytesAt_entry hload 0 (push64 r11) (by decide +kernel) (by decide +kernel)
    rwa [addr_add_zero] at h0
  testWidth := h.bytesAt_entry hload 2 (test64rr rcx rcx) (by decide +kernel) (by decide +kernel)
  jeDone := h.bytesAt_entry hload 5 (jccRel8 .e 14) (by decide +kernel) (by decide +kernel)
  leaLast := h.bytesAt_entry hload 7 (lea64Disp r11 rcx (-1)) (by decide +kernel) (by decide +kernel)
  addLast := h.bytesAt_entry hload 11 (alu64rr .add r11 rax) (by decide +kernel) (by decide +kernel)
  jaeDone := h.bytesAt_entry hload 14 (jccRel8 .ae 5) (by decide +kernel) (by decide +kernel)
  popR11 := h.bytesAt_entry hload 16 (pop64 r11) (by decide +kernel) (by decide +kernel)
  xorRax := h.bytesAt_entry hload 18 (alu32rr .xor rax rax) (by decide +kernel) (by decide +kernel)
  ret := h.bytesAt_entry hload 20 (ret) (by decide +kernel) (by decide +kernel)
  loadCtx := h.bytesAt_entry hload 21 (mov64rm r11 rsp 32) (by decide +kernel) (by decide +kernel)

theorem StoreHelperAt.extPrologue {feat : Features} {s : State} {base : Addr}
    {buf : ByteArray} {off : Nat} {disp : Int32} (hload : CodeBuf.LoadedX64 feat s base buf)
    (h : StoreHelperAt buf off disp) :
    ExtPrologueCode feat s (base.add off) where
  pushR10 := h.bytesAt_entry hload 221 (push64 r10) (by decide +kernel) (by decide +kernel)
  pushR12 := h.bytesAt_entry hload 223 (push64 r12) (by decide +kernel) (by decide +kernel)
  pushR13 := h.bytesAt_entry hload 225 (push64 r13) (by decide +kernel) (by decide +kernel)
  pushR14 := h.bytesAt_entry hload 227 (push64 r14) (by decide +kernel) (by decide +kernel)
  loadCtx := h.bytesAt_entry hload 229 (mov64rm r11 rsp 64) (by decide +kernel) (by decide +kernel)
  loadCount := h.bytesAt_entry hload 234 (mov64rm r12 r11 0x110) (by decide +kernel) (by decide +kernel)
  testCount := h.bytesAt_entry hload 241 (test64rr r12 r12) (by decide +kernel) (by decide +kernel)
  jeFailEmpty := h.bytesAt_entry hload 244 (jccRel32 .e 182) (by decide +kernel) (by decide +kernel)
  loadTable := h.bytesAt_entry hload 250 (mov64rm r11 r11 0x108) (by decide +kernel) (by decide +kernel)
  testTable := h.bytesAt_entry hload 257 (test64rr r11 r11) (by decide +kernel) (by decide +kernel)
  jeFailNull := h.bytesAt_entry hload 260 (jccRel32 .e 166) (by decide +kernel) (by decide +kernel)
  zeroLo := h.bytesAt_entry hload 266 (alu32rr .xor r13 r13) (by decide +kernel) (by decide +kernel)

theorem StoreHelperAt.searchLoop {feat : Features} {s : State} {base : Addr}
    {buf : ByteArray} {off : Nat} {disp : Int32} (hload : CodeBuf.LoadedX64 feat s base buf)
    (h : StoreHelperAt buf off disp) :
    SearchLoopCode feat s (base.add off) where
  cmpLoHi := h.bytesAt_entry hload 269 (alu64rr .cmp r13 r12) (by decide +kernel) (by decide +kernel)
  jaeDone := h.bytesAt_entry hload 272 (jccRel32 .ae 46) (by decide +kernel) (by decide +kernel)
  movHi := h.bytesAt_entry hload 278 (mov64rr r14 r12) (by decide +kernel) (by decide +kernel)
  subLo := h.bytesAt_entry hload 281 (alu64rr .sub r14 r13) (by decide +kernel) (by decide +kernel)
  halve := h.bytesAt_entry hload 284 (shift64imm .shr r14 1) (by decide +kernel) (by decide +kernel)
  addLo := h.bytesAt_entry hload 288 (alu64rr .add r14 r13) (by decide +kernel) (by decide +kernel)
  movMid := h.bytesAt_entry hload 291 (mov64rr r10 r14) (by decide +kernel) (by decide +kernel)
  scale := h.bytesAt_entry hload 294 (shift64imm .shl r10 5) (by decide +kernel) (by decide +kernel)
  addTable := h.bytesAt_entry hload 298 (alu64rr .add r10 r11) (by decide +kernel) (by decide +kernel)
  loadKey := h.bytesAt_entry hload 301 (mov64rm r10 r10 0) (by decide +kernel) (by decide +kernel)
  cmpKey := h.bytesAt_entry hload 304 (alu64rr .cmp rax r10) (by decide +kernel) (by decide +kernel)
  cmovbHi := h.bytesAt_entry hload 307 (cmovcc64rr .b r12 r14) (by decide +kernel) (by decide +kernel)
  leaMid1 := h.bytesAt_entry hload 311 (lea64Disp r14 r14 1) (by decide +kernel) (by decide +kernel)
  cmovaeLo := h.bytesAt_entry hload 315 (cmovcc64rr .ae r13 r14) (by decide +kernel) (by decide +kernel)
  jmpLoop := h.bytesAt_entry hload 319 (jmpRel32 (-55)) (by decide +kernel) (by decide +kernel)

theorem StoreHelperAt.candidate {feat : Features} {s : State} {base : Addr}
    {buf : ByteArray} {off : Nat} {disp : Int32} (hload : CodeBuf.LoadedX64 feat s base buf)
    (h : StoreHelperAt buf off disp) :
    CandidateCode feat s (base.add off) where
  testLo := h.bytesAt_entry hload 324 (test64rr r13 r13) (by decide +kernel) (by decide +kernel)
  jeFail := h.bytesAt_entry hload 327 (jccRel32 .e 99) (by decide +kernel) (by decide +kernel)
  decLo := h.bytesAt_entry hload 333 (alu64ri32 .sub r13 1) (by decide +kernel) (by decide +kernel)
  scale := h.bytesAt_entry hload 337 (shift64imm .shl r13 5) (by decide +kernel) (by decide +kernel)
  addEntry := h.bytesAt_entry hload 341 (alu64rr .add r11 r13) (by decide +kernel) (by decide +kernel)
  movVaddr := h.bytesAt_entry hload 344 (mov64rr r12 rax) (by decide +kernel) (by decide +kernel)
  loadVmAddr := h.bytesAt_entry hload 347 (mov64rm r13 r11 0) (by decide +kernel) (by decide +kernel)
  subVmAddr := h.bytesAt_entry hload 350 (alu64rr .sub r12 r13) (by decide +kernel) (by decide +kernel)
  jbFail := h.bytesAt_entry hload 353 (jccRel32 .b 73) (by decide +kernel) (by decide +kernel)
  loadLen := h.bytesAt_entry hload 359 (mov64rm r13 r11 8) (by decide +kernel) (by decide +kernel)
  subWidth := h.bytesAt_entry hload 363 (alu64rr .sub r13 rcx) (by decide +kernel) (by decide +kernel)
  jbGrow := h.bytesAt_entry hload 366 (jccRel32 .b 245) (by decide +kernel) (by decide +kernel)
  cmpOff := h.bytesAt_entry hload 372 (alu64rr .cmp r12 r13) (by decide +kernel) (by decide +kernel)
  jaGrow := h.bytesAt_entry hload 375 (jccRel32 .a 236) (by decide +kernel) (by decide +kernel)
  loadFlags := h.bytesAt_entry hload 381 (mov32rm r13 r11 24) (by decide +kernel) (by decide +kernel)
  andFlags := h.bytesAt_entry hload 385 (alu32ri32 .and r13 3) (by decide +kernel) (by decide +kernel)
  cmpWritable := h.bytesAt_entry hload 389 (alu32ri32 .cmp r13 1) (by decide +kernel) (by decide +kernel)
  jeHit := h.bytesAt_entry hload 393 (jccRel32 .e 15) (by decide +kernel) (by decide +kernel)
  cmpCow := h.bytesAt_entry hload 399 (alu32ri32 .cmp r13 2) (by decide +kernel) (by decide +kernel)
  jeCow := h.bytesAt_entry hload 403 (jccRel32 .e 36) (by decide +kernel) (by decide +kernel)
  jmpFail := h.bytesAt_entry hload 409 (jmpRel32 18) (by decide +kernel) (by decide +kernel)

theorem StoreHelperAt.hit {feat : Features} {s : State} {base : Addr}
    {buf : ByteArray} {off : Nat} {disp : Int32} (hload : CodeBuf.LoadedX64 feat s base buf)
    (h : StoreHelperAt buf off disp) :
    HitCode feat s (base.add off) where
  loadHostPtr := h.bytesAt_entry hload 414 (mov64rm rax r11 16) (by decide +kernel) (by decide +kernel)
  addOff := h.bytesAt_entry hload 418 (alu64rr .add rax r12) (by decide +kernel) (by decide +kernel)
  popR14 := h.bytesAt_entry hload 421 (pop64 r14) (by decide +kernel) (by decide +kernel)
  popR13 := h.bytesAt_entry hload 423 (pop64 r13) (by decide +kernel) (by decide +kernel)
  popR12 := h.bytesAt_entry hload 425 (pop64 r12) (by decide +kernel) (by decide +kernel)
  popR10 := h.bytesAt_entry hload 427 (pop64 r10) (by decide +kernel) (by decide +kernel)
  popR11 := h.bytesAt_entry hload 429 (pop64 r11) (by decide +kernel) (by decide +kernel)
  ret := h.bytesAt_entry hload 431 (ret) (by decide +kernel) (by decide +kernel)

theorem StoreHelperAt.fail {feat : Features} {s : State} {base : Addr}
    {buf : ByteArray} {off : Nat} {disp : Int32} (hload : CodeBuf.LoadedX64 feat s base buf)
    (h : StoreHelperAt buf off disp) :
    FailCode feat s (base.add off) where
  popR14 := h.bytesAt_entry hload 432 (pop64 r14) (by decide +kernel) (by decide +kernel)
  popR13 := h.bytesAt_entry hload 434 (pop64 r13) (by decide +kernel) (by decide +kernel)
  popR12 := h.bytesAt_entry hload 436 (pop64 r12) (by decide +kernel) (by decide +kernel)
  popR10 := h.bytesAt_entry hload 438 (pop64 r10) (by decide +kernel) (by decide +kernel)
  popR11 := h.bytesAt_entry hload 440 (pop64 r11) (by decide +kernel) (by decide +kernel)
  xorRax := h.bytesAt_entry hload 442 (alu32rr .xor rax rax) (by decide +kernel) (by decide +kernel)
  ret := h.bytesAt_entry hload 444 (ret) (by decide +kernel) (by decide +kernel)

theorem StoreHelperAt.cow {feat : Features} {s : State} {base : Addr}
    {buf : ByteArray} {off : Nat} {disp : Int32} (hload : CodeBuf.LoadedX64 feat s base buf)
    (h : StoreHelperAt buf off disp) :
    CowCode feat s (base.add off) where
  loadCtx := h.bytesAt_entry hload 445 (mov64rm r13 rsp 64) (by decide +kernel) (by decide +kernel)
  loadTramp := h.bytesAt_entry hload 450 (mov64rm r14 r13 0xB0) (by decide +kernel) (by decide +kernel)
  testCu := h.bytesAt_entry hload 457 (test64rr r15 r15) (by decide +kernel) (by decide +kernel)
  jgeKeep := h.bytesAt_entry hload 460 (jccRel8 .ge 3) (by decide +kernel) (by decide +kernel)
  dropTramp := h.bytesAt_entry hload 462 (alu32rr .xor r14 r14) (by decide +kernel) (by decide +kernel)
  testTramp := h.bytesAt_entry hload 465 (test64rr r14 r14) (by decide +kernel) (by decide +kernel)
  jeFail := h.bytesAt_entry hload 468 (jccRel32 .e (-42)) (by decide +kernel) (by decide +kernel)
  pushRax := h.bytesAt_entry hload 474 (push64 rax) (by decide +kernel) (by decide +kernel)
  pushRcx := h.bytesAt_entry hload 475 (push64 rcx) (by decide +kernel) (by decide +kernel)
  pushRdx := h.bytesAt_entry hload 476 (push64 rdx) (by decide +kernel) (by decide +kernel)
  pushRsi := h.bytesAt_entry hload 477 (push64 rsi) (by decide +kernel) (by decide +kernel)
  pushRdi := h.bytesAt_entry hload 478 (push64 rdi) (by decide +kernel) (by decide +kernel)
  pushR8 := h.bytesAt_entry hload 479 (push64 r8) (by decide +kernel) (by decide +kernel)
  pushR9 := h.bytesAt_entry hload 481 (push64 r9) (by decide +kernel) (by decide +kernel)
  movArg := h.bytesAt_entry hload 483 (mov64rr rdi r13) (by decide +kernel) (by decide +kernel)
  storeCu := h.bytesAt_entry hload 486 (mov64mr rdi 0x58 r15) (by decide +kernel) (by decide +kernel)
  storeFaultVaddr := h.bytesAt_entry hload 490 (mov64mr rdi 0xF8 rax) (by decide +kernel) (by decide +kernel)
  storeFaultLen := h.bytesAt_entry hload 497 (mov32mr rdi 0x100 rcx) (by decide +kernel) (by decide +kernel)
  storeFaultKind := h.bytesAt_entry hload 503 (mov32mi rdi 0x104 2) (by decide +kernel) (by decide +kernel)
  clearExit := h.bytesAt_entry hload 513 (mov32mi rdi 0x60 0) (by decide +kernel) (by decide +kernel)
  saveXmm5 := h.bytesAt_entry hload 520 (movqGprFromXmmBytes rax 5) (by decide +kernel) (by decide +kernel)
  pushXmm5 := h.bytesAt_entry hload 525 (push64 rax) (by decide +kernel) (by decide +kernel)
  saveXmm6 := h.bytesAt_entry hload 526 (movqGprFromXmmBytes rax 6) (by decide +kernel) (by decide +kernel)
  pushXmm6 := h.bytesAt_entry hload 531 (push64 rax) (by decide +kernel) (by decide +kernel)
  callTramp := h.bytesAt_entry hload 532 (callReg r14) (by decide +kernel) (by decide +kernel)
  popXmm6 := h.bytesAt_entry hload 535 (pop64 rax) (by decide +kernel) (by decide +kernel)
  restoreXmm6 := h.bytesAt_entry hload 536 (movqXmmFromGprBytes 6 rax) (by decide +kernel) (by decide +kernel)
  popXmm5 := h.bytesAt_entry hload 541 (pop64 rax) (by decide +kernel) (by decide +kernel)
  restoreXmm5 := h.bytesAt_entry hload 542 (movqXmmFromGprBytes 5 rax) (by decide +kernel) (by decide +kernel)
  loadCu := h.bytesAt_entry hload 547 (mov64rm r15 r13 0x58) (by decide +kernel) (by decide +kernel)
  loadExit := h.bytesAt_entry hload 551 (mov32rm rax r13 0x60) (by decide +kernel) (by decide +kernel)
  testExit := h.bytesAt_entry hload 555 (test32rr rax rax) (by decide +kernel) (by decide +kernel)
  jneFailPop := h.bytesAt_entry hload 557 (jccRel32 .ne 40) (by decide +kernel) (by decide +kernel)
  movArgRefresh := h.bytesAt_entry hload 563 (mov64rr rdi r13) (by decide +kernel) (by decide +kernel)
  loadEntryRsp := h.bytesAt_entry hload 566 (mov64rm rsi rsp 160) (by decide +kernel) (by decide +kernel)
  popR9 := h.bytesAt_entry hload 579 (pop64 r9) (by decide +kernel) (by decide +kernel)
  popR8 := h.bytesAt_entry hload 581 (pop64 r8) (by decide +kernel) (by decide +kernel)
  popRdi := h.bytesAt_entry hload 583 (pop64 rdi) (by decide +kernel) (by decide +kernel)
  popRsi := h.bytesAt_entry hload 584 (pop64 rsi) (by decide +kernel) (by decide +kernel)
  popRdx := h.bytesAt_entry hload 585 (pop64 rdx) (by decide +kernel) (by decide +kernel)
  popRcx := h.bytesAt_entry hload 586 (pop64 rcx) (by decide +kernel) (by decide +kernel)
  popRax := h.bytesAt_entry hload 587 (pop64 rax) (by decide +kernel) (by decide +kernel)
  popR14 := h.bytesAt_entry hload 588 (pop64 r14) (by decide +kernel) (by decide +kernel)
  popR13 := h.bytesAt_entry hload 590 (pop64 r13) (by decide +kernel) (by decide +kernel)
  popR12 := h.bytesAt_entry hload 592 (pop64 r12) (by decide +kernel) (by decide +kernel)
  popR10 := h.bytesAt_entry hload 594 (pop64 r10) (by decide +kernel) (by decide +kernel)
  popR11 := h.bytesAt_entry hload 596 (pop64 r11) (by decide +kernel) (by decide +kernel)
  jmpRetry := h.bytesAt_entry hload 598 (jmpRel32 (-603)) (by decide +kernel) (by decide +kernel)

theorem StoreHelperAt.cowFail {feat : Features} {s : State} {base : Addr}
    {buf : ByteArray} {off : Nat} {disp : Int32} (hload : CodeBuf.LoadedX64 feat s base buf)
    (h : StoreHelperAt buf off disp) :
    CowFailCode feat s (base.add off) where
  popR9 := h.bytesAt_entry hload 603 (pop64 r9) (by decide +kernel) (by decide +kernel)
  popR8 := h.bytesAt_entry hload 605 (pop64 r8) (by decide +kernel) (by decide +kernel)
  popRdi := h.bytesAt_entry hload 607 (pop64 rdi) (by decide +kernel) (by decide +kernel)
  popRsi := h.bytesAt_entry hload 608 (pop64 rsi) (by decide +kernel) (by decide +kernel)
  popRdx := h.bytesAt_entry hload 609 (pop64 rdx) (by decide +kernel) (by decide +kernel)
  popRcx := h.bytesAt_entry hload 610 (pop64 rcx) (by decide +kernel) (by decide +kernel)
  popRax := h.bytesAt_entry hload 611 (pop64 rax) (by decide +kernel) (by decide +kernel)
  jmpFail := h.bytesAt_entry hload 612 (jmpRel32 (-185)) (by decide +kernel) (by decide +kernel)

theorem StoreHelperAt.growCheck {feat : Features} {s : State} {base : Addr}
    {buf : ByteArray} {off : Nat} {disp : Int32} (hload : CodeBuf.LoadedX64 feat s base buf)
    (h : StoreHelperAt buf off disp) :
    GrowCheckCode feat s (base.add off) where
  loadFlags := h.bytesAt_entry hload 617 (mov32rm r13 r11 24) (by decide +kernel) (by decide +kernel)
  andFlags := h.bytesAt_entry hload 621 (alu32ri32 .and r13 6) (by decide +kernel) (by decide +kernel)
  jneCow := h.bytesAt_entry hload 625 (jccRel32 .ne (-186)) (by decide +kernel) (by decide +kernel)
  jmpFail := h.bytesAt_entry hload 631 (jmpRel32 (-204)) (by decide +kernel) (by decide +kernel)

#trjitt_verify_axioms StoreHelperAt.regionStack
#trjitt_verify_axioms StoreHelperAt.regionInput
#trjitt_verify_axioms StoreHelperAt.regionHeap
#trjitt_verify_axioms StoreHelperAt.wrapGuard
#trjitt_verify_axioms StoreHelperAt.extPrologue
#trjitt_verify_axioms StoreHelperAt.searchLoop
#trjitt_verify_axioms StoreHelperAt.candidate
#trjitt_verify_axioms StoreHelperAt.hit
#trjitt_verify_axioms StoreHelperAt.fail
#trjitt_verify_axioms StoreHelperAt.cow
#trjitt_verify_axioms StoreHelperAt.cowFail
#trjitt_verify_axioms StoreHelperAt.growCheck

/-- Every instruction of the helper in address order, the refresh call with displacement `0`. -/
def storeHelperListing : List (List Byte) := [
  push64 r11,
  test64rr rcx rcx,
  jccRel8 .e 14,
  lea64Disp r11 rcx (-1),
  alu64rr .add r11 rax,
  jccRel8 .ae 5,
  pop64 r11,
  alu32rr .xor rax rax,
  ret,
  mov64rm r11 rsp 32,
  push64 rax,
  shift64imm .shr rax 32,
  alu64ri32 .cmp rax 2,
  pop64 rax,
  jccRel8 .ne 53,
  push64 rax,
  mov32rr rax rax,
  mov64rm r11 rsp 40,
  mov64rm r11 r11 0xD0,
  alu64rr .sub r11 rcx,
  jccRel8 .b 27,
  alu64rr .cmp rax r11,
  jccRel8 .a 22,
  mov64rm r11 rsp 40,
  mov64rm r11 r11 0xC8,
  alu64rr .add rax r11,
  alu64ri32 .add rsp 8,
  pop64 r11,
  ret,
  pop64 rax,
  mov64rm r11 rsp 32,
  push64 rax,
  shift64imm .shr rax 32,
  alu64ri32 .cmp rax 4,
  pop64 rax,
  jccRel8 .ne 53,
  push64 rax,
  mov32rr rax rax,
  mov64rm r11 rsp 40,
  mov64rm r11 r11 0xF0,
  alu64rr .sub r11 rcx,
  jccRel8 .b 27,
  alu64rr .cmp rax r11,
  jccRel8 .a 22,
  mov64rm r11 rsp 40,
  mov64rm r11 r11 0xE8,
  alu64rr .add rax r11,
  alu64ri32 .add rsp 8,
  pop64 r11,
  ret,
  pop64 rax,
  mov64rm r11 rsp 32,
  push64 rax,
  shift64imm .shr rax 32,
  alu64ri32 .cmp rax 3,
  pop64 rax,
  jccRel8 .ne 53,
  push64 rax,
  mov32rr rax rax,
  mov64rm r11 rsp 40,
  mov64rm r11 r11 0xE0,
  alu64rr .sub r11 rcx,
  jccRel8 .b 27,
  alu64rr .cmp rax r11,
  jccRel8 .a 22,
  mov64rm r11 rsp 40,
  mov64rm r11 r11 0xD8,
  alu64rr .add rax r11,
  alu64ri32 .add rsp 8,
  pop64 r11,
  ret,
  pop64 rax,
  mov64rm r11 rsp 32,
  push64 r10,
  push64 r12,
  push64 r13,
  push64 r14,
  mov64rm r11 rsp 64,
  mov64rm r12 r11 0x110,
  test64rr r12 r12,
  jccRel32 .e 182,
  mov64rm r11 r11 0x108,
  test64rr r11 r11,
  jccRel32 .e 166,
  alu32rr .xor r13 r13,
  alu64rr .cmp r13 r12,
  jccRel32 .ae 46,
  mov64rr r14 r12,
  alu64rr .sub r14 r13,
  shift64imm .shr r14 1,
  alu64rr .add r14 r13,
  mov64rr r10 r14,
  shift64imm .shl r10 5,
  alu64rr .add r10 r11,
  mov64rm r10 r10 0,
  alu64rr .cmp rax r10,
  cmovcc64rr .b r12 r14,
  lea64Disp r14 r14 1,
  cmovcc64rr .ae r13 r14,
  jmpRel32 (-55),
  test64rr r13 r13,
  jccRel32 .e 99,
  alu64ri32 .sub r13 1,
  shift64imm .shl r13 5,
  alu64rr .add r11 r13,
  mov64rr r12 rax,
  mov64rm r13 r11 0,
  alu64rr .sub r12 r13,
  jccRel32 .b 73,
  mov64rm r13 r11 8,
  alu64rr .sub r13 rcx,
  jccRel32 .b 245,
  alu64rr .cmp r12 r13,
  jccRel32 .a 236,
  mov32rm r13 r11 24,
  alu32ri32 .and r13 3,
  alu32ri32 .cmp r13 1,
  jccRel32 .e 15,
  alu32ri32 .cmp r13 2,
  jccRel32 .e 36,
  jmpRel32 18,
  mov64rm rax r11 16,
  alu64rr .add rax r12,
  pop64 r14,
  pop64 r13,
  pop64 r12,
  pop64 r10,
  pop64 r11,
  ret,
  pop64 r14,
  pop64 r13,
  pop64 r12,
  pop64 r10,
  pop64 r11,
  alu32rr .xor rax rax,
  ret,
  mov64rm r13 rsp 64,
  mov64rm r14 r13 0xB0,
  test64rr r15 r15,
  jccRel8 .ge 3,
  alu32rr .xor r14 r14,
  test64rr r14 r14,
  jccRel32 .e (-42),
  push64 rax,
  push64 rcx,
  push64 rdx,
  push64 rsi,
  push64 rdi,
  push64 r8,
  push64 r9,
  mov64rr rdi r13,
  mov64mr rdi 0x58 r15,
  mov64mr rdi 0xF8 rax,
  mov32mr rdi 0x100 rcx,
  mov32mi rdi 0x104 2,
  mov32mi rdi 0x60 0,
  movqGprFromXmmBytes rax 5,
  push64 rax,
  movqGprFromXmmBytes rax 6,
  push64 rax,
  callReg r14,
  pop64 rax,
  movqXmmFromGprBytes 6 rax,
  pop64 rax,
  movqXmmFromGprBytes 5 rax,
  mov64rm r15 r13 0x58,
  mov32rm rax r13 0x60,
  test32rr rax rax,
  jccRel32 .ne 40,
  mov64rr rdi r13,
  mov64rm rsi rsp 160,
  callRel32 0,
  pop64 r9,
  pop64 r8,
  pop64 rdi,
  pop64 rsi,
  pop64 rdx,
  pop64 rcx,
  pop64 rax,
  pop64 r14,
  pop64 r13,
  pop64 r12,
  pop64 r10,
  pop64 r11,
  jmpRel32 (-603),
  pop64 r9,
  pop64 r8,
  pop64 rdi,
  pop64 rsi,
  pop64 rdx,
  pop64 rcx,
  pop64 rax,
  jmpRel32 (-185),
  mov32rm r13 r11 24,
  alu32ri32 .and r13 6,
  jccRel32 .ne (-186),
  jmpRel32 (-204)]

/-- The listing tiles the helper: its encodings, concatenated, are `storeHelperBytes`. -/
theorem storeHelperListing_bytes : storeHelperListing.flatten.map byteToU8 = storeHelperBytes := by
  decide +kernel

#trjitt_verify_axioms storeHelperListing_bytes

/-! ## 7. The placement follows from the emission -/

theorem u32LEBytes_pack (b0 b1 b2 b3 : UInt8) :
    CodeBuf.u32LEBytes
      (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)) =
      [b0, b1, b2, b3] := by
  have h0 : (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) |||
      (b3.toUInt32 <<< 24)).toUInt8 = b0 := by trjitt_bv_arith
  have h1 : ((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) |||
      (b3.toUInt32 <<< 24)) >>> 8).toUInt8 = b1 := by trjitt_bv_arith
  have h2 : ((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) |||
      (b3.toUInt32 <<< 24)) >>> 16).toUInt8 = b2 := by trjitt_bv_arith
  have h3 : ((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) |||
      (b3.toUInt32 <<< 24)) >>> 24).toUInt8 = b3 := by trjitt_bv_arith
  simp only [CodeBuf.u32LEBytes, h0, h1, h2, h3]

/-- The four bytes at `pos` are the little-endian bytes of the word `readI32LE` reads there. -/
theorem sliceAt_of_readI32LE {buf : ByteArray} {pos : Nat} {d : Int32}
    (hb : pos + 4 ≤ buf.size) (h : CodeBuf.readI32LE buf pos = d) :
    CodeBuf.SliceAt buf pos (CodeBuf.i32LEBytes d) := by
  subst h
  have hw : (CodeBuf.readI32LE buf pos).toUInt32 = Sbpf.readU32LE buf pos := by
    simp [CodeBuf.readI32LE]
  rw [CodeBuf.i32LEBytes, hw, Sbpf.readU32LE, u32LEBytes_pack]
  refine ⟨hb, fun i hi => ?_⟩
  have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    simp only [List.length_cons, List.length_nil] at hi; omega
  rcases hi4 with rfl | rfl | rfl | rfl <;> rfl

set_option maxRecDepth 100000 in
/-- The pre-fixup buffer `cb` holds the helper's output at `off`, the helper's own fixup is in
    `cb.fixups` at `off + 575`, and every other fixup slot lies outside the helper. Then the
    resolved image holds the helper at `off`, its refresh call resolved to target `refTgt`. -/
theorem StoreHelperAt.of_applyX64Rel32Fixups {ver : Version} {cfg : AgaveConfig}
    {b cb : CodeBuf} {refTgt : UInt32} {off : Nat} (targetOffs : Array UInt32)
    (pcTableId : UInt32) {po : UInt32} {kind : UInt8}
    (hgap : (cfg.enableStackFrameGaps && decide (cfg.stackFrameSize > 0)) = false)
    (hem : EmittedAt b (emitX64TranslateHelper ver cfg true b (some refTgt)) cb.bytes off)
    (hmem : (po, refTgt, kind) ∈ cb.fixups.toList)
    (hpo : po.toNat = off + storeHelperCallSlot)
    (hkind : kind ≠ fixupKindPcTableEntry) (htgt : refTgt.toNat < targetOffs.size)
    (hdisj : ∀ f ∈ cb.fixups.toList, f ≠ (po, refTgt, kind) →
      f.1.toNat + 4 ≤ off ∨ off + storeHelperBytes.length ≤ f.1.toNat) :
    StoreHelperAt (applyX64Rel32Fixups cb targetOffs pcTableId) off
      (rel32Disp (off + storeHelperCallSlot + 4) targetOffs[refTgt.toNat]!.toNat) := by
  have hsz := storeHelper_size ver cfg b refTgt hgap
  have hbytes := storeHelper_bytes ver cfg b refTgt hgap
  obtain ⟨_, hbnd, hget⟩ := hem
  rw [hsz, Nat.add_sub_cancel_left] at hbnd hget
  have hlen := storeHelperBytes_length
  have hslot : storeHelperCallSlot = 575 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [applyX64Rel32Fixups_size cb targetOffs pcTableId, hlen]; exact hbnd
  · intro k hk hfix
    have hk' : k < 636 := by omega
    have hs : CodeBuf.SliceAt cb.bytes (off + k) [storeHelperBytes[k]] := by
      refine ⟨by simp only [List.length_cons, List.length_nil]; omega, fun i hi => ?_⟩
      have hi0 : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
      subst hi0
      rw [Nat.add_zero, hget k hk', hbytes, List.getElem_cons_zero]
      exact (CodeBuf.sliceAt_pushBytes b.bytes storeHelperBytes).2 k hk
    have hfin := sliceAt_applyX64Rel32Fixups_disjoint cb targetOffs pcTableId (off + k)
      [storeHelperBytes[k]] hs (by
        intro f hf
        simp only [List.length_cons, List.length_nil]
        by_cases hfe : f = (po, refTgt, kind)
        · subst hfe
          show po.toNat + 4 ≤ off + k ∨ off + k + (0 + 1) ≤ po.toNat
          rw [hpo]; omega
        · rcases hdisj f hf hfe with h1 | h1
          · exact Or.inl (by omega)
          · exact Or.inr (by omega))
    exact hfin.2 0 (by simp)
  · have hread := applyX64Rel32Fixups_readI32LE_target cb targetOffs pcTableId po refTgt kind
      hmem hkind htgt (by rw [hpo]; omega) (by
        intro f hf hfe
        rcases hdisj f hf hfe with h1 | h1
        · exact Or.inl (by omega)
        · exact Or.inr (by omega))
    rw [hpo] at hread
    exact sliceAt_of_readI32LE
      (by rw [applyX64Rel32Fixups_size cb targetOffs pcTableId]; omega) hread

/-- The case where the helper's buffer is a prefix of `cb`: the helper sits at `b.bytes.size`. -/
theorem StoreHelperAt.of_isPrefix {ver : Version} {cfg : AgaveConfig} {b cb : CodeBuf}
    {refTgt : UInt32} (targetOffs : Array UInt32) (pcTableId : UInt32)
    (hgap : (cfg.enableStackFrameGaps && decide (cfg.stackFrameSize > 0)) = false)
    (hpre : CodeBuf.IsPrefix (emitX64TranslateHelper ver cfg true b (some refTgt)).bytes cb.bytes)
    (hsize : b.bytes.size + storeHelperCallSlot < 2 ^ 32)
    (hmem : ((b.bytes.size + storeHelperCallSlot).toUInt32, refTgt, fixupKindRel32) ∈
      cb.fixups.toList)
    (htgt : refTgt.toNat < targetOffs.size)
    (hdisj : ∀ f ∈ cb.fixups.toList,
      f ≠ ((b.bytes.size + storeHelperCallSlot).toUInt32, refTgt, fixupKindRel32) →
      f.1.toNat + 4 ≤ b.bytes.size ∨ b.bytes.size + storeHelperBytes.length ≤ f.1.toNat) :
    StoreHelperAt (applyX64Rel32Fixups cb targetOffs pcTableId) b.bytes.size
      (rel32Disp (b.bytes.size + storeHelperCallSlot + 4) targetOffs[refTgt.toNat]!.toNat) :=
  StoreHelperAt.of_applyX64Rel32Fixups targetOffs pcTableId hgap
    (EmittedAt.of_isPrefix (by rw [storeHelper_size ver cfg b refTgt hgap]; omega) hpre)
    hmem (by simp only [Nat.toUInt32, UInt32.toNat_ofNat']; omega) (by decide) htgt hdisj

/-- The helper emitted into an empty buffer and resolved against a one-entry target table. -/
theorem storeHelperAt_standalone (ver : Version) (cfg : AgaveConfig)
    (hgap : (cfg.enableStackFrameGaps && decide (cfg.stackFrameSize > 0)) = false) :
    StoreHelperAt
      (applyX64Rel32Fixups (emitX64TranslateHelper ver cfg true {} (some 0)) #[0] 0) 0
      (rel32Disp 579 0) := by
  have hemp : ({} : CodeBuf).fixups = #[] := by decide
  have hfix := storeHelper_fixups ver cfg {} 0 hgap
  rw [hemp] at hfix
  have h := StoreHelperAt.of_isPrefix (ver := ver) (cfg := cfg) (b := {})
    (cb := emitX64TranslateHelper ver cfg true {} (some 0)) (refTgt := 0) #[0] 0 hgap
    (CodeBuf.IsPrefix.refl _) (by decide) (by rw [hfix]; simp) (by decide) (by
      intro f hf hne
      rw [hfix] at hf
      simp only [List.push_toArray, List.nil_append, List.mem_singleton] at hf
      exact absurd hf hne)
  exact h

#trjitt_verify_axioms StoreHelperAt.of_applyX64Rel32Fixups
#trjitt_verify_axioms StoreHelperAt.of_isPrefix
#trjitt_verify_axioms storeHelperAt_standalone

end Trjitt.Backend.X64StoreFaultLayout
