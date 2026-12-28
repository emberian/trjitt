import Trjitt.Backend.X64CodeBuf

/-!
# One append per x86-64 instruction

The emitters of `X64CodeBuf` push an instruction field by field: prefix, opcode, ModRM, SIB,
displacement, immediate. Each push tests ownership and capacity again. Here an instruction of at
most eight bytes is first assembled in a register, together with its length, and appended once
(`pushPacked`). Only the choice of the word and the length depends on the operands, so the common
encodings need no branches. The `@[csimp]` equations keep the field-wise definitions as the ones
all instruction proofs refer to.
-/

namespace Trjitt.Backend.X64CodeBuf

open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend.X64IsaLemmas

/-! ## 1. The primitive -/

def packedLoop : Nat → UInt64 → ByteArray → ByteArray
  | 0, _, buf => buf
  | k + 1, w, buf => packedLoop k (w >>> 8) (buf.push w.toUInt8)

/-- Append the low `n` bytes of `w`, lowest first, with one ownership and capacity check. -/
@[extern "trjitt_ba_push_packed"]
def pushPacked (buf : ByteArray) (w : UInt64) (n : UInt8) : ByteArray :=
  packedLoop n.toNat w buf

/-- Always inlined: whoever emits takes the record apart once and hands on just the bytes. An
    out-of-line function on the *record* would be a trap. The compiler may then read `b.bytes.size` for a
    jump after the next instruction, holds the bytes for that, and the append copies the whole program. -/
@[inline] def emitWord (b : CodeBuf) (w : UInt64) (n : UInt8) : CodeBuf :=
  match b with
  | ⟨bytes, pcs, fs⟩ => ⟨pushPacked bytes w n, pcs, fs⟩

/-- Put `x` in front of the bytes of `w`. The highest byte of `w` is lost. -/
@[inline] def packByte (x : UInt8) (w : UInt64) : UInt64 := x.toUInt64 + w * 256

private theorem packedLoop_congr (k : Nat) (v w : UInt64) (buf : ByteArray)
    (h : v.toNat % 2 ^ (8 * k) = w.toNat % 2 ^ (8 * k)) :
    packedLoop k v buf = packedLoop k w buf := by
  induction k generalizing v w buf with
  | zero => rfl
  | succ k ih =>
    have hp : 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) := by
      rw [show 8 * (k + 1) = 8 + 8 * k by omega, Nat.pow_add]
    rw [hp, Nat.mod_mul, Nat.mod_mul] at h
    have hv := Nat.mod_lt v.toNat (show 0 < 256 by decide)
    have hw := Nat.mod_lt w.toNat (show 0 < 256 by decide)
    have low : v.toUInt8 = w.toUInt8 := by
      apply UInt8.toNat_inj.mp
      rw [UInt64.toNat_toUInt8, UInt64.toNat_toUInt8]
      omega
    rw [packedLoop, packedLoop, low]
    apply ih
    have s : ∀ x : UInt64, (x >>> 8).toNat = x.toNat / 256 := by
      intro x
      rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      rfl
    rw [s, s]
    omega

theorem packedLoop_cons (k : Nat) (hk : k ≤ 7) (x : UInt8) (w : UInt64) (buf : ByteArray) :
    packedLoop (k + 1) (packByte x w) buf = packedLoop k w (buf.push x) := by
  have hx := x.toNat_lt
  have hn : (packByte x w).toNat = x.toNat + 256 * (w.toNat % 2 ^ 56) := by
    unfold packByte
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, show (256 : UInt64).toNat = 256 from rfl]
    omega
  have low : (packByte x w).toUInt8 = x := by
    apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8, hn]
    omega
  rw [packedLoop, low]
  apply packedLoop_congr
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, hn]
  change (x.toNat + 256 * (w.toNat % 2 ^ 56)) / 256 % _ = _
  rw [show (x.toNat + 256 * (w.toNat % 2 ^ 56)) / 256 = w.toNat % 2 ^ 56 by omega]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))

theorem packedLoop_word (v : UInt32) (buf : ByteArray) :
    packedLoop 4 v.toUInt64 buf = CodeBuf.pushWord buf v := by
  have b0 : v.toUInt64.toUInt8 = v.toUInt8 := by
    apply UInt8.toNat_inj.mp; simp
  have b1 : (v.toUInt64 >>> 8).toUInt8 = (v >>> 8).toUInt8 := by
    apply UInt8.toNat_inj.mp; simp
  have b2 : (v.toUInt64 >>> 8 >>> 8).toUInt8 = (v >>> 16).toUInt8 := by
    apply UInt8.toNat_inj.mp; simp [← Nat.shiftRight_add]
  have b3 : (v.toUInt64 >>> 8 >>> 8 >>> 8).toUInt8 = (v >>> 24).toUInt8 := by
    apply UInt8.toNat_inj.mp; simp [← Nat.shiftRight_add]
  simp only [packedLoop, CodeBuf.pushWord, b0, b1, b2, b3]

theorem packedLoop_low (v : UInt32) (buf : ByteArray) :
    packedLoop 1 v.toUInt64 buf = buf.push v.toUInt8 := by
  have b0 : v.toUInt64.toUInt8 = v.toUInt8 := by
    apply UInt8.toNat_inj.mp; simp
  simp only [packedLoop, b0]

theorem packedLoop_byte (x : UInt8) (buf : ByteArray) :
    packedLoop 1 x.toUInt64 buf = buf.push x := by
  have b0 : x.toUInt64.toUInt8 = x := by
    apply UInt8.toNat_inj.mp; simp
  simp only [packedLoop, b0]

#trjitt_verify_axioms packedLoop_cons
#trjitt_verify_axioms packedLoop_word

/-! ## 2. Operands -/

theorem int32_toInt_cases (v : Int32) : v.toInt =
    if v.toUInt32.toNat < 2147483648 then (v.toUInt32.toNat : Int) else (v.toUInt32.toNat : Int) - 4294967296 := by
  have h := v.toUInt32.toNat_lt
  change v.toBitVec.toInt = _
  rw [BitVec.toInt_eq_toNat_cond]
  change (if 2 * v.toUInt32.toNat < 2 ^ 32 then (v.toUInt32.toNat : Int)
    else (v.toUInt32.toNat : Int) - ((2 ^ 32 : Nat) : Int)) = _
  split <;> split <;> omega

/-- The range test in one comparison, without converting to `Int`. -/
@[inline] def fitsInt8Fast (v : Int32) : Bool := v.toUInt32 + 128 < 256

@[csimp] theorem fitsInt8_eq_fast : fitsInt8 = fitsInt8Fast := by
  funext v
  unfold fitsInt8 fitsInt8Fast
  apply decide_eq_decide.mpr
  rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add]
  have h := v.toUInt32.toNat_lt
  rw [int32_toInt_cases, show (128 : UInt32).toNat = 128 from rfl, show (256 : UInt32).toNat = 256 from rfl]
  split <;> omega

#trjitt_verify_axioms fitsInt8_eq_fast

/-- A prefix that is only there for the high registers. -/
@[inline] def packIf (p : Bool) (x : UInt8) (w : UInt64) : UInt64 := if p then packByte x w else w
@[inline] def lenIf (p : Bool) (n : UInt8) : UInt8 := if p then n + 1 else n

theorem pushPacked_if (p : Bool) (x : UInt8) (w : UInt64) (n : UInt8) (hn : n.toNat ≤ 7)
    (buf : ByteArray) :
    pushPacked buf (packIf p x w) (lenIf p n) = packedLoop n.toNat w (if p then buf.push x else buf) := by
  cases p
  · rfl
  · unfold pushPacked packIf lenIf
    have : (n + 1).toNat = n.toNat + 1 := by
      rw [UInt8.toNat_add, show (1 : UInt8).toNat = 1 from rfl]; omega
    simp only [↓reduceIte, this]
    exact packedLoop_cons _ hn _ _ _

@[inline] private def dispNone (base : X64Reg) (disp : Int32) : Bool := disp == 0 && base.val % 8 != 5

/-- ModRM, SIB and displacement in one word. The bytes above `memLen` are not zero. -/
@[inline] def memWord (field : Nat) (base : X64Reg) (disp : Int32) : UInt64 :=
  let d := disp.toUInt32.toUInt64
  packByte (modrmU8 (if dispNone base disp then 0 else if fitsInt8 disp then 1 else 2) field base.val)
    (if base.val % 8 == 4 then packByte 0x24 d else d)

@[inline] def memLen (base : X64Reg) (disp : Int32) : UInt8 :=
  (if base.val % 8 == 4 then 2 else 1) + (if dispNone base disp then 0 else if fitsInt8 disp then 1 else 4)

theorem memLen_le (base : X64Reg) (disp : Int32) : (memLen base disp).toNat ≤ 6 := by
  unfold memLen
  split <;> split <;> first | decide | (split <;> decide)

private theorem mem_len {a b : UInt8} {k : Nat} (h : (a + b).toNat = k) (w : UInt64) (buf : ByteArray) :
    packedLoop (a + b).toNat w buf = packedLoop k w buf := by rw [h]

theorem packedLoop_mem (field : Nat) (base : X64Reg) (disp : Int32) (buf : ByteArray) :
    packedLoop (memLen base disp).toNat (memWord field base disp) buf = pushMemRM buf field base disp := by
  rw [pushMemRM_eq_fast]
  unfold memLen memWord pushMemRMFast dispNone pushLe32iFast pushLe32Fast
  dsimp only
  cases base.val % 8 == 4 <;> cases (disp == 0 && base.val % 8 != 5) <;> cases fitsInt8 disp <;>
    simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [mem_len (k := 4 + 1) rfl, packedLoop_cons _ (by decide), packedLoop_word]
  · rw [mem_len (k := 1 + 1) rfl, packedLoop_cons _ (by decide), packedLoop_low]
  · rw [mem_len (k := 0 + 1) rfl, packedLoop_cons _ (by decide), packedLoop]
  · rw [mem_len (k := 0 + 1) rfl, packedLoop_cons _ (by decide), packedLoop]
  · rw [mem_len (k := 4 + 1 + 1) rfl, packedLoop_cons _ (by decide), packedLoop_cons _ (by decide), packedLoop_word]
  · rw [mem_len (k := 1 + 1 + 1) rfl, packedLoop_cons _ (by decide), packedLoop_cons _ (by decide), packedLoop_low]
  · rw [mem_len (k := 0 + 1 + 1) rfl, packedLoop_cons _ (by decide), packedLoop_cons _ (by decide), packedLoop]
  · rw [mem_len (k := 0 + 1 + 1) rfl, packedLoop_cons _ (by decide), packedLoop_cons _ (by decide), packedLoop]

#trjitt_verify_axioms packedLoop_mem

/-- Append one or two bytes and a memory operand. -/
theorem pushPacked_mem1 (x : UInt8) (field : Nat) (base : X64Reg) (disp : Int32) (buf : ByteArray) :
    pushPacked buf (packByte x (memWord field base disp)) (memLen base disp + 1) =
      pushMemRM (buf.push x) field base disp := by
  have h := memLen_le base disp
  unfold pushPacked
  rw [show (memLen base disp + 1).toNat = (memLen base disp).toNat + 1 by
    rw [UInt8.toNat_add, show (1 : UInt8).toNat = 1 from rfl]; omega, packedLoop_cons _ (by omega), packedLoop_mem]

theorem pushPacked_mem2 (x y : UInt8) (field : Nat) (base : X64Reg) (disp : Int32) (buf : ByteArray) :
    pushPacked buf (packByte x (packByte y (memWord field base disp))) (memLen base disp + 2) =
      pushMemRM ((buf.push x).push y) field base disp := by
  have h := memLen_le base disp
  unfold pushPacked
  rw [show (memLen base disp + 2).toNat = (memLen base disp).toNat + 1 + 1 by
    rw [UInt8.toNat_add, show (2 : UInt8).toNat = 2 from rfl]; omega,
    packedLoop_cons _ (by omega), packedLoop_cons _ (by omega), packedLoop_mem]

theorem pushPacked_memIf (p : Bool) (x y : UInt8) (field : Nat) (base : X64Reg) (disp : Int32) (buf : ByteArray) :
    pushPacked buf (packIf p x (packByte y (memWord field base disp))) (lenIf p (memLen base disp + 1)) =
      pushMemRM ((if p then buf.push x else buf).push y) field base disp := by
  have h := memLen_le base disp
  have e : (memLen base disp + 1).toNat = (memLen base disp).toNat + 1 := by
    rw [UInt8.toNat_add, show (1 : UInt8).toNat = 1 from rfl]; omega
  rw [pushPacked_if _ _ _ _ (by omega), e, packedLoop_cons _ (by omega), packedLoop_mem]

/-! ## 3. Memory instructions -/

/-- Narrow each register once. ModRM and the instruction length use the
    same mode and SIB tests. Keep both the optional 32-bit prefix and the
    unconditional 64-bit prefix outside the displacement cases. -/
@[inline] private def memBytes (bytes : ByteArray) (wide : Bool) (opc reg base : UInt8)
    (disp : UInt32) : ByteArray :=
  let rm := base % 8
  let sib := rm == 4
  let bare := disp == 0 && rm != 5
  let short := decide (disp + 128 < 256)
  let mode : UInt8 := if bare then 0 else if short then 1 else 2
  let len : UInt8 := (if sib then 2 else 1) + (if bare then 0 else if short then 1 else 4)
  let modrm := mode * 64 + reg % 8 * 8 + rm
  let d := disp.toUInt64
  let word := packByte opc (packByte modrm (if sib then packByte 0x24 d else d))
  let r := decide (reg ≥ 8)
  let b := decide (base ≥ 8)
  let rex := rexU8Fast wide r false b
  if wide then pushPacked bytes (packByte rex word) (len + 2)
  else pushPacked bytes (packIf (r || false || b) rex word) (lenIf (r || false || b) (len + 1))

@[noinline] def mem64Bytes (bytes : ByteArray) (opc : UInt8) (reg base : X64Reg) (disp : Int32) : ByteArray :=
  memBytes bytes true opc reg.val.toUInt8 base.val.toUInt8 disp.toUInt32

@[noinline] def mem32Bytes (bytes : ByteArray) (opc : UInt8) (reg base : X64Reg) (disp : Int32) : ByteArray :=
  memBytes bytes false opc reg.val.toUInt8 base.val.toUInt8 disp.toUInt32

private theorem regHi : ∀ r : X64Reg, decide (r.val.toUInt8 ≥ 8) = decide (r.val ≥ 8) := by
  decide +kernel
private theorem regSib : ∀ r : X64Reg, (r.val.toUInt8 % 8 == 4) = (r.val % 8 == 4) := by
  decide +kernel
private theorem regDisp : ∀ r : X64Reg, (r.val.toUInt8 % 8 != 5) = (r.val % 8 != 5) := by
  decide +kernel
private theorem zeroDisp (v : Int32) : (v.toUInt32 == 0) = (v == 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ⟨fun h => congrArg (fun x : UInt32 => (⟨x⟩ : Int32)) h, fun h => h ▸ rfl⟩

private theorem modeByte (x y : Bool) :
    (if x then 0 else if y then 1 else 2 : UInt8) =
      (if x then 0 else if y then 1 else 2 : Nat).toUInt8 := by
  cases x <;> cases y <;> rfl

theorem mem64Bytes_eq (bytes : ByteArray) (opc : UInt8) (reg base : X64Reg) (disp : Int32) :
    mem64Bytes bytes opc reg base disp =
      pushPacked bytes (packByte (rexU8 true (reg.val ≥ 8) false (base.val ≥ 8))
        (packByte opc (memWord reg.val base disp))) (memLen base disp + 2) := by
  simp only [mem64Bytes, memBytes, memWord, memLen, dispNone, regSib, regDisp, regHi,
    zeroDisp, modeByte, fitsInt8_eq_fast, fitsInt8Fast, modrmU8_eq, modrmU8Fast, rexU8_eq, ↓reduceIte]

theorem mem32Bytes_eq (bytes : ByteArray) (opc : UInt8) (reg base : X64Reg) (disp : Int32) :
    mem32Bytes bytes opc reg base disp =
      let hr := decide (reg.val ≥ 8)
      let hb := decide (base.val ≥ 8)
      pushPacked bytes (packIf (hr || false || hb) (rexU8 false hr false hb)
        (packByte opc (memWord reg.val base disp))) (lenIf (hr || false || hb) (memLen base disp + 1)) := by
  simp only [mem32Bytes, memBytes, memWord, memLen, dispNone, regSib, regDisp, regHi,
    zeroDisp, modeByte, fitsInt8_eq_fast, fitsInt8Fast, modrmU8_eq, modrmU8Fast, rexU8_eq, Bool.false_eq_true,
    ↓reduceIte]

#trjitt_verify_axioms mem64Bytes_eq
#trjitt_verify_axioms mem32Bytes_eq

@[inline] def mem64Fast (b : CodeBuf) (opc : UInt8) (reg base : X64Reg) (disp : Int32) : CodeBuf :=
  b.withBytes fun bytes => mem64Bytes bytes opc reg base disp

@[inline] def mem32Fast (b : CodeBuf) (opc : UInt8) (reg base : X64Reg) (disp : Int32) : CodeBuf :=
  b.withBytes fun bytes => mem32Bytes bytes opc reg base disp

@[inline] def emitMov64rmFast (b : CodeBuf) (dst base : X64Reg) (disp : Int32) := mem64Fast b 0x8B dst base disp
@[inline] def emitMov64mrFast (b : CodeBuf) (base : X64Reg) (disp : Int32) (src : X64Reg) := mem64Fast b 0x89 src base disp
@[inline] def emitXor64rmFast (b : CodeBuf) (dst base : X64Reg) (disp : Int32) := mem64Fast b 0x33 dst base disp
@[inline] def emitLea64DispFast (b : CodeBuf) (dst base : X64Reg) (disp : Int32) := mem64Fast b 0x8D dst base disp
@[inline] def emitMov32rmFast (b : CodeBuf) (dst base : X64Reg) (disp : Int32) := mem32Fast b 0x8B dst base disp
@[inline] def emitMov32mrFast (b : CodeBuf) (base : X64Reg) (disp : Int32) (src : X64Reg) := mem32Fast b 0x89 src base disp

@[csimp] theorem emitMov64rm_eq_fast : emitMov64rm = emitMov64rmFast := by
  funext b dst base disp; cases b
  simp only [emitMov64rm, emitMov64rmFast, mem64Fast, mem64Bytes_eq, emitWord, CodeBuf.withBytes, pushPacked_mem2]
@[csimp] theorem emitMov64mr_eq_fast : emitMov64mr = emitMov64mrFast := by
  funext b base disp src; cases b
  simp only [emitMov64mr, emitMov64mrFast, mem64Fast, mem64Bytes_eq, emitWord, CodeBuf.withBytes, pushPacked_mem2]
@[csimp] theorem emitXor64rm_eq_fast : emitXor64rm = emitXor64rmFast := by
  funext b dst base disp; cases b
  simp only [emitXor64rm, emitXor64rmFast, mem64Fast, mem64Bytes_eq, emitWord, CodeBuf.withBytes, pushPacked_mem2]
@[csimp] theorem emitLea64Disp_eq_fast : emitLea64Disp = emitLea64DispFast := by
  funext b dst base disp; cases b
  simp only [emitLea64Disp, emitLea64DispFast, mem64Fast, mem64Bytes_eq, emitWord, CodeBuf.withBytes, pushPacked_mem2]

theorem pushRexOpt_if (buf : ByteArray) (r x b : Bool) :
    pushRexOpt buf r x b = if (r || x || b) then buf.push (rexU8 false r x b) else buf := rfl

@[csimp] theorem emitMov32rm_eq_fast : emitMov32rm = emitMov32rmFast := by
  funext b dst base disp; cases b
  simp only [emitMov32rm, emitMov32rmFast, mem32Fast, mem32Bytes_eq, emitWord, CodeBuf.withBytes, pushPacked_memIf, pushRexOpt_if]
@[csimp] theorem emitMov32mr_eq_fast : emitMov32mr = emitMov32mrFast := by
  funext b base disp src; cases b
  simp only [emitMov32mr, emitMov32mrFast, mem32Fast, mem32Bytes_eq, emitWord, CodeBuf.withBytes, pushPacked_memIf, pushRexOpt_if]

/-- With a REX prefix, a SIB byte and a long displacement these have nine bytes. -/
@[noinline] def movzxBytes (bytes : ByteArray) (opc : UInt8) (dst base : X64Reg) (disp : Int32) : ByteArray :=
  let hd := decide (dst.val ≥ 8)
  let hb := decide (base.val ≥ 8)
  pushPacked (pushPacked bytes (rexU8 false hd false hb).toUInt64 (if hd || false || hb then 1 else 0))
    (packByte 0x0F (packByte opc (memWord dst.val base disp))) (memLen base disp + 2)

@[inline] def movzxFast (b : CodeBuf) (opc : UInt8) (dst base : X64Reg) (disp : Int32) : CodeBuf :=
  b.withBytes fun bytes => movzxBytes bytes opc dst base disp

theorem pushPacked_byte1 (x : UInt8) (buf : ByteArray) : pushPacked buf x.toUInt64 1 = buf.push x := packedLoop_byte x buf

private theorem pushPacked_opt1 (p : Bool) (x : UInt8) (buf : ByteArray) :
    pushPacked buf x.toUInt64 (if p then 1 else 0) = if p then buf.push x else buf := by
  cases p
  · rfl
  · exact packedLoop_byte x buf

theorem pushPacked_word (v : UInt32) (buf : ByteArray) : pushPacked buf v.toUInt64 4 = CodeBuf.pushWord buf v :=
  packedLoop_word v buf

@[inline] def emitMovzx8rmFast (b : CodeBuf) (dst base : X64Reg) (disp : Int32) := movzxFast b 0xB6 dst base disp
@[inline] def emitMovzx16rmFast (b : CodeBuf) (dst base : X64Reg) (disp : Int32) := movzxFast b 0xB7 dst base disp

@[csimp] theorem emitMovzx8rm_eq_fast : emitMovzx8rm = emitMovzx8rmFast := by
  funext b dst base disp; cases b
  simp only [emitMovzx8rm, emitMovzx8rmFast, movzxFast, movzxBytes, emitWord, CodeBuf.withBytes, pushPacked_mem2, pushPacked_opt1, pushRexOpt_if]
@[csimp] theorem emitMovzx16rm_eq_fast : emitMovzx16rm = emitMovzx16rmFast := by
  funext b dst base disp; cases b
  simp only [emitMovzx16rm, emitMovzx16rmFast, movzxFast, movzxBytes, emitWord, CodeBuf.withBytes, pushPacked_mem2, pushPacked_opt1, pushRexOpt_if]

@[inline] def emitMov16mrFast (b : CodeBuf) (base : X64Reg) (disp : Int32) (src : X64Reg) : CodeBuf :=
  mem32Fast (emitWord b (0x66 : UInt8).toUInt64 1) 0x89 src base disp

@[csimp] theorem emitMov16mr_eq_fast : emitMov16mr = emitMov16mrFast := by
  funext b base disp src; cases b
  simp only [emitMov16mr, emitMov16mrFast, mem32Fast, mem32Bytes_eq, emitWord, CodeBuf.withBytes, pushPacked_byte1, pushPacked_memIf, pushRexOpt_if]

@[inline] def emitMov8mrFast (b : CodeBuf) (base : X64Reg) (disp : Int32) (src : X64Reg) : CodeBuf :=
  let p := !legacyByteOperands base src
  emitWord b (packIf p (rexU8 false (src.val ≥ 8) false (base.val ≥ 8)) (packByte 0x88 (memWord src.val base disp)))
      (lenIf p (memLen base disp + 1))

@[csimp] theorem emitMov8mr_eq_fast : emitMov8mr = emitMov8mrFast := by
  funext b base disp src; cases b
  simp only [emitMov8mr, emitMov8mrFast, emitWord, CodeBuf.withBytes, pushPacked_memIf]
  cases legacyByteOperands base src <;> rfl

@[inline] def emitMov64miFast (b : CodeBuf) (base : X64Reg) (disp imm : Int32) : CodeBuf :=
  emitWord (mem64Fast b 0xC7 rax base disp) imm.toUInt32.toUInt64 4

@[csimp] theorem emitMov64mi_eq_fast : emitMov64mi = emitMov64miFast := by
  funext b base disp imm; cases b
  simp only [emitMov64mi, emitMov64miFast, mem64Fast, mem64Bytes_eq, emitWord, CodeBuf.withBytes, pushPacked_mem2, pushPacked_word, pushLe32_eq_fast, pushLe32Fast, CodeBuf.pushPair]
  rfl

@[inline] def emitMov32miFast (b : CodeBuf) (base : X64Reg) (disp : Int32) (imm : UInt32) : CodeBuf :=
  emitWord (mem32Fast b 0xC7 rax base disp) imm.toUInt64 4

@[csimp] theorem emitMov32mi_eq_fast : emitMov32mi = emitMov32miFast := by
  funext b base disp imm; cases b
  simp only [emitMov32mi, emitMov32miFast, mem32Fast, mem32Bytes_eq, emitWord, CodeBuf.withBytes, pushPacked_memIf, pushPacked_word, pushRexOpt_if, pushLe32_eq_fast, pushLe32Fast]
  rfl

/-! ## 4. Register and immediate instructions -/

theorem pushPacked_2 (x y : UInt8) (buf : ByteArray) :
    pushPacked buf (packByte x y.toUInt64) 2 = (buf.push x).push y := by
  change packedLoop (1 + 1) _ _ = _
  rw [packedLoop_cons _ (by decide), packedLoop_byte]

/-- Ten bytes: prefix and opcode, then the constant. -/
@[inline] def emitMov64riFast (b : CodeBuf) (dst : X64Reg) (imm : UInt64) : CodeBuf :=
  b.withBytes fun bytes =>
    pushLe64Fast (pushPacked bytes (packByte (rexU8 true false false (dst.val ≥ 8)) ((0xB8 + dst.val % 8).toUInt8).toUInt64) 2) imm

@[csimp] theorem emitMov64ri_eq_fast : emitMov64ri = emitMov64riFast := by
  funext b dst imm; cases b
  simp only [emitMov64ri, emitMov64riFast, CodeBuf.withBytes, pushPacked_2, pushLe64_eq_fast]

theorem pushPacked_4 (x y z t : UInt8) (buf : ByteArray) :
    pushPacked buf (packByte x (packByte y (packByte z t.toUInt64))) 4 = (((buf.push x).push y).push z).push t := by
  change packedLoop (3 + 1) _ _ = _
  rw [packedLoop_cons _ (by decide)]
  change packedLoop (2 + 1) _ _ = _
  rw [packedLoop_cons _ (by decide)]
  change packedLoop (1 + 1) _ _ = _
  rw [packedLoop_cons _ (by decide), packedLoop_byte]

theorem pushPacked_5 (x y z t u : UInt8) (buf : ByteArray) :
    pushPacked buf (packByte x (packByte y (packByte z (packByte t u.toUInt64)))) 5 =
      ((((buf.push x).push y).push z).push t).push u := by
  change packedLoop (4 + 1) _ _ = _
  rw [packedLoop_cons _ (by decide)]
  exact pushPacked_4 y z t u (buf.push x)

/-- An operand byte and a signed immediate, short when it fits. -/
@[inline] private def immLen (imm : Int32) (n : UInt8) : UInt8 := if fitsInt8 imm then n + 1 else n + 4

theorem pushPacked_opImm (p : Bool) (r y z : UInt8) (v : UInt32) (short : Bool) (buf : ByteArray) :
    pushPacked buf (packIf p r (packByte y (packByte z v.toUInt64))) (lenIf p (if short then 3 else 6)) =
      (if short then (((if p then buf.push r else buf).push y).push z).push v.toUInt8
       else CodeBuf.pushWord (((if p then buf.push r else buf).push y).push z) v) := by
  rw [pushPacked_if _ _ _ _ (by cases short <;> decide)]
  cases short
  · change packedLoop (5 + 1) _ _ = _
    rw [packedLoop_cons _ (by decide)]
    change packedLoop (4 + 1) _ _ = _
    rw [packedLoop_cons _ (by decide), packedLoop_word]; rfl
  · change packedLoop (2 + 1) _ _ = _
    rw [packedLoop_cons _ (by decide)]
    change packedLoop (1 + 1) _ _ = _
    rw [packedLoop_cons _ (by decide), packedLoop_low]; rfl

@[inline] def emitAlu64ri32Fast (b : CodeBuf) (op : X64AluOp) (dst : X64Reg) (imm : Int32) : CodeBuf :=
  let s := fitsInt8 imm
  emitWord b (packIf true (rexU8 true false false (dst.val ≥ 8))
      (packByte (if s then 0x83 else 0x81) (packByte (modrmU8 3 op.grp1Ext dst.val) imm.toUInt32.toUInt64)))
      (lenIf true (if s then 3 else 6))

@[csimp] theorem emitAlu64ri32_eq_fast : emitAlu64ri32 = emitAlu64ri32Fast := by
  funext b op dst imm; cases b
  simp only [emitAlu64ri32, emitAlu64ri32Fast, emitWord, CodeBuf.withBytes, pushPacked_opImm, pushLe32i_eq_fast, pushLe32iFast,
    pushLe32Fast, CodeBuf.pushTriple]
  cases fitsInt8 imm <;> rfl

@[inline] def emitAlu32ri32Fast (b : CodeBuf) (op : X64AluOp) (dst : X64Reg) (imm : Int32) : CodeBuf :=
  let s := fitsInt8 imm
  let hd := decide (dst.val ≥ 8)
  emitWord b (packIf hd (rexU8 false false false hd)
      (packByte (if s then 0x83 else 0x81) (packByte (modrmU8 3 op.grp1Ext dst.val) imm.toUInt32.toUInt64)))
      (lenIf hd (if s then 3 else 6))

@[csimp] theorem emitAlu32ri32_eq_fast : emitAlu32ri32 = emitAlu32ri32Fast := by
  funext b op dst imm; cases b
  simp only [emitAlu32ri32, emitAlu32ri32Fast, emitWord, CodeBuf.withBytes, pushPacked_opImm, pushLe32i_eq_fast, pushLe32iFast,
    pushLe32Fast, CodeBuf.pushTriple, CodeBuf.pushPair, pushRexOpt_if, Bool.false_or]
  cases fitsInt8 imm <;> rfl

@[inline] def emitImul64rri32Fast (b : CodeBuf) (dst src : X64Reg) (imm : Int32) : CodeBuf :=
  let s := fitsInt8 imm
  emitWord b (packIf true (rexU8 true (dst.val ≥ 8) false (src.val ≥ 8))
      (packByte (if s then 0x6B else 0x69) (packByte (modrmU8 3 dst.val src.val) imm.toUInt32.toUInt64)))
      (lenIf true (if s then 3 else 6))

@[csimp] theorem emitImul64rri32_eq_fast : emitImul64rri32 = emitImul64rri32Fast := by
  funext b dst src imm; cases b
  simp only [emitImul64rri32, emitImul64rri32Fast, emitWord, CodeBuf.withBytes, pushPacked_opImm, pushLe32i_eq_fast, pushLe32iFast,
    pushLe32Fast, CodeBuf.pushTriple]
  cases fitsInt8 imm <;> rfl

@[inline] def emitImul32rri32Fast (b : CodeBuf) (dst src : X64Reg) (imm : Int32) : CodeBuf :=
  let s := fitsInt8 imm
  let hd := decide (dst.val ≥ 8)
  let hs := decide (src.val ≥ 8)
  emitWord b (packIf (hd || false || hs) (rexU8 false hd false hs)
      (packByte (if s then 0x6B else 0x69) (packByte (modrmU8 3 dst.val src.val) imm.toUInt32.toUInt64)))
      (lenIf (hd || false || hs) (if s then 3 else 6))

@[csimp] theorem emitImul32rri32_eq_fast : emitImul32rri32 = emitImul32rri32Fast := by
  funext b dst src imm; cases b
  simp only [emitImul32rri32, emitImul32rri32Fast, emitWord, CodeBuf.withBytes, pushPacked_opImm, pushLe32i_eq_fast, pushLe32iFast,
    pushLe32Fast, CodeBuf.pushTriple, CodeBuf.pushPair, pushRexOpt_if]
  cases fitsInt8 imm <;> rfl

/-- A register byte pair behind an optional prefix. -/
theorem pushPacked_opt2 (p : Bool) (r y z : UInt8) (buf : ByteArray) :
    pushPacked buf (packIf p r (packByte y z.toUInt64)) (lenIf p 2) = ((if p then buf.push r else buf).push y).push z := by
  rw [pushPacked_if _ _ _ _ (by decide)]
  exact pushPacked_2 _ _ _

theorem pushPacked_opt3 (p : Bool) (r y z t : UInt8) (buf : ByteArray) :
    pushPacked buf (packIf p r (packByte y (packByte z t.toUInt64))) (lenIf p 3) =
      (((if p then buf.push r else buf).push y).push z).push t := by
  rw [pushPacked_if _ _ _ _ (by decide)]
  change packedLoop (2 + 1) _ _ = _
  rw [packedLoop_cons _ (by decide)]
  exact pushPacked_2 _ _ _

@[inline] private def rr32Fast (b : CodeBuf) (opc : UInt8) (reg rm : X64Reg) : CodeBuf :=
  let hr := decide (reg.val ≥ 8)
  let hm := decide (rm.val ≥ 8)
  emitWord b (packIf (hr || false || hm) (rexU8 false hr false hm) (packByte opc (modrmU8 3 reg.val rm.val).toUInt64))
      (lenIf (hr || false || hm) 2)

@[inline] def emitMov32rrFast (b : CodeBuf) (dst src : X64Reg) := rr32Fast b 0x89 src dst
@[inline] def emitTest32rrFast (b : CodeBuf) (x y : X64Reg) := rr32Fast b 0x85 y x
@[inline] def emitAlu32rrFast (b : CodeBuf) (op : X64AluOp) (dst src : X64Reg) := rr32Fast b (byteToU8 op.rmRegOpc) src dst

@[csimp] theorem emitMov32rr_eq_fast : emitMov32rr = emitMov32rrFast := by
  funext b dst src; cases b
  simp only [emitMov32rr, emitMov32rrFast, rr32Fast, emitWord, CodeBuf.withBytes, pushPacked_opt2, pushRexOpt_if, CodeBuf.pushPair]
@[csimp] theorem emitTest32rr_eq_fast : emitTest32rr = emitTest32rrFast := by
  funext b x y; cases b
  simp only [emitTest32rr, emitTest32rrFast, rr32Fast, emitWord, CodeBuf.withBytes, pushPacked_opt2, pushRexOpt_if, CodeBuf.pushPair]
@[csimp] theorem emitAlu32rr_eq_fast : emitAlu32rr = emitAlu32rrFast := by
  funext b op dst src; cases b
  simp only [emitAlu32rr, emitAlu32rrFast, rr32Fast, emitWord, CodeBuf.withBytes, pushPacked_opt2, pushRexOpt_if, CodeBuf.pushPair]

@[inline] def emitImul32rrFast (b : CodeBuf) (dst src : X64Reg) : CodeBuf :=
  let hd := decide (dst.val ≥ 8)
  let hs := decide (src.val ≥ 8)
  emitWord b (packIf (hd || false || hs) (rexU8 false hd false hs)
      (packByte 0x0F (packByte 0xAF (modrmU8 3 dst.val src.val).toUInt64))) (lenIf (hd || false || hs) 3)

@[csimp] theorem emitImul32rr_eq_fast : emitImul32rr = emitImul32rrFast := by
  funext b dst src; cases b
  simp only [emitImul32rr, emitImul32rrFast, emitWord, CodeBuf.withBytes, pushPacked_opt3, pushRexOpt_if, CodeBuf.pushTriple]

@[inline] private def movxFast (b : CodeBuf) (legacy : Bool) (opc : UInt8) (dst src : X64Reg) : CodeBuf :=
  emitWord b (packIf (!legacy) (rexU8 true (dst.val ≥ 8) false (src.val ≥ 8))
      (packByte 0x0F (packByte opc (modrmU8 3 dst.val src.val).toUInt64))) (lenIf (!legacy) 3)

@[inline] def emitMovzx8_64Fast (b : CodeBuf) (dst src : X64Reg) := movxFast b (legacyByteOperands dst src) 0xB6 dst src
@[inline] def emitMovzx16_64Fast (b : CodeBuf) (dst src : X64Reg) := movxFast b (legacyWordOperands dst src) 0xB7 dst src
@[inline] def emitMovsx8_64Fast (b : CodeBuf) (dst src : X64Reg) := movxFast b false 0xBE dst src
@[inline] def emitMovsx16_64Fast (b : CodeBuf) (dst src : X64Reg) := movxFast b false 0xBF dst src
@[inline] def emitImul64rrFast (b : CodeBuf) (dst src : X64Reg) := movxFast b false 0xAF dst src
@[inline] def emitCmovcc64rrFast (b : CodeBuf) (cc : X64Cond) (dst src : X64Reg) :=
  movxFast b false ((0x40 + cc.code).toUInt8) dst src

@[csimp] theorem emitMovzx8_64_eq_fast : emitMovzx8_64 = emitMovzx8_64Fast := by
  funext b dst src; cases b
  simp only [emitMovzx8_64, emitMovzx8_64Fast, movxFast, emitWord, CodeBuf.withBytes, pushPacked_opt3, CodeBuf.pushTriple]
  cases legacyByteOperands dst src <;> rfl
@[csimp] theorem emitMovzx16_64_eq_fast : emitMovzx16_64 = emitMovzx16_64Fast := by
  funext b dst src; cases b
  simp only [emitMovzx16_64, emitMovzx16_64Fast, movxFast, emitWord, CodeBuf.withBytes, pushPacked_opt3, CodeBuf.pushTriple]
  cases legacyWordOperands dst src <;> rfl
@[csimp] theorem emitMovsx8_64_eq_fast : emitMovsx8_64 = emitMovsx8_64Fast := by
  funext b dst src; cases b
  simp only [emitMovsx8_64, emitMovsx8_64Fast, movxFast, emitWord, CodeBuf.withBytes, pushPacked_opt3, CodeBuf.pushTriple]; rfl
@[csimp] theorem emitMovsx16_64_eq_fast : emitMovsx16_64 = emitMovsx16_64Fast := by
  funext b dst src; cases b
  simp only [emitMovsx16_64, emitMovsx16_64Fast, movxFast, emitWord, CodeBuf.withBytes, pushPacked_opt3, CodeBuf.pushTriple]; rfl
@[csimp] theorem emitImul64rr_eq_fast : emitImul64rr = emitImul64rrFast := by
  funext b dst src; cases b
  simp only [emitImul64rr, emitImul64rrFast, movxFast, emitWord, CodeBuf.withBytes, pushPacked_opt3, CodeBuf.pushTriple]; rfl
@[csimp] theorem emitCmovcc64rr_eq_fast : emitCmovcc64rr = emitCmovcc64rrFast := by
  funext b cc dst src; cases b
  simp only [emitCmovcc64rr, emitCmovcc64rrFast, movxFast, emitWord, CodeBuf.withBytes, pushPacked_opt3, CodeBuf.pushTriple]; rfl

@[inline] def emitShift64immFast (b : CodeBuf) (op : X64ShiftOp) (dst : X64Reg) (imm : UInt8) : CodeBuf :=
  emitWord b (packByte (rexU8 true false false (dst.val ≥ 8))
      (packByte 0xC1 (packByte (modrmU8 3 op.grp2Ext dst.val) (imm8U8 imm).toUInt64))) 4

@[csimp] theorem emitShift64imm_eq_fast : emitShift64imm = emitShift64immFast := by
  funext b op dst imm; cases b
  simp only [emitShift64imm, emitShift64immFast, emitWord, CodeBuf.withBytes, pushPacked_4, CodeBuf.pushTriple]

@[inline] def emitShift32immFast (b : CodeBuf) (op : X64ShiftOp) (dst : X64Reg) (imm : UInt8) : CodeBuf :=
  let hd := decide (dst.val ≥ 8)
  emitWord b (packIf hd (rexU8 false false false hd)
      (packByte 0xC1 (packByte (modrmU8 3 op.grp2Ext dst.val) (imm8U8 imm).toUInt64))) (lenIf hd 3)

@[csimp] theorem emitShift32imm_eq_fast : emitShift32imm = emitShift32immFast := by
  funext b op dst imm; cases b
  simp only [emitShift32imm, emitShift32immFast, emitWord, CodeBuf.withBytes, pushPacked_opt3, pushRexOpt_if, CodeBuf.pushTriple, Bool.false_or]

@[inline] def emitShift32clFast (b : CodeBuf) (op : X64ShiftOp) (dst : X64Reg) : CodeBuf :=
  let hd := decide (dst.val ≥ 8)
  emitWord b (packIf hd (rexU8 false false false hd) (packByte 0xD3 (modrmU8 3 op.grp2Ext dst.val).toUInt64)) (lenIf hd 2)

@[csimp] theorem emitShift32cl_eq_fast : emitShift32cl = emitShift32clFast := by
  funext b op dst; cases b
  simp only [emitShift32cl, emitShift32clFast, emitWord, CodeBuf.withBytes, pushPacked_opt2, pushRexOpt_if, CodeBuf.pushPair, Bool.false_or]

/-- An operand byte and a full word behind an optional prefix. -/
theorem pushPacked_optWord1 (p : Bool) (r y : UInt8) (v : UInt32) (buf : ByteArray) :
    pushPacked buf (packIf p r (packByte y v.toUInt64)) (lenIf p 5) =
      CodeBuf.pushWord ((if p then buf.push r else buf).push y) v := by
  rw [pushPacked_if _ _ _ _ (by decide)]
  change packedLoop (4 + 1) _ _ = _
  rw [packedLoop_cons _ (by decide), packedLoop_word]

theorem pushPacked_optWord2 (p : Bool) (r y z : UInt8) (v : UInt32) (buf : ByteArray) :
    pushPacked buf (packIf p r (packByte y (packByte z v.toUInt64))) (lenIf p 6) =
      CodeBuf.pushWord (((if p then buf.push r else buf).push y).push z) v := by
  have h := pushPacked_opImm p r y z v false buf
  simpa only [Bool.false_eq_true, ↓reduceIte] using h

@[inline] def emitMov32riFast (b : CodeBuf) (dst : X64Reg) (imm : UInt32) : CodeBuf :=
  let hd := decide (dst.val ≥ 8)
  emitWord b (packIf hd (rexU8 false false false hd) (packByte ((0xB8 + dst.val % 8).toUInt8) imm.toUInt64)) (lenIf hd 5)

@[csimp] theorem emitMov32ri_eq_fast : emitMov32ri = emitMov32riFast := by
  funext b dst imm; cases b
  simp only [emitMov32ri, emitMov32riFast, emitWord, CodeBuf.withBytes, pushPacked_optWord1, pushRexOpt_if, pushLe32_eq_fast,
    pushLe32Fast, Bool.false_or]

@[inline] def emitMov64ri32Fast (b : CodeBuf) (dst : X64Reg) (imm : Int32) : CodeBuf :=
  emitWord b (packIf true (rexU8 true false false (dst.val ≥ 8))
      (packByte 0xC7 (packByte (modrmU8 3 0 dst.val) imm.toUInt32.toUInt64))) (lenIf true 6)

@[csimp] theorem emitMov64ri32_eq_fast : emitMov64ri32 = emitMov64ri32Fast := by
  funext b dst imm; cases b
  simp only [emitMov64ri32, emitMov64ri32Fast, emitWord, CodeBuf.withBytes, pushPacked_optWord2, pushLe32i_eq_fast, pushLe32iFast,
    pushLe32Fast, CodeBuf.pushTriple, ↓reduceIte]

@[inline] def emitTest64ri32Fast (b : CodeBuf) (x : X64Reg) (imm : Int32) : CodeBuf :=
  emitWord b (packIf true (rexU8 true false false (x.val ≥ 8))
      (packByte 0xF7 (packByte (modrmU8 3 0 x.val) imm.toUInt32.toUInt64))) (lenIf true 6)

@[csimp] theorem emitTest64ri32_eq_fast : emitTest64ri32 = emitTest64ri32Fast := by
  funext b x imm; cases b
  simp only [emitTest64ri32, emitTest64ri32Fast, emitWord, CodeBuf.withBytes, pushPacked_optWord2, pushLe32i_eq_fast, pushLe32iFast,
    pushLe32Fast, CodeBuf.pushTriple, ↓reduceIte]

@[inline] def emitTest32ri32Fast (b : CodeBuf) (x : X64Reg) (imm : UInt32) : CodeBuf :=
  let hx := decide (x.val ≥ 8)
  emitWord b (packIf hx (rexU8 false false false hx)
      (packByte 0xF7 (packByte (modrmU8 3 0 x.val) imm.toUInt64))) (lenIf hx 6)

@[csimp] theorem emitTest32ri32_eq_fast : emitTest32ri32 = emitTest32ri32Fast := by
  funext b x imm; cases b
  simp only [emitTest32ri32, emitTest32ri32Fast, emitWord, CodeBuf.withBytes, pushPacked_optWord2, pushRexOpt_if, pushLe32_eq_fast,
    pushLe32Fast, CodeBuf.pushPair, Bool.false_or]

@[inline] private def movqFast (b : CodeBuf) (opc xmm : UInt8) (gpr : X64Reg) : CodeBuf :=
  let r := gpr.val.toUInt8
  let rex := (0x48 : UInt8) ||| ((xmm &&& 8) >>> 1) ||| (r >>> 3)
  let rm := (0xc0 : UInt8) ||| ((xmm &&& 7) <<< 3) ||| (r &&& 7)
  emitWord b (packByte 0x66 (packByte rex (packByte 0x0f (packByte opc rm.toUInt64)))) 5

@[inline] def emitMovqXmmFromGprFast (b : CodeBuf) (xmm : UInt8) (gpr : X64Reg) := movqFast b 0x6e xmm gpr
@[inline] def emitMovqGprFromXmmFast (b : CodeBuf) (gpr : X64Reg) (xmm : UInt8) := movqFast b 0x7e xmm gpr

@[csimp] theorem emitMovqXmmFromGpr_eq_fast : emitMovqXmmFromGpr = emitMovqXmmFromGprFast := by
  funext b xmm gpr; cases b
  simp only [emitMovqXmmFromGpr, emitMovqXmmFromGprFast, movqFast, emitWord, CodeBuf.withBytes, pushPacked_5, pushMovq]
@[csimp] theorem emitMovqGprFromXmm_eq_fast : emitMovqGprFromXmm = emitMovqGprFromXmmFast := by
  funext b gpr xmm; cases b
  simp only [emitMovqGprFromXmm, emitMovqGprFromXmmFast, movqFast, emitWord, CodeBuf.withBytes, pushPacked_5, pushMovq]

theorem pushPacked_3 (x y z : UInt8) (buf : ByteArray) :
    pushPacked buf (packByte x (packByte y z.toUInt64)) 3 = ((buf.push x).push y).push z := by
  change packedLoop (2 + 1) _ _ = _
  rw [packedLoop_cons _ (by decide)]
  exact pushPacked_2 y z (buf.push x)

@[inline] def emitMov64rrFast (b : CodeBuf) (dst src : X64Reg) : CodeBuf :=
  emitWord b (packByte (rexU8 true (src.val ≥ 8) false (dst.val ≥ 8)) (packByte 0x89 (modrmU8 3 src.val dst.val).toUInt64)) 3
@[csimp] theorem emitMov64rr_eq_fast : emitMov64rr = emitMov64rrFast := by
  funext b dst src; cases b
  simp only [emitMov64rr, emitMov64rrFast, emitWord, CodeBuf.withBytes, pushPacked_3, CodeBuf.pushTriple]
@[inline] def emitMovsxdFast (b : CodeBuf) (dst src : X64Reg) : CodeBuf :=
  emitWord b (packByte (rexU8 true (dst.val ≥ 8) false (src.val ≥ 8)) (packByte 0x63 (modrmU8 3 dst.val src.val).toUInt64)) 3
@[csimp] theorem emitMovsxd_eq_fast : emitMovsxd = emitMovsxdFast := by
  funext b dst src; cases b
  simp only [emitMovsxd, emitMovsxdFast, emitWord, CodeBuf.withBytes, pushPacked_3, CodeBuf.pushTriple]
@[inline] def emitAlu64rrFast (b : CodeBuf) (op : X64AluOp) (dst src : X64Reg) : CodeBuf :=
  emitWord b (packByte (rexU8 true (src.val ≥ 8) false (dst.val ≥ 8)) (packByte (byteToU8 op.rmRegOpc) (modrmU8 3 src.val dst.val).toUInt64)) 3
@[csimp] theorem emitAlu64rr_eq_fast : emitAlu64rr = emitAlu64rrFast := by
  funext b op dst src; cases b
  simp only [emitAlu64rr, emitAlu64rrFast, emitWord, CodeBuf.withBytes, pushPacked_3, CodeBuf.pushTriple]
@[inline] def emitTest64rrFast (b : CodeBuf) (x y : X64Reg) : CodeBuf :=
  emitWord b (packByte (rexU8 true (y.val ≥ 8) false (x.val ≥ 8)) (packByte 0x85 (modrmU8 3 y.val x.val).toUInt64)) 3
@[csimp] theorem emitTest64rr_eq_fast : emitTest64rr = emitTest64rrFast := by
  funext b x y; cases b
  simp only [emitTest64rr, emitTest64rrFast, emitWord, CodeBuf.withBytes, pushPacked_3, CodeBuf.pushTriple]
@[inline] def emitNeg64Fast (b : CodeBuf) (dst : X64Reg) : CodeBuf :=
  emitWord b (packByte (rexU8 true false false (dst.val ≥ 8)) (packByte 0xF7 (modrmU8 3 3 dst.val).toUInt64)) 3
@[csimp] theorem emitNeg64_eq_fast : emitNeg64 = emitNeg64Fast := by
  funext b dst; cases b
  simp only [emitNeg64, emitNeg64Fast, emitWord, CodeBuf.withBytes, pushPacked_3, CodeBuf.pushTriple]
@[inline] def emitMul64Fast (b : CodeBuf) (src : X64Reg) : CodeBuf :=
  emitWord b (packByte (rexU8 true false false (src.val ≥ 8)) (packByte 0xF7 (modrmU8 3 4 src.val).toUInt64)) 3
@[csimp] theorem emitMul64_eq_fast : emitMul64 = emitMul64Fast := by
  funext b src; cases b
  simp only [emitMul64, emitMul64Fast, emitWord, CodeBuf.withBytes, pushPacked_3, CodeBuf.pushTriple]
@[inline] def emitImul64WideFast (b : CodeBuf) (src : X64Reg) : CodeBuf :=
  emitWord b (packByte (rexU8 true false false (src.val ≥ 8)) (packByte 0xF7 (modrmU8 3 5 src.val).toUInt64)) 3
@[csimp] theorem emitImul64Wide_eq_fast : emitImul64Wide = emitImul64WideFast := by
  funext b src; cases b
  simp only [emitImul64Wide, emitImul64WideFast, emitWord, CodeBuf.withBytes, pushPacked_3, CodeBuf.pushTriple]
@[inline] def emitShift64clFast (b : CodeBuf) (op : X64ShiftOp) (dst : X64Reg) : CodeBuf :=
  emitWord b (packByte (rexU8 true false false (dst.val ≥ 8)) (packByte 0xD3 (modrmU8 3 op.grp2Ext dst.val).toUInt64)) 3
@[csimp] theorem emitShift64cl_eq_fast : emitShift64cl = emitShift64clFast := by
  funext b op dst; cases b
  simp only [emitShift64cl, emitShift64clFast, emitWord, CodeBuf.withBytes, pushPacked_3, CodeBuf.pushTriple]
@[inline] def emitJccRel8Fast (b : CodeBuf) (cc : X64Cond) (off : Int8) : CodeBuf := emitWord b (packByte ((0x70 + cc.code).toUInt8) (imm8U8 off.toUInt8).toUInt64) 2
@[csimp] theorem emitJccRel8_eq_fast : emitJccRel8 = emitJccRel8Fast := by
  funext b cc off; cases b
  simp only [emitJccRel8, emitJccRel8Fast, emitWord, CodeBuf.withBytes, pushPacked_2, CodeBuf.pushPair]
@[inline] def emitJmpRel8Fast (b : CodeBuf) (off : Int8) : CodeBuf := emitWord b (packByte 0xEB (imm8U8 off.toUInt8).toUInt64) 2
@[csimp] theorem emitJmpRel8_eq_fast : emitJmpRel8 = emitJmpRel8Fast := by
  funext b off; cases b
  simp only [emitJmpRel8, emitJmpRel8Fast, emitWord, CodeBuf.withBytes, pushPacked_2]
@[inline] def emitPush64Fast (b : CodeBuf) (r : X64Reg) : CodeBuf :=
  let h := decide (r.val ≥ 8)
  emitWord b (packIf h (rexU8 false false false h) ((0x50 + r.val % 8).toUInt8).toUInt64) (lenIf h 1)
@[csimp] theorem emitPush64_eq_fast : emitPush64 = emitPush64Fast := by
  funext b r; cases b
  simp only [emitPush64, emitPush64Fast, emitWord, CodeBuf.withBytes, pushRexOpt_if, Bool.false_or]
  rw [pushPacked_if _ _ _ _ (by decide)]
  exact congrArg (CodeBuf.mk · _ _) (packedLoop_byte _ _).symm
@[inline] def emitPop64Fast (b : CodeBuf) (r : X64Reg) : CodeBuf :=
  let h := decide (r.val ≥ 8)
  emitWord b (packIf h (rexU8 false false false h) ((0x58 + r.val % 8).toUInt8).toUInt64) (lenIf h 1)
@[csimp] theorem emitPop64_eq_fast : emitPop64 = emitPop64Fast := by
  funext b r; cases b
  simp only [emitPop64, emitPop64Fast, emitWord, CodeBuf.withBytes, pushRexOpt_if, Bool.false_or]
  rw [pushPacked_if _ _ _ _ (by decide)]
  exact congrArg (CodeBuf.mk · _ _) (packedLoop_byte _ _).symm
@[inline] def emitRetFast (b : CodeBuf) : CodeBuf := emitWord b (0xC3 : UInt8).toUInt64 1
@[csimp] theorem emitRet_eq_fast : emitRet = emitRetFast := by
  funext b; cases b
  simp only [emitRet, emitRetFast, emitWord, CodeBuf.withBytes, pushPacked_byte1]

/-! ## 5. Branches with a fixup

The opcode and the four zero bytes of the field go out together. -/

@[inline] def pushBranch5 (b : CodeBuf) (opc : UInt8) (id : UInt32) (kind : UInt8) : CodeBuf :=
  match b with
  | ⟨bytes, pcs, fs⟩ =>
    let at_ := bytes.size.toUInt32 + 1
    ⟨pushPacked bytes opc.toUInt64 5, pcs, CodeBuf.pushFixup fs at_ id kind⟩

@[inline] def pushBranch6 (b : CodeBuf) (cc : X64Cond) (id : UInt32) (kind : UInt8) : CodeBuf :=
  match b with
  | ⟨bytes, pcs, fs⟩ =>
    let at_ := bytes.size.toUInt32 + 2
    ⟨pushPacked bytes (packByte 0x0F ((0x80 + cc.code).toUInt8).toUInt64) 6, pcs, CodeBuf.pushFixup fs at_ id kind⟩

private theorem size_u32 (n k : Nat) : (n + k).toUInt32 = n.toUInt32 + k.toUInt32 := UInt32.ofNat_add n k

private theorem zero_word (x : UInt8) : x.toUInt64 = packByte x (0 : UInt32).toUInt64 := by
  apply UInt64.toNat_inj.mp
  have := x.toNat_lt
  simp [packByte]

theorem pushBranch5_eq (b : CodeBuf) (opc : UInt8) (id : UInt32) (kind : UInt8) :
    (b.emitU8 opc).emitRel32Fixup id kind = pushBranch5 b opc id kind := by
  cases b with
  | mk bytes pcs fs =>
    simp only [CodeBuf.emitU8, CodeBuf.emitRel32Fixup, CodeBuf.emitU32LE, CodeBuf.appendWord_eq_pushWord, pushBranch5]
    rw [ByteArray.size_push, size_u32]
    congr 1
    rw [zero_word]
    change _ = packedLoop (4 + 1) _ _
    rw [packedLoop_cons _ (by decide), packedLoop_word]

theorem pushBranch6_eq (b : CodeBuf) (cc : X64Cond) (id : UInt32) (kind : UInt8) :
    ((b.emitU8 0x0F).emitU8 ((0x80 + cc.code).toUInt8)).emitRel32Fixup id kind = pushBranch6 b cc id kind := by
  cases b with
  | mk bytes pcs fs =>
    simp only [CodeBuf.emitU8, CodeBuf.emitRel32Fixup, CodeBuf.emitU32LE, CodeBuf.appendWord_eq_pushWord, pushBranch6]
    rw [ByteArray.size_push, ByteArray.size_push, Nat.add_assoc, size_u32]
    congr 1
    rw [zero_word ((0x80 + cc.code).toUInt8)]
    change _ = packedLoop (5 + 1) _ _
    rw [packedLoop_cons _ (by decide)]
    change _ = packedLoop (4 + 1) _ _
    rw [packedLoop_cons _ (by decide), packedLoop_word]

@[inline] def emitJmpFixupFast (b : CodeBuf) (id : UInt32) := pushBranch5 b 0xE9 id fixupKindRel32
@[inline] def emitCallFixupFast (b : CodeBuf) (id : UInt32) := pushBranch5 b 0xE8 id fixupKindRel32
@[inline] def emitJccFixupFast (b : CodeBuf) (cc : X64Cond) (id : UInt32) := pushBranch6 b cc id fixupKindRel32

@[csimp] theorem emitJmpFixup_eq_fast : emitJmpFixup = emitJmpFixupFast := by
  funext b id; exact pushBranch5_eq _ _ _ _
@[csimp] theorem emitCallFixup_eq_fast : emitCallFixup = emitCallFixupFast := by
  funext b id; exact pushBranch5_eq _ _ _ _
@[csimp] theorem emitJccFixup_eq_fast : emitJccFixup = emitJccFixupFast := by
  funext b cc id; exact pushBranch6_eq _ _ _ _

#trjitt_verify_axioms emitMov64rr_eq_fast
#trjitt_verify_axioms emitMovsxd_eq_fast
#trjitt_verify_axioms emitAlu64rr_eq_fast
#trjitt_verify_axioms emitTest64rr_eq_fast
#trjitt_verify_axioms emitNeg64_eq_fast
#trjitt_verify_axioms emitMul64_eq_fast
#trjitt_verify_axioms emitImul64Wide_eq_fast
#trjitt_verify_axioms emitShift64cl_eq_fast
#trjitt_verify_axioms emitJccRel8_eq_fast
#trjitt_verify_axioms emitJmpRel8_eq_fast
#trjitt_verify_axioms emitPush64_eq_fast
#trjitt_verify_axioms emitPop64_eq_fast
#trjitt_verify_axioms emitRet_eq_fast
#trjitt_verify_axioms emitMov64ri_eq_fast
#trjitt_verify_axioms emitMov64rm_eq_fast
#trjitt_verify_axioms emitMov64mr_eq_fast
#trjitt_verify_axioms emitXor64rm_eq_fast
#trjitt_verify_axioms emitLea64Disp_eq_fast
#trjitt_verify_axioms emitMov32rm_eq_fast
#trjitt_verify_axioms emitMov32mr_eq_fast
#trjitt_verify_axioms emitMovzx8rm_eq_fast
#trjitt_verify_axioms emitMovzx16rm_eq_fast
#trjitt_verify_axioms emitMov16mr_eq_fast
#trjitt_verify_axioms emitMov8mr_eq_fast
#trjitt_verify_axioms emitMov64mi_eq_fast
#trjitt_verify_axioms emitMov32mi_eq_fast
#trjitt_verify_axioms emitAlu64ri32_eq_fast
#trjitt_verify_axioms emitAlu32ri32_eq_fast
#trjitt_verify_axioms emitImul64rri32_eq_fast
#trjitt_verify_axioms emitImul32rri32_eq_fast
#trjitt_verify_axioms emitMov32rr_eq_fast
#trjitt_verify_axioms emitTest32rr_eq_fast
#trjitt_verify_axioms emitAlu32rr_eq_fast
#trjitt_verify_axioms emitImul32rr_eq_fast
#trjitt_verify_axioms emitMovzx8_64_eq_fast
#trjitt_verify_axioms emitMovzx16_64_eq_fast
#trjitt_verify_axioms emitMovsx8_64_eq_fast
#trjitt_verify_axioms emitMovsx16_64_eq_fast
#trjitt_verify_axioms emitImul64rr_eq_fast
#trjitt_verify_axioms emitCmovcc64rr_eq_fast
#trjitt_verify_axioms emitShift64imm_eq_fast
#trjitt_verify_axioms emitShift32imm_eq_fast
#trjitt_verify_axioms emitShift32cl_eq_fast
#trjitt_verify_axioms emitMov32ri_eq_fast
#trjitt_verify_axioms emitMov64ri32_eq_fast
#trjitt_verify_axioms emitTest64ri32_eq_fast
#trjitt_verify_axioms emitTest32ri32_eq_fast
#trjitt_verify_axioms emitMovqXmmFromGpr_eq_fast
#trjitt_verify_axioms emitMovqGprFromXmm_eq_fast
#trjitt_verify_axioms emitJmpFixup_eq_fast
#trjitt_verify_axioms emitCallFixup_eq_fast
#trjitt_verify_axioms emitJccFixup_eq_fast

end Trjitt.Backend.X64CodeBuf
