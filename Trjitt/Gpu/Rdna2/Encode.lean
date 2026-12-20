import Trjitt.Gpu.Rdna2.Decode
import Trjitt.AxiomGate

/-!
# Direct `gfx1031` RDNA 2 Machine-Code Binary Encoder & Universal Decoder Inverse

Encodes structured `Trjitt.Gpu.Rdna2.Code` ASTs directly into raw `UInt32` `gfx1031`
machine-code dwords in Lean (zero assembly text, zero `glslc`, zero SPIR-V, zero Mesa ACO)
and proves the universal round-trip theorem `decode_encodeCode`:

  `encodeCode c = some words → decode words = some c`
-/

namespace Trjitt.Gpu.Rdna2

def cmpCode : Cmp → Nat
  | .lt => 1 | .eq => 2 | .le => 3
  | .gt => 4 | .ne => 5 | .ge => 6

@[simp] theorem cmpOf_cmpCode (c : Cmp) : cmpOf (cmpCode c) = some c := by
  cases c <;> rfl

theorem cmpCode_bounds (c : Cmp) : 1 ≤ cmpCode c ∧ cmpCode c ≤ 6 := by
  cases c <;> decide

def vecCode? : Vec → Option Nat
  | .mov => some 385
  | .select => some 257
  | .shr => some 278
  | .ashr => some 280
  | .shl => some 282
  | .shl64 => some 767
  | .shr64 => some 768
  | .ashr64 => some 769
  | .logic .band => some 283
  | .logic .bor => some 284
  | .logic .xor => some 285
  | .logic .andn2 => none
  | .add => some 293
  | .sub => some 294
  | .subrev => some 295
  | .carry false false true => some 296
  | .carry true false true => some 297
  | .carry true true true => some 298
  | .carry false false false => some 783
  | .carry true false false => some 784
  | .carry true true false => some 793
  | .carry _ _ _ => none
  | .mulLo => some 361
  | .mulHi => some 362
  | .cmp pred isWide setExec isSigned =>
    some ((if isSigned then 128 else 192) +
          (if isWide then 32 else 0) +
          (if setExec then 16 else 0) +
          cmpCode pred)

theorem vecOf_vecCode {v : Vec} {op : Nat} (h : vecCode? v = some op) :
    vecOf op = some v ∧ op < 1024 := by
  cases v with
  | logic l =>
    cases l <;> simp [vecCode?] at h <;> subst h <;> decide
  | carry s r c =>
    cases s <;> cases r <;> cases c <;> simp [vecCode?] at h <;> subst h <;> decide
  | cmp p w x sg =>
    cases p <;> cases w <;> cases x <;> cases sg <;>
      simp [vecCode?, cmpCode] at h <;> subst h <;> decide
  | _ =>
    simp [vecCode?] at h; subst h; decide

def condBranchCode? : Cond → Option Nat
  | .always => some 2
  | .scc0   => some 4
  | .scc1   => some 5
  | .vccz   => some 6
  | .vccnz  => some 7
  | .execz  => some 8
  | .execnz => some 9

def sop2BaseCode : Logic → Nat
  | .band  => 14
  | .bor   => 16
  | .xor   => 18
  | .andn2 => 20

/-- Encode a single `Inst` as 1 or 2 `gfx1031` little-endian `UInt32` dwords. -/
def encodeInst : Inst → Option (List UInt32)
  | .nop => some [0xbf800000]
  | .wait imm =>
    if imm < 65536 && bits imm 7 1 == 0 then
      some [UInt32.ofNat (0xbf8c0000 + imm)]
    else none
  | .waitStore => some [0xbbfd0000]
  | .movk dst imm =>
    if dst ≤ 105 && imm < 65536 then
      some [UInt32.ofNat (0xb0000000 + dst * 65536 + imm)]
    else none
  | .vmovimm dst imm =>
    if dst < 256 then
      some [UInt32.ofNat (0x7e0002ff + dst * 131072), imm]
    else none
  | .smov dst src false =>
    if dst ≤ 105 && src < 256 && source src false then
      some [UInt32.ofNat (0xbe800300 + dst * 65536 + src)]
    else none
  | .smov dst src true =>
    if pair dst && dst < 128 && src < 256 && source src true then
      some [UInt32.ofNat (0xbe800400 + dst * 65536 + src)]
    else none
  | .save dst src =>
    if pair dst && dst < 126 && src < 256 && source src true then
      some [UInt32.ofNat (0xbe802400 + dst * 65536 + src)]
    else none
  | .slogic op dst a b wide =>
    if a < 256 && b < 256 && source a wide && source b wide &&
       (if wide then pair dst && dst < 128 else dst ≤ 105) then
      let opc := sop2BaseCode op + wide.toNat
      some [UInt32.ofNat (0x80000000 + opc * 8388608 + dst * 65536 + b * 256 + a)]
    else none
  | .scmp .. => none
  | .smem dst base n off =>
    if n == 4 && base ≤ 104 && base % 2 == 0 && dst + 4 ≤ 106 && dst % 4 == 0 && off < 0x100000 then
      some [UInt32.ofNat (0xf4080000 + dst * 64 + base / 2),
            UInt32.ofNat (0xfa000000 + off)]
    else none
  | .vec v dst a b md mi => do
    let opc ← vecCode? v
    guard (a < 512 && b < 512 && mi < 512)
    guard (source a v.wideA && (if v == .mov then b == 0 else source b v.wideB))
    guard (dst + v.wideD.toNat < 256)
    let cmpOk : Bool :=
      match v with
      | .cmp _ _ setEx _ => dst == md && pair md && ((md == 126) == setEx)
      | _ => true
    guard cmpOk
    guard (if v.isCmp then true
           else if v.writeMask then pair md && md != 126 && md < 128
           else md == 0)
    guard (if v.readMask then pair mi else mi == 0)
    let wMd := if v.isCmp || !v.writeMask then 0 else md
    let wNat := dst + 256 * wMd + 65536 * opc + 53 * 67108864
    let hNat := a + 512 * b + 262144 * mi
    some [UInt32.ofNat wNat, UInt32.ofNat hNat]
  | .buffer store n data addr base soff off =>
    if (n == 1 || n == 2 || n == 4) && base ≤ 100 && base % 4 == 0 &&
       soff < 256 && source soff false && data + n ≤ 256 && addr < 256 && off < 4096 then
      let mubufOp := (if store then 28 else 12) + (if n == 1 then 0 else if n == 2 then 1 else 2)
      let wNat := 0xe0001000 + mubufOp * 262144 + off
      let hNat := soff * 16777216 + (base / 4) * 65536 + data * 256 + addr
      some [UInt32.ofNat wNat, UInt32.ofNat hNat]
    else none
  | .global .. => none

/-- Encode a forward SOPP branch skipping `disp` dwords (`0 ≤ disp < 32768`). -/
def encodeBranch (c : Cond) (disp : Nat) : Option UInt32 := do
  let code ← condBranchCode? c
  guard (disp < 32768)
  some (UInt32.ofNat (0xbf800000 + code * 65536 + disp))

/-- Encode a structured `Code` region (`last = true` emits trailing `s_endpgm` `0xbf810000`). -/
def encodeRegion (last : Bool) : Code → Option (List UInt32)
  | .stop => if last then some [0xbf810000] else some []
  | .next i rest => do
    let wi ← encodeInst i
    let wr ← encodeRegion last rest
    some (wi ++ wr)
  | .skip c region rest => do
    let wreg ← encodeRegion false region
    let wb ← encodeBranch c wreg.length
    let wrest ← encodeRegion last rest
    some (wb :: (wreg ++ wrest))

/-- Encode a complete RDNA 2 `Code` program ending in `s_endpgm`. -/
def encodeCode (c : Code) : Option (List UInt32) :=
  encodeRegion true c

/-! ## Round-Trip Proofs: `decodeInst_encodeInst` & `decode_encodeCode` -/

private theorem bits_eq_div_mod (x start width : Nat) :
    bits x start width = (x / 2 ^ start) % (2 ^ width) := by
  simp [bits, Nat.shiftRight_eq_div_pow]

set_option maxHeartbeats 1200000 in
theorem decodeInst_encodeInst {i : Inst} {ws : List UInt32} (tail : List UInt32)
    (h : encodeInst i = some ws) :
    ∃ w wsRest,
      ws = w :: wsRest ∧
      wsRest.length ≤ 1 ∧
      decodeInst w (wsRest ++ tail).head? = some (.inst i, ws.length) ∧
      (wsRest ++ tail).drop (ws.length - 1) = tail := by
  cases i with
  | nop =>
    simp only [encodeInst, Option.some.injEq] at h; subst h
    refine ⟨0xbf800000, [], rfl, by decide, ?_, rfl⟩
    simp only [List.nil_append]; rfl
  | wait imm =>
    unfold encodeInst at h
    split at h; rotate_left
    · simp at h
    simp only [Option.some.injEq] at h
    rename_i hok; subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨himm, hbit7⟩ := hok
    refine ⟨UInt32.ofNat (0xbf8c0000 + imm), [], rfl, by decide, ?_, rfl⟩
    unfold decodeInst scalar
    have hw : (UInt32.ofNat (0xbf8c0000 + imm)).toNat = 0xbf8c0000 + imm := by
      rw [UInt32.toNat_ofNat_of_lt (by omega)]
    have htop : (0xbf8c0000 + imm) >>> 25 = 95 := by rw [Nat.shiftRight_eq_div_pow]; omega
    have hop : bits (0xbf8c0000 + imm) 23 7 = 127 := by rw [bits_eq_div_mod]; omega
    have hd : bits (0xbf8c0000 + imm) 16 7 = 12 := by rw [bits_eq_div_mod]; omega
    have himmExtr : bits (0xbf8c0000 + imm) 0 16 = imm := by rw [bits_eq_div_mod]; omega
    simp [hw, htop, hop, hd, himmExtr, hbit7, guard, pure, bind, Option.bind]
  | waitStore =>
    simp only [encodeInst, Option.some.injEq] at h; subst h
    refine ⟨0xbbfd0000, [], rfl, by decide, ?_, rfl⟩
    simp only [List.nil_append]; rfl
  | movk dst imm =>
    unfold encodeInst at h
    split at h; rotate_left
    · simp at h
    simp only [Option.some.injEq] at h
    rename_i hok; subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hdst, himm⟩ := hok
    let wNat := 0xb0000000 + dst * 65536 + imm
    refine ⟨UInt32.ofNat wNat, [], rfl, by decide, ?_, rfl⟩
    unfold decodeInst scalar
    have hw : (UInt32.ofNat wNat).toNat = wNat := UInt32.toNat_ofNat_of_lt (by dsimp [wNat]; omega)
    have htop : wNat >>> 25 = 88 := by dsimp [wNat]; rw [Nat.shiftRight_eq_div_pow]; omega
    have hop : bits wNat 23 7 = 96 := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
    have hd : bits wNat 16 7 = dst := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
    have hi : bits wNat 0 16 = imm := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
    simp [hw, htop, hop, hd, hi, hdst, bind, Option.bind]
  | vmovimm dst imm =>
    unfold encodeInst at h
    split at h; rotate_left
    · simp at h
    simp only [Option.some.injEq] at h
    rename_i hdst; subst h
    simp only [decide_eq_true_eq] at hdst
    let wNat := 0x7e0002ff + dst * 131072
    refine ⟨UInt32.ofNat wNat, [imm], rfl, by decide, ?_, rfl⟩
    unfold decodeInst
    have hw : (UInt32.ofNat wNat).toNat = wNat := UInt32.toNat_ofNat_of_lt (by dsimp [wNat]; omega)
    have hop : wNat >>> 25 = 63 := by dsimp [wNat]; rw [Nat.shiftRight_eq_div_pow]; omega
    have hb9 : bits wNat 9 8 = 1 := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
    have ha : bits wNat 0 9 = 255 := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
    have hd : bits wNat 17 8 = dst := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
    simp [hw, hop, hb9, ha, hd, bind, Option.bind]
  | smov dst src wide =>
    cases wide
    · unfold encodeInst at h
      split at h; rotate_left
      · simp at h
      simp only [Option.some.injEq] at h
      rename_i hok; subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hdst, hsrc256⟩, hsrcOk⟩ := hok
      let wNat := 0xbe800300 + dst * 65536 + src
      refine ⟨UInt32.ofNat wNat, [], rfl, by decide, ?_, rfl⟩
      unfold decodeInst scalar
      have hw : (UInt32.ofNat wNat).toNat = wNat := UInt32.toNat_ofNat_of_lt (by dsimp [wNat]; omega)
      have htop : wNat >>> 25 = 95 := by dsimp [wNat]; rw [Nat.shiftRight_eq_div_pow]; omega
      have hop : bits wNat 23 7 = 125 := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
      have hd : bits wNat 16 7 = dst := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
      have hb : bits wNat 8 8 = 3 := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
      have ha : bits wNat 0 8 = src := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
      simp [hw, htop, hop, hd, hb, ha, hdst, hsrcOk, guard, bind, Option.bind]
    · unfold encodeInst at h
      split at h; rotate_left
      · simp at h
      simp only [Option.some.injEq] at h
      rename_i hok; subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨hpair, hdst128⟩, hsrc256⟩, hsrcOk⟩ := hok
      let wNat := 0xbe800400 + dst * 65536 + src
      refine ⟨UInt32.ofNat wNat, [], rfl, by decide, ?_, rfl⟩
      unfold decodeInst scalar
      have hw : (UInt32.ofNat wNat).toNat = wNat := UInt32.toNat_ofNat_of_lt (by dsimp [wNat]; omega)
      have htop : wNat >>> 25 = 95 := by dsimp [wNat]; rw [Nat.shiftRight_eq_div_pow]; omega
      have hop : bits wNat 23 7 = 125 := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
      have hd : bits wNat 16 7 = dst := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
      have hb : bits wNat 8 8 = 4 := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
      have ha : bits wNat 0 8 = src := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
      simp [hw, htop, hop, hd, hb, ha, hpair, hsrcOk, guard, bind, Option.bind]
  | save dst src =>
    unfold encodeInst at h
    split at h; rotate_left
    · simp at h
    simp only [Option.some.injEq] at h
    rename_i hok; subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hpair, hdst126⟩, hsrc256⟩, hsrcOk⟩ := hok
    let wNat := 0xbe802400 + dst * 65536 + src
    refine ⟨UInt32.ofNat wNat, [], rfl, by decide, ?_, rfl⟩
    unfold decodeInst scalar
    have hw : (UInt32.ofNat wNat).toNat = wNat := UInt32.toNat_ofNat_of_lt (by dsimp [wNat]; omega)
    have htop : wNat >>> 25 = 95 := by dsimp [wNat]; rw [Nat.shiftRight_eq_div_pow]; omega
    have hop : bits wNat 23 7 = 125 := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
    have hd : bits wNat 16 7 = dst := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
    have hb : bits wNat 8 8 = 36 := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
    have ha : bits wNat 0 8 = src := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
    simp [hw, htop, hop, hd, hb, ha, hpair, hdst126, hsrcOk, guard, bind, Option.bind]
  | slogic op dst a b wide =>
    cases wide
    · unfold encodeInst at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      split at h; rotate_left
      · simp at h
      simp only [Option.some.injEq] at h
      rename_i hok; subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨ha256, hb256⟩, hsrcA⟩, hsrcB⟩, hdst105⟩ := hok
      let opc := sop2BaseCode op
      have hopcBounds : 14 ≤ opc ∧ opc ≤ 20 := by cases op <;> dsimp [opc, sop2BaseCode] <;> omega
      let wNat := 0x80000000 + opc * 8388608 + dst * 65536 + b * 256 + a
      refine ⟨UInt32.ofNat wNat, [], rfl, by decide, ?_, rfl⟩
      unfold decodeInst scalar
      have hw : (UInt32.ofNat wNat).toNat = wNat := UInt32.toNat_ofNat_of_lt (by dsimp [wNat]; omega)
      have htop1 : ¬ (wNat >>> 25 < 64) := by dsimp [wNat]; rw [Nat.shiftRight_eq_div_pow]; omega
      have htop2 : wNat >>> 25 < 96 := by dsimp [wNat]; rw [Nat.shiftRight_eq_div_pow]; omega
      have hopExtr : bits wNat 23 7 = opc := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
      have hd : bits wNat 16 7 = dst := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
      have hb : bits wNat 8 8 = b := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
      have ha : bits wNat 0 8 = a := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
      simp only [Bool.toNat_false, Nat.add_zero, hw, htop1, htop2, ↓reduceIte, hopExtr, hd, hb, ha]
      cases op <;> dsimp [opc, sop2BaseCode] at * <;> simp_all [guard, bind, Option.bind]
    · unfold encodeInst at h
      simp only [↓reduceIte] at h
      split at h; rotate_left
      · simp at h
      simp only [Option.some.injEq] at h
      rename_i hok; subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨ha256, hb256⟩, hsrcA⟩, hsrcB⟩, hpair, hdst128⟩ := hok
      let opc := sop2BaseCode op + 1
      have hopcBounds : 15 ≤ opc ∧ opc ≤ 21 := by cases op <;> dsimp [opc, sop2BaseCode] <;> omega
      let wNat := 0x80000000 + opc * 8388608 + dst * 65536 + b * 256 + a
      refine ⟨UInt32.ofNat wNat, [], rfl, by decide, ?_, rfl⟩
      unfold decodeInst scalar
      have hw : (UInt32.ofNat wNat).toNat = wNat := UInt32.toNat_ofNat_of_lt (by dsimp [wNat]; omega)
      have htop1 : ¬ (wNat >>> 25 < 64) := by dsimp [wNat]; rw [Nat.shiftRight_eq_div_pow]; omega
      have htop2 : wNat >>> 25 < 96 := by dsimp [wNat]; rw [Nat.shiftRight_eq_div_pow]; omega
      have hopExtr : bits wNat 23 7 = opc := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
      have hd : bits wNat 16 7 = dst := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
      have hb : bits wNat 8 8 = b := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
      have ha : bits wNat 0 8 = a := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
      simp only [Bool.toNat_true, hw, htop1, htop2, ↓reduceIte, hopExtr, hd, hb, ha]
      cases op <;> dsimp [opc, sop2BaseCode] at * <;> simp_all [guard, bind, Option.bind]
  | scmp _ _ _ => simp [encodeInst] at h
  | smem dst base n off =>
    unfold encodeInst at h
    split at h; rotate_left
    · simp at h
    simp only [Option.some.injEq] at h
    rename_i hok; subst h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨hn4, hbase104⟩, hbaseEven⟩, hdst106⟩, hdst4⟩, hoff⟩ := hok
    subst hn4
    let wNat := 0xf4080000 + dst * 64 + base / 2
    let hNat := 0xfa000000 + off
    refine ⟨UInt32.ofNat wNat, [UInt32.ofNat hNat], rfl, by decide, ?_, rfl⟩
    unfold decodeInst extended
    have hw : (UInt32.ofNat wNat).toNat = wNat := UInt32.toNat_ofNat_of_lt (by dsimp [wNat]; omega)
    have hh : (UInt32.ofNat hNat).toNat = hNat := UInt32.toNat_ofNat_of_lt (by dsimp [hNat]; omega)
    have htop1 : ¬ (wNat >>> 25 < 64) := by dsimp [wNat]; rw [Nat.shiftRight_eq_div_pow]; omega
    have htop2 : ¬ (wNat >>> 25 < 96) := by dsimp [wNat]; rw [Nat.shiftRight_eq_div_pow]; omega
    have hfam : wNat >>> 26 = 61 := by dsimp [wNat]; rw [Nat.shiftRight_eq_div_pow]; omega
    have hop : bits wNat 18 8 = 2 := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
    have hw13 : bits wNat 13 5 = 0 := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
    have hh21 : hNat >>> 21 = 2000 := by dsimp [hNat]; rw [Nat.shiftRight_eq_div_pow]; omega
    have hhlt : hNat < 0xfa100000 := by dsimp [hNat]; omega
    have hd : bits wNat 6 7 = dst := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
    have hb : 2 * bits wNat 0 6 = base := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
    have ho : bits hNat 0 21 = off := by dsimp [hNat]; rw [bits_eq_div_mod]; omega
    have hpow : (2 ^ 2 : Nat) = 4 := rfl
    have hmin : min 4 4 = 4 := rfl
    simp [hw, hh, htop1, htop2, hfam, hop, hw13, hh21, hhlt, hd, hb, ho, hpow, hmin,
      hbase104, hdst106, hdst4, guard, bind, Option.bind]
  | vec v dst a b md mi =>
    unfold encodeInst at h
    cases hopc : vecCode? v with
    | none => simp [hopc, bind, Option.bind] at h
    | some opc =>
      obtain ⟨hvecOf, hopcLt⟩ := vecOf_vecCode hopc
      simp only [hopc, bind, Option.bind] at h
      by_cases hg1 : (a < 512 && b < 512 && mi < 512) = true; rotate_left
      · simp [hg1, guard] at h
      by_cases hg2 : (source a v.wideA && (if v == .mov then b == 0 else source b v.wideB)) = true; rotate_left
      · simp [hg1, hg2, guard] at h
      by_cases hg3 : (dst + v.wideD.toNat < 256) = true; rotate_left
      · simp [hg1, hg2, hg3, guard] at h
      let cmpOk : Bool := match v with
        | .cmp _ _ setEx _ => dst == md && pair md && ((md == 126) == setEx)
        | _ => true
      by_cases hg4 : cmpOk = true; rotate_left
      · simp [hg1, hg2, hg3, cmpOk, hg4, guard] at h
      by_cases hg5 : (if v.isCmp then true else if v.writeMask then pair md && md != 126 && md < 128 else md == 0) = true; rotate_left
      · simp [hg1, hg2, hg3, cmpOk, hg4, hg5, guard] at h
      by_cases hg6 : (if v.readMask then pair mi else mi == 0) = true; rotate_left
      · simp [hg1, hg2, hg3, cmpOk, hg4, hg5, hg6, guard] at h
      simp only [hg1, hg2, hg3, cmpOk, hg4, hg5, hg6, guard, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg1 hg2 hg3
      obtain ⟨⟨ha512, hb512⟩, hmi512⟩ := hg1
      let wMd := if v.isCmp || !v.writeMask then 0 else md
      have hwMd128 : wMd < 128 := by
        dsimp [wMd]
        by_cases hc : v.isCmp = true
        · simp [hc]
        · by_cases hw : v.writeMask = true
          · simp only [hc, hw, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
            simp only [hc, Bool.false_eq_true, ↓reduceIte, hw, Bool.and_eq_true, decide_eq_true_eq] at hg5
            exact hg5.2
          · simp [hc, hw]
      have hdst256 : dst < 256 := by omega
      let wNat := dst + 256 * wMd + 65536 * opc + 53 * 67108864
      let hNat := a + 512 * b + 262144 * mi
      refine ⟨UInt32.ofNat wNat, [UInt32.ofNat hNat], rfl, by decide, ?_, rfl⟩
      unfold decodeInst extended vector
      have hw : (UInt32.ofNat wNat).toNat = wNat := UInt32.toNat_ofNat_of_lt (by dsimp [wNat]; omega)
      have hh : (UInt32.ofNat hNat).toNat = hNat := UInt32.toNat_ofNat_of_lt (by dsimp [hNat]; omega)
      have htop1 : ¬ (wNat >>> 25 < 64) := by dsimp [wNat]; rw [Nat.shiftRight_eq_div_pow]; omega
      have htop2 : ¬ (wNat >>> 25 < 96) := by dsimp [wNat]; rw [Nat.shiftRight_eq_div_pow]; omega
      have hfam : wNat >>> 26 = 53 := by dsimp [wNat]; rw [Nat.shiftRight_eq_div_pow]; omega
      have hopExtr : bits wNat 16 10 = opc := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
      have hw15 : bits wNat 15 1 = 0 := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
      have hwmdExtr : bits wNat 8 7 = wMd := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
      have hdExtr : bits wNat 0 8 = dst := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
      have hh27 : hNat >>> 27 = 0 := by dsimp [hNat]; rw [Nat.shiftRight_eq_div_pow]; omega
      have haExtr : bits hNat 0 9 = a := by dsimp [hNat]; rw [bits_eq_div_mod]; omega
      have hbExtr : bits hNat 9 9 = b := by dsimp [hNat]; rw [bits_eq_div_mod]; omega
      have hmiExtr : bits hNat 18 9 = mi := by dsimp [hNat]; rw [bits_eq_div_mod]; omega
      simp only [hw, hh, htop1, htop2, ↓reduceIte, hfam, show (53 == 61) = false by decide,
        show (53 == 53) = true by decide, hopExtr, hvecOf, hdExtr, haExtr, hbExtr, hmiExtr,
        hwmdExtr, hw15, hh27, bind, Option.bind]
      cases v <;> dsimp [wMd, cmpOk, Vec.isCmp, Vec.writeMask, Vec.readMask] at * <;>
        simp_all [guard, pure]
  | buffer store n data addr base soff off =>
    unfold encodeInst at h
    split at h; rotate_left
    · simp at h
    simp only [Option.some.injEq] at h
    rename_i hok; subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨hnOk, hbase100⟩, hbase4⟩, hsoff256⟩, hsoffSrc⟩, hdata256⟩, haddr256⟩, hoff4096⟩ := hok
    let mubufOp := (if store then 28 else 12) + (if n == 1 then 0 else if n == 2 then 1 else 2)
    have hmopBounds : (12 ≤ mubufOp ∧ mubufOp ≤ 14) ∨ (28 ≤ mubufOp ∧ mubufOp ≤ 30) := by
      cases store <;> dsimp [mubufOp] <;> omega
    let wNat := 0xe0001000 + mubufOp * 262144 + off
    let hNat := soff * 16777216 + (base / 4) * 65536 + data * 256 + addr
    refine ⟨UInt32.ofNat wNat, [UInt32.ofNat hNat], rfl, by decide, ?_, rfl⟩
    unfold decodeInst extended
    have hw : (UInt32.ofNat wNat).toNat = wNat := UInt32.toNat_ofNat_of_lt (by dsimp [wNat]; omega)
    have hh : (UInt32.ofNat hNat).toNat = hNat := UInt32.toNat_ofNat_of_lt (by dsimp [hNat]; omega)
    have htop1 : ¬ (wNat >>> 25 < 64) := by dsimp [wNat]; rw [Nat.shiftRight_eq_div_pow]; omega
    have htop2 : ¬ (wNat >>> 25 < 96) := by dsimp [wNat]; rw [Nat.shiftRight_eq_div_pow]; omega
    have hfam : wNat >>> 26 = 56 := by dsimp [wNat]; rw [Nat.shiftRight_eq_div_pow]; omega
    have hopExtr : bits wNat 18 8 = mubufOp := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
    have hw12 : bits wNat 12 6 = 1 := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
    have hoffExtr : bits wNat 0 12 = off := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
    have haddrExtr : bits hNat 0 8 = addr := by dsimp [hNat]; rw [bits_eq_div_mod]; omega
    have hdataExtr : bits hNat 8 8 = data := by dsimp [hNat]; rw [bits_eq_div_mod]; omega
    have hbaseExtr : 4 * bits hNat 16 5 = base := by dsimp [hNat]; rw [bits_eq_div_mod]; omega
    have hh21 : bits hNat 21 3 = 0 := by dsimp [hNat]; rw [bits_eq_div_mod]; omega
    have hsoffExtr : hNat >>> 24 = soff := by dsimp [hNat]; rw [Nat.shiftRight_eq_div_pow]; omega
    simp only [hw, hh, htop1, htop2, ↓reduceIte, hfam, show (56 == 61) = false by decide,
      show (56 == 53) = false by decide, show (56 == 56) = true by decide,
      hopExtr, hw12, hoffExtr, haddrExtr, hdataExtr, hbaseExtr, hh21, hsoffExtr,
      hbase100, hsoffSrc, hdata256]
    rcases Bool.or_eq_true_iff.mp hnOk with hn12 | hn4
    · rcases Bool.or_eq_true_iff.mp hn12 with hn1 | hn2
      · have := beq_iff_eq.mp hn1; subst this
        cases store <;> simp [mubufOp, guard, bind, Option.bind]
      · have := beq_iff_eq.mp hn2; subst this
        cases store <;> simp [mubufOp, guard, bind, Option.bind]
    · have := beq_iff_eq.mp hn4; subst this
      cases store <;> simp [mubufOp, guard, bind, Option.bind]
  | global _ _ _ _ _ _ => simp [encodeInst] at h

theorem decodeInst_encodeBranch {c : Cond} {disp : Nat} {w : UInt32} (ext : Option UInt32)
    (h : encodeBranch c disp = some w) :
    decodeInst w ext = some (.branch c (Int.ofNat disp), 1) := by
  unfold encodeBranch at h
  cases hc : condBranchCode? c with
  | none => simp [hc, bind, Option.bind] at h
  | some code =>
    simp only [hc, bind, Option.bind] at h
    by_cases hlt : disp < 32768
    rotate_left
    · simp [hlt, guard] at h
    simp only [hlt, guard, pure, ↓reduceIte, Option.some.injEq] at h
    subst h
    have hcBounds : 2 ≤ code ∧ code ≤ 9 := by
      cases c <;> simp [condBranchCode?] at hc <;> subst hc <;> omega
    let wNat := 0xbf800000 + code * 65536 + disp
    unfold decodeInst scalar
    have hw : (UInt32.ofNat wNat).toNat = wNat := UInt32.toNat_ofNat_of_lt (by dsimp [wNat]; omega)
    have htop1 : ¬ (wNat >>> 25 < 64) := by dsimp [wNat]; rw [Nat.shiftRight_eq_div_pow]; omega
    have htop2 : wNat >>> 25 < 96 := by dsimp [wNat]; rw [Nat.shiftRight_eq_div_pow]; omega
    have hop : bits wNat 23 7 = 127 := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
    have hd : bits wNat 16 7 = code := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
    have himm : bits wNat 0 16 = disp := by dsimp [wNat]; rw [bits_eq_div_mod]; omega
    have hsig : signed disp 16 = Int.ofNat disp := by
      unfold signed
      have : disp < 2 ^ (16 - 1) := by simpa using hlt
      simp [this]
    simp only [hw, htop1, htop2, ↓reduceIte, hop, hd, himm, hsig]
    cases c <;> simp [condBranchCode?] at hc <;> subst hc <;> rfl

private theorem parse_encodeRegion :
    ∀ (c : Code) (last : Bool) (ws : List UInt32) (fuel : Nat),
      encodeRegion last c = some ws →
      ws.length < fuel →
      parse fuel last ws = some c
  | .stop, false, ws, fuel, h, hfuel => by
    simp only [encodeRegion, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    cases fuel with
    | zero => omega
    | succ f => simp [parse]
  | .stop, true, ws, fuel, h, hfuel => by
    simp only [encodeRegion, ↓reduceIte, Option.some.injEq] at h
    subst h
    cases fuel with
    | zero => simp at hfuel
    | succ f =>
      simp only [parse]
      have hdec : decodeInst 0xbf810000 none = some (.stop, 1) := by decide
      simp [hdec, guard, bind, Option.bind]
  | .next i rest, last, ws, fuel, h, hfuel => by
    unfold encodeRegion at h
    cases hi : encodeInst i with
    | none => simp [hi, bind, Option.bind] at h
    | some wi =>
      simp only [hi, bind, Option.bind] at h
      cases hr : encodeRegion last rest with
      | none => simp [hr] at h
      | some wr =>
        simp only [hr, Option.some.injEq] at h
        subst h
        obtain ⟨w, wsRest, hwiEq, hrestLen, hdec, hdrop⟩ := decodeInst_encodeInst wr hi
        subst hwiEq
        cases fuel with
        | zero => simp at hfuel
        | succ f =>
          simp only [List.cons_append, List.length_cons, List.length_append] at hfuel ⊢
          unfold parse
          rw [hdec]
          simp only [bind, Option.bind, pure]
          rw [hdrop, parse_encodeRegion rest last wr f hr (by omega)]
  | .skip cond region rest, last, ws, fuel, h, hfuel => by
    unfold encodeRegion at h
    cases hreg : encodeRegion false region with
    | none => simp [hreg, bind, Option.bind] at h
    | some wreg =>
      simp only [hreg, bind, Option.bind] at h
      cases hbr : encodeBranch cond wreg.length with
      | none => simp [hbr] at h
      | some wb =>
        simp only [hbr] at h
        cases hrest : encodeRegion last rest with
        | none => simp [hrest] at h
        | some wrest =>
          simp only [hrest, Option.some.injEq] at h
          subst h
          cases fuel with
          | zero => simp at hfuel
          | succ f =>
            simp only [List.length_cons, List.length_append] at hfuel
            unfold parse
            rw [decodeInst_encodeBranch (wreg ++ wrest).head? hbr]
            simp only [Nat.sub_self, List.drop_zero, bind, Option.bind, pure]
            have hge : (decide (Int.ofNat wreg.length ≥ 0) &&
                decide ((Int.ofNat wreg.length).toNat ≤ (wreg ++ wrest).length)) = true := by
              simp
            simp only [hge, guard, ↓reduceIte, pure, bind, Option.bind]
            have htoNat : (Int.ofNat wreg.length).toNat = wreg.length := rfl
            rw [htoNat, List.take_left, List.drop_left,
                parse_encodeRegion region false wreg f hreg (by omega),
                parse_encodeRegion rest last wrest f hrest (by omega)]

/-- **Universal `gfx1031` Binary Encoder-Decoder Round-Trip Theorem**:
    Every machine-code stream produced by `encodeCode` decodes back to the exact `Code` AST. -/
theorem decode_encodeCode {c : Code} {words : List UInt32}
    (h : encodeCode c = some words) :
    decode words = some c :=
  parse_encodeRegion c true words (words.length + 1) h (Nat.lt_succ_self _)

#trjitt_verify_axioms decode_encodeCode

end Trjitt.Gpu.Rdna2
