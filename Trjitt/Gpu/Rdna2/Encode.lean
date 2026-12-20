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

def cmpVecOk (v : Vec) (dst md : Nat) : Bool :=
  match v with
  | .cmp _ _ setEx _ => dst == md && pair md && ((md == 126) == setEx)
  | _ => true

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
    guard (cmpVecOk v dst md)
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

private theorem toNat_u32_of_lt {x : Nat} (h : x < 4294967296) :
    (UInt32.ofNat x).toNat = x := by
  rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt h

private theorem shr_pack {x lo hi s ks : Nat}
    (hks : 2 ^ s = ks) (hx : x = lo + ks * hi) (hlo : lo < ks) :
    x >>> s = hi := by
  have hkpos : 0 < ks := by rw [← hks]; exact Nat.two_pow_pos s
  rw [Nat.shiftRight_eq_div_pow, hks, hx, Nat.add_mul_div_left _ _ hkpos,
      Nat.div_eq_of_lt hlo, Nat.zero_add]

private theorem bits_zero_pack {x lo hi w kw : Nat}
    (hkw : 2 ^ w = kw) (hx : x = lo + kw * hi) (hlo : lo < kw) :
    bits x 0 w = lo := by
  rw [bits_eq_div_mod, Nat.pow_zero, Nat.div_one, hkw, hx,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]

private theorem bits_pack {x lo mid hi s w ks kw : Nat}
    (hks : 2 ^ s = ks) (hkw : 2 ^ w = kw)
    (hx : x = lo + ks * (mid + kw * hi)) (hlo : lo < ks) (hmid : mid < kw) :
    bits x s w = mid := by
  have hkpos : 0 < ks := by rw [← hks]; exact Nat.two_pow_pos s
  rw [bits_eq_div_mod, hks, hkw, hx, Nat.add_mul_div_left _ _ hkpos,
      Nat.div_eq_of_lt hlo, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmid]

private theorem bits_top_pack {x lo mid s w ks kw : Nat}
    (hks : 2 ^ s = ks) (hkw : 2 ^ w = kw)
    (hx : x = lo + ks * mid) (hlo : lo < ks) (hmid : mid < kw) :
    bits x s w = mid := by
  simpa using bits_pack (hi := 0) hks hkw (by simpa using hx) hlo hmid

private theorem shr25_bounds {x lo hi : Nat}
    (hlo : lo * 33554432 ≤ x) (hhi : x < hi * 33554432) :
    ¬ (x >>> 25 < lo) ∧ (x >>> 25 < hi) := by
  rw [Nat.shiftRight_eq_div_pow]
  have hp : (2 ^ 25 : Nat) = 33554432 := rfl
  rw [hp]
  exact ⟨Nat.not_lt.mpr ((Nat.le_div_iff_mul_le (by omega)).mpr hlo),
         (Nat.div_lt_iff_lt_mul (by omega)).mpr hhi⟩

set_option maxHeartbeats 1200000 in

private def DecodePost (i : Inst) (ws tail : List UInt32) : Prop :=
  ∃ w wsRest,
    ws = w :: wsRest ∧
    wsRest.length ≤ 1 ∧
    decodeInst w (wsRest ++ tail).head? = some (.inst i, ws.length) ∧
    (wsRest ++ tail).drop (ws.length - 1) = tail

private theorem decode_wait (imm : Nat) {ws : List UInt32} (tail : List UInt32)
    (h : encodeInst (.wait imm) = some ws) : DecodePost (.wait imm) ws tail := by
    dsimp only [encodeInst] at h
    split at h; rotate_left
    · simp at h
    simp only [Option.some.injEq] at h
    rename_i hok; subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨himm, hbit7⟩ := hok
    obtain ⟨wNat, hwDef⟩ : ∃ wNat, wNat = 0xbf8c0000 + imm := ⟨_, rfl⟩
    refine ⟨UInt32.ofNat wNat, [], by rw [hwDef], by simp, ?_, rfl⟩
    unfold decodeInst scalar
    have hw : (UInt32.ofNat wNat).toNat = wNat := toNat_u32_of_lt (by omega)
    have htop : wNat >>> 25 = 95 := by
      refine shr_pack (ks := 33554432) ?_ (lo := imm + 0x18c0000) ?_ (by omega)
      · rfl
      · omega
    have hop : bits wNat 23 7 = 127 := by
      refine bits_pack (ks := 8388608) (kw := 128) ?_ ?_ (lo := imm + 12 * 65536) (hi := 2) ?_ (by omega) (by omega)
      · rfl
      · rfl
      · omega
    have hd : bits wNat 16 7 = 12 := by
      refine bits_pack (ks := 65536) (kw := 128) ?_ ?_ (lo := imm) (hi := 383) ?_ himm (by omega)
      · rfl
      · rfl
      · omega
    have himmExtr : bits wNat 0 16 = imm := by
      refine bits_zero_pack (kw := 65536) ?_ (hi := 0xbf8c) ?_ himm
      · rfl
      · omega
    rw [hw]
    simp [htop, hop, hd, himmExtr, hbit7, guard, pure, bind, Option.bind]

private theorem decode_movk (dst imm : Nat) {ws : List UInt32} (tail : List UInt32)
    (h : encodeInst (.movk dst imm) = some ws) : DecodePost (.movk dst imm) ws tail := by
    dsimp only [encodeInst] at h
    split at h; rotate_left
    · simp at h
    simp only [Option.some.injEq] at h
    rename_i hok; subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hdst, himm⟩ := hok
    obtain ⟨wNat, hwDef⟩ : ∃ wNat, wNat = 0xb0000000 + dst * 65536 + imm := ⟨_, rfl⟩
    refine ⟨UInt32.ofNat wNat, [], by rw [hwDef], by simp, ?_, rfl⟩
    unfold decodeInst scalar
    have hw : (UInt32.ofNat wNat).toNat = wNat := toNat_u32_of_lt (by omega)
    have htop : wNat >>> 25 = 88 := by
      refine shr_pack (ks := 33554432) ?_ (lo := imm + dst * 65536) ?_ (by omega)
      · rfl
      · omega
    have hop : bits wNat 23 7 = 96 := by
      refine bits_pack (ks := 8388608) (kw := 128) ?_ ?_ (lo := imm + dst * 65536) (hi := 2) ?_ (by omega) (by omega)
      · rfl
      · rfl
      · omega
    have hd : bits wNat 16 7 = dst := by
      refine bits_pack (ks := 65536) (kw := 128) ?_ ?_ (lo := imm) (hi := 352) ?_ himm (by omega)
      · rfl
      · rfl
      · omega
    have hi : bits wNat 0 16 = imm := by
      refine bits_zero_pack (kw := 65536) ?_ (hi := dst + 0xb000) ?_ himm
      · rfl
      · omega
    rw [hw]
    simp [htop, hop, hd, hi, hdst, bind, Option.bind]

private theorem decode_vmovimm (dst : Nat) (imm : UInt32) {ws : List UInt32} (tail : List UInt32)
    (h : encodeInst (.vmovimm dst imm) = some ws) : DecodePost (.vmovimm dst imm) ws tail := by
    dsimp only [encodeInst] at h
    split at h; rotate_left
    · simp at h
    simp only [Option.some.injEq] at h
    rename_i hdst; subst h
    obtain ⟨wNat, hwDef⟩ : ∃ wNat, wNat = 0x7e0002ff + dst * 131072 := ⟨_, rfl⟩
    refine ⟨UInt32.ofNat wNat, [imm], by rw [hwDef], by simp, ?_, rfl⟩
    unfold decodeInst
    have hw : (UInt32.ofNat wNat).toNat = wNat := toNat_u32_of_lt (by omega)
    have hop : wNat >>> 25 = 63 := by
      refine shr_pack (ks := 33554432) ?_ (lo := 0x2ff + dst * 131072) ?_ (by omega)
      · rfl
      · omega
    have hb9 : bits wNat 9 8 = 1 := by
      refine bits_pack (ks := 512) (kw := 256) ?_ ?_ (lo := 0xff) (hi := dst + 63 * 256) ?_ (by omega) (by omega)
      · rfl
      · rfl
      · omega
    have ha : bits wNat 0 9 = 255 := by
      refine bits_zero_pack (kw := 512) ?_ (hi := 1 + 256 * (dst + 63 * 256)) ?_ (by omega)
      · rfl
      · omega
    have hd : bits wNat 17 8 = dst := by
      refine bits_pack (ks := 131072) (kw := 256) ?_ ?_ (lo := 0x2ff) (hi := 63) ?_ (by omega) hdst
      · rfl
      · rfl
      · omega
    dsimp only [List.cons_append, List.head?_cons]
    rw [hw]
    simp [hop, hb9, ha, hd, bind, Option.bind]

private theorem decode_smov (dst src : Nat) (wide : Bool) {ws : List UInt32} (tail : List UInt32)
    (h : encodeInst (.smov dst src wide) = some ws) : DecodePost (.smov dst src wide) ws tail := by
    cases wide
    · dsimp only [encodeInst] at h
      split at h; rotate_left
      · simp at h
      simp only [Option.some.injEq] at h
      rename_i hok; subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hdst, hsrc256⟩, hsrcOk⟩ := hok
      obtain ⟨wNat, hwDef⟩ : ∃ wNat, wNat = 0xbe800300 + dst * 65536 + src := ⟨_, rfl⟩
      refine ⟨UInt32.ofNat wNat, [], by rw [hwDef], by simp, ?_, rfl⟩
      unfold decodeInst scalar
      have hw : (UInt32.ofNat wNat).toNat = wNat := toNat_u32_of_lt (by omega)
      have htop : wNat >>> 25 = 95 := by
        refine shr_pack (ks := 33554432) ?_ (lo := src + 0x300 + dst * 65536 + 0x800000) ?_ (by omega)
        · rfl
        · omega
      have hop : bits wNat 23 7 = 125 := by
        refine bits_pack (ks := 8388608) (kw := 128) ?_ ?_ (lo := src + 0x300 + dst * 65536) (hi := 2) ?_ (by omega) (by omega)
        · rfl
        · rfl
        · omega
      have hd : bits wNat 16 7 = dst := by
        refine bits_pack (ks := 65536) (kw := 128) ?_ ?_ (lo := src + 0x300) (hi := 381) ?_ (by omega) (by omega)
        · rfl
        · rfl
        · omega
      have hb : bits wNat 8 8 = 3 := by
        refine bits_pack (ks := 256) (kw := 256) ?_ ?_ (lo := src) (hi := dst + 0xbe80) ?_ hsrc256 (by omega)
        · rfl
        · rfl
        · omega
      have ha : bits wNat 0 8 = src := by
        refine bits_zero_pack (kw := 256) ?_ (hi := 3 + 256 * (dst + 0xbe80)) ?_ hsrc256
        · rfl
        · omega
      rw [hw]
      simp [htop, hop, hd, hb, ha, hdst, hsrcOk, guard, bind, Option.bind]
    · dsimp only [encodeInst] at h
      split at h; rotate_left
      · simp at h
      simp only [Option.some.injEq] at h
      rename_i hok; subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨hpair, hdst128⟩, hsrc256⟩, hsrcOk⟩ := hok
      obtain ⟨wNat, hwDef⟩ : ∃ wNat, wNat = 0xbe800400 + dst * 65536 + src := ⟨_, rfl⟩
      refine ⟨UInt32.ofNat wNat, [], by rw [hwDef], by simp, ?_, rfl⟩
      unfold decodeInst scalar
      have hw : (UInt32.ofNat wNat).toNat = wNat := toNat_u32_of_lt (by omega)
      have htop : wNat >>> 25 = 95 := by
        refine shr_pack (ks := 33554432) ?_ (lo := src + 0x400 + dst * 65536 + 0x800000) ?_ (by omega)
        · rfl
        · omega
      have hop : bits wNat 23 7 = 125 := by
        refine bits_pack (ks := 8388608) (kw := 128) ?_ ?_ (lo := src + 0x400 + dst * 65536) (hi := 2) ?_ (by omega) (by omega)
        · rfl
        · rfl
        · omega
      have hd : bits wNat 16 7 = dst := by
        refine bits_pack (ks := 65536) (kw := 128) ?_ ?_ (lo := src + 0x400) (hi := 381) ?_ (by omega) hdst128
        · rfl
        · rfl
        · omega
      have hb : bits wNat 8 8 = 4 := by
        refine bits_pack (ks := 256) (kw := 256) ?_ ?_ (lo := src) (hi := dst + 0xbe80) ?_ hsrc256 (by omega)
        · rfl
        · rfl
        · omega
      have ha : bits wNat 0 8 = src := by
        refine bits_zero_pack (kw := 256) ?_ (hi := 4 + 256 * (dst + 0xbe80)) ?_ hsrc256
        · rfl
        · omega
      rw [hw]
      simp [htop, hop, hd, hb, ha, hpair, hsrcOk, guard, bind, Option.bind]

private theorem decode_save (dst src : Nat) {ws : List UInt32} (tail : List UInt32)
    (h : encodeInst (.save dst src) = some ws) : DecodePost (.save dst src) ws tail := by
    dsimp only [encodeInst] at h
    split at h; rotate_left
    · simp at h
    simp only [Option.some.injEq] at h
    rename_i hok; subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hpair, hdst126⟩, hsrc256⟩, hsrcOk⟩ := hok
    obtain ⟨wNat, hwDef⟩ : ∃ wNat, wNat = 0xbe802400 + dst * 65536 + src := ⟨_, rfl⟩
    refine ⟨UInt32.ofNat wNat, [], by rw [hwDef], by simp, ?_, rfl⟩
    unfold decodeInst scalar
    have hw : (UInt32.ofNat wNat).toNat = wNat := toNat_u32_of_lt (by omega)
    have htop : wNat >>> 25 = 95 := by
      refine shr_pack (ks := 33554432) ?_ (lo := src + 0x2400 + dst * 65536 + 0x800000) ?_ (by omega)
      · rfl
      · omega
    have hop : bits wNat 23 7 = 125 := by
      refine bits_pack (ks := 8388608) (kw := 128) ?_ ?_ (lo := src + 0x2400 + dst * 65536) (hi := 2) ?_ (by omega) (by omega)
      · rfl
      · rfl
      · omega
    have hd : bits wNat 16 7 = dst := by
      refine bits_pack (ks := 65536) (kw := 128) ?_ ?_ (lo := src + 0x2400) (hi := 381) ?_ (by omega) (by omega)
      · rfl
      · rfl
      · omega
    have hb : bits wNat 8 8 = 36 := by
      refine bits_pack (ks := 256) (kw := 256) ?_ ?_ (lo := src) (hi := dst + 0xbe80) ?_ hsrc256 (by omega)
      · rfl
      · rfl
      · omega
    have ha : bits wNat 0 8 = src := by
      refine bits_zero_pack (kw := 256) ?_ (hi := 36 + 256 * (dst + 0xbe80)) ?_ hsrc256
      · rfl
      · omega
    rw [hw]
    simp [htop, hop, hd, hb, ha, hpair, hdst126, hsrcOk, guard, bind, Option.bind]

private theorem decode_slogic (op : Logic) (dst a b : Nat) (wide : Bool) {ws : List UInt32} (tail : List UInt32)
    (h : encodeInst (.slogic op dst a b wide) = some ws) : DecodePost (.slogic op dst a b wide) ws tail := by
    cases wide
    · dsimp only [encodeInst] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      split at h; rotate_left
      · simp at h
      simp only [Option.some.injEq] at h
      rename_i hok; subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨ha256, hb256⟩, hsrcA⟩, hsrcB⟩, hdst105⟩ := hok
      let opc := sop2BaseCode op
      have hopcBounds : 14 ≤ opc ∧ opc ≤ 20 := by cases op <;> dsimp [opc, sop2BaseCode] <;> omega
      obtain ⟨wNat, hwDef⟩ : ∃ wNat, wNat = 0x80000000 + opc * 8388608 + dst * 65536 + b * 256 + a := ⟨_, rfl⟩
      refine ⟨UInt32.ofNat wNat, [], by rw [hwDef]; rfl, by simp, ?_, rfl⟩
      unfold decodeInst scalar
      have hw : (UInt32.ofNat wNat).toNat = wNat := toNat_u32_of_lt (by omega)
      obtain ⟨htop1, htop2⟩ := shr25_bounds (x := wNat) (lo := 64) (hi := 96)
        (by omega) (by omega)
      have hopExtr : bits wNat 23 7 = opc := by
        refine bits_pack (ks := 8388608) (kw := 128) ?_ ?_ (lo := a + b * 256 + dst * 65536) (hi := 2) ?_ (by omega) (by omega)
        · rfl
        · rfl
        · omega
      have hd : bits wNat 16 7 = dst := by
        refine bits_pack (ks := 65536) (kw := 128) ?_ ?_ (lo := a + b * 256) (hi := opc + 256) ?_ (by omega) (by omega)
        · rfl
        · rfl
        · omega
      have hb : bits wNat 8 8 = b := by
        refine bits_pack (ks := 256) (kw := 256) ?_ ?_ (lo := a) (hi := dst + 128 * (opc + 256)) ?_ ha256 hb256
        · rfl
        · rfl
        · omega
      have ha : bits wNat 0 8 = a := by
        refine bits_zero_pack (kw := 256) ?_ (hi := b + 256 * (dst + 128 * (opc + 256))) ?_ ha256
        · rfl
        · omega
      rw [hw]
      simp [htop1, htop2, hopExtr, hd, hb, ha]
      cases op <;> (
        dsimp only [opc, sop2BaseCode]
        simp only [Nat.reduceEqDiff, false_and, ↓reduceIte]
        clear hw htop1 htop2 hopExtr hd hb ha hwDef wNat
        simp [hsrcA, hsrcB, hdst105, guard, Option.bind])
    · dsimp only [encodeInst] at h
      simp only [↓reduceIte] at h
      split at h; rotate_left
      · simp at h
      simp only [Option.some.injEq] at h
      rename_i hok; subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨ha256, hb256⟩, hsrcA⟩, hsrcB⟩, hpair, hdst128⟩ := hok
      let opc := sop2BaseCode op + 1
      have hopcBounds : 15 ≤ opc ∧ opc ≤ 21 := by cases op <;> dsimp [opc, sop2BaseCode] <;> omega
      obtain ⟨wNat, hwDef⟩ : ∃ wNat, wNat = 0x80000000 + opc * 8388608 + dst * 65536 + b * 256 + a := ⟨_, rfl⟩
      refine ⟨UInt32.ofNat wNat, [], by rw [hwDef]; rfl, by simp, ?_, rfl⟩
      unfold decodeInst scalar
      have hw : (UInt32.ofNat wNat).toNat = wNat := toNat_u32_of_lt (by omega)
      obtain ⟨htop1, htop2⟩ := shr25_bounds (x := wNat) (lo := 64) (hi := 96)
        (by omega) (by omega)
      have hopExtr : bits wNat 23 7 = opc := by
        refine bits_pack (ks := 8388608) (kw := 128) ?_ ?_ (lo := a + b * 256 + dst * 65536) (hi := 2) ?_ (by omega) (by omega)
        · rfl
        · rfl
        · omega
      have hd : bits wNat 16 7 = dst := by
        refine bits_pack (ks := 65536) (kw := 128) ?_ ?_ (lo := a + b * 256) (hi := opc + 256) ?_ (by omega) hdst128
        · rfl
        · rfl
        · omega
      have hb : bits wNat 8 8 = b := by
        refine bits_pack (ks := 256) (kw := 256) ?_ ?_ (lo := a) (hi := dst + 128 * (opc + 256)) ?_ ha256 hb256
        · rfl
        · rfl
        · omega
      have ha : bits wNat 0 8 = a := by
        refine bits_zero_pack (kw := 256) ?_ (hi := b + 256 * (dst + 128 * (opc + 256))) ?_ ha256
        · rfl
        · omega
      rw [hw]
      simp [htop1, htop2, hopExtr, hd, hb, ha]
      cases op <;> (
        dsimp only [opc, sop2BaseCode]
        simp only [Nat.reduceEqDiff, false_and, ↓reduceIte]
        clear hw htop1 htop2 hopExtr hd hb ha hwDef wNat
        simp [hsrcA, hsrcB, hpair, guard, Option.bind])

private theorem decode_smem (dst base n off : Nat) {ws : List UInt32} (tail : List UInt32)
    (h : encodeInst (.smem dst base n off) = some ws) : DecodePost (.smem dst base n off) ws tail := by
    dsimp only [encodeInst] at h
    split at h; rotate_left
    · simp at h
    simp only [Option.some.injEq] at h
    rename_i hok; subst h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨hn4, hbase104⟩, hbaseEven⟩, hdst106⟩, hdst4⟩, hoff⟩ := hok
    subst hn4
    obtain ⟨wNat, hwDef⟩ : ∃ wNat, wNat = 0xf4080000 + dst * 64 + base / 2 := ⟨_, rfl⟩
    obtain ⟨hNat, hhDef⟩ : ∃ hNat, hNat = 0xfa000000 + off := ⟨_, rfl⟩
    refine ⟨UInt32.ofNat wNat, [UInt32.ofNat hNat], by rw [hwDef, hhDef], by simp, ?_, rfl⟩
    unfold decodeInst extended
    have hw : (UInt32.ofNat wNat).toNat = wNat := toNat_u32_of_lt (by omega)
    have hh : (UInt32.ofNat hNat).toNat = hNat := toNat_u32_of_lt (by omega)
    have hwShr : wNat >>> 25 = 122 := by
      refine shr_pack (ks := 33554432) ?_ (lo := base / 2 + dst * 64 + 2 * 262144) ?_ (by omega)
      · rfl
      · omega
    have htop1 : ¬ (wNat >>> 25 < 64) := by rw [hwShr]; omega
    have htop2 : ¬ (wNat >>> 25 < 96) := by rw [hwShr]; omega
    have hfam : wNat >>> 26 = 61 := by
      refine shr_pack (ks := 67108864) ?_ (lo := base / 2 + dst * 64 + 2 * 262144) ?_ (by omega)
      · rfl
      · omega
    have hop : bits wNat 18 8 = 2 := by
      refine bits_pack (ks := 262144) (kw := 256) ?_ ?_ (lo := base / 2 + dst * 64) (hi := 61) ?_ (by omega) (by omega)
      · rfl
      · rfl
      · omega
    have hw13 : bits wNat 13 5 = 0 := by
      refine bits_pack (ks := 8192) (kw := 32) ?_ ?_ (lo := base / 2 + dst * 64) (hi := 2 + 256 * 61) ?_ (by omega) (by omega)
      · rfl
      · rfl
      · omega
    have hh21 : hNat >>> 21 = 2000 := by
      refine shr_pack (ks := 2097152) ?_ (lo := off) ?_ (by omega)
      · rfl
      · omega
    have hhlt : hNat < 0xfa100000 := by omega
    have hd : bits wNat 6 7 = dst := by
      refine bits_pack (ks := 64) (kw := 128) ?_ ?_ (lo := base / 2) (hi := 32 * (2 + 256 * 61)) ?_ (by omega) (by omega)
      · rfl
      · rfl
      · omega
    have hb : 2 * bits wNat 0 6 = base := by
      have hb0 : bits wNat 0 6 = base / 2 := by
        refine bits_zero_pack (kw := 64) ?_ (hi := dst + 4096 * (2 + 256 * 61)) ?_ (by omega)
        · rfl
        · omega
      rw [hb0]; omega
    have ho : bits hNat 0 21 = off := by
      refine bits_zero_pack (kw := 2097152) ?_ (hi := 2000) ?_ (by omega)
      · rfl
      · omega
    have hpow : (2 ^ 2 : Nat) = 4 := rfl
    have hmin : min 4 4 = 4 := rfl
    simp only [List.cons_append, List.head?_cons, bind, Option.bind]
    rw [hw, hh]
    (try dsimp only)
    simp [htop1, htop2, hfam, hop, hw13, hh21, hhlt, hd, hb, ho, hpow, hmin,
      hbase104, hdst106, hdst4, guard]

set_option maxHeartbeats 1200000 in
private theorem decode_vec (v : Vec) (dst a b md mi : Nat) {ws : List UInt32} (tail : List UInt32)
    (h : encodeInst (.vec v dst a b md mi) = some ws) : DecodePost (.vec v dst a b md mi) ws tail := by
    dsimp only [encodeInst] at h
    cases hopc : vecCode? v with
    | none => simp [hopc, bind, Option.bind] at h
    | some opc =>
      obtain ⟨hvecOf, hopcLt⟩ := vecOf_vecCode hopc
      simp only [hopc, bind, Option.bind] at h
      by_cases hg1 : (a < 512 && b < 512 && mi < 512) = true; rotate_left
      · simp only [hg1] at h; dsimp [guard, Alternative.failure] at h; cases h
      simp only [hg1] at h; dsimp [guard, pure] at h
      by_cases hg2 : (source a v.wideA && (if v == .mov then b == 0 else source b v.wideB)) = true; rotate_left
      · simp only [hg2] at h; dsimp [guard, Alternative.failure] at h; cases h
      simp only [hg2] at h; dsimp [guard, pure] at h
      by_cases hg3 : dst + v.wideD.toNat < 256; rotate_left
      · simp only [hg3] at h; dsimp [guard, Alternative.failure] at h; cases h
      simp only [hg3] at h; dsimp [guard, pure] at h
      by_cases hg4 : cmpVecOk v dst md = true; rotate_left
      · simp only [hg4] at h; dsimp [guard, Alternative.failure] at h; cases h
      simp only [hg4] at h; dsimp [guard, pure] at h
      by_cases hg5 : (if v.isCmp then true else if v.writeMask then pair md && md != 126 && md < 128 else md == 0) = true; rotate_left
      · simp only [hg5] at h; dsimp [guard, Alternative.failure] at h; cases h
      simp only [hg5] at h; dsimp [guard, pure] at h
      by_cases hg6 : (if v.readMask then pair mi else mi == 0) = true; rotate_left
      · simp only [hg6] at h; dsimp [guard, Alternative.failure] at h; cases h
      simp only [hg6] at h; dsimp [guard, pure] at h
      injection h with h; subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg1 hg2
      obtain ⟨⟨ha512, hb512⟩, hmi512⟩ := hg1
      obtain ⟨wMd, hwMdDef⟩ : ∃ wMd, wMd = if v.isCmp || !v.writeMask then 0 else md := ⟨_, rfl⟩
      have hwMd128 : wMd < 128 := by
        rw [hwMdDef]
        by_cases hc : v.isCmp = true
        · simp [hc]
        · by_cases hw : v.writeMask = true
          · simp only [hc, hw, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
            simp only [hc, Bool.false_eq_true, ↓reduceIte, hw, Bool.and_eq_true, decide_eq_true_eq] at hg5
            exact hg5.2
          · simp [hc, hw]
      have hdst256 : dst < 256 := by omega
      obtain ⟨wNat, hwDef⟩ : ∃ wNat, wNat = dst + 256 * wMd + 65536 * opc + 53 * 67108864 := ⟨_, rfl⟩
      obtain ⟨hNat, hhDef⟩ : ∃ hNat, hNat = a + 512 * b + 262144 * mi := ⟨_, rfl⟩
      refine ⟨UInt32.ofNat wNat, [UInt32.ofNat hNat], by rw [hwDef, hwMdDef, hhDef], by simp, ?_, rfl⟩
      unfold decodeInst extended
      have hw : (UInt32.ofNat wNat).toNat = wNat := toNat_u32_of_lt (by omega)
      have hh : (UInt32.ofNat hNat).toNat = hNat := toNat_u32_of_lt (by omega)
      obtain ⟨htop2, htop3⟩ := shr25_bounds (x := wNat) (lo := 96) (hi := 128)
        (by omega) (by omega)
      have htop1 : ¬ (wNat >>> 25 < 64) := fun h => htop2 (Nat.lt_trans h (by omega))
      have hfam : wNat >>> 26 = 53 := by
        refine shr_pack (ks := 67108864) ?_ (lo := dst + 256 * wMd + 65536 * opc) ?_ (by omega)
        · rfl
        · omega
      have hopExtr : bits wNat 16 10 = opc := by
        refine bits_pack (ks := 65536) (kw := 1024) ?_ ?_ (lo := dst + 256 * wMd) (hi := 53) ?_ (by omega) hopcLt
        · rfl
        · rfl
        · rw [hwDef]; simp only [Nat.mul_add, Nat.reduceMul]; ac_rfl
      have hw15 : bits wNat 15 1 = 0 := by
        refine bits_pack (ks := 32768) (kw := 2) ?_ ?_ (lo := dst + 256 * wMd) (hi := opc + 1024 * 53) ?_ (by omega) (by omega)
        · rfl
        · rfl
        · rw [hwDef]; simp only [Nat.mul_add, Nat.zero_add, ← Nat.mul_assoc, Nat.reduceMul]; ac_rfl
      have hwmdExtr : bits wNat 8 7 = wMd := by
        refine bits_pack (ks := 256) (kw := 128) ?_ ?_ (lo := dst) (hi := 2 * (opc + 1024 * 53)) ?_ hdst256 hwMd128
        · rfl
        · rfl
        · rw [hwDef]; simp only [Nat.mul_add, ← Nat.mul_assoc, Nat.reduceMul]; ac_rfl
      have hdExtr : bits wNat 0 8 = dst := by
        refine bits_zero_pack (kw := 256) ?_ (hi := wMd + 256 * (opc + 1024 * 53)) ?_ hdst256
        · rfl
        · rw [hwDef]; simp only [Nat.mul_add, ← Nat.mul_assoc, Nat.reduceMul]; ac_rfl
      have hh27 : hNat >>> 27 = 0 := by
        refine shr_pack (ks := 134217728) ?_ (lo := a + 512 * b + 262144 * mi) ?_ (by omega)
        · rfl
        · omega
      have haExtr : bits hNat 0 9 = a := by
        refine bits_zero_pack (kw := 512) ?_ (hi := b + 512 * mi) ?_ ha512
        · rfl
        · omega
      have hbExtr : bits hNat 9 9 = b := by
        refine bits_pack (ks := 512) (kw := 512) ?_ ?_ (lo := a) (hi := mi) ?_ ha512 hb512
        · rfl
        · rfl
        · omega
      have hmiExtr : bits hNat 18 9 = mi := by
        refine bits_top_pack (ks := 262144) (kw := 512) ?_ ?_ (lo := a + 512 * b) ?_ (by omega) hmi512
        · rfl
        · rfl
        · omega
      simp only [List.cons_append, List.head?_cons, bind, Option.bind]
      rw [hw, hh]
      simp only [htop1, htop2, Bool.false_eq_true, ↓reduceIte, hfam,
        show (53 == 61) = false from rfl, show (53 == 53) = true from rfl,
        hopExtr, hvecOf, hdExtr, haExtr, hbExtr, hmiExtr,
        hwmdExtr, hw15, hh27, List.length_cons, List.length_nil]
      clear hw hh htop1 htop2 htop3 hfam hopExtr hw15 hwmdExtr hdExtr hh27 haExtr hbExtr hmiExtr
        hwDef hhDef wNat hNat hopc hopcLt
      subst hwMdDef
      cases v with
      | carry sub rev ci =>
        cases ci <;> (
          unfold vector
          rw [hvecOf]
          clear hvecOf opc
          dsimp [cmpVecOk, Vec.isCmp, Vec.writeMask, Vec.readMask] at *
          simp_all [guard, pure, Option.bind])
      | _ =>
        unfold vector
        rw [hvecOf]
        clear hvecOf opc
        dsimp [cmpVecOk, Vec.isCmp, Vec.writeMask, Vec.readMask] at *
        simp_all [guard, pure, Option.bind]

private theorem decode_buffer (store : Bool) (n data addr base soff off : Nat) {ws : List UInt32} (tail : List UInt32)
    (h : encodeInst (.buffer store n data addr base soff off) = some ws) :
    DecodePost (.buffer store n data addr base soff off) ws tail := by
    dsimp only [encodeInst] at h
    split at h; rotate_left
    · simp at h
    simp only [Option.some.injEq] at h
    rename_i hok; subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨hnOk, hbase100⟩, hbase4b⟩, hsoff256⟩, hsoffSrc⟩, hdata256⟩, haddr256⟩, hoff4096⟩ := hok
    have hbase4 : base % 4 = 0 := beq_iff_eq.mp hbase4b
    have hnCases : n = 1 ∨ n = 2 ∨ n = 4 := by
      rcases Bool.or_eq_true_iff.mp hnOk with h12 | h4
      · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
        · exact Or.inl (beq_iff_eq.mp h1)
        · exact Or.inr (Or.inl (beq_iff_eq.mp h2))
      · exact Or.inr (Or.inr (beq_iff_eq.mp h4))
    have hdataLt : data < 256 := by rcases hnCases with rfl | rfl | rfl <;> omega
    let mubufOp := (if store then 28 else 12) + (if n == 1 then 0 else if n == 2 then 1 else 2)
    have hmopBounds : (12 ≤ mubufOp ∧ mubufOp ≤ 14) ∨ (28 ≤ mubufOp ∧ mubufOp ≤ 30) := by
      rcases hnCases with rfl | rfl | rfl <;> cases store <;> dsimp [mubufOp] <;> omega
    obtain ⟨wNat, hwDef⟩ : ∃ wNat, wNat = 0xe0001000 + mubufOp * 262144 + off := ⟨_, rfl⟩
    obtain ⟨hNat, hhDef⟩ : ∃ hNat, hNat = soff * 16777216 + (base / 4) * 65536 + data * 256 + addr := ⟨_, rfl⟩
    refine ⟨UInt32.ofNat wNat, [UInt32.ofNat hNat], by rw [hwDef, hhDef], by simp, ?_, rfl⟩
    unfold decodeInst extended
    have hw : (UInt32.ofNat wNat).toNat = wNat := toNat_u32_of_lt (by omega)
    have hh : (UInt32.ofNat hNat).toNat = hNat := toNat_u32_of_lt (by omega)
    have hwShr : wNat >>> 25 = 112 := by
      refine shr_pack (ks := 33554432) ?_ (lo := off + 4096 + mubufOp * 262144) ?_ (by omega)
      · rfl
      · omega
    have htop1 : ¬ (wNat >>> 25 < 64) := by rw [hwShr]; omega
    have htop2 : ¬ (wNat >>> 25 < 96) := by rw [hwShr]; omega
    have hfam : wNat >>> 26 = 56 := by
      refine shr_pack (ks := 67108864) ?_ (lo := off + 4096 + mubufOp * 262144) ?_ (by omega)
      · rfl
      · omega
    have hopExtr : bits wNat 18 8 = mubufOp := by
      refine bits_pack (ks := 262144) (kw := 256) ?_ ?_ (lo := off + 4096) (hi := 56) ?_ (by omega) (by omega)
      · rfl
      · rfl
      · omega
    have hw12 : bits wNat 12 6 = 1 := by
      refine bits_pack (ks := 4096) (kw := 64) ?_ ?_ (lo := off) (hi := mubufOp + 256 * 56) ?_ hoff4096 (by omega)
      · rfl
      · rfl
      · omega
    have hoffExtr : bits wNat 0 12 = off := by
      refine bits_zero_pack (kw := 4096) ?_ (hi := 1 + 64 * (mubufOp + 256 * 56)) ?_ hoff4096
      · rfl
      · omega
    have haddrExtr : bits hNat 0 8 = addr := by
      refine bits_zero_pack (kw := 256) ?_ (hi := data + 256 * (base / 4 + 256 * soff)) ?_ haddr256
      · rfl
      · omega
    have hdataExtr : bits hNat 8 8 = data := by
      refine bits_pack (ks := 256) (kw := 256) ?_ ?_ (lo := addr) (hi := base / 4 + 256 * soff) ?_ haddr256 hdataLt
      · rfl
      · rfl
      · omega
    have hbaseExtr : 4 * bits hNat 16 5 = base := by
      have hb16 : bits hNat 16 5 = base / 4 := by
        refine bits_pack (ks := 65536) (kw := 32) ?_ ?_ (lo := addr + data * 256) (hi := 8 * soff) ?_ (by omega) (by omega)
        · rfl
        · rfl
        · omega
      rw [hb16]; omega
    have hh21 : bits hNat 21 3 = 0 := by
      refine bits_pack (ks := 2097152) (kw := 8) ?_ ?_ (lo := addr + data * 256 + (base / 4) * 65536) (hi := soff) ?_ (by omega) (by omega)
      · rfl
      · rfl
      · omega
    have hsoffExtr : hNat >>> 24 = soff := by
      refine shr_pack (ks := 16777216) ?_ (lo := addr + data * 256 + (base / 4) * 65536) ?_ (by omega)
      · rfl
      · omega
    simp only [List.cons_append, List.head?_cons, bind, Option.bind]
    rw [hw, hh]
    simp only [htop1, htop2, Bool.false_eq_true, ↓reduceIte, hfam,
      show (56 == 61) = false from rfl, show (56 == 53) = false from rfl,
      show (56 == 56) = true from rfl,
      hopExtr, hw12, hoffExtr, haddrExtr, hdataExtr, hbaseExtr, hh21, hsoffExtr,
      hbase100, hsoffSrc, List.length_cons, List.length_nil]
    clear hw hh hwShr htop1 htop2 hfam hopExtr hw12 hoffExtr haddrExtr hdataExtr hbaseExtr
      hh21 hsoffExtr hwDef hhDef wNat hNat
    rcases hnCases with rfl | rfl | rfl <;> cases store <;>
      (dsimp [mubufOp] at *; simp [hdata256, guard, pure])

theorem decodeInst_encodeInst {i : Inst} {ws : List UInt32} (tail : List UInt32)
    (h : encodeInst i = some ws) :
    ∃ w wsRest,
      ws = w :: wsRest ∧
      wsRest.length ≤ 1 ∧
      decodeInst w (wsRest ++ tail).head? = some (.inst i, ws.length) ∧
      (wsRest ++ tail).drop (ws.length - 1) = tail := by
  change DecodePost i ws tail
  cases i with
  | nop =>
    simp only [encodeInst, Option.some.injEq] at h; subst h
    refine ⟨0xbf800000, [], rfl, by simp, ?_, rfl⟩
    simp only [List.nil_append]; rfl
  | wait imm => exact decode_wait imm tail h
  | waitStore =>
    simp only [encodeInst, Option.some.injEq] at h; subst h
    refine ⟨0xbbfd0000, [], rfl, by simp, ?_, rfl⟩
    simp only [List.nil_append]; rfl
  | movk dst imm => exact decode_movk dst imm tail h
  | vmovimm dst imm => exact decode_vmovimm dst imm tail h
  | smov dst src wide => exact decode_smov dst src wide tail h
  | save dst src => exact decode_save dst src tail h
  | slogic op dst a b wide => exact decode_slogic op dst a b wide tail h
  | scmp _ _ _ => simp [encodeInst] at h
  | smem dst base n off => exact decode_smem dst base n off tail h
  | vec v dst a b md mi => exact decode_vec v dst a b md mi tail h
  | buffer store n data addr base soff off => exact decode_buffer store n data addr base soff off tail h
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
    · simp only [hlt, guard, Alternative.failure, ↓reduceIte] at h; cases h
    simp only [hlt, guard, pure, ↓reduceIte, Option.some.injEq] at h
    subst h
    have hcBounds : 2 ≤ code ∧ code ≤ 9 := by
      cases c <;> simp [condBranchCode?] at hc <;> subst hc <;> omega
    obtain ⟨wNat, hwDef⟩ : ∃ wNat, wNat = 0xbf800000 + code * 65536 + disp := ⟨_, rfl⟩
    rw [← hwDef]
    unfold decodeInst scalar
    have hw : (UInt32.ofNat wNat).toNat = wNat := toNat_u32_of_lt (by omega)
    have hwShr : wNat >>> 25 = 95 := by
      refine shr_pack (ks := 33554432) ?_ (lo := disp + code * 65536 + 0x1800000) ?_ (by omega)
      · rfl
      · omega
    have htop1 : ¬ (wNat >>> 25 < 64) := by rw [hwShr]; omega
    have htop2 : wNat >>> 25 < 96 := by rw [hwShr]; omega
    have hop : bits wNat 23 7 = 127 := by
      refine bits_pack (ks := 8388608) (kw := 128) ?_ ?_ (lo := disp + code * 65536) (hi := 2) ?_ (by omega) (by omega)
      · rfl
      · rfl
      · omega
    have hd : bits wNat 16 7 = code := by
      refine bits_pack (ks := 65536) (kw := 128) ?_ ?_ (lo := disp) (hi := 383) ?_ (by omega) (by omega)
      · rfl
      · rfl
      · omega
    have himm : bits wNat 0 16 = disp := by
      refine bits_zero_pack (kw := 65536) ?_ (hi := code + 0xbf80) ?_ (by omega)
      · rfl
      · omega
    have hsig : signed disp 16 = Int.ofNat disp := by
      unfold signed
      have : disp < 2 ^ (16 - 1) := by simpa using hlt
      simp [this]
    rw [hw]
    simp [htop1, htop2, hop, hd, himm, hsig]
    cases c <;> simp [condBranchCode?] at hc <;> subst hc <;> simp [Option.bind]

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
            simp only [hge, guard, ↓reduceIte, pure]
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
