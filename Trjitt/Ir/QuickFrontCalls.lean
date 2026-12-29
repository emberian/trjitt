import Trjitt.Ir.QuickFrontRegistry
import Trjitt.Backend.X64LazyClass

/-! # `mark` resolves the calls of the old versions as `LegacyRegistry` does -/
namespace Trjitt.Ir.QuickFront.Calls
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor LegacyRegistry

open_private Trjitt.LegacyRegistry.relativeTarget Trjitt.LegacyRegistry.relativeTargetFast Trjitt.LegacyRegistry.relativeTarget_eq
  Trjitt.LegacyRegistry.ba_get!_set!_self_lr Trjitt.LegacyRegistry.ba_get!_set!_ne_lr from Trjitt.LegacyRegistry

/-! ## Bytes of words -/

/-- Byte `k` of a word. -/
def byteW (x : UInt64) (k : Nat) : UInt8 := (x >>> UInt64.ofNat (8 * k)).toUInt8

theorem byteW_toNat (x : UInt64) {k : Nat} (h : k < 8) : (byteW x k).toNat = x.toNat / 2 ^ (8 * k) % 256 := by
  unfold byteW
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' (by show 8 * k < 2 ^ 64; omega), Nat.mod_eq_of_lt (by omega : 8 * k < 64),
    Nat.shiftRight_eq_div_pow]

theorem byteW_and (x y : UInt64) (k : Nat) : byteW (x &&& y) k = byteW x k &&& byteW y k := by
  unfold byteW; rw [UInt64.shiftRight_and, UInt64.toUInt8_and]

theorem byteW_or (x y : UInt64) (k : Nat) : byteW (x ||| y) k = byteW x k ||| byteW y k := by
  unfold byteW; rw [UInt64.shiftRight_or, UInt64.toUInt8_or]

theorem byteW_high (r : UInt32) {k : Nat} (h : k < 4) : byteW (r.toUInt64 <<< 32) k = 0 ∧ byteW (r.toUInt64 <<< 32) (4 + k) = (r >>> UInt32.ofNat (8 * k)).toUInt8 := by
  have hr := r.toNat_lt
  have e : (r.toUInt64 <<< 32).toNat = r.toNat * 2 ^ 32 := by
    rw [UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  constructor
  · apply UInt8.toNat_inj.mp
    rw [byteW_toNat _ (by omega), e]
    show _ = 0
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    all_goals omega
  · apply UInt8.toNat_inj.mp
    rw [byteW_toNat _ (by omega), e, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, UInt32.toNat_ofNat_of_lt' (by show 8 * k < 2 ^ 32; omega),
      Nat.mod_eq_of_lt (by omega : 8 * k < 32), Nat.shiftRight_eq_div_pow]
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    all_goals omega

private theorem or_shift (x y : UInt32) (s : UInt32) (hs : s.toNat < 32) (h : y.toNat * 2 ^ s.toNat < 2 ^ 32) (hx : x.toNat < 2 ^ s.toNat) :
    (x ||| (y <<< s)).toNat = x.toNat + y.toNat * 2 ^ s.toNat := by
  rw [UInt32.toNat_or, UInt32.toNat_shiftLeft, Nat.mod_eq_of_lt hs, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h, Nat.or_comm, ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq, Nat.add_comm]

theorem read32_toNat (b : ByteArray) (o : Nat) (h : o + 4 ≤ b.size) :
    (baReadU32LE b o).toNat = (b.get! o).toNat + (b.get! (o + 1)).toNat * 2 ^ 8 + (b.get! (o + 2)).toNat * 2 ^ 16 + (b.get! (o + 3)).toNat * 2 ^ 24 := by
  unfold baReadU32LE
  rw [ite_eq_left h]
  have h0 := (b.get! o).toNat_lt; have h1 := (b.get! (o + 1)).toNat_lt; have h2 := (b.get! (o + 2)).toNat_lt; have h3 := (b.get! (o + 3)).toNat_lt
  generalize b.get! o = b0 at *; generalize b.get! (o + 1) = b1 at *; generalize b.get! (o + 2) = b2 at *; generalize b.get! (o + 3) = b3 at *
  have e1 := or_shift b0.toUInt32 b1.toUInt32 8 (by decide) (by simp only [UInt8.toNat_toUInt32]; show _ * 2 ^ 8 < _; omega) (by simp only [UInt8.toNat_toUInt32]; exact h0)
  have e2 := or_shift (b0.toUInt32 ||| (b1.toUInt32 <<< 8)) b2.toUInt32 16 (by decide) (by simp only [UInt8.toNat_toUInt32]; show _ * 2 ^ 16 < _; omega)
    (by rw [e1]; simp only [UInt8.toNat_toUInt32]; show _ + _ * 2 ^ 8 < 2 ^ 16; omega)
  have e3 := or_shift (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16)) b3.toUInt32 24 (by decide) (by simp only [UInt8.toNat_toUInt32]; show _ * 2 ^ 24 < _; omega)
    (by rw [e2, e1]; simp only [UInt8.toNat_toUInt32]; show _ + _ * 2 ^ 8 + _ * 2 ^ 16 < 2 ^ 24; omega)
  rw [e3, e2, e1]
  simp only [UInt8.toNat_toUInt32]
  rfl

theorem read64_toNat (b : ByteArray) (o : Nat) (h : o + 8 ≤ b.size) : (baReadU64LE b o).toNat = (baReadU32LE b o).toNat + (baReadU32LE b (o + 4)).toNat * 2 ^ 32 := by
  unfold baReadU64LE
  rw [ite_eq_left h]
  have h1 := (baReadU32LE b o).toNat_lt
  have h2 := (baReadU32LE b (o + 4)).toNat_lt
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64, show (32 : UInt64).toNat % 64 = 32 from rfl,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt h1, Nat.shiftLeft_eq, Nat.add_comm]

theorem byteW_read (b : ByteArray) (o : Nat) (h : o + 8 ≤ b.size) {k : Nat} (hk : k < 8) : byteW (baReadU64LE b o) k = b.get! (o + k) := by
  apply UInt8.toNat_inj.mp
  rw [byteW_toNat _ hk, read64_toNat b o h, read32_toNat b o (by omega), read32_toNat b (o + 4) (by omega)]
  have h0 := (b.get! o).toNat_lt; have h1 := (b.get! (o + 1)).toNat_lt; have h2 := (b.get! (o + 2)).toNat_lt; have h3 := (b.get! (o + 3)).toNat_lt
  have h4 := (b.get! (o + 4)).toNat_lt; have h5 := (b.get! (o + 4 + 1)).toNat_lt; have h6 := (b.get! (o + 4 + 2)).toNat_lt; have h7 := (b.get! (o + 4 + 3)).toNat_lt
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  all_goals simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul] at *; omega

theorem word_eq_of_bytes {x y : UInt64} (h : ∀ k < 8, byteW x k = byteW y k) : x = y := by
  apply UInt64.toNat_inj.mp
  have g := fun k (hk : k < 8) => congrArg UInt8.toNat (h k hk)
  have g0 := g 0 (by decide); have g1 := g 1 (by decide); have g2 := g 2 (by decide); have g3 := g 3 (by decide)
  have g4 := g 4 (by decide); have g5 := g 5 (by decide); have g6 := g 6 (by decide); have g7 := g 7 (by decide)
  rw [byteW_toNat _ (by decide), byteW_toNat _ (by decide)] at g0 g1 g2 g3 g4 g5 g6 g7
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  omega

theorem read64_congr {a b : ByteArray} {o : Nat} (hs : a.size = b.size) (ho : o + 8 ≤ a.size) (h : ∀ k < 8, a.get! (o + k) = b.get! (o + k)) :
    baReadU64LE a o = baReadU64LE b o :=
  word_eq_of_bytes fun k hk => by rw [byteW_read a o ho hk, byteW_read b o (hs ▸ ho) hk, h k hk]

theorem bytes_ext {a b : ByteArray} (hs : a.size = b.size) (h : ∀ i, a.get! i = b.get! i) : a = b := by
  cases a; cases b
  congr 1
  refine Array.ext hs fun i h1 h2 => ?_
  have := h i
  simpa [ByteArray.get!, h1, h2] using this

/-- An array that differs only in one word is the other with that word written. -/
theorem write64_unique {a b : ByteArray} {o : Nat} {v : UInt64} (hs : a.size = b.size) (ho : o + 8 ≤ b.size) (out : ∀ i, i < o ∨ o + 8 ≤ i → a.get! i = b.get! i)
    (h : ∀ k < 8, a.get! (o + k) = byteW v k) : a = baWriteU64LE b o v := by
  refine bytes_ext (hs.trans (baWriteU64LE_size _ _ _).symm) fun i => ?_
  by_cases hi : i < o ∨ o + 8 ≤ i
  · rw [out i hi, baWriteU64LE_get!_out _ _ _ _ hi]
  · obtain ⟨k, rfl⟩ : ∃ k, i = o + k := ⟨i - o, by omega⟩
    have hk : k < 8 := by omega
    rw [h k hk, ← byteW_read _ o (by rw [baWriteU64LE_size]; exact ho) hk, baReadU64LE_write_self _ _ _ ho]

/-! ## One call -/

private theorem byte_ff (x : UInt32) : (x &&& 0xFF).toUInt8 = x.toUInt8 := by
  apply UInt8.toNat_inj.mp
  rw [UInt32.toNat_toUInt8, UInt32.toNat_toUInt8, UInt32.toNat_and]
  show (x.toNat &&& (2 ^ 8 - 1)) % 256 = _
  rw [Nat.and_two_pow_sub_one_eq_mod]; omega

private theorem write32_byte (b : ByteArray) (o : Nat) (v : UInt32) (h : o + 4 ≤ b.size) {k : Nat} (hk : k < 4) :
    (baWriteU32LE b o v).get! (o + k) = (v >>> UInt32.ofNat (8 * k)).toUInt8 := by
  unfold baWriteU32LE
  rw [ite_eq_left h]
  dsimp only
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  · rw [ba_get!_set!_ne_lr _ _ _ _ (by omega), ba_get!_set!_ne_lr _ _ _ _ (by omega), ba_get!_set!_ne_lr _ _ _ _ (by omega), Nat.add_zero,
      ba_get!_set!_self_lr _ _ _ (by omega), byte_ff]
    congr 1
  · rw [ba_get!_set!_ne_lr _ _ _ _ (by omega), ba_get!_set!_ne_lr _ _ _ _ (by omega), ba_get!_set!_self_lr _ _ _ (by simp only [ByteArray.size_set!]; omega), byte_ff]; rfl
  · rw [ba_get!_set!_ne_lr _ _ _ _ (by omega), ba_get!_set!_self_lr _ _ _ (by simp only [ByteArray.size_set!]; omega), byte_ff]; rfl
  · rw [ba_get!_set!_self_lr _ _ _ (by simp only [ByteArray.size_set!]; omega), byte_ff]; rfl

private theorem clear_bytes (w : UInt64) {k : Nat} (hk : k < 8) :
    byteW (w &&& 0xFFFFFFFFFFFF0FFF) k = if k = 1 then byteW w 1 &&& 0x0F else byteW w k := by
  rw [byteW_and]
  have full : ∀ x : UInt8, x &&& 0xFF = x := u8_all (by decide +kernel)
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  all_goals first | exact full _ | rfl

private theorem near_bytes (w : UInt64) (r : UInt32) {k : Nat} (hk : k < 8) :
    byteW (((w &&& (0xFFFFFFFFFFFF0FFF : UInt64)) &&& (0xFFFFFFFF : UInt64)) ||| (0x1000 : UInt64) ||| (r.toUInt64 <<< (32 : UInt64))) k =
      if k < 4 then (if k = 1 then (byteW w 1 &&& 0x0F) ||| 0x10 else byteW w k) else (r >>> UInt32.ofNat (8 * (k - 4))).toUInt8 := by
  rw [byteW_or, byteW_or, byteW_and, clear_bytes w hk]
  have low : ∀ x : UInt8, (x &&& 0xFF ||| 0) ||| 0 = x := u8_all (by decide +kernel)
  have one : ∀ x : UInt8, ((x &&& 0x0F) &&& 0xFF ||| 0x10) ||| 0 = (x &&& 0x0F) ||| 0x10 := u8_all (by decide +kernel)
  have high : ∀ x y : UInt8, (x &&& 0 ||| 0) ||| y = y := fun x y => by simp
  obtain h | ⟨j, hj, rfl⟩ : k < 4 ∨ ∃ j < 4, k = 4 + j := by
    by_cases h : k < 4
    · exact .inl h
    · exact .inr ⟨k - 4, by omega, by omega⟩
  · rw [ite_eq_left h, (byteW_high r h).1]
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    all_goals first | exact low _ | exact one _
  · rw [ite_eq_right (by omega), (byteW_high r hj).2, Nat.add_sub_cancel_left]
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    all_goals exact high _ _

variable {keys funcs : ByteArray} (hk : keys.size < 2 ^ 26) (hf : funcs.size < 2 ^ 27)
  (hz : baReadU64LE (registry keys funcs) ((registry keys funcs).size - 8) = 0)

include hk hf hz in
/-- **`resolved` is one step of `resolveLegacyCalls`.** -/
theorem patch_eq (buf : ByteArray) {pc : UInt32} (hpc : pc.toNat < 2 ^ 25) (hs : 8 * pc.toNat + 8 ≤ buf.size) :
    patchLegacyCallSlot keys (isSortedSyscallKeys keys) funcs (isSortedFuncPairs funcs) pc.toNat buf =
      baWriteU64LE buf (8 * pc.toNat) (resolved (registry keys funcs) funcs pc (baReadU64LE buf (8 * pc.toNat))) := by
  have hrd := fun {k} hk => byteW_read buf (8 * pc.toNat) hs (k := k) hk
  have hkey : (ShiftRight.shiftRight (baReadU64LE buf (8 * pc.toNat)) 32).toUInt32 = baReadU32LE buf (8 * pc.toNat + 4) := by
    unfold baReadU64LE; rw [ite_eq_left hs]; exact (pack_words _ _).2
  refine write64_unique (patchLegacyCallSlot_size _ _ _ _ _ _) hs (fun i hi => patchLegacyCallSlot_get!_out _ _ _ _ _ _ _ (by omega)) fun k hk8 => ?_
  have hfind := registry_find keys funcs hk hf hz (baReadU32LE buf (8 * pc.toNat + 4))
  have hsys := hasSyscallKey_iff keys (baReadU32LE buf (8 * pc.toNat + 4))
  have hfun := lookupFuncTarget_spec funcs (baReadU32LE buf (8 * pc.toNat + 4))
  unfold patchLegacyCallSlot resolved
  dsimp only
  rw [show pc.toNat * 8 = 8 * pc.toNat from Nat.mul_comm _ _, hkey]
  dsimp only at hfind
  generalize QuickFront.find _ _ _ _ _ = what at hfind ⊢
  -- What both do where no function is called.
  have plain : (if (buf.get! (8 * pc.toNat + 1) &&& 0x0F == buf.get! (8 * pc.toNat + 1)) = true then buf
      else buf.set! (8 * pc.toNat + 1) (buf.get! (8 * pc.toNat + 1) &&& 0x0F)).get! (8 * pc.toNat + k) = byteW (baReadU64LE buf (8 * pc.toNat) &&& 0xFFFFFFFFFFFF0FFF) k := by
    rw [clear_bytes _ hk8, hrd (by decide), hrd hk8]
    split
    · rename_i h
      split
      · rename_i h1; subst h1; exact (beq_iff_eq.mp h).symm
      · rfl
    · split
      · rename_i h1; subst h1; exact ba_get!_set!_self_lr _ _ _ (by omega)
      · exact ba_get!_set!_ne_lr _ _ _ _ (by omega)
  rcases hfind with ⟨h1, h2⟩ | ⟨h1, h2, j, hj, h3, h4, h5⟩
  · rw [ite_eq_left h1]
    rcases h2 with h2 | h2
    · rw [hsys.mpr h2, ite_eq_left rfl]; exact plain
    · split
      · exact plain
      · cases hl : lookupFuncTarget funcs (isSortedFuncPairs funcs) (baReadU32LE buf (8 * pc.toNat + 4)) with
        | none => exact plain
        | some t =>
          rw [hl] at hfun
          obtain ⟨i, hi, e, -⟩ := hfun
          exact absurd e (h2 i hi)
  · have hno : hasSyscallKey keys (isSortedSyscallKeys keys) (baReadU32LE buf (8 * pc.toNat + 4)) = false := by
      cases h : hasSyscallKey keys (isSortedSyscallKeys keys) (baReadU32LE buf (8 * pc.toNat + 4))
      · rfl
      · exact absurd (hsys.mp h) h2
    rw [ite_eq_right h1, hno, ite_eq_right Bool.false_ne_true, h4]
    cases hl : lookupFuncTarget funcs (isSortedFuncPairs funcs) (baReadU32LE buf (8 * pc.toNat + 4)) with
    | none => rw [hl] at hfun; exact absurd h3 (hfun j hj)
    | some t =>
      rw [hl] at hfun
      obtain ⟨i, hi, e, ht⟩ := hfun
      have ht : funcPc funcs j = t := (h5 i hi e).symm.trans ht
      rw [ht]
      dsimp only
      have rel : computeCallRelImm pc.toNat t.toNat = if t ≤ pc + 0x80000000 then some (t - pc - 1) else none := by
        have h := congrFun (congrFun relativeTarget_eq pc.toNat) t
        unfold relativeTarget relativeTargetFast at h
        rw [ite_eq_left (by omega), show pc.toNat.toUInt32 = pc from UInt32.ofNat_toNat] at h
        exact h
      rw [rel]
      by_cases hle : t ≤ pc + 0x80000000
      · rw [ite_eq_left hle, ite_eq_left hle]
        refine Eq.trans ?_ (near_bytes _ _ hk8).symm
        dsimp only
        split
        · rw [baWriteU32LE_get!_out _ _ _ _ (by omega)]
          split
          · rename_i h1; subst h1; rw [hrd (by decide)]; exact ba_get!_set!_self_lr _ _ _ (by omega)
          · rw [hrd hk8]; exact ba_get!_set!_ne_lr _ _ _ _ (by omega)
        · rename_i h4k
          rw [show 8 * pc.toNat + k = 8 * pc.toNat + 4 + (k - 4) by omega]
          exact write32_byte _ _ _ (by rw [ByteArray.size_set!]; omega) (by omega)
      · rw [ite_eq_right hle, ite_eq_right hle]; exact plain

/-! ## The walk -/

section Walk
variable (dl : Bool) (n : UInt32)

/-- `resolveLegacyCalls` from slot `pc` on. -/
def restOf (keys funcs : ByteArray) (dl : Bool) (n : UInt32) (pc : Nat) (buf : ByteArray) : ByteArray :=
  resolveLegacyCallsGo dl keys (isSortedSyscallKeys keys) funcs (isSortedFuncPairs funcs) n.toNat (n.toNat - pc) pc buf

theorem restOf_step {n : UInt32} {pc : Nat} {buf : ByteArray} (hs : buf.size = 8 * n.toNat) (h : pc < n.toNat) :
    restOf keys funcs dl n pc buf =
      if (buf.get! (8 * pc) == 0x18 && !dl) = true then restOf keys funcs dl n (pc + 2) buf
      else if (buf.get! (8 * pc) == 0x85) = true then restOf keys funcs dl n (pc + 1) (patchLegacyCallSlot keys (isSortedSyscallKeys keys) funcs (isSortedFuncPairs funcs) pc buf)
      else restOf keys funcs dl n (pc + 1) buf := by
  unfold restOf
  obtain ⟨r, hr⟩ : ∃ r, n.toNat - pc = r + 1 := ⟨n.toNat - pc - 1, by omega⟩
  rw [hr, resolveLegacyCallsGo.eq_def]
  dsimp only
  rw [ite_eq_right (by omega : ¬ pc ≥ n.toNat)]
  rw [ite_eq_left (by omega : pc * 8 + 8 ≤ buf.size), show pc * 8 = 8 * pc from Nat.mul_comm _ _, show n.toNat - (pc + 1) = r by omega]
  split
  · cases r with
    | zero => rw [show n.toNat - (pc + 2) = 0 by omega]; rfl
    | succ r => rw [show n.toNat - (pc + 2) = r by omega]
  · rfl

theorem restOf_end {n : UInt32} {pc : Nat} {buf : ByteArray} (h : n.toNat ≤ pc) : restOf keys funcs dl n pc buf = buf := by
  unfold restOf; rw [show n.toNat - pc = 0 by omega]; rfl

theorem opcOr_get {T : ByteArray} {pc n : UInt32} (h : pc < n) (hn : n.toNat < 2 ^ 27) (ht : T.size = 8 * n.toNat) : opcOr T pc = T.get! (8 * pc.toNat) := by
  have := UInt32.lt_iff_toNat_lt.mp h
  have e : (pc <<< 3).toNat = 8 * pc.toNat := shl3 (by omega)
  show byteAt T (pc <<< 3) = _
  unfold byteAt
  rw [dite_eq_left (by omega), uget_eq_get!, u32_toUSize_toNat, e]

include hk hf hz in
theorem resolveRest_eq (hn : n.toNat < 2 ^ 25) (hn' : n.toNat ≤ 2 ^ 31) : ∀ rem (pc : UInt32) (buf : ByteArray), n.toNat - pc.toNat = rem → buf.size = 8 * n.toNat →
    resolveRest (!dl) (registry keys funcs) funcs n hn' pc buf = restOf keys funcs dl n pc.toNat buf := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro pc buf hrem hs
    rw [resolveRest]
    by_cases h : pc < n
    · have hlt := UInt32.lt_iff_toNat_lt.mp h
      have h1 : (pc + 1).toNat = pc.toNat + 1 := u32_add_toNat (by show pc.toNat + 1 < _; omega)
      have h2 : (pc + 2).toNat = pc.toNat + 2 := u32_add_toNat (by show pc.toNat + 2 < _; omega)
      have h8 : (pc <<< 3).toNat = 8 * pc.toNat := shl3 (by omega)
      rw [dite_eq_left h, restOf_step dl hs hlt]
      dsimp only
      rw [opcOr_get h (by omega) hs, patch_eq hk hf hz buf (by omega) (by omega)]
      have w8 : w64 buf (pc <<< 3) (resolved (registry keys funcs) funcs pc (wordAt buf pc)) =
          baWriteU64LE buf (8 * pc.toNat) (resolved (registry keys funcs) funcs pc (baReadU64LE buf (8 * pc.toNat))) := by
        unfold w64 wordAt; rw [show (ShiftLeft.shiftLeft pc 3).toNat = 8 * pc.toNat from h8]; rw [h8]
      by_cases hc : (buf.get! (8 * pc.toNat) == 0x85) = true
      · have : (buf.get! (8 * pc.toNat) == 0x18) = false := by rw [eq_of_beq hc]; rfl
        rw [ite_eq_left hc, this, Bool.false_and, ite_eq_right Bool.false_ne_true, ite_eq_left hc]
        exact (congrArg _ w8).trans ((ih _ (by omega) (pc + 1) _ rfl (by rw [baWriteU64LE_size]; exact hs)).trans (by rw [h1]))
      · rw [ite_eq_right hc, ite_eq_right hc]
        split
        · rw [ih _ (by omega) (pc + 2) buf rfl hs, h2]
        · rw [ih _ (by omega) (pc + 1) buf rfl hs, h1]
    · have := mt UInt32.lt_iff_toNat_lt.mpr h
      rw [dite_eq_right h, restOf_end dl (by omega)]

end Walk

theorem calls_class (ver : Version) (hv : ver.staticSyscalls = false) (o : UInt8) :
    ((Backend.X64Lazy.classes ver).get! o.toNat == 1) = (o == 0x85) ∧ ((Backend.X64Lazy.classes ver).get! o.toNat == 8) = (o == 0x18 && !ver.disableLddw) := by
  have num : ∀ o : UInt8, o.toNat = o.toNat % 256 := fun o => (Nat.mod_eq_of_lt o.toNat_lt).symm
  cases ver with
  | v3 => cases hv
  | v0 =>
    rw [Backend.X64Lazy.classes_v0]
    exact u8_all (P := fun o => (Backend.X64Lazy.classLit0.get! o.toNat == 1) = (o == 0x85) ∧ (Backend.X64Lazy.classLit0.get! o.toNat == 8) = (o == 0x18 && !Version.v0.disableLddw)) (by decide +kernel) o
  | v1 =>
    rw [Backend.X64Lazy.classes_v1]
    exact u8_all (P := fun o => (Backend.X64Lazy.classLit1.get! o.toNat == 1) = (o == 0x85) ∧ (Backend.X64Lazy.classLit1.get! o.toNat == 8) = (o == 0x18 && !Version.v1.disableLddw)) (by decide +kernel) o
  | v2 =>
    rw [Backend.X64Lazy.classes_v2]
    exact u8_all (P := fun o => (Backend.X64Lazy.classLit2.get! o.toNat == 1) = (o == 0x85) ∧ (Backend.X64Lazy.classLit2.get! o.toNat == 8) = (o == 0x18 && !Version.v2.disableLddw)) (by decide +kernel) o

/-- What the walk that resolves (`a`) and the walk over the resolved text `R` (`b`) have in common. -/
def Same (wide : Bool) (reg funcs : ByteArray) (n : UInt32) (hn : n.toNat ≤ 2 ^ 31) (R : ByteArray) (a b : Marks) : Prop :=
  a.fine = b.fine ∧ (a.fine = true → a.text = R ∧ a.lead = b.lead ∧ a.barr = b.barr ∧ a.flags = b.flags) ∧ resolveRest wide reg funcs n hn a.stop a.text = R

private theorem Same.ite {wide : Bool} {reg funcs : ByteArray} {n : UInt32} {hn : n.toNat ≤ 2 ^ 31} {R : ByteArray} {c : Prop} [Decidable c] {a b a' b' : Marks}
    (h : Same wide reg funcs n hn R a a') (h' : Same wide reg funcs n hn R b b') : Same wide reg funcs n hn R (if c then a else b) (if c then a' else b') := by
  split <;> assumption

include hk hf hz in
theorem mark_rest (ver : Version) (hv : ver.staticSyscalls = false) (tags : ByteArray) (hg : tags.size = 256) (htags : tags = Backend.X64Lazy.classes ver)
    (n : UInt32) (hn : n.toNat < 2 ^ 27) (hn25 : n.toNat < 2 ^ 25) (hn31 : n.toNat ≤ 2 ^ 31) (regB funcsB R : ByteArray) (htR : R.size = 8 * n.toNat) :
    ∀ rem (pc fl : UInt32) (cur lead barr : ByteArray) (ht : cur.size = 8 * n.toNat), n.toNat - pc.toNat = rem → restOf keys funcs ver.disableLddw n pc.toNat cur = R →
      Same (!ver.disableLddw) (registry keys funcs) funcs n hn31 R (mark ver false (registry keys funcs) funcs tags hg n hn pc fl cur lead barr ht)
        (mark ver true regB funcsB tags hg n hn pc fl R lead barr htR) := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro pc fl cur lead barr ht hrem hR
    rw [mark.eq_def ver false (registry keys funcs) funcs tags hg n hn pc fl cur lead barr ht, mark.eq_def ver true regB funcsB tags hg n hn pc fl R lead barr htR]
    have rest := fun (pc : UInt32) (buf : ByteArray) (hb : buf.size = 8 * n.toNat) => resolveRest_eq hk hf hz ver.disableLddw n hn25 hn31 _ pc buf rfl hb
    by_cases h : pc < n
    · have hlt := UInt32.lt_iff_toNat_lt.mp h
      have h1 : (pc + 1).toNat = pc.toNat + 1 := u32_add_toNat (by show pc.toNat + 1 < _; omega)
      have h2 : (pc + 2).toNat = pc.toNat + 2 := u32_add_toNat (by show pc.toNat + 2 < _; omega)
      have h8 : (ShiftLeft.shiftLeft pc 3).toNat = 8 * pc.toNat := shl3 (by omega)
      rw [dite_eq_left h, dite_eq_left h]
      have hop : ∀ s : Nat, R.get! (8 * s) = cur.get! (8 * s) := fun s => by
        rw [← hR, show 8 * s = s * 8 from Nat.mul_comm _ _]; exact resolveLegacyCallsGo_preserves_opcodes _ _ _ _ _ _ _ _ _ _
      have hopc : ∀ (T : ByteArray) (hT : In T n pc), opcAt T pc hT = T.get! (8 * pc.toNat) := fun T hT => by
        unfold opcAt; rw [uget_eq_get!, (text_at h hn hT.size (by decide)).1]; rfl
      have hregs : ∀ (T : ByteArray) (hT : In T n pc), regsAt T pc hT = T.get! (8 * pc.toNat + 1) := fun T hT => by
        unfold regsAt; rw [uget_eq_get!, (text_at h hn hT.size (by decide)).1]; rfl
      have hword : ∀ T : ByteArray, wordAt T pc = baReadU64LE T (8 * pc.toNat) := fun T => by unfold wordAt; rw [h8]
      have hat : ∀ d : UInt32, byteAt R (ShiftLeft.shiftLeft d 3) = byteAt cur (ShiftLeft.shiftLeft d 3) := fun d => by
        obtain ⟨s, hs⟩ : ∃ s, (ShiftLeft.shiftLeft d 3).toNat = 8 * s := by
          refine ⟨d.toNat % 2 ^ 29, ?_⟩
          show (d <<< 3).toNat = _
          rw [UInt32.toNat_shiftLeft, show (3 : UInt32).toNat % 32 = 3 from rfl, Nat.shiftLeft_eq]; omega
        unfold byteAt
        simp only [uget_eq_get!, u32_toUSize_toNat, hs, htR, ht, hop]
      have before : ∀ {pc' : Nat} {buf : ByteArray}, restOf keys funcs ver.disableLddw n pc' buf = R → ∀ j, j < pc' * 8 → R.get! j = buf.get! j := fun {pc' buf} h j hj => by
        rw [← h]; exact resolveLegacyCallsGo_preserves_before _ _ _ _ _ _ _ _ _ _ hj
      obtain ⟨c1, c8⟩ := calls_class ver hv (cur.get! (8 * pc.toNat))
      rw [← htags] at c1 c8
      have step := restOf_step (keys := keys) (funcs := funcs) ver.disableLddw ht hlt
      rw [hR] at step
      have refuse : ∀ l b l' b' s' f', Same (!ver.disableLddw) (registry keys funcs) funcs n hn31 R ⟨cur, l, b, pc, fl, false⟩ ⟨R, l', b', s', f', false⟩ := fun _ _ _ _ _ _ =>
        ⟨rfl, fun h => absurd h Bool.false_ne_true, by rw [rest pc cur ht]; exact hR⟩
      by_cases hc : (cur.get! (8 * pc.toNat) == 0x85) = true
      · -- a call
        have hw : (cur.get! (8 * pc.toNat) == 0x18) = false := by rw [eq_of_beq hc]; rfl
        rw [hw, Bool.false_and, ite_eq_right Bool.false_ne_true, ite_eq_left hc] at step
        have hX : patchLegacyCallSlot keys (isSortedSyscallKeys keys) funcs (isSortedFuncPairs funcs) pc.toNat cur =
            w64 cur (ShiftLeft.shiftLeft pc 3) (resolved (registry keys funcs) funcs pc (wordAt cur pc)) := by
          rw [patch_eq hk hf hz cur (by omega) (by omega), hword]; unfold w64; rw [h8]
        generalize hvd : resolved (registry keys funcs) funcs pc (wordAt cur pc) = v at hX
        rw [hX] at step
        have hXs : (w64 cur (ShiftLeft.shiftLeft pc 3) (v)).size = 8 * n.toNat := by
          unfold w64; rw [baWriteU64LE_size]; exact ht
        have hXw : baReadU64LE (w64 cur (ShiftLeft.shiftLeft pc 3) (v)) (8 * pc.toNat) =
            v := by
          unfold w64; rw [h8]; exact baReadU64LE_write_self _ _ _ (by omega)
        have hRw : wordAt R pc = v := by
          rw [hword, ← hXw]
          exact read64_congr (by rw [htR, hXs]) (by omega) fun k hk => before step.symm _ (by omega)
        have hkeep : (if (v == wordAt cur pc) = true then cur
            else w64 cur (ShiftLeft.shiftLeft pc 3) (v)) =
            w64 cur (ShiftLeft.shiftLeft pc 3) (v) := by
          split
          · rename_i he
            unfold w64
            rw [eq_of_beq he, h8]
            exact write64_unique rfl (by omega) (fun _ _ => rfl) fun k hk => by rw [hword, byteW_read cur _ (by omega) hk]
          · rfl
        have hk1 : tags.get! (cur.get! (8 * pc.toNat)).toNat = 1 := eq_of_beq (c1.trans hc)
        have go := fun fl lead barr => ih _ (by omega) (pc + 1) fl _ lead barr hXs rfl (by rw [h1]; exact step.symm)
        have refuse' : ∀ l b l' b' s' f', Same (!ver.disableLddw) (registry keys funcs) funcs n hn31 R
            ⟨w64 cur (ShiftLeft.shiftLeft pc 3) (v), l, b, pc + 1, fl, false⟩ ⟨R, l', b', s', f', false⟩ := fun _ _ _ _ _ _ =>
          ⟨rfl, fun h => absurd h Bool.false_ne_true, by rw [rest (pc + 1) _ hXs, h1]; exact step.symm⟩
        have hatX : ∀ d : UInt32, byteAt R (ShiftLeft.shiftLeft d 3) = byteAt (w64 cur (ShiftLeft.shiftLeft pc 3) (v)) (ShiftLeft.shiftLeft d 3) := fun d => by
          obtain ⟨s, hs⟩ : ∃ s, (ShiftLeft.shiftLeft d 3).toNat = 8 * s := by
            refine ⟨d.toNat % 2 ^ 29, ?_⟩
            show (d <<< 3).toNat = _
            rw [UInt32.toNat_shiftLeft, show (3 : UInt32).toNat % 32 = 3 from rfl, Nat.shiftLeft_eq]; omega
          have hop' : ∀ s : Nat, R.get! (8 * s) = (w64 cur (ShiftLeft.shiftLeft pc 3) (v)).get! (8 * s) := fun s => by
            rw [step, show 8 * s = s * 8 from Nat.mul_comm _ _]; exact resolveLegacyCallsGo_preserves_opcodes _ _ _ _ _ _ _ _ _ _
          unfold byteAt
          simp only [uget_eq_get!, u32_toUSize_toNat, hs, htR, hXs, hop']
        simp only [hvd, hopc, hregs, hop, uget_eq_get!, u32_toUSize_toNat, UInt8.toNat_toUInt32, hk1, hRw, hkeep, hatX, hv, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
        simp only [show ¬ ((1 : UInt8) - 5 < 2) from by decide, show ((1 : UInt8) == 7) = false from rfl, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        repeat' first | exact go _ _ _ | exact refuse' _ _ _ _ _ _ | refine Same.ite ?_ ?_
      · -- no call
        have hc1 : (tags.get! (cur.get! (8 * pc.toNat)).toNat == 1) = false := by rw [c1]; simpa using hc
        rw [ite_eq_right hc] at step
        have hsame : wordAt R pc = wordAt cur pc ∧ R.get! (8 * pc.toNat + 1) = cur.get! (8 * pc.toNat + 1) := by
          have : ∀ j, j < pc.toNat * 8 + 8 → R.get! j = cur.get! j := fun j hj => by
            split at step
            · exact before step.symm j (by omega)
            · exact before step.symm j (by omega)
          refine ⟨?_, this _ (by omega)⟩
          rw [hword, hword]
          exact read64_congr (by rw [htR, ht]) (by omega) fun k hk => this _ (by omega)
        simp only [hopc, hregs, hop, uget_eq_get!, u32_toUSize_toNat, UInt8.toNat_toUInt32, hsame.1, hsame.2, hat, hc1, Bool.false_eq_true, ↓reduceIte]
        have hw0 : (wordAt cur pc).toUInt8 = cur.get! (8 * pc.toNat) := by
          have h0 := byteW_read cur (8 * pc.toNat) (by omega) (k := 0) (by decide)
          rw [hword, ← Nat.add_zero (8 * pc.toNat), ← h0, Nat.add_zero]
          unfold byteW; congr 1
        generalize tags.get! (cur.get! (8 * pc.toNat)).toNat = K at *
        generalize cur.get! (8 * pc.toNat + 1) = r at *
        generalize wordAt cur pc = w at *
        by_cases hK : (K == 8) = true
        · rw [← c8, ite_eq_left hK] at step
          have go := fun fl lead barr => ih _ (by omega) (pc + 2) fl cur lead barr ht rfl (by rw [h2]; exact step.symm)
          have hw7 : (w.toUInt8 == 7) = false := by rw [hw0, eq_of_beq (Bool.and_eq_true_iff.mp (c8.symm.trans hK)).1]; rfl
          obtain rfl := eq_of_beq hK
          clear hw0 c8 c1 hK
          simp only [show ¬ ((8 : UInt8) - 5 < 2) from by decide, show ((8 : UInt8) == 7) = false from rfl, show ((8 : UInt8) == 6) = false from rfl, decide_false, Bool.false_and,
            Bool.false_or, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hw7, Bool.and_false]
          repeat' first | exact go _ _ _ | exact refuse _ _ _ _ _ _ | refine Same.ite ?_ ?_
        · rw [← c8, ite_eq_right hK] at step
          have hK : (K == 8) = false := Bool.eq_false_iff.mpr hK
          have go := fun fl lead barr => ih _ (by omega) (pc + 1) fl cur lead barr ht rfl (by rw [h1]; exact step.symm)
          simp only [hK, Bool.false_eq_true, ↓reduceIte]
          repeat' first | exact go _ _ _ | exact refuse _ _ _ _ _ _ | refine Same.ite ?_ ?_
    · have := mt UInt32.lt_iff_toNat_lt.mpr h
      rw [dite_eq_right h, dite_eq_right h]
      rw [restOf_end _ (by omega)] at hR
      exact ⟨rfl, fun _ => ⟨hR, rfl, rfl, rfl⟩, by rw [rest n cur ht, restOf_end _ (Nat.le_refl _)]; exact hR⟩

private def Keeps (T : ByteArray) (m : Marks) : Prop := m.text = T

private theorem Keeps.ite {T : ByteArray} {c : Prop} [Decidable c] {a b : Marks} (h : Keeps T a) (h' : Keeps T b) : Keeps T (if c then a else b) := by
  split <;> assumption

private theorem mark_keeps (ver : Version) (reg funcs tags : ByteArray) (hg : tags.size = 256) (n : UInt32) (hn : n.toNat < 2 ^ 27) (T : ByteArray) (ht : T.size = 8 * n.toNat) :
    ∀ rem (pc fl : UInt32) (lead barr : ByteArray), n.toNat - pc.toNat = rem → Keeps T (mark ver true reg funcs tags hg n hn pc fl T lead barr ht) := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro pc fl lead barr hrem
    rw [mark.eq_def]
    by_cases h : pc < n
    · have hlt := UInt32.lt_iff_toNat_lt.mp h
      have h1 : (pc + 1).toNat = pc.toNat + 1 := u32_add_toNat (by show pc.toNat + 1 < _; omega)
      have h2 : (pc + 2).toNat = pc.toNat + 2 := u32_add_toNat (by show pc.toNat + 2 < _; omega)
      have go := fun fl lead barr => ih _ (by omega) (pc + 1) fl lead barr rfl
      have go2 := fun fl lead barr => ih _ (by omega) (pc + 2) fl lead barr rfl
      have hopc : ∀ hT : In T n pc, opcAt T pc hT = T.get! (8 * pc.toNat) := fun hT => by
        unfold opcAt; rw [uget_eq_get!, (text_at h hn hT.size (by decide)).1]; rfl
      have hregs : ∀ hT : In T n pc, regsAt T pc hT = T.get! (8 * pc.toNat + 1) := fun hT => by
        unfold regsAt; rw [uget_eq_get!, (text_at h hn hT.size (by decide)).1]; rfl
      rw [dite_eq_left h]
      simp only [hopc, hregs, uget_eq_get!, beq_self_eq_true, ↓reduceIte]
      generalize tags.get! _ = K
      generalize T.get! (8 * pc.toNat + 1) = r
      repeat' first | exact go _ _ _ | exact go2 _ _ _ | exact (rfl : Keeps T ⟨T, _, _, _, _, _⟩) | refine Keeps.ite ?_ ?_
    · rw [dite_eq_right h]; rfl

/-- Over a text whose calls are resolved `mark` writes nothing. -/
theorem mark_text (ver : Version) (reg funcs tags : ByteArray) (hg : tags.size = 256) (n : UInt32) (hn : n.toNat < 2 ^ 27) (T lead barr : ByteArray)
    (ht : T.size = 8 * n.toNat) (pc fl : UInt32) : (mark ver true reg funcs tags hg n hn pc fl T lead barr ht).text = T :=
  mark_keeps ver reg funcs tags hg n hn T ht _ pc fl lead barr rfl

include hk hf hz in
/-- **The first walk resolves the calls as `resolveLegacyCalls` does**, and says of the text what it says of the resolved one. Where it stops, `resolveRest` finishes. -/
theorem mark_calls (ver : Version) (hv : ver.staticSyscalls = false) (tags : ByteArray) (hg : tags.size = 256) (htags : tags = Backend.X64Lazy.classes ver)
    (n : UInt32) (hn : n.toNat < 2 ^ 27) (hn25 : n.toNat < 2 ^ 25) (hn31 : n.toNat ≤ 2 ^ 31) (regB funcsB text lead barr : ByteArray) (ht : text.size = 8 * n.toNat)
    (htR : (resolveLegacyCalls ver keys funcs text).size = 8 * n.toNat) :
    Same (!ver.disableLddw) (registry keys funcs) funcs n hn31 (resolveLegacyCalls ver keys funcs text)
      (mark ver false (registry keys funcs) funcs tags hg n hn 0 0 text lead barr ht)
      (mark ver true regB funcsB tags hg n hn 0 0 (resolveLegacyCalls ver keys funcs text) lead barr htR) := by
  refine mark_rest hk hf hz ver hv tags hg htags n hn hn25 hn31 regB funcsB _ htR _ 0 0 text lead barr ht rfl ?_
  unfold restOf resolveLegacyCalls
  rw [hv, ite_eq_right Bool.false_ne_true]
  dsimp only
  rw [show text.size / 8 = n.toNat by omega]
  rfl

#trjitt_verify_axioms mark_calls
#trjitt_verify_axioms mark_text

end Trjitt.Ir.QuickFront.Calls
