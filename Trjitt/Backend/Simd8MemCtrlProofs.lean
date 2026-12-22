import Trjitt.Backend.Simd8SelectSound
import Trjitt.Decompile.SymStep

/-!
# Memory, control and metering of the 8-lane backend, lane by lane

`Trjitt.Backend.Simd8SelectSound` covers the instructions between memory accesses. This module
covers the rest of what runs in vector code, on the data model of `Simd8Select`:

* the operations selected for an access to one line of the transposed arena read and write exactly
  the guest bytes of the lanes in the mask;
* the block-entry compute debit, the lane masks a branch produces, and the way lanes split and
  rejoin;
* `native_run_sound`: any sequence of native block executions advances each of the eight lanes
  along its own `Sbpf.runFuel` trace.

What a block does is the relation `NativeBlock`, written after `X64Simd8Emit.emitBlock` over the
operation lists that emitter encodes. Not proved: that the emitted bytes, run by a processor,
perform `NativeBlock` (there is no machine model of AVX-512 here), and the runtime's part: tile
fills, lanes that cannot pay for a block, native calls and returns, and every instruction and
access the emitter leaves to `ffi/trjitt_simd8.c`. Stack-frame gaps are assumed off, as they are
wherever the runtime lets vector code serve the stack.
-/

namespace Trjitt.Backend.Simd8Select

open Trjitt Trjitt.Sbpf
open Trjitt.Decompile (readInput)
open Trjitt.Decompile.Sym (selByte readInput_bit byteBit widthMask_bit u64_ext bsel_bit
  toUInt8_bit writeBytesLE_get!)

/-! ## Bits of the lane operations -/

/-- The mask the constant vectors hold for a width. -/
abbrev wmask (w : MemWidth) : UInt64 := Trjitt.Decompile.Sym.widthMask w

/-- `vpternlogq` with table `0xD8` selects by the third operand. -/
theorem ternlog_D8 (a b c : UInt64) : ternlog 0xD8 a b c = (a &&& ~~~c) ||| (b &&& c) := by
  apply u64_ext
  intro k hk
  simp only [ternlog, List.range, List.range.loop, List.foldl]
  have h0 : ((0xD8 : BitVec 8).getLsbD 0) = false := by decide
  have h1 : ((0xD8 : BitVec 8).getLsbD 1) = false := by decide
  have h2 : ((0xD8 : BitVec 8).getLsbD 2) = false := by decide
  have h3 : ((0xD8 : BitVec 8).getLsbD 3) = true := by decide
  have h4 : ((0xD8 : BitVec 8).getLsbD 4) = true := by decide
  have h5 : ((0xD8 : BitVec 8).getLsbD 5) = false := by decide
  have h6 : ((0xD8 : BitVec 8).getLsbD 6) = true := by decide
  have h7 : ((0xD8 : BitVec 8).getLsbD 7) = true := by decide
  have t30 : Nat.testBit 3 0 = true := by decide
  have t31 : Nat.testBit 3 1 = true := by decide
  have t32 : Nat.testBit 3 2 = false := by decide
  have t40 : Nat.testBit 4 0 = false := by decide
  have t41 : Nat.testBit 4 1 = false := by decide
  have t42 : Nat.testBit 4 2 = true := by decide
  have t60 : Nat.testBit 6 0 = false := by decide
  have t61 : Nat.testBit 6 1 = true := by decide
  have t62 : Nat.testBit 6 2 = true := by decide
  have t70 : Nat.testBit 7 0 = true := by decide
  have t71 : Nat.testBit 7 1 = true := by decide
  have t72 : Nat.testBit 7 2 = true := by decide
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, t30, t31, t32, t40, t41, t42, t60, t61, t62, t70, t71,
    t72, ↓reduceIte, Bool.false_eq_true, UInt64.toBitVec_or, UInt64.toBitVec_and,
    UInt64.toBitVec_not, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hk,
    UInt64.toBitVec_zero, BitVec.getLsbD_zero, decide_true, Bool.true_and, Bool.false_or]
  cases a.toBitVec.getLsbD k <;> cases b.toBitVec.getLsbD k <;> cases c.toBitVec.getLsbD k <;> rfl

/-- The constant vectors hold their constants, `0xFF` included. -/
structure MemConstsOk (st : Lane) : Prop extends ConstsOk st where
  hM8 : st zM8 = 0xFF

theorem width_cases (w : MemWidth) : w.bytes.toNat = 1 ∨ w.bytes.toNat = 2 ∨ w.bytes.toNat = 4 ∨
    w.bytes.toNat = 8 := by
  cases w
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem widthMask_val (w : MemWidth) (hw : w.bytes.toNat ≠ 8) (st : Lane) (hc : MemConstsOk st) :
    st (widthMask w.bytes.toNat) = wmask w := by
  cases w
  · exact hc.hM8
  · exact hc.hM16
  · exact hc.hM32
  · exact absurd rfl hw

theorem widthMask_ge (n : Nat) : 29 ≤ widthMask n := by
  unfold widthMask zM8 zM16 zM32; split <;> (try split) <;> omega

theorem srl_bit (x : UInt64) (n k : Nat) (hn : n < 64) :
    (LSh.srl.eval x n).toBitVec.getLsbD k = x.toBitVec.getLsbD (n + k) := by
  have : (n.toUInt64).toNat = n := by
    change n % 2 ^ 64 = n; omega
  simp only [LSh.eval, hn, ↓reduceIte, UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq',
    BitVec.getLsbD_ushiftRight]
  have h2 : (n.toUInt64.toBitVec % 64).toNat = n := by
    change (n.toUInt64 % 64).toNat = n
    rw [UInt64.toNat_mod, this]; change n % 64 = n; omega
  rw [h2]

theorem sll_bit (x : UInt64) (n k : Nat) (hn : n < 64) (hk : k < 64) :
    (LSh.sll.eval x n).toBitVec.getLsbD k = (decide (n ≤ k) && x.toBitVec.getLsbD (k - n)) := by
  have : (n.toUInt64).toNat = n := by
    change n % 2 ^ 64 = n; omega
  simp only [LSh.eval, hn, ↓reduceIte, UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq',
    BitVec.getLsbD_shiftLeft, hk, decide_true, Bool.true_and]
  have h2 : (n.toUInt64.toBitVec % 64).toNat = n := by
    change (n.toUInt64 % 64).toNat = n
    rw [UInt64.toNat_mod, this]; change n % 64 = n; omega
  rw [h2]
  by_cases h : k < n
  · simp [h, show ¬ n ≤ k by omega]
  · simp [h, show n ≤ k by omega]

/-- What an access reads out of a quadword of the line: `w` bytes from byte `b` up, zero-extended. -/
def lineRead (w : MemWidth) (b : Nat) (q : UInt64) : UInt64 := LSh.srl.eval q (8 * b) &&& wmask w

/-- The quadword after a store of the low `w` bytes of `v` at byte `b`. -/
def lineWrite (w : MemWidth) (b : Nat) (q v : UInt64) : UInt64 :=
  (q &&& ~~~(LSh.sll.eval (wmask w) (8 * b))) ||| (LSh.sll.eval v (8 * b) &&& LSh.sll.eval (wmask w) (8 * b))

theorem lineRead_bit (w : MemWidth) (b : Nat) (q : UInt64) (k : Nat) (hb : b < 8) (hk : k < 64) :
    (lineRead w b q).toBitVec.getLsbD k =
      (decide (k < 8 * w.bytes.toNat) && q.toBitVec.getLsbD (8 * b + k)) := by
  unfold lineRead
  rw [UInt64.toBitVec_and, BitVec.getLsbD_and, srl_bit _ _ _ (by omega), widthMask_bit w k hk,
    Bool.and_comm]

theorem lineWrite_bit (w : MemWidth) (b : Nat) (q v : UInt64) (k : Nat) (hb : b < 8) (hk : k < 64) :
    (lineWrite w b q v).toBitVec.getLsbD k =
      if 8 * b ≤ k ∧ k < 8 * b + 8 * w.bytes.toNat then v.toBitVec.getLsbD (k - 8 * b)
      else q.toBitVec.getLsbD k := by
  unfold lineWrite
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_not, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_not, hk, decide_true, Bool.true_and,
    sll_bit _ (8 * b) k (by omega) hk, widthMask_bit w (k - 8 * b) (by omega)]
  by_cases h1 : 8 * b ≤ k
  · by_cases h2 : k < 8 * b + 8 * w.bytes.toNat
    · simp [h1, h2, show k - 8 * b < 8 * w.bytes.toNat by omega]
    · simp [h1, h2, show ¬ k - 8 * b < 8 * w.bytes.toNat by omega]
  · simp [h1]

/-- Unfolds a selected access on a lane. -/
macro "mem_simp" : tactic =>
  `(tactic| simp only [runM, List.foldl, MOp.eval, LOp.eval, LSrc.val, LBin.eval, Lane.set,
      Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false, Bool.false_and,
      Bool.true_and, Bool.false_eq_true, ↓reduceIte])

theorem srl_zero (q : UInt64) : LSh.srl.eval q (8 * 0) = q := by
  apply u64_ext; intro k _; rw [srl_bit _ _ _ (by omega)]; simp

theorem sll_zero (q : UInt64) : LSh.sll.eval q (8 * 0) = q := by
  apply u64_ext; intro k hk; rw [sll_bit _ _ _ (by omega) hk]; simp

/-- **Load selection.** In an active lane, the operations selected for a load of `w` bytes at byte
    `b` of the line put those bytes, zero-extended, in the destination; the line and every other
    guest register stay as they were. An inactive lane keeps all of them. -/
theorem loadSel_sound (w : MemWidth) (d b cnt : Nat) (st : Lane) (q : UInt64) (hd : d < 16)
    (hb : b + w.bytes.toNat ≤ 8) (hc : MemConstsOk st) (act : Bool) :
    let s' := runM act cnt (st, q) (loadSel w.bytes.toNat d b)
    s'.2 = q ∧ (act = true → s'.1 d = lineRead w b q) ∧
      ∀ r, r ≠ zT2 → (act = true → r ≠ d) → s'.1 r = st r := by
  have hd18 : d ≠ 18 := by omega
  have hge := widthMask_ge w.bytes.toNat
  have hm18 : widthMask w.bytes.toNat ≠ 18 := by omega
  by_cases h8 : w.bytes.toNat = 8
  · have hb0 : b = 0 := by omega
    subst hb0
    have hw : w = .b8 := by cases w <;> first | rfl | exact absurd h8 (by decide)
    subst hw
    have hread : lineRead .b8 0 q = q := by
      unfold lineRead; rw [srl_zero]; exact Trjitt.Decompile.Sym.and_all_ones q
    have hsel : loadSel (MemWidth.b8.bytes).toNat d 0 = [.load d true] := rfl
    rw [hsel, hread]
    cases act
    · refine ⟨rfl, fun h => (by cases h), fun r _ _ => rfl⟩
    · refine ⟨rfl, fun _ => (by mem_simp), fun r _ hr => ?_⟩
      mem_simp; rw [ite_eq_right (hr rfl)]
  · have hmask := widthMask_val w h8 st hc
    have h8' : (w.bytes.toNat == 8) = false := by simpa using h8
    simp only [loadSel, h8', Bool.false_eq_true, ↓reduceIte]
    by_cases hb0 : b = 0
    · subst hb0
      simp only [BEq.rfl, ↓reduceIte]
      cases act
      · refine ⟨rfl, fun h => (by cases h), fun r _ _ => rfl⟩
      · refine ⟨rfl, fun _ => ?_, fun r _ hr => ?_⟩
        · mem_simp; rw [hmask]; unfold lineRead; rw [srl_zero, UInt64.and_comm]
        · mem_simp; rw [ite_eq_right (hr rfl)]
    · have hb0' : (b == 0) = false := by simpa using hb0
      simp only [hb0', Bool.false_eq_true, ↓reduceIte]
      by_cases he : b + w.bytes.toNat = 8
      · have he' : (b + w.bytes.toNat == 8) = true := by simpa using he
        simp only [he', ↓reduceIte]
        cases act
        · refine ⟨rfl, fun h => (by cases h), fun r _ _ => rfl⟩
        · refine ⟨rfl, fun _ => ?_, fun r _ hr => ?_⟩
          · mem_simp
            apply u64_ext; intro k hk
            have hwp := width_cases w
            rw [lineRead_bit w b q k (by omega) hk, srl_bit q (8 * b) k (by omega)]
            by_cases hkw : k < 8 * w.bytes.toNat
            · simp [hkw]
            · rw [BitVec.getLsbD_of_ge q.toBitVec (8 * b + k) (by omega)]; simp
          · mem_simp; rw [ite_eq_right (hr rfl)]
      · have he' : (b + w.bytes.toNat == 8) = false := by simpa using he
        simp only [he', Bool.false_eq_true, ↓reduceIte]
        cases act
        · refine ⟨rfl, fun h => (by cases h), fun r h1 _ => ?_⟩
          mem_simp; rw [ite_eq_right (show r ≠ zT2 from h1)]
        · refine ⟨rfl, fun _ => ?_, fun r h1 hr => ?_⟩
          · mem_simp; rw [ite_eq_right (show widthMask w.bytes.toNat ≠ zT2 from hm18), hmask]; rfl
          · mem_simp; rw [ite_eq_right (hr rfl), ite_eq_right (show r ≠ zT2 from h1)]

/-- **Store selection.** In an active lane, the operations selected for a store put the low `w`
    bytes of the source at byte `b` of the lane's quadword and leave its other bytes; an inactive
    lane's quadword is unchanged. No guest register changes in either. -/
theorem storeSel_sound (w : MemWidth) (src b cnt : Nat) (st : Lane) (q : UInt64)
    (hs : src < 16 ∨ src = zT5) (hb : b + w.bytes.toNat ≤ 8) (hc : MemConstsOk st) (act : Bool) :
    let s' := runM act cnt (st, q) (storeSel w.bytes.toNat src b)
    s'.2 = (if act then lineWrite w b q (st src) else q) ∧ ∀ r, r < 16 ∨ 21 ≤ r → s'.1 r = st r := by
  have hge := widthMask_ge w.bytes.toNat
  have h5 : zT5 = 21 := rfl
  have e2 : zT2 = 18 := rfl
  have e3 : zT3 = 19 := rfl
  have e4 : zT4 = 20 := rfl
  by_cases h8 : w.bytes.toNat = 8
  · have hb0 : b = 0 := by omega
    subst hb0
    have hw : w = .b8 := by cases w <;> first | rfl | exact absurd h8 (by decide)
    subst hw
    have hsel : storeSel (MemWidth.b8.bytes).toNat src 0 = [.store src true] := rfl
    have hwr : lineWrite .b8 0 q (st src) = st src := by
      apply u64_ext; intro k hk
      rw [lineWrite_bit _ _ _ _ _ (by omega) hk]
      have : (MemWidth.b8.bytes).toNat = 8 := rfl
      rw [ite_eq_left (by omega)]; rfl
    rw [hsel, hwr]
    cases act <;> exact ⟨rfl, fun r _ => rfl⟩
  · have hmask := widthMask_val w h8 st hc
    have h8' : (w.bytes.toNat == 8) = false := by simpa using h8
    simp only [storeSel, h8', Bool.false_eq_true, ↓reduceIte]
    by_cases hb0 : b = 0
    · subst hb0
      simp only [BEq.rfl, ↓reduceIte]
      have n1 : src ≠ zT2 := by omega
      have n2 : widthMask w.bytes.toNat ≠ zT2 := by omega
      cases act
      · refine ⟨by mem_simp, fun r hr => ?_⟩
        mem_simp; rw [ite_eq_right (show r ≠ zT2 by omega)]
      · refine ⟨?_, fun r hr => ?_⟩
        · mem_simp
          rw [ite_eq_right n1, ite_eq_right n2, ternlog_D8, hmask]
          unfold lineWrite; rw [sll_zero, sll_zero]
        · mem_simp
          rw [ite_eq_right (show r ≠ zT2 by omega), ite_eq_right (show r ≠ zT2 by omega)]
    · have hb0' : (b == 0) = false := by simpa using hb0
      simp only [hb0', Bool.false_eq_true, ↓reduceIte]
      have m3 : widthMask w.bytes.toNat ≠ zT3 := by omega
      cases act
      · refine ⟨by mem_simp, fun r hr => ?_⟩
        mem_simp
        rw [ite_eq_right (show r ≠ zT2 by omega), ite_eq_right (show r ≠ zT4 by omega),
          ite_eq_right (show r ≠ zT3 by omega)]
      · refine ⟨?_, fun r hr => ?_⟩
        · mem_simp
          rw [ternlog_D8]
          simp only [e2, e3, e4, Nat.reduceEqDiff, ↓reduceIte]
          rw [ite_eq_right (show widthMask w.bytes.toNat ≠ 19 by omega), hmask]
          rfl
        · mem_simp
          rw [ite_eq_right (show r ≠ zT2 by omega), ite_eq_right (show r ≠ zT2 by omega),
            ite_eq_right (show r ≠ zT4 by omega), ite_eq_right (show r ≠ zT3 by omega)]

/-- **Load at a run-time byte offset** (`w < 8`); `cnt` is `8 * b`, the count the emitted code
    puts in `zT3`. -/
theorem loadDynSel_sound (w : MemWidth) (d b : Nat) (st : Lane) (q : UInt64)
    (hw : w.bytes.toNat ≠ 8) (hc : MemConstsOk st) (act : Bool) :
    let s' := runM act (8 * b) (st, q) (loadDynSel w.bytes.toNat d)
    s'.2 = q ∧ (act = true → s'.1 d = lineRead w b q) ∧
      ∀ r, r ≠ zT2 → (act = true → r ≠ d) → s'.1 r = st r := by
  have hge := widthMask_ge w.bytes.toNat
  have e2 : zT2 = 18 := rfl
  have hmask := widthMask_val w hw st hc
  simp only [loadDynSel]
  cases act
  · refine ⟨rfl, fun h => (by cases h), fun r h1 _ => ?_⟩
    mem_simp; rw [ite_eq_right h1, ite_eq_right h1]
  · refine ⟨rfl, fun _ => ?_, fun r h1 hr => ?_⟩
    · mem_simp
      rw [ite_eq_right (show widthMask w.bytes.toNat ≠ zT2 by omega),
        ite_eq_right (show widthMask w.bytes.toNat ≠ zT2 by omega), hmask]; rfl
    · mem_simp; rw [ite_eq_right (hr rfl), ite_eq_right h1, ite_eq_right h1]

/-- **Store at a run-time byte offset** (`w < 8`). -/
theorem storeDynSel_sound (w : MemWidth) (src b : Nat) (st : Lane) (q : UInt64)
    (hw : w.bytes.toNat ≠ 8) (hc : MemConstsOk st) (act : Bool) :
    let s' := runM act (8 * b) (st, q) (storeDynSel w.bytes.toNat src)
    s'.2 = (if act then lineWrite w b q (st src) else q) ∧ ∀ r, r < 16 ∨ 21 ≤ r → s'.1 r = st r := by
  have hge := widthMask_ge w.bytes.toNat
  have e1 : zT1 = 17 := rfl
  have e2 : zT2 = 18 := rfl
  have e4 : zT4 = 20 := rfl
  have hmask := widthMask_val w hw st hc
  simp only [storeDynSel]
  cases act
  · refine ⟨by mem_simp, fun r hr => ?_⟩
    mem_simp
    rw [ite_eq_right (show r ≠ zT2 by omega), ite_eq_right (show r ≠ zT1 by omega),
      ite_eq_right (show r ≠ zT4 by omega)]
  · refine ⟨?_, fun r hr => ?_⟩
    · mem_simp
      rw [ternlog_D8]
      simp only [e1, e2, e4, Nat.reduceEqDiff, ↓reduceIte]
      rw [ite_eq_right (show widthMask w.bytes.toNat ≠ 20 by omega), hmask]
      rfl
    · mem_simp
      rw [ite_eq_right (show r ≠ zT2 by omega), ite_eq_right (show r ≠ zT2 by omega),
        ite_eq_right (show r ≠ zT1 by omega), ite_eq_right (show r ≠ zT4 by omega)]

/-! ## The transposed arena -/

/-- A set of lanes, as an opmask holds it. -/
abbrev LMask := BitVec 8

/-- Where the arena keeps each region, in guest bytes. -/
structure ArenaMap where
  aoff : MemRegionId → Nat
  span : MemRegionId → Nat

/-- The upper half of the guest addresses of a region the arena serves. -/
def regionHi : MemRegionId → Nat
  | .stack => 2 | .heap => 3 | .input => 4 | .rodata => 0

/-- The placement `s8_rt_prepare` builds: tile-aligned regions with at least 64 KiB of
    never-present tiles before, between and after them, and no read-only data. -/
structure ArenaMap.Ok (A : ArenaMap) : Prop where
  ro : A.span .rodata = 0
  align : ∀ r, A.aoff r % 64 = 0
  guard : ∀ r, 65536 ≤ A.aoff r
  apart : ∀ r r', r ≠ r' → r ≠ .rodata → r' ≠ .rodata →
    A.aoff r + A.span r + 65536 ≤ A.aoff r' ∨ A.aoff r' + A.span r' + 65536 ≤ A.aoff r

/-- The arena: `tile (8 * w + lane)` is guest word `w` of `lane`; `present t` and `store t` are the
    two mask bytes of tile `t` (64 guest bytes). -/
structure Arena where
  tile : Nat → UInt64
  present : Nat → LMask
  store : Nat → LMask

/-- Tile `t` lies in region `r`. -/
def ArenaMap.TileIn (A : ArenaMap) (r : MemRegionId) (t : Nat) : Prop :=
  A.aoff r ≤ 64 * t ∧ 64 * t + 64 ≤ A.aoff r + A.span r

/-- Lane `i`'s columns describe the guest memory `m`: a present column lies in a region, inside its
    data, and holds that region's bytes; a storable one is present and its region is writable. -/
structure LaneMem (A : ArenaMap) (a : Arena) (i : Fin 8) (m : GuestMem) : Prop where
  held : ∀ t, (a.present t).getLsbD i = true → ∃ r, A.TileIn r t ∧
    64 * t + 64 ≤ A.aoff r + (getRegion m r).data.size ∧
    ∀ o, 64 * t ≤ A.aoff r + o → A.aoff r + o < 64 * t + 64 →
      selByte (a.tile (8 * ((A.aoff r + o) / 8) + i)) ((A.aoff r + o) % 8) =
        (getRegion m r).data.get! o
  stored : ∀ t, (a.store t).getLsbD i = true → (a.present t).getLsbD i = true ∧
    ∀ r, A.TileIn r t → (getRegion m r).writable = true

/-- Regions at the addresses the emitted lookup assumes. -/
structure CanonMem (m : GuestMem) : Prop where
  stack : m.stack.vaddr.toNat = 2 * 2 ^ 32
  heap : m.heap.vaddr.toNat = 3 * 2 ^ 32
  input : m.input.vaddr.toNat = 4 * 2 ^ 32
  size : ∀ r, (getRegion m r).data.size ≤ 2 ^ 32

theorem selByte_bit (q : UInt64) (j k : Nat) (hj : j < 8) (hk : k < 8) :
    (selByte q j).toBitVec.getLsbD k = q.toBitVec.getLsbD (8 * j + k) := by
  unfold selByte
  rw [toUInt8_bit, bsel_bit _ _ _ hj]
  simp [hk]

theorem u8_ext {x y : UInt8} (h : ∀ k, k < 8 → x.toBitVec.getLsbD k = y.toBitVec.getLsbD k) :
    x = y :=
  UInt8.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq h)

/-- Bytes of a quadword after a store. -/
theorem selByte_lineWrite (w : MemWidth) (b j : Nat) (q v : UInt64) (hb : b + w.bytes.toNat ≤ 8)
    (hj : j < 8) : selByte (lineWrite w b q v) j =
      if b ≤ j ∧ j < b + w.bytes.toNat then selByte v (j - b) else selByte q j := by
  have hwp := width_cases w
  apply u8_ext
  intro k hk
  rw [selByte_bit _ _ _ hj hk, lineWrite_bit w b q v _ (by omega) (by omega)]
  by_cases h : b ≤ j ∧ j < b + w.bytes.toNat
  · rw [ite_eq_left h, ite_eq_left (by omega), selByte_bit _ _ _ (by omega) hk]
    congr 1; omega
  · rw [ite_eq_right h, ite_eq_right (by omega), selByte_bit _ _ _ hj hk]

theorem readRegionBytes_eq (r : MemRegion) (w : MemWidth) (o : Nat) :
    readRegionBytes r w o = readInput r.data w o := by cases w <;> rfl

/-- Reading the bytes one lane holds in a line is reading the region. -/
theorem lineRead_eq_region (r : MemRegion) (w : MemWidth) (o b : Nat) (q : UInt64)
    (hb : b + w.bytes.toNat ≤ 8)
    (h : ∀ j, j < w.bytes.toNat → selByte q (b + j) = r.data.get! (o + j)) :
    lineRead w b q = readRegionBytes r w o := by
  have hwp := width_cases w
  rw [readRegionBytes_eq]
  apply u64_ext
  intro k hk
  rw [lineRead_bit w b q k (by omega) hk, readInput_bit]
  unfold byteBit
  by_cases hkw : k < 8 * w.bytes.toNat
  · have h1 := h (k / 8) (by omega)
    rw [← h1, selByte_bit _ _ _ (by omega) (by omega)]
    simp only [hkw, decide_true, Bool.true_and]
    congr 1; omega
  · simp [hkw]

theorem offsetOf_hit (r : MemRegion) (v len : UInt64) (o : Nat) (hv : v.toNat = r.vaddr.toNat + o)
    (h : o + len.toNat ≤ r.data.size) : r.offsetOf v len = some o := by
  have hge : v ≥ r.vaddr := by change r.vaddr.toNat ≤ v.toNat; omega
  have hsub : (v - r.vaddr).toNat = o := by rw [UInt64.toNat_sub_of_le _ _ hge]; omega
  unfold MemRegion.offsetOf
  simp only [hge, ↓reduceIte, hsub, h]

theorem offsetOf_miss (r : MemRegion) (v len : UInt64) (hl : 0 < len.toNat)
    (h : v.toNat < r.vaddr.toNat ∨ r.vaddr.toNat + r.data.size ≤ v.toNat) :
    r.offsetOf v len = none := by
  unfold MemRegion.offsetOf
  split
  · rename_i hge
    have hgeN : r.vaddr.toNat ≤ v.toNat := hge
    have hsub : (v - r.vaddr).toNat = v.toNat - r.vaddr.toNat := UInt64.toNat_sub_of_le _ _ hge
    dsimp only
    rw [ite_eq_right (by omega)]
  · rfl

/-- The scalar load at an address of a served region. -/
theorem load_region {m : GuestMem} (hc : CanonMem m) (w : MemWidth) (r : MemRegionId)
    (hr : r ≠ .rodata) (o : Nat) (v : UInt64) (hv : v.toNat = regionHi r * 2 ^ 32 + o)
    (ho : o + w.bytes.toNat ≤ (getRegion m r).data.size) :
    m.load w v = some (readRegionBytes (getRegion m r) w o) := by
  have hwp := width_cases w
  have hs := hc.size .stack
  have hi := hc.size .input
  have hh := hc.size .heap
  have h1 := hc.stack
  have h2 := hc.heap
  have h3 := hc.input
  simp only [getRegion] at hs hi hh
  unfold GuestMem.load
  cases r with
  | rodata => exact absurd rfl hr
  | stack =>
    simp only [getRegion, regionHi] at ho hv ⊢
    rw [offsetOf_hit m.stack v w.bytes o (by omega) ho]; cases w <;> rfl
  | input =>
    simp only [getRegion, regionHi] at ho hv ⊢
    rw [offsetOf_miss m.stack v w.bytes (by omega) (by omega),
      offsetOf_hit m.input v w.bytes o (by omega) ho]; cases w <;> rfl
  | heap =>
    simp only [getRegion, regionHi] at ho hv ⊢
    rw [offsetOf_miss m.stack v w.bytes (by omega) (by omega),
      offsetOf_miss m.input v w.bytes (by omega) (by omega),
      offsetOf_hit m.heap v w.bytes o (by omega) ho]; cases w <;> rfl

/-- The scalar store at an address of a served, writable region. -/
theorem store_region {m : GuestMem} (hc : CanonMem m) (w : MemWidth) (r : MemRegionId)
    (hr : r ≠ .rodata) (o : Nat) (v val : UInt64) (hv : v.toNat = regionHi r * 2 ^ 32 + o)
    (ho : o + w.bytes.toNat ≤ (getRegion m r).data.size) (hw : (getRegion m r).writable = true) :
    m.store w v val = some (writeRegionBytes m r o w val) := by
  have hwp := width_cases w
  have hs := hc.size .stack
  have hi := hc.size .input
  have hh := hc.size .heap
  have h1 := hc.stack
  have h2 := hc.heap
  have h3 := hc.input
  simp only [getRegion] at hs hi hh
  unfold GuestMem.store writeRegionBytes
  cases r with
  | rodata => exact absurd rfl hr
  | stack =>
    simp only [getRegion, regionHi] at ho hv hw ⊢
    simp only [offsetOf_hit m.stack v w.bytes o (by omega) ho, hw, ↓reduceIte]
  | input =>
    simp only [getRegion, regionHi] at ho hv hw ⊢
    simp only [offsetOf_miss m.stack v w.bytes (by omega) (by omega),
      offsetOf_hit m.input v w.bytes o (by omega) ho, hw, ↓reduceIte]
  | heap =>
    simp only [getRegion, regionHi] at ho hv hw ⊢
    simp only [offsetOf_miss m.stack v w.bytes (by omega) (by omega),
      offsetOf_miss m.input v w.bytes (by omega) (by omega),
      offsetOf_hit m.heap v w.bytes o (by omega) ho, hw, ↓reduceIte]

/-- Two regions cannot share a guest byte of the arena. -/
theorem ArenaMap.Ok.unique {A : ArenaMap} (hA : A.Ok) {r r' : MemRegionId} {t x : Nat}
    (h' : A.TileIn r' t) (hx : 64 * t ≤ x) (hx' : x < 64 * t + 64)
    (h : A.aoff r ≤ x) (hs : x < A.aoff r + A.span r) : r' = r := by
  have hro := hA.ro
  have n1 : r ≠ .rodata := by rintro rfl; omega
  have n2 : r' ≠ .rodata := by rintro rfl; have := h'.1; have := h'.2; omega
  by_cases he : r' = r
  · exact he
  · have h1 := h'.1
    have h2 := h'.2
    rcases hA.apart r' r he n2 n1 with h3 | h3 <;> omega

/-- **A lane's load.** The bytes the emitted load extracts from the lane's quadword are what the
    scalar semantics loads, when the access lies in one word of a present column. -/
theorem LaneMem.load {A : ArenaMap} (hA : A.Ok) {a : Arena} {i : Fin 8} {m : GuestMem}
    (h : LaneMem A a i m) (hc : CanonMem m) (w : MemWidth) (r : MemRegionId) (o : Nat) (v : UInt64)
    (hv : v.toNat = regionHi r * 2 ^ 32 + o) (hs : o < A.span r)
    (hp : (a.present ((A.aoff r + o) / 64)).getLsbD i = true)
    (hb : (A.aoff r + o) % 8 + w.bytes.toNat ≤ 8) :
    m.load w v = some (lineRead w ((A.aoff r + o) % 8) (a.tile (8 * ((A.aoff r + o) / 8) + i))) := by
  have hwp := width_cases w
  have hro := hA.ro
  have hr : r ≠ .rodata := by rintro rfl; omega
  obtain ⟨r', hin, hsz, hby⟩ := h.held _ hp
  have he := hA.unique hin (r := r) (x := A.aoff r + o) (by omega) (by omega) (by omega) (by omega)
  subst he
  rw [load_region hc w r' hr o v hv (by omega)]
  congr 1
  refine (lineRead_eq_region _ w o _ _ hb fun j hj => ?_).symm
  have h1 := hby (o + j) (by omega) (by omega)
  rw [show (A.aoff r' + (o + j)) / 8 = (A.aoff r' + o) / 8 by omega,
    show (A.aoff r' + (o + j)) % 8 = (A.aoff r' + o) % 8 + j by omega] at h1
  exact h1

/-- Replace one line. -/
def Arena.putLine (a : Arena) (W : Nat) (q : Fin 8 → UInt64) : Arena :=
  { a with tile := fun n => if n / 8 = W then q ⟨n % 8, Nat.mod_lt _ (by decide)⟩ else a.tile n }

theorem putLine_same (a : Arena) (W : Nat) (q : Fin 8 → UInt64) (i : Fin 8) :
    (a.putLine W q).tile (8 * W + i) = q i := by
  have hi := i.isLt
  simp only [Arena.putLine]
  rw [ite_eq_left (by omega)]
  congr 1
  apply Fin.ext
  change (8 * W + i.val) % 8 = i.val
  omega

theorem putLine_ne (a : Arena) (W : Nat) (q : Fin 8 → UInt64) (i : Fin 8) {W' : Nat} (h : W' ≠ W) :
    (a.putLine W q).tile (8 * W' + i) = a.tile (8 * W' + i) := by
  have hi := i.isLt
  simp only [Arena.putLine]
  rw [ite_eq_right (by omega)]

/-- A line write that keeps a lane's quadword keeps everything the lane sees. -/
theorem LaneMem.putLine_keep {A : ArenaMap} {a : Arena} {i : Fin 8} {m : GuestMem}
    (h : LaneMem A a i m) (W : Nat) (q : Fin 8 → UInt64) (hq : q i = a.tile (8 * W + i)) :
    LaneMem A (a.putLine W q) i m := by
  have ht : ∀ W', (a.putLine W q).tile (8 * W' + i) = a.tile (8 * W' + i) := fun W' => by
    by_cases he : W' = W
    · subst he; rw [putLine_same, hq]
    · exact putLine_ne a W q i he
  refine ⟨fun t hp => ?_, h.stored⟩
  obtain ⟨r, h1, h2, h3⟩ := h.held t hp
  exact ⟨r, h1, h2, fun o ho ho' => by rw [ht]; exact h3 o ho ho'⟩

theorem getRegion_write (m : GuestMem) (r r' : MemRegionId) (o : Nat) (w : MemWidth) (v : UInt64) :
    (getRegion (writeRegionBytes m r o w v) r').data.size = (getRegion m r').data.size ∧
    (getRegion (writeRegionBytes m r o w v) r').writable = (getRegion m r').writable ∧
    (getRegion (writeRegionBytes m r o w v) r').vaddr = (getRegion m r').vaddr ∧
    (r' ≠ r → getRegion (writeRegionBytes m r o w v) r' = getRegion m r') ∧
    (r ≠ .rodata → (getRegion (writeRegionBytes m r o w v) r).data =
      writeBytesLE (getRegion m r).data o w v) := by
  cases r <;> cases r' <;>
    simp [getRegion, writeRegionBytes, writeBytesLE_size]

theorem CanonMem.write {m : GuestMem} (hc : CanonMem m) (r : MemRegionId) (o : Nat) (w : MemWidth)
    (v : UInt64) : CanonMem (writeRegionBytes m r o w v) := by
  have hg := fun r' => getRegion_write m r r' o w v
  refine ⟨?_, ?_, ?_, fun r' => by rw [(hg r').1]; exact hc.size r'⟩
  · have := (hg .stack).2.2.1; simp only [getRegion] at this; rw [this]; exact hc.stack
  · have := (hg .heap).2.2.1; simp only [getRegion] at this; rw [this]; exact hc.heap
  · have := (hg .input).2.2.1; simp only [getRegion] at this; rw [this]; exact hc.input

/-- **A lane's store.** Replacing the lane's quadword by what the emitted store writes is the
    scalar store, when the access lies in one word of a storable column. -/
theorem LaneMem.store_sound {A : ArenaMap} (hA : A.Ok) {a : Arena} {i : Fin 8} {m : GuestMem}
    (h : LaneMem A a i m) (hc : CanonMem m) (w : MemWidth) (r : MemRegionId) (o : Nat)
    (v val : UInt64) (hv : v.toNat = regionHi r * 2 ^ 32 + o) (hs : o < A.span r)
    (hp : (a.store ((A.aoff r + o) / 64)).getLsbD i = true)
    (hb : (A.aoff r + o) % 8 + w.bytes.toNat ≤ 8) (q : Fin 8 → UInt64)
    (hq : q i = lineWrite w ((A.aoff r + o) % 8) (a.tile (8 * ((A.aoff r + o) / 8) + i)) val) :
    m.store w v val = some (writeRegionBytes m r o w val) ∧
      LaneMem A (a.putLine ((A.aoff r + o) / 8) q) i (writeRegionBytes m r o w val) := by
  have hwp := width_cases w
  have hro := hA.ro
  have hr : r ≠ .rodata := by rintro rfl; omega
  obtain ⟨hpr, hwr⟩ := h.stored _ hp
  obtain ⟨r1, hin1, hsz1, -⟩ := h.held _ hpr
  have he := hA.unique hin1 (r := r) (x := A.aoff r + o) (by omega) (by omega) (by omega) (by omega)
  subst he
  have hfit : o + w.bytes.toNat ≤ (getRegion m r1).data.size := by omega
  refine ⟨store_region hc w r1 hr o v val hv hfit (hwr r1 hin1), fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨r', hin, hsz, hby⟩ := h.held t ht
    obtain ⟨g1, -, -, g4, g5⟩ := getRegion_write m r1 r' o w val
    refine ⟨r', hin, by rw [g1]; exact hsz, fun o' ho ho' => ?_⟩
    have hold := hby o' ho ho'
    by_cases hrr : r' = r1
    · subst hrr
      rw [g5 hr, writeBytesLE_get! _ _ _ _ _ hfit]
      by_cases hW : (A.aoff r' + o') / 8 = (A.aoff r' + o) / 8
      · rw [hW, putLine_same, hq, selByte_lineWrite w _ _ _ _ hb (by omega)]
        by_cases hin2 : o ≤ o' ∧ o' < o + w.bytes.toNat
        · rw [ite_eq_left hin2, ite_eq_left (by omega)]; congr 1; omega
        · rw [ite_eq_right hin2, ite_eq_right (by omega), ← hW]; exact hold
      · rw [putLine_ne _ _ _ _ hW, ite_eq_right (by omega)]; exact hold
    · rw [g4 hrr]
      have hW : (A.aoff r' + o') / 8 ≠ (A.aoff r1 + o) / 8 := by
        intro hW
        refine hrr (hA.unique hin (r := r1) (x := A.aoff r1 + o) ?_ ?_ (by omega) (by omega)) <;>
          omega
      rw [putLine_ne _ _ _ _ hW]; exact hold
  · obtain ⟨h1, h2⟩ := h.stored t ht
    refine ⟨h1, fun r' hin => ?_⟩
    rw [(getRegion_write m r1 r' o w val).2.1]; exact h2 r' hin

/-- **A frame-relative access that finds its tile present is a stack access.** The emitted code
    adds the constant offset to the hoisted frame pointer without a bounds check; the guard tiles
    around each region make the presence bit of the resulting tile the check. -/
theorem frame_in_stack {A : ArenaMap} (hA : A.Ok) {a : Arena} {i : Fin 8} {m : GuestMem}
    (h : LaneMem A a i m) (fp : Nat) (off : Int) (hfp : fp ≤ A.span .stack)
    (hlo : -32768 ≤ off) (hhi : off ≤ 32767)
    (hp : (a.present (((A.aoff .stack + fp : Nat) + off).toNat / 64)).getLsbD i = true) :
    0 ≤ (fp : Int) + off ∧ (fp : Int) + off < A.span .stack := by
  have hg := hA.guard .stack
  obtain ⟨r, hin, -, -⟩ := h.held _ hp
  have h1 := hin.1
  have h2 := hin.2
  by_cases hr : r = .stack
  · subst hr; omega
  · have hro := hA.ro
    have n : r ≠ .rodata := by rintro rfl; omega
    rcases hA.apart r .stack hr n (by decide) with h3 | h3 <;> omega

/-! ## Eight lanes and their guest machines -/

/-- Vector registers of the eight lanes, and the arena. -/
structure Simd8State where
  z : Lanes8
  ar : Arena

/-- `zmm11`, the compute meter. -/
def zCu : Nat := 11

/-- A lane's meter, as the signed compare at block entry reads it. -/
def laneCu (s : Simd8State) (i : Fin 8) : Int := (s.z i zCu).toBitVec.toInt

/-- **Lane `i` is the guest machine `vm`.** `r0..r10` are the lane's quadwords of `zmm0..zmm10`;
    `zmm11` holds what is left of the budget after `pre` more instructions, the ones of the current
    block already paid for; the lane's columns of the arena describe its memory. -/
structure LaneRel (A : ArenaMap) (s : Simd8State) (pre : Nat) (i : Fin 8) (vm : VmState) : Prop where
  size : vm.regs.size = 11
  reg : ∀ r, r < 11 → s.z i r = vm.regs[r]!
  consts : MemConstsOk (s.z i)
  meter : laneCu s i + pre = vm.cu.toInt
  canon : CanonMem vm.mem
  mem : LaneMem A s.ar i vm.mem

/-- Apply lane operations to every lane under the write mask `act`. -/
def Simd8State.ops (s : Simd8State) (act : Fin 8 → Bool) (ops : List LOp) : Simd8State :=
  { s with z := fun i => run (act i) (s.z i) ops }

/-- Apply a memory selection to line `W` under the write mask `act`. -/
def Simd8State.line (s : Simd8State) (act : Fin 8 → Bool) (cnt W : Nat) (ops : List MOp) :
    Simd8State :=
  { z := fun i => (runM (act i) cnt (s.z i, s.ar.tile (8 * W + i)) ops).1
    ar := s.ar.putLine W fun i => (runM (act i) cnt (s.z i, s.ar.tile (8 * W + i)) ops).2 }

theorem getReg_eq (vm : VmState) (r : Reg) : vm.getReg r = vm.regs[r.toNat]! := rfl

theorem setReg_get (vm : VmState) (d : Reg) (v : UInt64) (r : Nat) (hs : vm.regs.size = 11)
    (hr : r < 11) : (vm.setReg d v).regs[r]! = if r = d.toNat then v else vm.regs[r]! := by
  unfold VmState.setReg
  dsimp only
  by_cases h : r = d.toNat
  · subst h
    rw [ite_eq_left rfl]; exact getElem_bang_set_bang_self _ _ _ (by omega)
  · rw [ite_eq_right h]; exact getElem_bang_set_bang_ne _ _ _ _ (Ne.symm h)

/-- The scalar machine one instruction later. -/
def nextVm (vm : VmState) (d : Option (Reg × UInt64)) (mem : GuestMem) (pc : Nat) : VmState :=
  let st := { vm with cu := vm.cu - 1 }
  { (match d with | some (r, v) => st.setReg r v | none => st) with mem := mem, pc := pc }

/-- The register file after an optional write. -/
def regsAfter (vm : VmState) : Option (Reg × UInt64) → Array UInt64
  | some (r, v) => vm.regs.set! r.toNat v
  | none => vm.regs

theorem nextVm_regs (vm : VmState) (d : Option (Reg × UInt64)) (mem : GuestMem) (pc : Nat) :
    (nextVm vm d mem pc).regs = regsAfter vm d := by
  unfold nextVm VmState.setReg regsAfter; cases d <;> rfl

theorem cu_pred {cu : Int64} (h : 0 < cu.toInt) : (cu - 1).toInt = cu.toInt - 1 := by
  have h1 := cu.toInt_lt
  have h2 : (cu - 1).toBitVec.toInt = cu.toBitVec.toInt - 1 := by
    rw [Int64.toBitVec_sub, BitVec.toInt_sub]
    have : (1 : Int64).toBitVec.toInt = 1 := by decide
    rw [this]
    change ((cu.toInt - 1).bmod (2 ^ 64)) = cu.toInt - 1
    exact Int.bmod_eq_of_le (by omega) (by omega)
  exact h2

/-- A lane that writes one guest register, or none, and keeps the rest follows its machine. -/
theorem LaneRel.step {A : ArenaMap} {s s' : Simd8State} {n : Nat} {i : Fin 8} {vm : VmState}
    (h : LaneRel A s (n + 1) i vm) (hcu : 0 ≤ laneCu s i) (d : Option (Reg × UInt64))
    (mem : GuestMem) (pc : Nat)
    (hd : ∀ r v, d = some (r, v) → s'.z i r.toNat = v)
    (hk : ∀ r, r < 16 ∨ 28 ≤ r → (∀ q v, d = some (q, v) → r ≠ q.toNat) → s'.z i r = s.z i r)
    (hd11 : ∀ r v, d = some (r, v) → r.toNat < 11)
    (hc : CanonMem mem) (hm : LaneMem A s'.ar i mem) :
    LaneRel A s' n i (nextVm vm d mem pc) ∧ laneCu s' i = laneCu s i := by
  have hz : s'.z i zCu = s.z i zCu := by
    refine hk _ (Or.inl (by decide)) fun q v hq => ?_
    have := hd11 q v hq
    unfold zCu; omega
  have hcu' : laneCu s' i = laneCu s i := by unfold laneCu; rw [hz]
  have hconst : ∀ r, 28 ≤ r → s'.z i r = s.z i r := fun r hr => by
    refine hk r (Or.inr hr) fun q v hq => ?_
    have := hd11 q v hq
    omega
  have hmet := h.meter
  have hpos : 0 < vm.cu.toInt := by omega
  have hcuR : (nextVm vm d mem pc).cu = vm.cu - 1 := by
    unfold nextVm VmState.setReg; cases d <;> rfl
  have hregs := nextVm_regs vm d mem pc
  refine ⟨⟨?_, fun r hr => ?_, ?_, ?_, hc, hm⟩, hcu'⟩
  · rw [hregs]
    unfold regsAfter
    split
    · rw [array_set_bang_size]; exact h.size
    · exact h.size
  · rw [hregs]
    unfold regsAfter
    split
    · rename_i q v
      have h11 := hd11 q v rfl
      by_cases he : r = q.toNat
      · subst he
        rw [hd q v rfl, getElem_bang_set_bang_self _ _ _ (by rw [h.size]; exact hr)]
      · rw [getElem_bang_set_bang_ne _ _ _ _ (Ne.symm he),
          hk r (Or.inl (by omega)) (fun q' v' hq => by cases hq; exact he)]
        exact h.reg r hr
    · rw [hk r (Or.inl (by omega)) (fun q v hq => by cases hq)]; exact h.reg r hr
  · exact ⟨⟨by rw [hconst _ (by decide)]; exact h.consts.h63,
      by rw [hconst _ (by decide)]; exact h.consts.hM16,
      by rw [hconst _ (by decide)]; exact h.consts.hM32⟩,
      by rw [hconst _ (by decide)]; exact h.consts.hM8⟩
  · rw [hcu', hcuR, cu_pred hpos]; omega

/-- A lane none of whose guest state changes keeps its machine. -/
theorem LaneRel.keep {A : ArenaMap} {s s' : Simd8State} {n : Nat} {i : Fin 8} {vm : VmState}
    (h : LaneRel A s n i vm) (hk : ∀ r, r < 16 ∨ 28 ≤ r → s'.z i r = s.z i r)
    (hm : LaneMem A s'.ar i vm.mem) : LaneRel A s' n i vm ∧ laneCu s' i = laneCu s i := by
  have hcu' : laneCu s' i = laneCu s i := by unfold laneCu; rw [hk _ (Or.inl (by decide))]
  refine ⟨⟨h.size, fun r hr => by rw [hk r (Or.inl (by omega))]; exact h.reg r hr, ?_,
    by rw [hcu']; exact h.meter, h.canon, hm⟩, hcu'⟩
  exact ⟨⟨by rw [hk _ (Or.inr (by decide))]; exact h.consts.h63,
    by rw [hk _ (Or.inr (by decide))]; exact h.consts.hM16,
    by rw [hk _ (Or.inr (by decide))]; exact h.consts.hM32⟩,
    by rw [hk _ (Or.inr (by decide))]; exact h.consts.hM8⟩

/-! ## One instruction in every lane -/

/-- The register a lane operation writes. -/
def LOp.dst : LOp → Nat
  | .bin _ d _ _ _ | .sh _ d _ _ _ | .mov d _ _ | .bswap _ d _ _ => d

theorem run_other (act : Bool) (r : Nat) : ∀ (ops : List LOp) (st : Lane),
    (∀ op ∈ ops, op.dst ≠ r) → run act st ops r = st r
  | [], _, _ => rfl
  | op :: ops, st, h => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    change run act (LOp.eval act st op) ops r = st r
    rw [run_other act r ops _ h2]
    cases op <;> simp only [LOp.eval, LOp.dst] at h1 ⊢ <;>
      (split <;> first | rfl | exact Lane.set_ne _ _ (Ne.symm h1))

/-- Every operation of a selection writes the destination or a scratch vector. -/
theorem alu64Sel_dst (ver : Version) (op : AluOp) (d : Nat) (rhs : LSrc) (isImm : Bool)
    (ops : List LOp) (h : alu64Sel ver op d rhs isImm = some ops) :
    ∀ o ∈ ops, o.dst = d ∨ o.dst = 16 ∨ o.dst = 17 := by
  cases op <;> simp only [alu64Sel] at h <;>
    (try split at h) <;> (try cases rhs) <;> (try cases h) <;> simp [LOp.dst, zT0]

theorem alu32Sel_dst (ver : Version) (op : AluOp) (d : Nat) (rhs : LSrc) (isImm : Bool)
    (ops : List LOp) (h : alu32Sel ver op d rhs isImm = some ops) :
    ∀ o ∈ ops, o.dst = d ∨ o.dst = 16 ∨ o.dst = 17 := by
  cases op <;> simp only [alu32Sel, ext32] at h <;>
    (try split at h) <;> (try cases rhs) <;> (try split at h) <;> (try cases h) <;>
    (try split) <;> simp [LOp.dst, zT0, zT1]

theorem endianSel_dst (k : EndianKind) (d : Nat) : ∀ o ∈ endianSel k d, o.dst = d := by
  cases k <;> simp [endianSel, LOp.dst]

theorem jccSel_dst (is64 : Bool) (c : JmpCond) (d : Nat) (rhs : LSrc) :
    ∀ o ∈ (jccSel is64 c d rhs).prep, o.dst = 16 ∨ o.dst = 17 := by
  cases is64 <;> cases rhs <;> simp [jccSel, LOp.dst, zT0, zT1]

/-- Register lane operations in an active lane: the machine writes `v` to `d`. -/
theorem ops_step {A : ArenaMap} {s : Simd8State} {n : Nat} {i : Fin 8} {vm : VmState}
    (h : LaneRel A s (n + 1) i vm) (hcu : 0 ≤ laneCu s i) (act : Fin 8 → Bool) (d : Reg)
    (hd : d.toNat < 11) (ops : List LOp) (v : UInt64) (pc : Nat)
    (hdst : ∀ o ∈ ops, o.dst = d.toNat ∨ o.dst = 16 ∨ o.dst = 17)
    (hv : run (act i) (s.z i) ops d.toNat = v) :
    LaneRel A (s.ops act ops) n i (nextVm vm (some (d, v)) vm.mem pc) ∧
      laneCu (s.ops act ops) i = laneCu s i := by
  refine h.step hcu _ _ _ (fun r v' he => ?_) (fun r hr he => ?_) (fun r v' he => ?_) h.canon h.mem
  · cases he; exact hv
  · refine run_other _ _ _ _ fun o ho => ?_
    have := he d v rfl
    rcases hdst o ho with h1 | h1 | h1 <;> omega
  · cases he; exact hd

/-- Register lane operations in a lane outside the write mask change no guest state. -/
theorem ops_keep {A : ArenaMap} {s : Simd8State} {n : Nat} {i : Fin 8} {vm : VmState}
    (h : LaneRel A s n i vm) (act : Fin 8 → Bool) (d : Nat) (ops : List LOp)
    (hdst : ∀ o ∈ ops, o.dst = d ∨ o.dst = 16 ∨ o.dst = 17)
    (hin : ∀ r, r < 16 → run (act i) (s.z i) ops r = s.z i r) (hd : d < 16) :
    LaneRel A (s.ops act ops) n i vm ∧ laneCu (s.ops act ops) i = laneCu s i := by
  refine h.keep (fun r hr => ?_) h.mem
  rcases hr with hr | hr
  · exact hin r hr
  · refine run_other _ _ _ _ fun o ho => ?_
    rcases hdst o ho with h1 | h1 | h1 <;> omega

/-- The guest address of an access. -/
def accAddr (b : UInt64) (off : Int16) : UInt64 := b + Int64.toUInt64 (Int64.ofInt off.toInt)

/-- **The checks in front of a vector access succeeded**: every lane of `k` addresses the same
    guest byte (`uniformBase`, or the hoisted frame pointer), it is byte `o` of region `r`, the
    access stays in one word, and the tile's mask has every lane of `k`. -/
structure AccessOk (A : ArenaMap) (s : Simd8State) (k : LMask) (w : MemWidth) (base : Nat)
    (off : Int16) (r : MemRegionId) (o : Nat) (mask : Nat → LMask) : Prop where
  addr : ∀ i : Fin 8, k.getLsbD i = true →
    (accAddr (s.z i base) off).toNat = regionHi r * 2 ^ 32 + o
  span : o < A.span r
  word : (A.aoff r + o) % 8 + w.bytes.toNat ≤ 8
  tile : ∀ i : Fin 8, k.getLsbD i = true → (mask ((A.aoff r + o) / 64)).getLsbD i = true

/-- **A body instruction that runs in vector code.** `act` is the write mask in force: every lane
    in unified mode, the lanes `k` of the block in split mode. The operation lists are the ones
    `X64Simd8Emit` encodes. -/
inductive BodyStep (ver : Version) (A : ArenaMap) (act : Fin 8 → Bool) (k : LMask) :
    Insn → Simd8State → Simd8State → Prop where
  | alu64Imm {s op d imm ops} (hd : d.toNat < 11)
      (h : alu64Sel ver op d.toNat (.const (sext32To64 imm)) true = some ops) :
      BodyStep ver A act k (.alu64Imm op d imm) s (s.ops act ops)
  | alu64Reg {s op d r ops} (hd : d.toNat < 11) (hr : r.toNat < 11)
      (h : alu64Sel ver op d.toNat (.reg r.toNat) false = some ops) :
      BodyStep ver A act k (.alu64Reg op d r) s (s.ops act ops)
  | alu32Imm {s op d imm ops} (hd : d.toNat < 11)
      (h : alu32Sel ver op d.toNat (.const (sext32To64 imm)) true = some ops) :
      BodyStep ver A act k (.alu32Imm op d imm) s (s.ops act ops)
  | alu32Reg {s op d r ops} (hd : d.toNat < 11) (hr : r.toNat < 11)
      (h : alu32Sel ver op d.toNat (.reg r.toNat) false = some ops) :
      BodyStep ver A act k (.alu32Reg op d r) s (s.ops act ops)
  | endian {s kind d} (hd : d.toNat < 11) :
      BodyStep ver A act k (.endian kind d) s (s.ops act (endianSel kind d.toNat))
  | lddw {s d imm} (hd : d.toNat < 11) :
      BodyStep ver A act k (.lddw d imm) s (s.ops act [.mov d.toNat (.const imm) true])
  | ldx {s w d b off r o cnt} (hd : d.toNat < 11) (hb : b.toNat < 11)
      (hok : AccessOk A s k w b.toNat off r o s.ar.present) :
      BodyStep ver A act k (.ldx w d b off) s
        (s.line act cnt ((A.aoff r + o) / 8) (loadSel w.bytes.toNat d.toNat ((A.aoff r + o) % 8)))
  | ldxDyn {s w d b off r o} (hw : w.bytes.toNat ≠ 8) (hd : d.toNat < 11) (hb : b.toNat < 11)
      (hok : AccessOk A s k w b.toNat off r o s.ar.present) :
      BodyStep ver A act k (.ldx w d b off) s
        (s.line act (8 * ((A.aoff r + o) % 8)) ((A.aoff r + o) / 8)
          (loadDynSel w.bytes.toNat d.toNat))
  | stx {s w b src off r o cnt} (hb : b.toNat < 11) (hs : src.toNat < 11)
      (hok : AccessOk A s k w b.toNat off r o s.ar.store) :
      BodyStep ver A act k (.stx w b src off) s
        (s.line act cnt ((A.aoff r + o) / 8)
          (storeSel w.bytes.toNat src.toNat ((A.aoff r + o) % 8)))
  | stxDyn {s w b src off r o} (hw : w.bytes.toNat ≠ 8) (hb : b.toNat < 11) (hs : src.toNat < 11)
      (hok : AccessOk A s k w b.toNat off r o s.ar.store) :
      BodyStep ver A act k (.stx w b src off) s
        (s.line act (8 * ((A.aoff r + o) % 8)) ((A.aoff r + o) / 8)
          (storeDynSel w.bytes.toNat src.toNat))
  | stImm {s w b off imm r o cnt} (hb : b.toNat < 11)
      (hok : AccessOk A s k w b.toNat off r o s.ar.store) :
      BodyStep ver A act k (.stImm w b off imm) s
        ((s.ops act [.mov zT5 (.const (sext32To64 imm)) false]).line act cnt ((A.aoff r + o) / 8)
          (storeSel w.bytes.toNat zT5 ((A.aoff r + o) % 8)))
  | stImmDyn {s w b off imm r o} (hw : w.bytes.toNat ≠ 8) (hb : b.toNat < 11)
      (hok : AccessOk A s k w b.toNat off r o s.ar.store) :
      BodyStep ver A act k (.stImm w b off imm) s
        ((s.ops act [.mov zT5 (.const (sext32To64 imm)) false]).line act
          (8 * ((A.aoff r + o) % 8)) ((A.aoff r + o) / 8) (storeDynSel w.bytes.toNat zT5))

/-- What the access checks give one lane about a load. -/
theorem load_lane {A : ArenaMap} (hA : A.Ok) {s : Simd8State} {k : LMask} {w : MemWidth}
    {base : Nat} {off : Int16} {r : MemRegionId} {o n : Nat} {i : Fin 8} {vm : VmState}
    (h : LaneRel A s n i vm) (hk : k.getLsbD i = true) (hb : base < 11)
    (hok : AccessOk A s k w base off r o s.ar.present) :
    vm.mem.load w (accAddr (vm.regs[base]!) off) =
      some (lineRead w ((A.aoff r + o) % 8) (s.ar.tile (8 * ((A.aoff r + o) / 8) + i))) := by
  rw [← h.reg base hb]
  exact h.mem.load hA h.canon w r o _ (hok.addr i hk) hok.span (hok.tile i hk) hok.word

/-- A load through one line, in a lane of the block. -/
theorem line_load_step {A : ArenaMap} {s : Simd8State} {n cnt W b : Nat} {i : Fin 8} {vm : VmState}
    {w : MemWidth} {ops : List MOp} (h : LaneRel A s (n + 1) i vm) (hcu : 0 ≤ laneCu s i)
    (act : Fin 8 → Bool) (ha : act i = true) (d : Reg) (hd : d.toNat < 11) (pc : Nat)
    (hsel : let s' := runM (act i) cnt (s.z i, s.ar.tile (8 * W + i)) ops
      s'.2 = s.ar.tile (8 * W + i) ∧ (act i = true → s'.1 d.toNat = lineRead w b (s.ar.tile (8 * W + i))) ∧
      ∀ r, r ≠ zT2 → (act i = true → r ≠ d.toNat) → s'.1 r = s.z i r) :
    LaneRel A (s.line act cnt W ops) n i
      (nextVm vm (some (d, lineRead w b (s.ar.tile (8 * W + i)))) vm.mem pc) ∧
      laneCu (s.line act cnt W ops) i = laneCu s i := by
  obtain ⟨h1, h2, h3⟩ := hsel
  have e2 : zT2 = 18 := rfl
  refine h.step hcu _ _ _ (fun r v he => ?_) (fun r hr he => ?_) (fun r v he => ?_) h.canon
    (h.mem.putLine_keep W (fun j => (runM (act j) cnt (s.z j, s.ar.tile (8 * W + j)) ops).2) h1)
  · cases he; exact h2 ha
  · exact h3 r (by omega) (fun _ => he d _ rfl)
  · cases he; exact hd

/-- A line operation in a lane it leaves alone. -/
theorem line_keep {A : ArenaMap} {s : Simd8State} {n cnt W : Nat} {i : Fin 8} {vm : VmState}
    {ops : List MOp} (h : LaneRel A s n i vm) (act : Fin 8 → Bool)
    (h1 : (runM (act i) cnt (s.z i, s.ar.tile (8 * W + i)) ops).2 = s.ar.tile (8 * W + i))
    (h2 : ∀ r, r < 16 ∨ 28 ≤ r →
      (runM (act i) cnt (s.z i, s.ar.tile (8 * W + i)) ops).1 r = s.z i r) :
    LaneRel A (s.line act cnt W ops) n i vm ∧ laneCu (s.line act cnt W ops) i = laneCu s i :=
  h.keep h2
    (h.mem.putLine_keep W (fun j => (runM (act j) cnt (s.z j, s.ar.tile (8 * W + j)) ops).2) h1)

/-- A store through one line, in a lane of the block. -/
theorem line_store_step {A : ArenaMap} (hA : A.Ok) {s : Simd8State} {k : LMask} {n cnt : Nat}
    {i : Fin 8} {vm : VmState} {w : MemWidth} {ops : List MOp} {base : Nat} {off : Int16}
    {r : MemRegionId} {o : Nat} {val : UInt64}
    (h : LaneRel A s (n + 1) i vm) (hcu : 0 ≤ laneCu s i) (act : Fin 8 → Bool) (ha : act i = true)
    (hk : k.getLsbD i = true) (hb : base < 11)
    (hok : AccessOk A s k w base off r o s.ar.store) (pc : Nat)
    (hsel : let s' := runM (act i) cnt (s.z i, s.ar.tile (8 * ((A.aoff r + o) / 8) + i)) ops
      s'.2 = (if act i then lineWrite w ((A.aoff r + o) % 8)
        (s.ar.tile (8 * ((A.aoff r + o) / 8) + i)) val else s.ar.tile (8 * ((A.aoff r + o) / 8) + i)) ∧
      ∀ r, r < 16 ∨ 21 ≤ r → s'.1 r = s.z i r) :
    ∃ mem', vm.mem.store w (accAddr (vm.regs[base]!) off) val = some mem' ∧
      LaneRel A (s.line act cnt ((A.aoff r + o) / 8) ops) n i (nextVm vm none mem' pc) ∧
      laneCu (s.line act cnt ((A.aoff r + o) / 8) ops) i = laneCu s i := by
  obtain ⟨h1, h2⟩ := hsel
  rw [ha] at h1
  simp only [↓reduceIte] at h1
  obtain ⟨g1, g2⟩ := h.mem.store_sound hA h.canon w r o (accAddr (s.z i base) off) val
    (hok.addr i hk) hok.span (hok.tile i hk) hok.word
    (fun j => (runM (act j) cnt (s.z j, s.ar.tile (8 * ((A.aoff r + o) / 8) + j)) ops).2)
    (by rw [ha]; exact h1)
  refine ⟨_, by rw [← h.reg base hb]; exact g1, ?_⟩
  exact h.step hcu none _ pc (fun _ _ he => by cases he)
    (fun r hr _ => h2 r (by omega)) (fun _ _ he => by cases he) (h.canon.write r o w val) g2

/-- The immediate of a store, broadcast to `zT5` in front of it, disturbs nothing. -/
theorem splat_lane {A : ArenaMap} {s : Simd8State} {k : LMask} {n : Nat} {i : Fin 8} {vm : VmState}
    {w : MemWidth} {base : Nat} {off : Int16} {r : MemRegionId} {o : Nat} {imm : UInt64}
    (act : Fin 8 → Bool) (h : LaneRel A s n i vm) (hok : AccessOk A s k w base off r o s.ar.store) :
    LaneRel A (s.ops act [.mov zT5 (.const imm) false]) n i vm ∧
    laneCu (s.ops act [.mov zT5 (.const imm) false]) i = laneCu s i ∧
    (base < 11 → AccessOk A (s.ops act [.mov zT5 (.const imm) false]) k w base off r o s.ar.store) ∧
    (s.ops act [.mov zT5 (.const imm) false]).z i zT5 = imm := by
  have hz : ∀ (j : Fin 8) (q : Nat), q ≠ 21 →
      (s.ops act [.mov zT5 (.const imm) false]).z j q = s.z j q := fun j q hq =>
    run_other _ _ _ _ fun o ho => by
      rw [List.mem_singleton] at ho; subst ho; exact Ne.symm hq
  obtain ⟨g1, g2⟩ := h.keep (s' := s.ops act [.mov zT5 (.const imm) false])
    (fun q hq => hz i q (by omega)) h.mem
  refine ⟨g1, g2, fun hb => ⟨fun j hj => ?_, hok.span, hok.word, hok.tile⟩, ?_⟩
  · rw [hz j base (by omega)]; exact hok.addr j hj
  · simp [Simd8State.ops, run, LOp.eval, LSrc.val]

/-- The destination of a load, as the scalar step names it. -/
theorem readReg_lane {A : ArenaMap} {s : Simd8State} {n : Nat} {i : Fin 8} {vm : VmState}
    (h : LaneRel A s n i vm) (r : Reg) (hr : r.toNat < 11) : vm.getReg r = s.z i r.toNat :=
  (h.reg _ hr).symm

set_option maxHeartbeats 400000 in
/-- **A body instruction is one step of every lane's machine.** For each lane of the block whose
    prepaid count covers the instruction, the scalar semantics takes exactly this step; the lane
    then holds the resulting machine, with one instruction less prepaid. -/
theorem bodyStep_sound (p : VerifiedProgram) (sys : SyscallHandler) (A : ArenaMap) (hA : A.Ok)
    (hgap : p.cfg.enableStackFrameGaps = false) (act : Fin 8 → Bool) (k : LMask) (insn : Insn)
    (s s' : Simd8State) (hstep : BodyStep p.version A act k insn s s') (i : Fin 8)
    (hk : k.getLsbD i = true) (ha : act i = true) (n : Nat) (vm : VmState)
    (h : LaneRel A s (n + 1) i vm) (hcu : 0 ≤ laneCu s i) (hpc : vm.pc < p.numSlots)
    (hi : p.insns[vm.pc]! = some insn) :
    ∃ vm', stepInsn p sys vm = .cont vm' ∧ LaneRel A s' n i vm' ∧ laneCu s' i = laneCu s i ∧
      vm'.pc = vm.pc + insn.slots := by
  have hpos : ¬ vm.cu ≤ 0 := fun hle => by
    have h1 := Int64.le_iff_toInt_le.mp hle
    have h0 : (0 : Int64).toInt = 0 := by decide
    have := h.meter
    omega
  have hge : ¬ vm.pc ≥ p.numSlots := by omega
  have hload : ∀ (w : MemWidth) (v : UInt64), vm.mem.loadWithCfg p.cfg w v = vm.mem.load w v :=
    fun w v => by simp only [GuestMem.loadWithCfg, hgap, Bool.not_false, ↓reduceIte]
  have hstore : ∀ (w : MemWidth) (v x : UInt64),
      vm.mem.storeWithCfg p.cfg w v x = vm.mem.store w v x :=
    fun w v x => by simp only [GuestMem.storeWithCfg, hgap, Bool.not_false, ↓reduceIte]
  unfold stepInsn
  rw [ite_eq_right hpos, ite_eq_right hge, hi]
  dsimp only
  have hgr : ∀ r : Reg, ({ vm with cu := vm.cu - 1 } : VmState).getReg r = vm.getReg r :=
    fun _ => rfl
  -- register instructions
  have reg : ∀ (d : Reg) (ops : List LOp) (v : UInt64), d.toNat < 11 →
      (∀ o ∈ ops, o.dst = d.toNat ∨ o.dst = 16 ∨ o.dst = 17) →
      run true (s.z i) ops d.toNat = v → ∀ pc,
      LaneRel A (s.ops act ops) n i (nextVm vm (some (d, v)) vm.mem pc) ∧
        laneCu (s.ops act ops) i = laneCu s i := fun d ops v hd hdst hv pc =>
    ops_step h hcu act d hd ops v pc hdst (by rw [ha]; exact hv)
  have mm := h.consts
  cases hstep with
  | @alu64Imm _ op d imm ops hd hsel =>
    have hv := alu64Sel_active p.version op d.toNat (.const (sext32To64 imm)) true ops (s.z i) (by omega) trivial
      mm.toConstsOk hsel
    rw [← readReg_lane h d hd] at hv
    simp only [LSrc.val] at hv
    simp only [hgr, hv]
    obtain ⟨g1, g2⟩ := reg d ops _ hd (alu64Sel_dst _ _ _ _ _ _ hsel) rfl (vm.pc + 1)
    exact ⟨_, rfl, g1, g2, rfl⟩
  | @alu64Reg _ op d r ops hd hr hsel =>
    have hv := alu64Sel_active p.version op d.toNat (.reg r.toNat) false ops (s.z i) (by omega)
      (by change r.toNat < 16; omega) mm.toConstsOk hsel
    simp only [LSrc.val] at hv
    rw [← readReg_lane h d hd, ← readReg_lane h r hr] at hv
    simp only [hgr, hv]
    obtain ⟨g1, g2⟩ := reg d ops _ hd (alu64Sel_dst _ _ _ _ _ _ hsel) rfl (vm.pc + 1)
    exact ⟨_, rfl, g1, g2, rfl⟩
  | @alu32Imm _ op d imm ops hd hsel =>
    have hv := alu32Sel_active p.version op d.toNat (.const (sext32To64 imm)) true ops (s.z i) (by omega) trivial
      mm.toConstsOk hsel
    rw [← readReg_lane h d hd] at hv
    simp only [LSrc.val] at hv
    simp only [hgr, hv]
    obtain ⟨g1, g2⟩ := reg d ops _ hd (alu32Sel_dst _ _ _ _ _ _ hsel) rfl (vm.pc + 1)
    exact ⟨_, rfl, g1, g2, rfl⟩
  | @alu32Reg _ op d r ops hd hr hsel =>
    have hv := alu32Sel_active p.version op d.toNat (.reg r.toNat) false ops (s.z i) (by omega)
      (by change r.toNat < 16; omega) mm.toConstsOk hsel
    simp only [LSrc.val] at hv
    rw [← readReg_lane h d hd, ← readReg_lane h r hr] at hv
    simp only [hgr, hv]
    obtain ⟨g1, g2⟩ := reg d ops _ hd (alu32Sel_dst _ _ _ _ _ _ hsel) rfl (vm.pc + 1)
    exact ⟨_, rfl, g1, g2, rfl⟩
  | @endian _ kind d hd =>
    have hv := endianSel_active kind d.toNat (s.z i) mm.toConstsOk
    rw [← readReg_lane h d hd] at hv
    obtain ⟨g1, g2⟩ := reg d _ _ hd (fun o ho => Or.inl (endianSel_dst _ _ o ho)) hv (vm.pc + 1)
    exact ⟨_, rfl, g1, g2, rfl⟩
  | @lddw _ d imm hd =>
    obtain ⟨g1, g2⟩ := reg d [.mov d.toNat (.const imm) true] imm hd (by simp [LOp.dst])
      (by simp [run, LOp.eval, LSrc.val]) (vm.pc + 2)
    exact ⟨_, rfl, g1, g2, rfl⟩
  | @ldx _ w d b off r o cnt hd hb hok =>
    have hl := load_lane hA h hk hb hok
    have hsel := loadSel_sound w d.toNat ((A.aoff r + o) % 8) cnt (s.z i)
      (s.ar.tile (8 * ((A.aoff r + o) / 8) + i)) (by omega) hok.word mm (act i)
    obtain ⟨g1, g2⟩ := line_load_step h hcu act ha d hd (vm.pc + 1) hsel
    simp only [hgr, hload]
    change vm.mem.load w (vm.getReg b + Int64.toUInt64 (Int64.ofInt off.toInt)) = _ at hl
    rw [hl]
    exact ⟨_, rfl, g1, g2, rfl⟩
  | @ldxDyn _ w d b off r o hw hd hb hok =>
    have hl := load_lane hA h hk hb hok
    have hsel := loadDynSel_sound w d.toNat ((A.aoff r + o) % 8) (s.z i)
      (s.ar.tile (8 * ((A.aoff r + o) / 8) + i)) hw mm (act i)
    obtain ⟨g1, g2⟩ := line_load_step h hcu act ha d hd (vm.pc + 1) hsel
    simp only [hgr, hload]
    change vm.mem.load w (vm.getReg b + Int64.toUInt64 (Int64.ofInt off.toInt)) = _ at hl
    rw [hl]
    exact ⟨_, rfl, g1, g2, rfl⟩
  | @stx _ w b src off r o cnt hb hs hok =>
    have hsel := storeSel_sound w src.toNat ((A.aoff r + o) % 8) cnt (s.z i)
      (s.ar.tile (8 * ((A.aoff r + o) / 8) + i)) (Or.inl (by omega)) hok.word mm (act i)
    obtain ⟨mem', g0, g1, g2⟩ := line_store_step hA h hcu act ha hk hb hok (vm.pc + 1) hsel
    rw [← readReg_lane h src hs] at g0
    simp only [hgr, hstore]
    change vm.mem.store w (vm.getReg b + Int64.toUInt64 (Int64.ofInt off.toInt)) _ = _ at g0
    rw [g0]
    exact ⟨_, rfl, g1, g2, rfl⟩
  | @stxDyn _ w b src off r o hw hb hs hok =>
    have hsel := storeDynSel_sound w src.toNat ((A.aoff r + o) % 8) (s.z i)
      (s.ar.tile (8 * ((A.aoff r + o) / 8) + i)) hw mm (act i)
    obtain ⟨mem', g0, g1, g2⟩ := line_store_step hA h hcu act ha hk hb hok (vm.pc + 1) hsel
    rw [← readReg_lane h src hs] at g0
    simp only [hgr, hstore]
    change vm.mem.store w (vm.getReg b + Int64.toUInt64 (Int64.ofInt off.toInt)) _ = _ at g0
    rw [g0]
    exact ⟨_, rfl, g1, g2, rfl⟩
  | @stImm _ w b off imm r o cnt hb hok =>
    obtain ⟨h1, h1cu, hok1, hsrc⟩ := splat_lane (imm := sext32To64 imm) act h hok
    have hsel := storeSel_sound w zT5 ((A.aoff r + o) % 8) cnt _
      (s.ar.tile (8 * ((A.aoff r + o) / 8) + i)) (Or.inr rfl) hok.word h1.consts (act i)
    obtain ⟨mem', g0, g1, g2⟩ := line_store_step hA h1 (by rw [h1cu]; exact hcu) act ha hk hb (hok1 hb)
      (vm.pc + 1) hsel
    rw [hsrc] at g0
    simp only [hgr, hstore]
    change vm.mem.store w (vm.getReg b + Int64.toUInt64 (Int64.ofInt off.toInt)) _ = _ at g0
    rw [g0]
    exact ⟨_, rfl, g1, g2.trans h1cu, rfl⟩
  | @stImmDyn _ w b off imm r o hw hb hok =>
    obtain ⟨h1, h1cu, hok1, hsrc⟩ := splat_lane (imm := sext32To64 imm) act h hok
    have hsel := storeDynSel_sound w zT5 ((A.aoff r + o) % 8) _
      (s.ar.tile (8 * ((A.aoff r + o) / 8) + i)) hw h1.consts (act i)
    obtain ⟨mem', g0, g1, g2⟩ := line_store_step hA h1 (by rw [h1cu]; exact hcu) act ha hk hb (hok1 hb)
      (vm.pc + 1) hsel
    rw [hsrc] at g0
    simp only [hgr, hstore]
    change vm.mem.store w (vm.getReg b + Int64.toUInt64 (Int64.ofInt off.toInt)) _ = _ at g0
    rw [g0]
    exact ⟨_, rfl, g1, g2.trans h1cu, rfl⟩

/-- A body instruction leaves a lane outside the write mask as it was. -/
theorem bodyStep_keep {ver : Version} {A : ArenaMap} {act : Fin 8 → Bool} {k : LMask} {insn : Insn}
    {s s' : Simd8State} (hstep : BodyStep ver A act k insn s s') {i : Fin 8} (ha : act i = false)
    {n : Nat} {vm : VmState} (h : LaneRel A s n i vm) :
    LaneRel A s' n i vm ∧ laneCu s' i = laneCu s i := by
  have mm := h.consts
  have reg : ∀ (d : Reg) (ops : List LOp), d.toNat < 11 →
      (∀ o ∈ ops, o.dst = d.toNat ∨ o.dst = 16 ∨ o.dst = 17) →
      (∀ r, r < 16 → run false (s.z i) ops r = s.z i r) →
      LaneRel A (s.ops act ops) n i vm ∧ laneCu (s.ops act ops) i = laneCu s i :=
    fun d ops hd hdst hin => ops_keep h act d.toNat ops hdst (by rw [ha]; exact hin) (by omega)
  have ld : ∀ {cnt W : Nat} {ops : List MOp} {d : Nat} {v : UInt64},
      (let s' := runM (act i) cnt (s.z i, s.ar.tile (8 * W + i)) ops;
        s'.2 = s.ar.tile (8 * W + i) ∧ (act i = true → s'.1 d = v) ∧
        ∀ r, r ≠ zT2 → (act i = true → r ≠ d) → s'.1 r = s.z i r) →
      LaneRel A (s.line act cnt W ops) n i vm ∧ laneCu (s.line act cnt W ops) i = laneCu s i :=
    fun hsel => line_keep h act hsel.1 fun r hr =>
      hsel.2.2 r (by have : zT2 = 18 := rfl; omega) (fun h => by rw [ha] at h; cases h)
  have st : ∀ {s1 : Simd8State} {cnt W : Nat} {ops : List MOp} {v : UInt64},
      LaneRel A s1 n i vm →
      (let s' := runM (act i) cnt (s1.z i, s1.ar.tile (8 * W + i)) ops;
        s'.2 = (if act i then v else s1.ar.tile (8 * W + i)) ∧ ∀ r, r < 16 ∨ 21 ≤ r → s'.1 r = s1.z i r) →
      LaneRel A (s1.line act cnt W ops) n i vm ∧ laneCu (s1.line act cnt W ops) i = laneCu s1 i :=
    fun h1 hsel => line_keep h1 act (by rw [hsel.1, ha]; rfl) fun r hr => hsel.2 r (by omega)
  cases hstep with
  | alu64Imm hd hsel =>
    exact reg _ _ hd (alu64Sel_dst _ _ _ _ _ _ hsel) fun r hr => alu64Sel_inactive _ _ _ _ _ _ _ r hr hsel
  | alu64Reg hd _ hsel =>
    exact reg _ _ hd (alu64Sel_dst _ _ _ _ _ _ hsel) fun r hr => alu64Sel_inactive _ _ _ _ _ _ _ r hr hsel
  | alu32Imm hd hsel =>
    exact reg _ _ hd (alu32Sel_dst _ _ _ _ _ _ hsel) fun r hr => alu32Sel_inactive _ _ _ _ _ _ _ r hr hsel
  | alu32Reg hd _ hsel =>
    exact reg _ _ hd (alu32Sel_dst _ _ _ _ _ _ hsel) fun r hr => alu32Sel_inactive _ _ _ _ _ _ _ r hr hsel
  | endian hd =>
    exact reg _ _ hd (fun o ho => Or.inl (endianSel_dst _ _ o ho)) fun r _ => endianSel_inactive _ _ _ r
  | lddw hd => exact reg _ _ hd (by simp [LOp.dst]) fun r _ => rfl
  | ldx hd _ hok => exact ld (loadSel_sound _ _ _ _ _ _ (by omega) hok.word mm _)
  | ldxDyn hw _ _ _ => exact ld (loadDynSel_sound _ _ _ _ _ hw mm _)
  | stx _ hs hok => exact st h (storeSel_sound _ _ _ _ _ _ (Or.inl (by omega)) hok.word mm _)
  | stxDyn hw _ _ _ => exact st h (storeDynSel_sound _ _ _ _ _ hw mm _)
  | stImm _ hok =>
    obtain ⟨h1, h1cu, -, -⟩ := splat_lane act h hok
    obtain ⟨g1, g2⟩ := st h1 (storeSel_sound _ _ _ _ _ _ (Or.inr rfl) hok.word h1.consts _)
    exact ⟨g1, g2.trans h1cu⟩
  | stImmDyn hw _ hok =>
    obtain ⟨h1, h1cu, -, -⟩ := splat_lane act h hok
    obtain ⟨g1, g2⟩ := st h1 (storeDynSel_sound _ _ _ _ _ hw h1.consts _)
    exact ⟨g1, g2.trans h1cu⟩

/-! ## Opmasks -/

/-- The lanes where a predicate holds, as `vpcmpq` and `vptestmq` leave them in an opmask. -/
def maskOf (f : Fin 8 → Bool) : LMask :=
  (BitVec.ofBoolListLE (List.ofFn f)).setWidth 8

@[simp] theorem maskOf_bit (f : Fin 8 → Bool) (i : Fin 8) : (maskOf f).getLsbD i = f i := by
  rw [maskOf, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn]
  simp [i.isLt]

theorem lmask_ext {a b : LMask} (h : ∀ i : Fin 8, a.getLsbD i = b.getLsbD i) : a = b :=
  BitVec.eq_of_getLsbD_eq fun i hi => h ⟨i, hi⟩

theorem lmask_zero {a : LMask} : a = 0#8 ↔ ∀ i : Fin 8, a.getLsbD i = false := by
  refine ⟨fun h i => by rw [h]; exact BitVec.getLsbD_zero, fun h => lmask_ext fun i => ?_⟩
  rw [h i]; exact BitVec.getLsbD_zero.symm

/-- `kandnb k2, meta, kc; kortestb k2, k2`: `ZF` says every lane of `kc` has its tile bit. -/
theorem tileCheck_sound (tileBits kc : LMask) :
    ~~~tileBits &&& kc = 0#8 ↔ ∀ i : Fin 8, kc.getLsbD i = true → tileBits.getLsbD i = true := by
  rw [lmask_zero]
  refine forall_congr' fun i => ?_
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
  simp only [i.isLt, decide_true, Bool.true_and]
  cases tileBits.getLsbD i <;> cases kc.getLsbD i <;> simp

/-- `kortestb k2, k6` with `k6` the lanes not running: `CF` (all ones) says every running lane
    took the branch. -/
theorem allTaken_sound (k2 live : LMask) (h : ∀ i : Fin 8, k2.getLsbD i = true → live.getLsbD i = true) :
    k2 ||| ~~~live = 0xFF#8 ↔ k2 = live := by
  have hff : ∀ i : Fin 8, (0xFF#8).getLsbD i = true := by decide
  constructor
  · intro he
    refine lmask_ext fun i => ?_
    have h1 := congrArg (fun x : LMask => x.getLsbD i) he
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and, hff] at h1
    have h2 := h i
    cases hk : k2.getLsbD i <;> cases hl : live.getLsbD i <;> simp_all
  · intro he
    subst he
    refine lmask_ext fun i => ?_
    rw [BitVec.getLsbD_or, BitVec.getLsbD_not, hff]
    simp [i.isLt]

/-- `kxorb k2, k1, k7; kortestb k2, k2`: `ZF` says the lanes of the block are all the running
    lanes, and the split version hands over to the unified one. -/
theorem rejoin_sound (k1 k7 : LMask) : k1 ^^^ k7 = 0#8 ↔ k1 = k7 := BitVec.xor_eq_zero_iff

/-- The value `vpcompressq` moves to the lowest quadword: that of the lowest lane of `k`. -/
def lowest (k : LMask) (v : Fin 8 → UInt64) : UInt64 :=
  match (List.finRange 8).find? fun i : Fin 8 => k.getLsbD i with
  | some i => v i
  | none => 0

/-- **`uniformBase`.** When no lane of `k` differs from the lowest lane's value, that value, which
    the emitted code goes on with in `rax`, is every lane's. -/
theorem uniformBase_sound (k : LMask) (v : Fin 8 → UInt64)
    (h : maskOf (fun i => v i != lowest k v) &&& k = 0#8) :
    ∀ i : Fin 8, k.getLsbD i = true → v i = lowest k v := by
  intro i hi
  have h1 := lmask_zero.mp h i
  rw [BitVec.getLsbD_and, maskOf_bit, hi, Bool.and_true] at h1
  simpa using h1

/-- The lanes of `kc` without the units for `n` instructions (`vpcmpq` with predicate `lt`). -/
def cuShort (s : Simd8State) (kc : LMask) (n : Nat) : LMask :=
  maskOf (fun i => LCmp.slt.eval (s.z i zCu) n.toUInt64) &&& kc

/-- **The block-entry check.** An empty mask means every lane of the block can pay for all `n`
    instructions. -/
theorem cuShort_sound (s : Simd8State) (kc : LMask) (n : Nat) (hn : n < 2 ^ 62)
    (h : cuShort s kc n = 0#8) (i : Fin 8) (hi : kc.getLsbD i = true) : (n : Int) ≤ laneCu s i := by
  have h1 := lmask_zero.mp h i
  unfold cuShort at h1
  rw [BitVec.getLsbD_and, maskOf_bit, hi, Bool.and_true] at h1
  simp only [LCmp.eval, decide_eq_false_iff_not, Int64.lt_iff_toInt_lt] at h1
  have h2 : (Int64.ofUInt64 n.toUInt64).toInt = n := by
    change (BitVec.ofNat 64 n).toInt = n
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
    omega
  rw [h2] at h1
  change ¬ laneCu s i < n at h1
  omega

/-- The block-entry debit (`vpsubq zmm11 {k}, zmm11, n`). -/
def Simd8State.debit (s : Simd8State) (act : Fin 8 → Bool) (n : Nat) : Simd8State :=
  s.ops act [.bin .sub zCu zCu (.const n.toUInt64) true]

/-- **Metering, lane by lane.** After the debit a lane of the block has `n` instructions prepaid. -/
theorem debit_lane {A : ArenaMap} {s : Simd8State} {i : Fin 8} {vm : VmState} {n : Nat}
    (h : LaneRel A s 0 i vm) (act : Fin 8 → Bool) (ha : act i = true) (hn : n < 2 ^ 62)
    (hcu : (n : Int) ≤ laneCu s i) :
    LaneRel A (s.debit act n) n i vm ∧ 0 ≤ laneCu (s.debit act n) i := by
  have hz : ∀ r, r ≠ zCu → (s.debit act n).z i r = s.z i r := fun r hr =>
    run_other _ _ _ _ fun o ho => by
      rw [List.mem_singleton] at ho; subst ho; exact Ne.symm hr
  have hm : laneCu (s.debit act n) i = laneCu s i - n := by
    have h1 : (s.debit act n).z i zCu = s.z i zCu - n.toUInt64 := by
      simp [Simd8State.debit, Simd8State.ops, run, LOp.eval, LSrc.val, LBin.eval, ha]
    unfold laneCu at hcu ⊢
    rw [h1, UInt64.toBitVec_sub, BitVec.toInt_sub]
    have h2 : (n.toUInt64).toBitVec.toInt = n := by
      change (BitVec.ofNat 64 n).toInt = n
      rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
      omega
    rw [h2]
    have h3 := (s.z i zCu).toBitVec.toInt_lt
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hmet := h.meter
  have e : zCu = 11 := rfl
  refine ⟨⟨h.size, fun r hr => by rw [hz r (by omega)]; exact h.reg r hr, ?_, by rw [hm]; omega,
    h.canon, h.mem⟩, by rw [hm]; omega⟩
  exact ⟨⟨by rw [hz _ (by decide)]; exact h.consts.h63, by rw [hz _ (by decide)]; exact h.consts.hM16,
    by rw [hz _ (by decide)]; exact h.consts.hM32⟩, by rw [hz _ (by decide)]; exact h.consts.hM8⟩

theorem debit_keep {A : ArenaMap} {s : Simd8State} {i : Fin 8} {vm : VmState} {m n : Nat}
    (h : LaneRel A s m i vm) (act : Fin 8 → Bool) (ha : act i = false) :
    LaneRel A (s.debit act n) m i vm := by
  have hz : (s.debit act n).z i = s.z i := by
    simp [Simd8State.debit, Simd8State.ops, run, LOp.eval, ha]
  exact (h.keep (s' := s.debit act n) (fun r _ => by rw [hz]) h.mem).1

/-- The lanes of `k` that take a branch: the preparation runs unmasked, then one masked compare. -/
def takenMask (s : Simd8State) (k : LMask) (sel : JccSel) : LMask :=
  maskOf (fun i => sel.eval (s.z i)) &&& k

/-! ## Blocks -/

/-- The body of a block: `n` instructions from `pc`, all in vector code. -/
inductive BodyRun (p : VerifiedProgram) (A : ArenaMap) (act : Fin 8 → Bool) (k : LMask) :
    Nat → Nat → Simd8State → Nat → Simd8State → Prop where
  | nil {pc s} : BodyRun p A act k pc 0 s pc s
  | cons {pc n insn s s1 pc' s'} (hpc : pc < p.numSlots) (hi : p.insns[pc]! = some insn)
      (hstep : BodyStep p.version A act k insn s s1)
      (hrest : BodyRun p A act k (pc + insn.slots) n s1 pc' s') :
      BodyRun p A act k pc (n + 1) s pc' s'

/-- How a block ends in vector code: the instructions the terminator counts, the state after it,
    the lanes that go to `tgt`, and `tgt` and `fall`, the block heads the lanes continue at. -/
inductive Terminator (p : VerifiedProgram) (k : LMask) :
    Nat → Nat → Simd8State → Simd8State → LMask → Nat → Nat → Prop where
  /-- The next slot is a block head: no instruction, every lane goes on there. -/
  | next {pc s} : Terminator p k pc 0 s s k pc pc
  | ja {pc off s} (hpc : pc < p.numSlots) (hi : p.insns[pc]! = some (.ja off)) :
      Terminator p k pc 1 s s k (jumpTargetPc pc off) (jumpTargetPc pc off)
  | jcc64Imm {pc c d off imm s act} (hpc : pc < p.numSlots) (hd : d.toNat < 11)
      (hi : p.insns[pc]! = some (.jcc64Imm c d off imm)) :
      Terminator p k pc 1 s
        (s.ops act (jccSel true c d.toNat (.const (sext32To64 imm))).prep)
        (takenMask s k (jccSel true c d.toNat (.const (sext32To64 imm)))) (jumpTargetPc pc off) (pc + 1)
  | jcc64Reg {pc c d r off s act} (hpc : pc < p.numSlots) (hd : d.toNat < 11) (hr : r.toNat < 11)
      (hi : p.insns[pc]! = some (.jcc64Reg c d r off)) :
      Terminator p k pc 1 s (s.ops act (jccSel true c d.toNat (.reg r.toNat)).prep)
        (takenMask s k (jccSel true c d.toNat (.reg r.toNat))) (jumpTargetPc pc off) (pc + 1)
  | jcc32Imm {pc c d off imm s act} (hpc : pc < p.numSlots) (hd : d.toNat < 11)
      (hi : p.insns[pc]! = some (.jcc32Imm c d off imm)) :
      Terminator p k pc 1 s
        (s.ops act (jccSel false c d.toNat (.const (sext32To64 imm))).prep)
        (takenMask s k (jccSel false c d.toNat (.const (sext32To64 imm)))) (jumpTargetPc pc off) (pc + 1)
  | jcc32Reg {pc c d r off s act} (hpc : pc < p.numSlots) (hd : d.toNat < 11) (hr : r.toNat < 11)
      (hi : p.insns[pc]! = some (.jcc32Reg c d r off)) :
      Terminator p k pc 1 s (s.ops act (jccSel false c d.toNat (.reg r.toNat)).prep)
        (takenMask s k (jccSel false c d.toNat (.reg r.toNat))) (jumpTargetPc pc off) (pc + 1)

/-- `vm` reaches `vm'` in some number of scalar steps, whatever fuel is left over. -/
def Reaches (p : VerifiedProgram) (sys : SyscallHandler) (vm vm' : VmState) : Prop :=
  ∃ n, ∀ m, runFuel p sys (n + m) vm = runFuel p sys m vm'

theorem Reaches.refl (p : VerifiedProgram) (sys : SyscallHandler) (vm : VmState) :
    Reaches p sys vm vm := ⟨0, fun m => by rw [Nat.zero_add]⟩

theorem Reaches.trans {p : VerifiedProgram} {sys : SyscallHandler} {a b c : VmState}
    (h1 : Reaches p sys a b) (h2 : Reaches p sys b c) : Reaches p sys a c := by
  obtain ⟨n1, h1⟩ := h1
  obtain ⟨n2, h2⟩ := h2
  exact ⟨n1 + n2, fun m => by rw [Nat.add_assoc, h1, h2]⟩

theorem Reaches.one {p : VerifiedProgram} {sys : SyscallHandler} {a b : VmState}
    (h : stepInsn p sys a = .cont b) : Reaches p sys a b :=
  ⟨1, fun m => by rw [Nat.add_comm, runFuel, h]⟩

theorem bodyRun_sound (p : VerifiedProgram) (sys : SyscallHandler) (A : ArenaMap) (hA : A.Ok)
    (hgap : p.cfg.enableStackFrameGaps = false) (act : Fin 8 → Bool) (k : LMask)
    {pc n : Nat} {s : Simd8State} {pc' : Nat} {s' : Simd8State}
    (hrun : BodyRun p A act k pc n s pc' s') (i : Fin 8) (hk : k.getLsbD i = true)
    (ha : act i = true) (t : Nat) :
    ∀ vm : VmState, LaneRel A s (n + t) i vm → 0 ≤ laneCu s i → vm.pc = pc →
    ∃ vm', Reaches p sys vm vm' ∧ LaneRel A s' t i vm' ∧ 0 ≤ laneCu s' i ∧ vm'.pc = pc' := by
  induction hrun with
  | nil => intro vm h hcu hpc; exact ⟨vm, .refl _ _ _, by rwa [Nat.zero_add] at h, hcu, hpc⟩
  | @cons pc n insn s s1 pc' s' hpc hi hstep _ ih =>
    intro vm h hcu hvpc
    subst hvpc
    rw [show n + 1 + t = (n + t) + 1 by omega] at h
    obtain ⟨vm1, h1, h2, h3, h4⟩ :=
      bodyStep_sound p sys A hA hgap act k insn s s1 hstep i hk ha (n + t) vm h hcu hpc hi
    obtain ⟨vm', g1, g2, g3, g4⟩ := ih vm1 h2 (by rw [h3]; exact hcu) h4
    exact ⟨vm', (Reaches.one h1).trans g1, g2, g3, g4⟩

theorem bodyRun_keep {p : VerifiedProgram} {A : ArenaMap} {act : Fin 8 → Bool} {k : LMask}
    {pc n : Nat} {s : Simd8State} {pc' : Nat} {s' : Simd8State}
    (hrun : BodyRun p A act k pc n s pc' s') {i : Fin 8} (ha : act i = false) {m : Nat}
    {vm : VmState} (h : LaneRel A s m i vm) : LaneRel A s' m i vm := by
  induction hrun with
  | nil => exact h
  | cons _ _ hstep _ ih => exact ih (bodyStep_keep hstep ha h).1

/-- The preparation of a compare disturbs no lane. -/
theorem prep_keep {A : ArenaMap} {s : Simd8State} {n : Nat} {i : Fin 8} {vm : VmState}
    (h : LaneRel A s n i vm) (act : Fin 8 → Bool) (is64 : Bool) (c : JmpCond) (d : Nat)
    (rhs : LSrc) : LaneRel A (s.ops act (jccSel is64 c d rhs).prep) n i vm :=
  (ops_keep h act 0 _ (fun o ho => Or.inr (jccSel_dst _ _ _ _ o ho))
    (fun r hr => jccSel_prep_frame _ _ _ _ _ _ r hr) (by omega)).1

/-- **A terminator sends each lane where its machine goes.** -/
theorem terminator_sound (p : VerifiedProgram) (sys : SyscallHandler) (A : ArenaMap) (k : LMask)
    {pc t : Nat} {s s' : Simd8State} {k2 : LMask} {tgt fall : Nat}
    (hterm : Terminator p k pc t s s' k2 tgt fall) (i : Fin 8) (hk : k.getLsbD i = true)
    (vm : VmState) (h : LaneRel A s t i vm) (hcu : 0 ≤ laneCu s i) (hpc : vm.pc = pc) :
    ∃ vm', Reaches p sys vm vm' ∧ LaneRel A s' 0 i vm' ∧
      vm'.pc = if k2.getLsbD i then tgt else fall := by
  have jump : ∀ (s1 : Simd8State) (tgt : Nat), LaneRel A s1 1 i vm → 0 ≤ laneCu s1 i →
      LaneRel A s1 0 i { vm with cu := vm.cu - 1, pc := tgt } := fun s1 tgt h1 h2 =>
    (h1.step h2 none vm.mem tgt (fun _ _ he => by cases he) (fun _ _ _ => rfl)
      (fun _ _ he => by cases he) h1.canon h1.mem).1
  have hpos : t = 1 → ¬ vm.cu ≤ 0 := fun ht hle => by
    have h1 := Int64.le_iff_toInt_le.mp hle
    have h0 : (0 : Int64).toInt = 0 := by decide
    have := h.meter
    subst ht; omega
  have bit : ∀ sel : JccSel, (takenMask s k sel).getLsbD i = sel.eval (s.z i) := fun sel => by
    unfold takenMask; rw [BitVec.getLsbD_and, maskOf_bit, hk, Bool.and_true]
  have cuk : ∀ (act : Fin 8 → Bool) (is64 : Bool) (c : JmpCond) (d : Nat) (rhs : LSrc),
      laneCu (s.ops act (jccSel is64 c d rhs).prep) i = laneCu s i := fun act is64 c d rhs =>
    (ops_keep h act 0 _ (fun o ho => Or.inr (jccSel_dst is64 c d rhs o ho))
      (fun r hr => jccSel_prep_frame _ _ _ _ _ _ r hr) (by omega)).2
  cases hterm with
  | next => exact ⟨vm, .refl _ _ _, h, by simp [hpc]⟩
  | ja hlt hi =>
    rename_i off
    subst hpc
    refine ⟨_, Reaches.one ?_, jump s (jumpTargetPc vm.pc off) h hcu, by simp⟩
    unfold stepInsn
    rw [ite_eq_right (hpos rfl), ite_eq_right (by omega), hi]
  | @jcc64Imm c d off imm _ act hlt hd hi =>
    subst hpc
    have hev := jccSel_eval64 c d.toNat (.const (sext32To64 imm)) (s.z i)
    rw [← readReg_lane h d hd] at hev
    refine ⟨_, Reaches.one ?_, jump _ (if evalJcc64 c (vm.getReg d) (sext32To64 imm) then
      jumpTargetPc vm.pc off else vm.pc + 1) (prep_keep h act _ _ _ _) (by rw [cuk]; exact hcu), ?_⟩
    · unfold stepInsn
      rw [ite_eq_right (hpos rfl), ite_eq_right (by omega), hi]; rfl
    · rw [bit, hev]; rfl
  | @jcc64Reg c d r off _ act hlt hd hr hi =>
    subst hpc
    have hev := jccSel_eval64 c d.toNat (.reg r.toNat) (s.z i)
    simp only [LSrc.val] at hev
    rw [← readReg_lane h d hd, ← readReg_lane h r hr] at hev
    refine ⟨_, Reaches.one ?_, jump _ (if evalJcc64 c (vm.getReg d) (vm.getReg r) then
      jumpTargetPc vm.pc off else vm.pc + 1) (prep_keep h act _ _ _ _) (by rw [cuk]; exact hcu), ?_⟩
    · unfold stepInsn
      rw [ite_eq_right (hpos rfl), ite_eq_right (by omega), hi]; rfl
    · rw [bit, hev]
  | @jcc32Imm c d off imm _ act hlt hd hi =>
    subst hpc
    have hev := jccSel_eval32 c d.toNat (.const (sext32To64 imm)) (s.z i) (by omega) trivial
    rw [← readReg_lane h d hd] at hev
    refine ⟨_, Reaches.one ?_, jump _ (if evalJcc32 c (vm.getReg d) (sext32To64 imm) then
      jumpTargetPc vm.pc off else vm.pc + 1) (prep_keep h act _ _ _ _) (by rw [cuk]; exact hcu), ?_⟩
    · unfold stepInsn
      rw [ite_eq_right (hpos rfl), ite_eq_right (by omega), hi]; rfl
    · rw [bit, hev]; rfl
  | @jcc32Reg c d r off _ act hlt hd hr hi =>
    subst hpc
    have hev := jccSel_eval32 c d.toNat (.reg r.toNat) (s.z i) (by omega)
      (by change r.toNat < 16; omega)
    simp only [LSrc.val] at hev
    rw [← readReg_lane h d hd, ← readReg_lane h r hr] at hev
    refine ⟨_, Reaches.one ?_, jump _ (if evalJcc32 c (vm.getReg d) (vm.getReg r) then
      jumpTargetPc vm.pc off else vm.pc + 1) (prep_keep h act _ _ _ _) (by rw [cuk]; exact hcu), ?_⟩
    · unfold stepInsn
      rw [ite_eq_right (hpos rfl), ite_eq_right (by omega), hi]; rfl
    · rw [bit, hev]

theorem terminator_keep {p : VerifiedProgram} {A : ArenaMap} {k : LMask}
    {pc t : Nat} {s s' : Simd8State} {k2 : LMask} {tgt fall : Nat}
    (hterm : Terminator p k pc t s s' k2 tgt fall) {i : Fin 8} {vm : VmState}
    (h : LaneRel A s 0 i vm) : LaneRel A s' 0 i vm := by
  cases hterm <;> first | exact h | exact prep_keep h _ _ _ _ _

/-- Every lane a terminator sends to `tgt` is a lane of the block. -/
theorem terminator_sub {p : VerifiedProgram} {k : LMask}
    {pc t : Nat} {s s' : Simd8State} {k2 : LMask} {tgt fall : Nat}
    (hterm : Terminator p k pc t s s' k2 tgt fall) (i : Fin 8) (h : k2.getLsbD i = true) :
    k.getLsbD i = true := by
  cases hterm <;> first
    | exact h
    | (unfold takenMask at h; rw [BitVec.getLsbD_and, Bool.and_eq_true] at h; exact h.2)

/-! ## Split, rejoin, and whole runs -/

/-- The machine between blocks: vector state, the lanes waiting at each block head (the pending
    table; in unified mode one entry holds all running lanes), and the running lanes (`k7`). -/
structure SimdBatch8 where
  s : Simd8State
  pend : Nat → LMask
  live : LMask

/-- **The batch invariant.** Every running lane waits at the head its machine's pc names, and
    nowhere else, and holds its machine; only running lanes wait. -/
structure BatchRel (A : ArenaMap) (c : SimdBatch8) (vm : Fin 8 → VmState) : Prop where
  lane : ∀ i : Fin 8, c.live.getLsbD i = true → LaneRel A c.s 0 i (vm i)
  waits : ∀ (i : Fin 8) (pc : Nat), c.live.getLsbD i = true →
    ((c.pend pc).getLsbD i = true ↔ (vm i).pc = pc)
  sub : ∀ (i : Fin 8) (pc : Nat), (c.pend pc).getLsbD i = true → c.live.getLsbD i = true

/-- The pending table after a block: its own entry is taken out, then each successor's lanes are
    added. -/
def pendNext (pend : Nat → LMask) (pc0 tgt fall : Nat) (k k2 : LMask) : Nat → LMask := fun pc =>
  (if pc = pc0 then 0#8 else pend pc) ||| (if pc = tgt then k2 else 0#8) |||
    (if pc = fall then ~~~k2 &&& k else 0#8)

/-- **One block in vector code**, in either version. `act` is the write mask: in the split version
    exactly the lanes of the block, in the unified one every lane, which is allowed because then
    no running lane is elsewhere. The block is charged for all its instructions on entry, after
    the check that every lane of it can pay. -/
inductive NativeBlock (p : VerifiedProgram) (A : ArenaMap) : SimdBatch8 → SimdBatch8 → Prop where
  | mk {c : SimdBatch8} {pc0 n t pc1 : Nat} {act : Fin 8 → Bool} {s2 s3 : Simd8State} {k2 : LMask}
      {tgt fall : Nat}
      (hin : ∀ i : Fin 8, (c.pend pc0).getLsbD i = true → act i = true)
      (hout : ∀ i : Fin 8, c.live.getLsbD i = true → (c.pend pc0).getLsbD i = false → act i = false)
      (hn : n + t < 2 ^ 62) (hcu : cuShort c.s (c.pend pc0) (n + t) = 0#8)
      (hbody : BodyRun p A act (c.pend pc0) pc0 n (c.s.debit act (n + t)) pc1 s2)
      (hterm : Terminator p (c.pend pc0) pc1 t s2 s3 k2 tgt fall) :
      NativeBlock p A c ⟨s3, pendNext c.pend pc0 tgt fall (c.pend pc0) k2, c.live⟩

/-- **A native block advances eight machines.** Each running lane's machine makes the scalar steps
    of the block if the lane is in it and none otherwise, and the batch invariant holds for the
    resulting machines: lanes that disagree on the branch are split over the two successors, and
    lanes that arrive where others wait join them. -/
theorem native_block_sound (p : VerifiedProgram) (sys : SyscallHandler) (A : ArenaMap) (hA : A.Ok)
    (hgap : p.cfg.enableStackFrameGaps = false) {c c' : SimdBatch8} (hstep : NativeBlock p A c c')
    (vm : Fin 8 → VmState) (h : BatchRel A c vm) :
    ∃ vm' : Fin 8 → VmState, BatchRel A c' vm' ∧
      ∀ i : Fin 8, c.live.getLsbD i = true → Reaches p sys (vm i) (vm' i) := by
  cases hstep with
  | @mk pc0 n t pc1 act s2 s3 k2 tgt fall hin hout hn hcu hbody hterm =>
    have key : ∀ i : Fin 8, ∃ w : VmState, c.live.getLsbD i = true →
        Reaches p sys (vm i) w ∧ LaneRel A s3 0 i w ∧
        ((c.pend pc0).getLsbD i = true → w.pc = if k2.getLsbD i then tgt else fall) ∧
        ((c.pend pc0).getLsbD i = false → w.pc = (vm i).pc) := by
      intro i
      by_cases hl : c.live.getLsbD i = true
      · have hr := h.lane i hl
        cases hk : (c.pend pc0).getLsbD i with
        | true =>
          have ha := hin i hk
          have hpc := (h.waits i pc0 hl).mp hk
          have hfund := cuShort_sound c.s _ _ hn hcu i hk
          obtain ⟨d1, d2⟩ := debit_lane hr act ha hn hfund
          obtain ⟨v1, g1, g2, g3, g4⟩ :=
            bodyRun_sound p sys A hA hgap act _ hbody i hk ha t (vm i) d1 d2 hpc
          obtain ⟨v2, e1, e2, e3⟩ := terminator_sound p sys A _ hterm i hk v1 g2 g3 g4
          exact ⟨v2, fun _ => ⟨g1.trans e1, e2, fun _ => e3, fun hf => by cases hf⟩⟩
        | false =>
          have ha := hout i hl hk
          exact ⟨vm i, fun _ => ⟨.refl _ _ _,
            terminator_keep hterm (bodyRun_keep hbody ha (debit_keep hr act ha)),
            fun hf => (by cases hf), fun _ => rfl⟩⟩
      · exact ⟨vm i, fun hf => absurd hf hl⟩
    refine ⟨fun i => (key i).choose, ⟨fun i hl => ((key i).choose_spec hl).2.1, fun i pc hl => ?_,
      fun i pc hp => ?_⟩, fun i hl => ((key i).choose_spec hl).1⟩
    · obtain ⟨-, -, h1, h2⟩ := (key i).choose_spec hl
      generalize (key i).choose = w at *
      have hsub := terminator_sub hterm i
      have hw := h.waits i pc hl
      have hw0 := h.waits i pc0 hl
      simp only [pendNext, BitVec.getLsbD_or]
      cases hk : (c.pend pc0).getLsbD i with
      | true =>
        have hpc0 := hw0.mp hk
        rw [h1 hk]
        have hother : pc ≠ pc0 → (c.pend pc).getLsbD i = false := fun hne => by
          cases hb : (c.pend pc).getLsbD i with
          | false => rfl
          | true => exact absurd ((hw.mp hb).symm.trans hpc0) hne
        have e1 : (if pc = pc0 then 0#8 else c.pend pc).getLsbD i = false := by
          split
          · exact BitVec.getLsbD_zero
          · rename_i hne; exact hother hne
        rw [e1]
        cases hk2 : k2.getLsbD i with
        | true =>
          have e3 : (if pc = fall then ~~~k2 &&& c.pend pc0 else 0#8).getLsbD i = false := by
            split
            · rw [BitVec.getLsbD_and, BitVec.getLsbD_not, hk2]; simp
            · exact BitVec.getLsbD_zero
          rw [e3]
          simp only [Bool.false_or, Bool.or_false, ↓reduceIte]
          by_cases ht : pc = tgt
          · subst ht; simp [hk2]
          · rw [ite_eq_right ht]
            simp only [BitVec.getLsbD_zero, Bool.false_eq_true, false_iff]
            exact fun hc => ht hc.symm
        | false =>
          have e2 : (if pc = tgt then k2 else 0#8).getLsbD i = false := by
            split
            · exact hk2
            · exact BitVec.getLsbD_zero
          rw [e2]
          simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          by_cases ht : pc = fall
          · subst ht
            rw [ite_eq_left rfl, BitVec.getLsbD_and, BitVec.getLsbD_not, hk2, hk]
            simp [i.isLt]
          · rw [ite_eq_right ht]
            simp only [BitVec.getLsbD_zero, Bool.false_eq_true, false_iff]
            exact fun hc => ht hc.symm
      | false =>
        have hk2 : k2.getLsbD i = false := by
          cases hb : k2.getLsbD i with
          | false => rfl
          | true => rw [hsub hb] at hk; cases hk
        have e2 : (if pc = tgt then k2 else 0#8).getLsbD i = false := by
          split
          · exact hk2
          · exact BitVec.getLsbD_zero
        have e3 : (if pc = fall then ~~~k2 &&& c.pend pc0 else 0#8).getLsbD i = false := by
          split
          · rw [BitVec.getLsbD_and, hk]; simp
          · exact BitVec.getLsbD_zero
        rw [h2 hk, e2, e3, ← hw]
        simp only [Bool.or_false]
        by_cases hp0 : pc = pc0
        · subst hp0; rw [ite_eq_left rfl, hk]; simp
        · rw [ite_eq_right hp0]
    · simp only [pendNext, BitVec.getLsbD_or, Bool.or_eq_true] at hp
      rcases hp with (hp | hp) | hp
      · split at hp
        · rw [BitVec.getLsbD_zero] at hp; cases hp
        · exact h.sub i pc hp
      · split at hp
        · exact h.sub i pc0 (terminator_sub hterm i hp)
        · rw [BitVec.getLsbD_zero] at hp; cases hp
      · split at hp
        · rw [BitVec.getLsbD_and, Bool.and_eq_true] at hp; exact h.sub i pc0 hp.2
        · rw [BitVec.getLsbD_zero] at hp; cases hp

/-- Any number of native blocks. -/
inductive NativeRun (p : VerifiedProgram) (A : ArenaMap) : SimdBatch8 → SimdBatch8 → Prop where
  | refl (c) : NativeRun p A c c
  | step {c c1 c2} (h1 : NativeBlock p A c c1) (h2 : NativeRun p A c1 c2) : NativeRun p A c c2

theorem nativeRun_live {p : VerifiedProgram} {A : ArenaMap} {c c' : SimdBatch8}
    (h : NativeRun p A c c') : c'.live = c.live := by
  induction h with
  | refl => rfl
  | step h1 _ ih => rw [ih]; cases h1; rfl

/-- **Eight independent executions.** Whatever sequence of native blocks the dispatcher runs,
    unified or split, each running lane has followed its own `Sbpf.runFuel` trace: there is a
    step count for that lane alone after which its machine is the one the lane now holds. -/
theorem native_run_sound (p : VerifiedProgram) (sys : SyscallHandler) (A : ArenaMap) (hA : A.Ok)
    (hgap : p.cfg.enableStackFrameGaps = false) {c c' : SimdBatch8} (hrun : NativeRun p A c c') :
    ∀ vm : Fin 8 → VmState, BatchRel A c vm →
    ∃ vm' : Fin 8 → VmState, BatchRel A c' vm' ∧ ∀ i : Fin 8, c.live.getLsbD i = true →
      ∃ n, ∀ m, runFuel p sys (n + m) (vm i) = runFuel p sys m (vm' i) := by
  induction hrun with
  | refl c => exact fun vm h => ⟨vm, h, fun i _ => Reaches.refl p sys (vm i)⟩
  | @step c c1 c2 h1 _ ih =>
    intro vm h
    obtain ⟨v1, r1, t1⟩ := native_block_sound p sys A hA hgap h1 vm h
    obtain ⟨v2, r2, t2⟩ := ih v1 r1
    have hlive : c1.live = c.live := by cases h1; rfl
    exact ⟨v2, r2, fun i hi => (t1 i hi).trans (t2 i (by rw [hlive]; exact hi))⟩

/-! ## The hypotheses are met by a concrete batch -/

section Witness

/-- `r0 += 1; if r0 > 4 goto pc 0`. -/
def witnessProg : VerifiedProgram :=
  { (default : VerifiedProgram) with
    version := .v0, numSlots := 2
    insns := #[some (.alu64Imm .add 0 1), some (.jcc64Imm .gt 0 (-2) 4)]
    cfg := { enableStackFrameGaps := false } }

def witnessMem : GuestMem :=
  { rodata := { vaddr := 0x100000000, data := .empty, writable := false }
    stack := { vaddr := 0x200000000, data := .empty, writable := true }
    heap := { vaddr := 0x300000000, data := .empty, writable := true }
    input := { vaddr := 0x400000000, data := .empty, writable := true } }

/-- Lane `i` starts with `r0 = i` and a budget of 100. -/
def witnessVm (i : Fin 8) : VmState :=
  { regs := (Array.replicate 11 0).set! 0 i.val.toUInt64, pc := 0, cu := 100, frames := #[]
    mem := witnessMem }

def witnessMap : ArenaMap :=
  { aoff := fun | .stack => 65536 | .heap => 131072 | .input => 196608 | .rodata => 65536
    span := fun _ => 0 }

def witnessBatch : SimdBatch8 :=
  { s :=
      { z := fun i r => if r = 0 then i.val.toUInt64 else if r = 11 then 100 else if r = z63 then 63
          else if r = zM8 then 0xFF else if r = zM16 then 0xFFFF else if r = zM32 then 0xFFFFFFFF else 0
        ar := { tile := fun _ => 0, present := fun _ => 0, store := fun _ => 0 } }
    pend := fun pc => if pc = 0 then 0xFF#8 else 0#8
    live := 0xFF#8 }

theorem witnessMap_ok : witnessMap.Ok := by
  refine ⟨rfl, fun r => by cases r <;> rfl, fun r => by cases r <;> decide, fun r r' h h1 h2 => ?_⟩
  cases r <;> cases r' <;> first | exact absurd rfl h | exact absurd rfl h1 | exact absurd rfl h2 | decide

theorem witness_rel : BatchRel witnessMap witnessBatch witnessVm := by
  refine ⟨fun i _ => ⟨rfl, ?_, ⟨⟨rfl, rfl, rfl⟩, rfl⟩, ?_, ⟨rfl, rfl, rfl, fun r => by cases r <;> exact Nat.zero_le _⟩,
    ⟨fun t h => ?_, fun t h => ?_⟩⟩, ?_, ?_⟩
  · revert i; decide +kernel
  · revert i; decide +kernel
  · exact absurd h (by simp [witnessBatch])
  · exact absurd h (by simp [witnessBatch])
  · intro i pc _
    simp only [witnessBatch, witnessVm]
    by_cases h : pc = 0
    · subst h; simp; revert i; decide
    · simp [h, Ne.symm h]
  · intro i pc h; clear h; revert i; decide

/-- **All eight lanes run the block and split.** After it, the lanes whose `r0` passed 4 wait at
    pc 0 and the others at pc 2. -/
theorem witness_step : ∃ s', NativeBlock witnessProg witnessMap witnessBatch
    ⟨s', pendNext witnessBatch.pend 0 0 2 0xFF#8 0xF0#8, 0xFF#8⟩ := by
  have hterm := Terminator.jcc64Imm (p := witnessProg) (k := 0xFF#8) (pc := 1) (c := .gt) (d := 0)
    (off := -2) (imm := 4) (act := fun _ => true)
    (s := (witnessBatch.s.debit (fun _ => true) 2).ops (fun _ => true)
      [.bin .add 0 0 (.const (sext32To64 1)) true]) (by decide) (by decide) rfl
  have hk : takenMask ((witnessBatch.s.debit (fun _ => true) 2).ops (fun _ => true)
      [.bin .add 0 0 (.const (sext32To64 1)) true]) 0xFF#8
      (jccSel true .gt (0 : Reg).toNat (.const (sext32To64 4))) = 0xF0#8 := by decide +kernel
  rw [hk] at hterm
  exact ⟨_, NativeBlock.mk (c := witnessBatch) (pc0 := 0) (n := 1) (t := 1) (act := fun _ => true)
    (fun _ _ => rfl) (fun i _ h => by revert i; decide) (by decide) (by decide +kernel)
    (.cons (by decide) rfl (.alu64Imm (by decide) rfl) .nil) hterm⟩

/-- The run theorem applied to it. -/
theorem witness_traces (sys : SyscallHandler) : ∃ c' vm', NativeRun witnessProg witnessMap witnessBatch c' ∧
    BatchRel witnessMap c' vm' ∧ c'.pend 0 = 0xF0#8 ∧ c'.pend 2 = 0x0F#8 ∧
    ∀ i : Fin 8, ∃ n, ∀ m, runFuel witnessProg sys (n + m) (witnessVm i) =
      runFuel witnessProg sys m (vm' i) := by
  obtain ⟨s', h⟩ := witness_step
  obtain ⟨vm', h1, h2⟩ := native_run_sound witnessProg sys witnessMap witnessMap_ok rfl
    (.step h (.refl _)) witnessVm witness_rel
  exact ⟨_, vm', .step h (.refl _), h1, (by decide : pendNext witnessBatch.pend 0 0 2 0xFF#8 0xF0#8 0 = 0xF0#8),
    (by decide : pendNext witnessBatch.pend 0 0 2 0xFF#8 0xF0#8 2 = 0x0F#8), fun i => h2 i (by revert i; decide)⟩

end Witness

#trjitt_verify_axioms ternlog_D8
#trjitt_verify_axioms loadSel_sound
#trjitt_verify_axioms storeSel_sound
#trjitt_verify_axioms loadDynSel_sound
#trjitt_verify_axioms storeDynSel_sound
#trjitt_verify_axioms LaneMem.load
#trjitt_verify_axioms LaneMem.store_sound
#trjitt_verify_axioms frame_in_stack
#trjitt_verify_axioms LaneRel.step
#trjitt_verify_axioms bodyStep_sound
#trjitt_verify_axioms bodyStep_keep
#trjitt_verify_axioms tileCheck_sound
#trjitt_verify_axioms allTaken_sound
#trjitt_verify_axioms rejoin_sound
#trjitt_verify_axioms uniformBase_sound
#trjitt_verify_axioms cuShort_sound
#trjitt_verify_axioms debit_lane
#trjitt_verify_axioms terminator_sound
#trjitt_verify_axioms native_block_sound
#trjitt_verify_axioms native_run_sound
#trjitt_verify_axioms witness_traces

end Trjitt.Backend.Simd8Select
