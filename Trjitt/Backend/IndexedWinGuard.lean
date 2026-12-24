import Trjitt.AxiomGate
import Trjitt.Backend.WindowCap
import Trjitt.Backend.X64EmitOps

/-!
# The region table behind a window check, as arithmetic

The checks of the two backends are in `Arm64IndexedWinGuard` and `X64IndexedWinGuard`.
-/

namespace Trjitt.Backend.IndexedWinGuard

open BitVec
open ZellicX86
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend
open Trjitt.Backend.BitVecBridges
open Trjitt.Backend.X64EmitOps

/-! ## Section 1: Wrapping `BitVec 64` `adj_base` Algebra & 5-Entry Region Table Soundness -/

section AlgebraicCore

/-- Exact `BitVec 64` decomposition into upper 32-bit region tag shifted left by 32 plus
    zero-extended lower 32-bit offset: `((x >>> 32) <<< 32) + zext64(lo32(x)) = x`. -/
theorem bv64_hi32_lo32_decomp (x : BitVec 64) :
    ((x >>> 32) <<< 32) + (x.setWidth 32).setWidth 64 = x := by
  trjitt_bv_arith

/-- **Wrapping `BitVec 64` `adj_base` Ring Identity:**
    For ANY `hostPtr winStart : BitVec 64`, letting `tag := winStart >>> 32` and
    `adjBase := hostPtr - (tag <<< 32)`, we have `winStart + adjBase = hostPtr + lo32(winStart)`
    identically in the `BitVec 64` ring — zero masking/zero-extension of `winStart` required! -/
theorem adj_base_add_exact (hostPtr winStart : BitVec 64) :
    let tag := winStart >>> 32
    let adjBase := hostPtr - (tag <<< 32)
    winStart + adjBase = hostPtr + (winStart.setWidth 32).setWidth 64 := by
  dsimp only
  have hdec := bv64_hi32_lo32_decomp winStart
  have h1 := congrArg (· + (hostPtr - ((winStart >>> 32) <<< 32))) hdec.symm
  rw [h1, BitVec.add_comm ((winStart >>> 32) <<< 32), BitVec.add_assoc,
      BitVec.add_comm ((winStart >>> 32) <<< 32), BitVec.sub_add_cancel, BitVec.add_comm]

/-- Low 32 bits zero-extended to 64 equal `BitVec.ofNat 64 (x.toNat % 2 ^ 32)`. -/
theorem bv64_lo32_eq_ofNat (x : BitVec 64) :
    (x.setWidth 32).setWidth 64 = BitVec.ofNat 64 (x.toNat % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]

/-- `adj_base` addition yields exact `Addr.add hostPtr (winStart.toNat % 2 ^ 32)`. -/
theorem adj_base_add_eq_addr_add (hostPtr winStart : BitVec 64) :
    winStart + (hostPtr - ((winStart >>> 32) <<< 32)) =
      Addr.add hostPtr (winStart.toNat % 2 ^ 32) := by
  rw [adj_base_add_exact, bv64_lo32_eq_ofNat]
  rfl

/-- `canonicalTagVaddr` is defined single-source in `Trjitt.Backend.X64EmitOps`. -/
theorem canonicalTagVaddr_toBitVec (tag : Nat) (ht : tag ≤ 4) :
    (canonicalTagVaddr tag).toBitVec = (BitVec.ofNat 64 tag) <<< 32 := by
  apply BitVec.eq_of_toNat_eq
  have h1 : tag < 2 ^ 64 := by omega
  have hpow : (0x100000000 : Nat) = 2 ^ 32 := by omega
  have h2 : tag * 0x100000000 < 2 ^ 64 := by omega
  simp only [canonicalTagVaddr, UInt64.toBitVec_ofNat', BitVec.toNat_ofNat,
             BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt h1, hpow]

theorem canonicalTagVaddr_toNat (tag : Nat) (ht : tag ≤ 4) :
    (canonicalTagVaddr tag).toNat = tag * 2 ^ 32 := by
  have h : tag * 0x100000000 < 2 ^ 64 := by omega
  have hpow : (0x100000000 : Nat) = 2 ^ 32 := by omega
  simp only [canonicalTagVaddr, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h, hpow]

/-- Map region tag `tag ∈ {0..4}` to the corresponding `MemRegionId` under `ver`. -/
@[inline] def tagToRegion? (ver : Version) (tag : Nat) : Option MemRegionId :=
  match tag with
  | 0 => if ver.lowerRodataVaddr then some .rodata else none
  | 1 => if ver.lowerRodataVaddr then none else some .rodata
  | 2 => some .stack
  | 3 => some .heap
  | 4 => some .input
  | _ => none

/-- Single 16-byte entry `(adjBase, effLen)` in the 5-entry indexed region table. -/
structure RegionTableEntry where
  adjBase : BitVec 64
  effLen  : UInt64
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Specification of entry `tag ∈ {0..4}` in `roTbl` (`writable = false`) or
    `wrTbl` (`writable = true`), populated once in the function prologue.
    Setting `effLen = 0` disables any entry that is:
    - unused (`tag = 1` in v3, `tag = 0` in v0..v2, or `tag > 4`),
    - `.rodata` in `wrTbl` or a non-writable region in `wrTbl`,
    - `stack` when `cfg.enableStackFrameGaps = true` (rare non-`r10` gapped-stack accesses
      route to slow/deopt while `[r10 + off]` uses 1-insn `.fastFrame*`),
    - non-canonical base address (`r.vaddr ≠ tag * 2^32`, e.g. shifted ELF `.rodata`),
    - oversized (`r.data.size > 2^32`) or empty (`r.data.size = 0`, e.g. `direct_mapping`). -/
def mkRegionTableEntry (ver : Version) (cfg : AgaveConfig) (arena : NativeArena)
    (m : GuestMem) (writable : Bool) (tag : Nat) : RegionTableEntry :=
  match tagToRegion? ver tag with
  | none => { adjBase := 0#64, effLen := 0 }
  | some rid =>
    let r := getRegion m rid
    let writeOk := !writable || (r.writable && rid != .rodata)
    let gapOk   := rid != .stack || !cfg.enableStackFrameGaps
    let baseOk  := r.vaddr == canonicalTagVaddr tag
    let sizeOk  := r.data.size ≤ 0x100000000
    if writeOk && gapOk && baseOk && sizeOk then
      { adjBase := arena.regionPtr rid - (canonicalTagVaddr tag).toBitVec
        effLen  := UInt64.ofNat r.data.size }
    else
      { adjBase := 0#64, effLen := 0 }

/-- Every table entry satisfies `effLen ≤ 2^32`. -/
theorem mkRegionTableEntry_effLen_le (ver : Version) (cfg : AgaveConfig) (arena : NativeArena)
    (m : GuestMem) (writable : Bool) (tag : Nat) :
    (mkRegionTableEntry ver cfg arena m writable tag).effLen.toNat ≤ 2 ^ 32 := by
  unfold mkRegionTableEntry
  cases tagToRegion? ver tag with
  | none => simp
  | some rid =>
    dsimp only
    split
    · next h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hsz : (getRegion m rid).data.size ≤ 2 ^ 32 := by
        have hpow : (0x100000000 : Nat) = 2 ^ 32 := by omega
        omega
      dsimp only
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact hsz
    · simp

/-- Canonical 4 GiB virtual address band separation for Solana VM `GuestMem`:
    - `rodata` lies inside `[0, 0x2_0000_0000]` (covers both v3 `0x0` and v0..v2 `0x1_0000_0000`),
    - `stack`  lies inside `[0x2_0000_0000, 0x3_0000_0000]`,
    - `heap`   lies inside `[0x3_0000_0000, 0x4_0000_0000]`,
    - `input`  lies inside `[0x4_0000_0000, 0x5_0000_0000]`. -/
def CanonicalRegionBands (m : GuestMem) : Prop :=
  m.rodata.vaddr.toNat + m.rodata.data.size ≤ 2 * 2 ^ 32 ∧
  2 * 2 ^ 32 ≤ m.stack.vaddr.toNat ∧ m.stack.vaddr.toNat + m.stack.data.size ≤ 3 * 2 ^ 32 ∧
  3 * 2 ^ 32 ≤ m.heap.vaddr.toNat  ∧ m.heap.vaddr.toNat  + m.heap.data.size  ≤ 4 * 2 ^ 32 ∧
  4 * 2 ^ 32 ≤ m.input.vaddr.toNat ∧ m.input.vaddr.toNat + m.input.data.size ≤ 5 * 2 ^ 32

/-- Decision predicate for the 5-entry indexed region table lookup on `(g, winStart)`. -/
def indexedWinHits (ver : Version) (cfg : AgaveConfig) (arena : NativeArena) (m : GuestMem)
    (g : WindowGuardPlan) (winStart : UInt64) : Prop :=
  let tag   := (winStart.toBitVec >>> 32).toNat
  let off32 := (winStart.toBitVec.setWidth 32).toNat
  let entry := mkRegionTableEntry ver cfg arena m g.writable tag
  tag ≤ 4 ∧ g.span.toNat ≤ entry.effLen.toNat ∧ off32 ≤ entry.effLen.toNat - g.span.toNat

/-- Equivalence between `sext32To64 (imm : Int32)` and `sextInt64 imm.toInt`. -/
theorem sext32To64_eq_sextInt64 (imm : Int32) :
    sext32To64 imm = sextInt64 imm.toInt := by
  apply UInt64.eq_of_toBitVec_eq
  change BitVec.signExtend 64 imm.toBitVec = BitVec.ofInt 64 imm.toInt
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt]
  have hlo : -(2 ^ 31 : Int) ≤ imm.toInt := Int32.le_toInt imm
  have hhi : imm.toInt < 2 ^ 31 := Int32.toInt_lt imm
  have hlt : imm.toInt < 2 ^ 63 := by omega
  have hge : -(2 ^ 63 : Int) ≤ imm.toInt := by omega
  symm
  exact Int.bmod_eq_of_le hge hlt

/-- **Core Soundness Theorem of the 5-Entry Indexed Region Table (`indexedTableHit_sound`):**
    Under `CanonicalRegionBands vm.mem` and `0 < g.span.toNat`, whenever the 5-entry indexed table
    check passes (`tag ≤ 4`, `span ≤ eff_len`, `off32 ≤ eff_len - span`), adding `adj_base` to
    `winStart` produces the EXACT host pointer `Addr.add (arena.regionPtr rid) off32` AND
    establishes full `Sbpf.WinValid` + `CheckedWinPtrValid` covering `[minOff, minOff + span)`
    (with gapped v0 stack safely excluded when `cfg.enableStackFrameGaps = true`)! -/
theorem indexedTableHit_sound (ver : Version) (cfg : AgaveConfig) (arena : NativeArena)
    (vm : VmState) (g : WindowGuardPlan)
    (hbands : CanonicalRegionBands vm.mem)
    (hspanPos : 0 < g.span.toNat)
    (hhit : indexedWinHits ver cfg arena vm.mem g (vm.getReg g.baseReg + sext32To64 g.minOff)) :
    let winStart := vm.getReg g.baseReg + sext32To64 g.minOff
    let tag := (winStart.toBitVec >>> 32).toNat
    let entry := mkRegionTableEntry ver cfg arena vm.mem g.writable tag
    CheckedWinPtrValid arena vm g (winStart.toBitVec + entry.adjBase) ∧
    (∃ rid, tagToRegion? ver tag = some rid ∧
      (rid ≠ .stack ∨ cfg.enableStackFrameGaps = false) ∧
      winStart.toBitVec + entry.adjBase = Addr.add (arena.regionPtr rid) (winStart.toNat % 2 ^ 32)) := by
  dsimp only [indexedWinHits] at hhit
  let winStart : UInt64 := vm.getReg g.baseReg + sext32To64 g.minOff
  let tag : Nat := (winStart.toBitVec >>> 32).toNat
  let off32 : Nat := (winStart.toBitVec.setWidth 32).toNat
  let entry : RegionTableEntry := mkRegionTableEntry ver cfg arena vm.mem g.writable tag
  obtain ⟨htagLe, hspanLe, hoffLe⟩ := hhit
  change tag ≤ 4 at htagLe
  change g.span.toNat ≤ entry.effLen.toNat at hspanLe
  change off32 ≤ entry.effLen.toNat - g.span.toNat at hoffLe
  have hoff32_eq : off32 = winStart.toNat % 2 ^ 32 := by
    simp only [off32, BitVec.toNat_setWidth]; rfl
  have htag_eq : tag = winStart.toNat / 2 ^ 32 := by
    simp only [tag, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have hwinStart_nat : winStart.toNat = tag * 2 ^ 32 + off32 := by
    rw [htag_eq, hoff32_eq]; omega
  -- Since `0 < g.span.toNat ≤ entry.effLen.toNat`, entry MUST be enabled (`some rid` + condition true).
  have heffPos : 0 < entry.effLen.toNat := Nat.lt_of_lt_of_le hspanPos hspanLe
  cases hrid : tagToRegion? ver tag with
  | none =>
    have hzero : entry.effLen.toNat = 0 := by
      simp only [entry, mkRegionTableEntry, hrid]; rfl
    omega
  | some rid =>
    let r := getRegion vm.mem rid
    have hen :
        ((!g.writable || (r.writable && rid != .rodata)) &&
         (rid != .stack || !cfg.enableStackFrameGaps) &&
         (r.vaddr == canonicalTagVaddr tag) &&
         decide (r.data.size ≤ 0x100000000)) = true := by
      cases hcond : ((!g.writable || (r.writable && rid != .rodata)) &&
          (rid != .stack || !cfg.enableStackFrameGaps) &&
          (r.vaddr == canonicalTagVaddr tag) &&
          decide (r.data.size ≤ 0x100000000)) with
      | true => rfl
      | false =>
        have hzero : entry.effLen.toNat = 0 := by
          simp only [entry, mkRegionTableEntry, hrid, r, hcond]; rfl
        omega
    have hentry_eq :
        entry = { adjBase := arena.regionPtr rid - (canonicalTagVaddr tag).toBitVec
                  effLen  := UInt64.ofNat r.data.size } := by
      simp only [entry, mkRegionTableEntry, hrid, r, hen, ↓reduceIte]
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
               decide_eq_true_eq] at hen
    obtain ⟨⟨⟨hwriteOk, hgapOk⟩, hvaddrEq⟩, hszLe⟩ := hen
    have hszLe32 : r.data.size ≤ 2 ^ 32 := by omega
    have heffLenNat : entry.effLen.toNat = r.data.size := by
      rw [hentry_eq]; dsimp only
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hspan_bound : off32 + g.span.toNat ≤ r.data.size := by omega
    -- Host pointer ring cancellation: `winStart + adjBase = Addr.add (arena.regionPtr rid) off32`.
    have htagBv : (winStart.toBitVec >>> 32) = BitVec.ofNat 64 tag := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hptr : winStart.toBitVec + entry.adjBase = Addr.add (arena.regionPtr rid) off32 := by
      rw [hentry_eq]; dsimp only
      rw [canonicalTagVaddr_toBitVec tag htagLe, ← htagBv,
          adj_base_add_eq_addr_add, hoff32_eq]
      rfl
    -- `r.offsetOf winStart (UInt64.ofNat g.span.toNat) = some off32`
    have hvaddrNat : r.vaddr.toNat = tag * 2 ^ 32 := by
      rw [hvaddrEq, canonicalTagVaddr_toNat tag htagLe]
    have hgeVaddr : r.vaddr ≤ winStart := by
      show r.vaddr.toNat ≤ winStart.toNat
      omega
    have hsubOff : (winStart - r.vaddr).toNat = off32 := by
      have hbv : (winStart - r.vaddr).toNat = winStart.toNat - r.vaddr.toNat := by
        rw [UInt64.toNat_sub_of_le winStart r.vaddr hgeVaddr]
      omega
    have hspanU64 : (UInt64.ofNat g.span.toNat).toNat = g.span.toNat := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := g.span.toBitVec.isLt; omega)]
    have hoffOf : r.offsetOf winStart (UInt64.ofNat g.span.toNat) = some off32 := by
      unfold MemRegion.offsetOf
      have hge' : winStart ≥ r.vaddr := hgeVaddr
      simp only [hge', ↓reduceIte, hsubOff, hspanU64, hspan_bound]
    -- Rewrite `sextInt64 g.minOff.toInt` to `sext32To64 g.minOff`
    have hwinEq : vm.getReg g.baseReg + sextInt64 g.minOff.toInt = winStart := by
      rw [← sext32To64_eq_sextInt64]
    -- Prove `WinValid`
    obtain ⟨hroHi, hstLo, hstHi, hhpLo, hhpHi, hinLo, hinHi⟩ := hbands
    have hwinEndLe : winStart.toNat + g.span.toNat ≤ (tag + 1) * 2 ^ 32 := by omega
    have hwinValid : WinValid vm {
        region   := rid
        baseReg  := g.baseReg
        baseVal  := vm.getReg g.baseReg
        minOff   := g.minOff.toInt
        span     := g.span.toNat
        hostOff  := off32
        writable := g.writable
      } := by
      unfold WinValid
      dsimp only
      rw [hwinEq]
      refine ⟨rfl, by have := g.span.toBitVec.isLt; rw [UInt64.size]; omega,
              by rw [UInt64.size]; omega,
              hoffOf, ?_, ?_⟩
      · intro hwr
        rcases hwriteOk with hff | ⟨hrw, hneRo⟩
        · rw [hwr] at hff; cases hff
        · refine ⟨hrw, fun h => ?_⟩
          rw [h] at hneRo; cases hneRo
      · cases rid with
        | stack => trivial
        | input =>
          have htag4 : tag = 4 := by
            have : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 := by omega
            rcases this with h | h | h | h | h
            · rw [h] at hrid; simp [tagToRegion?] at hrid
            · rw [h] at hrid; simp [tagToRegion?] at hrid
            · rw [h] at hrid; simp [tagToRegion?] at hrid
            · rw [h] at hrid; simp [tagToRegion?] at hrid
            · exact h
          unfold regionDisjoint; simp only [decide_eq_true_eq]; right; omega
        | heap =>
          have htag3 : tag = 3 := by
            have : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 := by omega
            rcases this with h | h | h | h | h
            · rw [h] at hrid; simp [tagToRegion?] at hrid
            · rw [h] at hrid; simp [tagToRegion?] at hrid
            · rw [h] at hrid; simp [tagToRegion?] at hrid
            · exact h
            · rw [h] at hrid; simp [tagToRegion?] at hrid
          refine ⟨?_, ?_⟩
          · unfold regionDisjoint; simp only [decide_eq_true_eq]; right; omega
          · unfold regionDisjoint; simp only [decide_eq_true_eq]; left; omega
        | rodata =>
          have htag01 : tag ≤ 1 := by
            have : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 := by omega
            rcases this with h | h | h | h | h
            · omega
            · omega
            · rw [h] at hrid; simp [tagToRegion?] at hrid
            · rw [h] at hrid; simp [tagToRegion?] at hrid
            · rw [h] at hrid; simp [tagToRegion?] at hrid
          refine ⟨?_, ?_, ?_⟩
          · unfold regionDisjoint; simp only [decide_eq_true_eq]; left; omega
          · unfold regionDisjoint; simp only [decide_eq_true_eq]; left; omega
          · unfold regionDisjoint; simp only [decide_eq_true_eq]; left; omega
    have hgapOk' : rid ≠ .stack ∨ cfg.enableStackFrameGaps = false := by
      rcases hgapOk with h | h
      · exact Or.inl (fun heq => by rw [heq] at h; cases h)
      · exact Or.inr h
    refine ⟨⟨rid, off32, hptr, hwinValid, hspan_bound⟩, rid, hrid, hgapOk', ?_⟩
    rw [← hoff32_eq]; exact hptr

end AlgebraicCore

#trjitt_verify_axioms bv64_hi32_lo32_decomp
#trjitt_verify_axioms adj_base_add_exact
#trjitt_verify_axioms adj_base_add_eq_addr_add
#trjitt_verify_axioms indexedTableHit_sound

end Trjitt.Backend.IndexedWinGuard
