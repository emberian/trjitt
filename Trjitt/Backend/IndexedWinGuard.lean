import Trjitt.AxiomGate
import Trjitt.Tactics.StepWp
import Trjitt.Backend.Arm64CoreSpecs
import Trjitt.Backend.X64MemCallProofs

/-!
# Prologue-Initialized 5-Entry Indexed Region Table `WinGuard` (`Trjitt.Backend.IndexedWinGuard`)

Eliminates the 4-region linear branch waterfall (`if tag == 4 ... else if tag == 3 ... else if
tag == 2 ... else if tag == 0/1 ...`) from `WindowGuardPlan` hot blocks on BOTH ARMv8-A (`LNSym` /
`stepi_arm64_ext`) and Zen 5 x86-64 (`ZellicX86`), plus certifies that 2-op/3-op `IMUL` in
`X64EmitOps` never modifies `rdx` (`x64Win0`):

1. **Wrapping `BitVec 64` `adj_base` Identity & 5-Entry Indexed Region Table:**
   - Function prologue populates two `5 × 16 B = 80 B` tables `roTbl[0..4]` and `wrTbl[0..4]`
     on the host stack, each entry storing `(adj_base, eff_len)` where
     `adj_base := host_ptr - (tag <<< 32)` and `eff_len ≤ 2^32` (`0` for disabled entries such as
     `.rodata` in `wrTbl`, gapped v0 `stack`, non-canonical `.rodata`, or `len == 0` under
     `direct_mapping`).
   - Exact ring identity (`adj_base_add_exact`): when `winStart = (tag <<< 32) + off32`,
     `winStart + (host_ptr - (tag <<< 32)) = host_ptr + off32` without zero-extending `off32`
     before adding `adj_base`!
   - `indexedTableHit_sound` proves that every fast-path hit establishes full `Sbpf.WinValid` and
     `CheckedWinPtrValid` covering `[minOff, minOff + span)`.
2. **ARMv8-A `emitArm64IndexedWinGuard` + Full `LNSym` WP Proof (`emitArm64IndexedWinGuard_spec`):**
   - Single paired `LDP xTmp1, xTmp3, [xTmp2, #tblOff]` loads `(adj_base, eff_len)` in 1 instruction;
     exact closed-form word measure (`10` words = `40 B` hot path, down from `236 B`).
   - The extended-register compare uses the decoder miss extension in `stepi_arm64_ext`.
3. **Zen 5 x86-64 indexed guard prefix + `ZellicX86` proof (`emitX64IndexedWinGuard_spec`):**
   - The preserving variant uses only `rax` + `wReg` (`rdx` or `rcx`) so sibling window and all 10 guest GPRs are
     untouched (`~49 B` relaxed / `~61 B` Pass-1, down from `295 B`), using 2-byte `cmp wReg_32, eax`
     (`off32 ≤ eff_len - span`) without modifying `wReg`!
   - The first probe in each slice uses `emitX64DeadSiblingGuard_spec` and holds the entry pointer in the sibling.
   - Supports both leaf mode (`[rsp + rax + tblOff]`) and internal-call mode (`[entry_rsp + ...]`).
   - Proved universally across ALL `QuietOracle`s (`∀ o, QuietOracle o`).
4. **Non-`rdx`-Clobbering 2-op/3-op `IMUL` (`x64EmitAlu_mul_preserves_rdx`):**
   - Proves directly on `X64EmitOps.emitX64Alu{64,32}{Imm,Reg}` for `op = .mul` that 2-op/3-op
     `IMUL` never modifies `rdx` (`x64Win0`) or `rcx` (`x64Win1`) across ALL `QuietOracle`s!
-/

namespace Trjitt.Backend.IndexedWinGuard

open BitVec
open ZellicX86 ZellicX86.Decode
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics
open Trjitt.Tactics.LnsymSim
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Tactics.FrameSpec
open Trjitt.Tactics.StepWp
open Trjitt.Emit.Arm64Encoder
open Trjitt.Emit.Arm64Stepper
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Emit.X64Encoder
open Trjitt.Emit.X64Step
open Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend
open Trjitt.Backend.BitVecBridges
open Trjitt.Backend.Arm64IsaLemmas
open Trjitt.Backend.Arm64Emit
open Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64CoreSpecs
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs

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

/-- Validated host window pointer invariant bridging indexed `WinGuard` fast-path hits directly
    to `Sbpf.WinValid` and 1-instruction `fastWinLoad`/`fastWinStore` proofs. -/
def CheckedWinPtrValid (arena : NativeArena) (vm : VmState) (g : WindowGuardPlan)
    (hostPtr : BitVec 64) : Prop :=
  ∃ (rid : MemRegionId) (hostOff : Nat),
    hostPtr = Addr.add (arena.regionPtr rid) hostOff ∧
    WinValid vm {
      region   := rid
      baseReg  := g.baseReg
      baseVal  := vm.getReg g.baseReg
      minOff   := g.minOff.toInt
      span     := g.span.toNat
      hostOff  := hostOff
      writable := g.writable
    } ∧
    hostOff + g.span.toNat ≤ (getRegion vm.mem rid).data.size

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

/-! ## Section 2: ARMv8-A Prologue-Initialized 5-Entry Indexed `WinGuard` + Full `LNSym` WP Proof -/

section Arm64IndexedWinGuard

/-! ### 2.1–2.2 Single-Source ARMv8-A Emitters (`Trjitt.Backend.Arm64EmitCore`)
    `arm64RegionTableBytes`, `arm64RegionTablesTotalBytes`, `emitArm64InitRegionSlot`,
    `emitArm64InitRegionTables`, `measureArm64SubSpanWords`, `emitArm64SubSpanFlagsToBuf`,
    `emitArm64SubSpanFlagsToBuf_size`, `measureArm64IndexedWinGuardWords`,
    `emitArm64IndexedWinGuard`, and `emitArm64IndexedWinGuard_size` are defined single-source in
    `Trjitt.Backend.Arm64EmitCore` and consumed directly by `Trjitt.Backend.Arm64Emit`. -/

/-! ### 2.3 Elementary ARMv8-A `stepi_arm64_ext` Specs for `LSR`, Shifted `ADD`, & `SUBS #imm12` -/

/-- 1-step `Arm64StepSpec` for `LSR Xd, Xn, #sh` (`UBFM Xd, Xn, #sh, #63`). -/
theorem stepSpec_lsrImm64 (zones : ZoneMap) (addr : BitVec 64)
    (rd rn : BitVec 5) (sh : BitVec 6) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeLsrImm64 rd rn sh))
      (fun s s' => r .PC s' = addr + 4#64 ∧ r (.GPR rd) s' = r (.GPR rn) s >>> sh.toNat) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeUbfm64 rd rn sh 63#6)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_encodeLsrImm64 s addr rd rn sh h_rd h_rn herr hpc hf]
    refine ⟨arm64Frame_w_pc_w_gpr zones rd h_rd _ _ herr, r_of_w_same, ?_⟩
    rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]

/-- 1-step `Arm64StepSpec` for `ADD Xd, Xn, Xm, LSL #imm6` (`rd, rn, rm ≠ 31#5`). -/
theorem stepSpec_addReg64Lsl (zones : ZoneMap) (addr : BitVec 64)
    (rd rn rm : BitVec 5) (imm6 : BitVec 6)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeAddReg64 rd rn rm 0#2 imm6))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        r (.GPR rd) s' = r (.GPR rn) s + (r (.GPR rm) s <<< imm6.toNat)) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeAddReg64 rd rn rm 0#2 imm6)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_encodeAddReg64Lsl s addr rd rn rm imm6 h_rd h_rn h_rm herr hpc hf]
    refine ⟨arm64Frame_w_gpr_w_pc zones rd h_rd _ _ herr, ?_, r_of_w_same⟩
    rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]

/-- Pure-kernel `LNSym.stepi` execution of `SUBS Xd, Xn, #imm12, LSL #12` (`sh = 1#1`). -/
theorem stepi_encodeSubsImm64_sh1 (s : ArmState) (addr : BitVec 64)
    (rd rn : BitVec 5) (imm12 : BitVec 12) (h_rd : rd ≠ 31#5)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeSubsImm64 rd rn imm12 1#1)) :
    let imm64 : BitVec 64 := (BitVec.zeroExtend 64 imm12) <<< 12
    stepi s =
      w (.GPR rd) (r (.GPR rn) s - imm64)
        (write_pstate (AddWithCarry (r (.GPR rn) s) (~~~imm64) 1#1).snd
          (w .PC (addr + 4#64) s)) := by
  dsimp only
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ h_err h_pc h_fetch
        (decode_encodeSubsImm64 rd rn imm12 1#1)]
  dsimp only [exec_inst, DPI.exec_add_sub_imm]
  have hsh1 : BitVec.zeroExtend (if (1#1 : BitVec 1) = 1#1 then 64 else 32) ((0#52 ++ imm12) <<< 12) =
      (BitVec.zeroExtend 64 imm12) <<< 12 := by
    show BitVec.zeroExtend 64 ((0#52 ++ imm12) <<< 12) = (BitVec.zeroExtend 64 imm12) <<< 12
    apply BitVec.eq_of_toNat_eq
    have hlt := imm12.isLt
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
               BitVec.toNat_append, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
    rw [Nat.mod_eq_of_lt (by omega : imm12.toNat < 2 ^ 64),
        Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega : imm12.toNat <<< 12 < 2 ^ (52 + 12)),
        Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega : imm12.toNat <<< 12 < 2 ^ 64)]
  have hnot : BitVec.zeroExtend (if (1#1 : BitVec 1) = 1#1 then 64 else 32) (~~~((0#52 ++ imm12) <<< 12)) =
      ~~~((BitVec.zeroExtend 64 imm12) <<< 12) := by
    show BitVec.zeroExtend 64 (~~~((0#52 ++ imm12) <<< 12)) = ~~~((BitVec.zeroExtend 64 imm12) <<< 12)
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]
    congr 1
  have h1ne0 : ¬ ((1#1 : BitVec 1) = 0#1) := by decide
  have hread : read_gpr (if (1#1 : BitVec 1) = 1#1 then 64 else 32) rn s = r (.GPR rn) s := by
    show read_gpr 64 rn s = r (.GPR rn) s; simp [read_gpr]
  have hwr : ∀ (v : BitVec (if (1#1 : BitVec 1) = 1#1 then 64 else 32)) (st : ArmState),
      write_gpr_zr (if (1#1 : BitVec 1) = 1#1 then 64 else 32) rd v st = w (.GPR rd) v st := by
    intro v st; show write_gpr_zr 64 rd v st = w (.GPR rd) v st; simp [write_gpr_zr, write_gpr, h_rd]
  simp only [h1ne0, h_rd, false_and, ↓reduceIte, hread, hnot, read_pc, write_pc, h_pc, hwr]
  change w (.GPR rd) (AddWithCarry (r (.GPR rn) s) (~~~((BitVec.zeroExtend 64 imm12) <<< 12)) 1#1).fst
    (write_pstate (AddWithCarry (r (.GPR rn) s) (~~~((BitVec.zeroExtend 64 imm12) <<< 12)) 1#1).snd
      (w .PC (addr + 4#64) s)) = _
  rw [fst_AddWithCarry_eq_sub_neg, BitVec.not_not]

/-- Helper: `ConditionHolds Cond.cc` on `SUBS` flags equals `decide (a.toNat < b.toNat)`. -/
private theorem condHolds_cc_of_sub_pstate (a b : BitVec 64) (s0 : ArmState) (rd : BitVec 5) :
    ConditionHolds Cond.cc (w (.GPR rd) (a - b) (write_pstate (AddWithCarry a (~~~b) 1#1).snd s0)) =
      decide (a.toNat < b.toNat) := by
  have hc : read_flag .C (w (.GPR rd) (a - b) (write_pstate (AddWithCarry a (~~~b) 1#1).snd s0)) =
      if b.toNat ≤ a.toNat then 1#1 else 0#1 := by
    rw [read_flag, r_of_w_different (fun h => StateField.noConfusion h)]
    change read_flag .C (write_pstate _ _) = _
    rw [read_flag_C_write_pstate, addWithCarry_sub_carry_flag]
  have h1 : extractLsb' 1 3 Cond.cc = 0b001#3 := by decide
  have h2 : lsb Cond.cc 0 = 1#1 := by decide
  have h3 : Cond.cc ≠ 15#4 := by decide
  simp only [ConditionHolds, h1, h2, h3, ne_eq, not_false_eq_true, _root_.and_self, ↓reduceIte, hc]
  by_cases hlt : a.toNat < b.toNat
  · have hnotle : ¬ (b.toNat ≤ a.toNat) := by omega
    simp [hlt, hnotle]
  · have hle : b.toNat ≤ a.toNat := by omega
    simp [hlt, hle]

/-- 1-step `Arm64StepSpec` for `SUBS Xd, Xn, #imm12 {, LSL #12}` (`sh ∈ {0#1, 1#1}`). -/
theorem stepSpec_subsImm64_sh (zones : ZoneMap) (addr : BitVec 64)
    (rd rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) (h_rd : rd ≠ 31#5) :
    let imm64 : BitVec 64 := if sh = 0#1 then BitVec.zeroExtend 64 imm12 else (BitVec.zeroExtend 64 imm12) <<< 12
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat ||| flagsBit) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeSubsImm64 rd rn imm12 sh))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        r (.GPR rd) s' = r (.GPR rn) s - imm64 ∧
        ConditionHolds Cond.cc s' = decide ((r (.GPR rn) s).toNat < imm64.toNat)) := by
  dsimp only
  refine Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => ?_
  have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeSubsImm64 rd rn imm12 sh)
    ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  by_cases hsh : sh = 0#1
  · subst hsh
    simp only [↓reduceIte] at hf ⊢
    rw [heq, stepi_encodeSubsImm64 s addr rd rn imm12 h_rd herr hpc hf]
    refine ⟨arm64Frame_w_gpr_pstate_pc zones rd h_rd _ _ _ herr, ?_, r_of_w_same, ?_⟩
    · rw [r_of_w_different (fun h => StateField.noConfusion h), r_pc_write_pstate, r_of_w_same]
    · exact condHolds_cc_of_sub_pstate _ _ _ rd
  · have hsh1 : sh = 1#1 := by
      apply BitVec.eq_of_toNat_eq
      have hlt : sh.toNat < 2 := sh.isLt
      have hne : sh.toNat ≠ 0 := fun h => hsh (BitVec.eq_of_toNat_eq h)
      have h1 : (1#1 : BitVec 1).toNat = 1 := rfl
      rw [h1]; omega
    subst hsh1
    simp only [show ¬ ((1#1 : BitVec 1) = 0#1) by decide, ↓reduceIte] at hf ⊢
    rw [heq, stepi_encodeSubsImm64_sh1 s addr rd rn imm12 h_rd herr hpc hf]
    refine ⟨arm64Frame_w_gpr_pstate_pc zones rd h_rd _ _ _ herr, ?_, r_of_w_same, ?_⟩
    · rw [r_of_w_different (fun h => StateField.noConfusion h), r_pc_write_pstate, r_of_w_same]
    · exact condHolds_cc_of_sub_pstate _ _ _ rd

/-- `ConditionHolds Cond.cc` is the negation of `ConditionHolds Cond.cs`. -/
theorem condHolds_cc_eq_not_cs (s : ArmState) :
    ConditionHolds Cond.cc s = !ConditionHolds Cond.cs s := by
  have h1 : extractLsb' 1 3 Cond.cc = 0b001#3 := by decide
  have h2 : lsb Cond.cc 0 = 1#1 := by decide
  have h3 : Cond.cc ≠ 15#4 := by decide
  have h4 : extractLsb' 1 3 Cond.cs = 0b001#3 := by decide
  have h5 : ¬ (lsb Cond.cs 0 = 1#1) := by decide
  simp only [ConditionHolds, h1, h2, h3, h4, h5, ne_eq, not_false_eq_true, _root_.and_self, false_and, ↓reduceIte]

/-- `ConditionHolds (cond ^^^ 1#4)` is the negation of `ConditionHolds cond` for `cond ∈ {Cond.hi, Cond.lt}`. -/
theorem condHolds_invert_hi_lt (cond : BitVec 4) (hc : cond = Cond.hi ∨ cond = Cond.lt) (s : ArmState) :
    ConditionHolds (cond ^^^ 1#4) s = !ConditionHolds cond s := by
  rcases hc with rfl | rfl
  · have h1 : Cond.hi ^^^ 1#4 = Cond.ls := by decide
    have ha : extractLsb' 1 3 Cond.hi = 0b100#3 := by decide
    have hb : ¬ (lsb Cond.hi 0 = 1#1) := by decide
    have hc' : extractLsb' 1 3 Cond.ls = 0b100#3 := by decide
    have hd : lsb Cond.ls 0 = 1#1 := by decide
    have he : Cond.ls ≠ 15#4 := by decide
    rw [h1]; simp only [ConditionHolds, ha, hb, hc', hd, he, ne_eq, not_false_eq_true, _root_.and_self, false_and, ↓reduceIte]
  · change ConditionHolds Cond.ge s = !ConditionHolds Cond.lt s
    simp [ConditionHolds, Cond.ge, Cond.lt, show lsb 10#4 0 = 0#1 by decide, show lsb 11#4 0 = 1#1 by decide]

/-! ### 2.4 Prefix bridge for patched images -/

-- This prefix is only a proof witness. Its underlying array contains
-- exactly the bytes preceding the patched instruction.
private def prefixBytes (b : ByteArray) (n : Nat) : ByteArray := ⟨b.data.extract 0 n⟩

private theorem prefixBytes_size (b : ByteArray) (n : Nat) (hn : n ≤ b.size) :
    (prefixBytes b n).size = n := by
  change (b.data.extract 0 n).size = n
  simp [Nat.min_eq_left hn]

private theorem byteArray_get!_extract_zero (b : ByteArray) (n i : Nat)
    (hn : n ≤ b.size) (hi : i < n) :
    (prefixBytes b n).get! i = b.get! i := by
  have h1 : i < (b.data.extract 0 n).size := by
    change i < (prefixBytes b n).size
    rw [prefixBytes_size b n hn]
    exact hi
  have h2 : i < b.data.size := Nat.lt_of_lt_of_le hi hn
  change (b.data.extract 0 n)[i]! = b.data[i]!
  rw [getElem!_pos _ i h1, getElem!_pos _ i h2, Array.getElem_extract]
  simp

/-- Build a fresh `CodeBuf` whose bytes equal `prefixBytes finalBuf (4 * wOff)`, bridging any
    disjoint `SliceAt finalBuf (4 * wOff) slice` directly to `CodeBuf.IsPrefix` for
    `Arm64CoreSpecs` emitters (`emitAddImm64DeltaToBuf_spec`, `emitMovImm64ToBuf_spec`)! -/
private theorem isPrefix_pushBytes_extract {finalBuf : ByteArray} {off : Nat} {slice : List UInt8}
    (hs : CodeBuf.SliceAt finalBuf off slice) :
    CodeBuf.IsPrefix (CodeBuf.pushBytes (prefixBytes finalBuf off) slice) finalBuf := by
  have hoffLe : off ≤ finalBuf.size := by have := hs.1; omega
  have hexSz : (prefixBytes finalBuf off).size = off := by
    exact prefixBytes_size _ _ hoffLe
  refine ⟨by rw [CodeBuf.pushBytes_size, hexSz]; exact hs.1, fun i hi => ?_⟩
  rw [CodeBuf.pushBytes_size, hexSz] at hi
  by_cases hlt : i < off
  · have hpre := CodeBuf.isPrefix_pushBytes (prefixBytes finalBuf off) slice
    rw [hpre.2 i (by rw [hexSz]; exact hlt)]
    exact (byteArray_get!_extract_zero finalBuf off i hoffLe hlt).symm
  · have hk : i - off < slice.length := by omega
    have hsub := CodeBuf.sliceAt_pushBytes (prefixBytes finalBuf off) slice
    rw [hexSz] at hsub
    have h1 := hsub.2 (i - off) hk
    have h2 := hs.2 (i - off) hk
    have hiEq : off + (i - off) = i := by omega
    rw [hiEq] at h1 h2
    exact h2.trans h1.symm

private theorem emitArm64Word_pushBytes (b : CodeBuf) (w : BitVec 32) :
    (b.emitArm64Word w).bytes = CodeBuf.pushBytes b.bytes (CodeBuf.u32LEBytes (UInt32.ofBitVec w)) := by
  rw [CodeBuf.emitArm64Word, CodeBuf.emitU32LE, CodeBuf.appendWord_eq_pushWord]
  rfl

/-- `emitMovImm64ToBuf` appends a `b`-independent byte list. -/
private theorem emitMovImm64ToBuf_pushBytes (rd : BitVec 5) (imm : UInt64) :
    ∃ ws : List UInt8,
      ∀ b' : CodeBuf, (emitMovImm64ToBuf b' rd imm).bytes = CodeBuf.pushBytes b'.bytes ws := by
  unfold emitMovImm64ToBuf; dsimp only
  split
  · exact ⟨_, fun b' => emitArm64Word_pushBytes b' _⟩
  · split
    · exact ⟨_, fun b' => by rw [emitArm64Word_pushBytes, emitArm64Word_pushBytes, CodeBuf.pushBytes_append]⟩
    · split
      · exact ⟨_, fun b' => emitArm64Word_pushBytes b' _⟩
      · split
        · exact ⟨_, fun b' => emitArm64Word_pushBytes b' _⟩
        · split
          · exact ⟨_, fun b' => emitArm64Word_pushBytes b' _⟩
          · let w0 := CodeBuf.u32LEBytes (UInt32.ofBitVec (encodeMovz64 rd (BitVec.ofNat 16 (imm.toNat % 65536)) 0#2))
            let w1 := if BitVec.ofNat 16 ((imm.toNat / 65536) % 65536) == 0#16 then []
                      else CodeBuf.u32LEBytes (UInt32.ofBitVec (encodeMovk64 rd (BitVec.ofNat 16 ((imm.toNat / 65536) % 65536)) 1#2))
            let w2 := if BitVec.ofNat 16 ((imm.toNat / 4294967296) % 65536) == 0#16 then []
                      else CodeBuf.u32LEBytes (UInt32.ofBitVec (encodeMovk64 rd (BitVec.ofNat 16 ((imm.toNat / 4294967296) % 65536)) 2#2))
            let w3 := if BitVec.ofNat 16 ((imm.toNat / 281474976710656) % 65536) == 0#16 then []
                      else CodeBuf.u32LEBytes (UInt32.ofBitVec (encodeMovk64 rd (BitVec.ofNat 16 ((imm.toNat / 281474976710656) % 65536)) 3#2))
            refine ⟨w0 ++ w1 ++ w2 ++ w3, fun b' => ?_⟩
            dsimp only [w0, w1, w2, w3]
            split <;> split <;> split <;>
              simp [emitArm64Word_pushBytes, CodeBuf.pushBytes_append]

/-- `emitAddImm64DeltaToBuf` appends a `b`-independent byte list. -/
private theorem emitAddImm64DeltaToBuf_pushBytes (rd rn : BitVec 5) (delta : Int32) :
    ∃ ws : List UInt8,
      ∀ b' : CodeBuf, (emitAddImm64DeltaToBuf b' rd rn delta).bytes = CodeBuf.pushBytes b'.bytes ws := by
  unfold emitAddImm64DeltaToBuf; dsimp only
  split
  · split
    · exact ⟨[], fun _ => rfl⟩
    · exact ⟨_, fun b' => emitArm64Word_pushBytes b' _⟩
  · split
    · exact ⟨_, fun b' => emitArm64Word_pushBytes b' _⟩
    · split
      · exact ⟨_, fun b' => emitArm64Word_pushBytes b' _⟩
      · obtain ⟨ws1, h1⟩ := emitMovImm64ToBuf_pushBytes xTmp1 (sext32To64 delta)
        exact ⟨ws1 ++ CodeBuf.u32LEBytes (UInt32.ofBitVec (encodeAddReg64 rd rn xTmp1)), fun b' => by
          rw [emitArm64Word_pushBytes, h1, CodeBuf.pushBytes_append]⟩

/-- Lift `emitAddImm64DeltaToBuf_spec` onto ANY patched `finalBuf` containing the emitted slice at
    word index `wOff` (`EmittedAt b (emitAddImm64DeltaToBuf b rd rn delta) finalBuf (4 * wOff)`). -/
theorem emitAddImm64DeltaToBuf_spec_at (zones : ZoneMap) (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (rd rn : BitVec 5) (delta : Int32)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rn_t1 : rn ≠ xTmp1)
    (hem : EmittedAt b (emitAddImm64DeltaToBuf b rd rn delta) finalBuf (4 * wOff)) :
    Arm64StepSpec stepi_arm64_ext zones (measureAddImm64DeltaWords rd rn delta)
      (regBit rd.toNat ||| regBit xTmp1.toNat) 0
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
      (fun s s' => CodeBuf.LoadedArm64 s' base finalBuf ∧
        r .PC s' = wordAddr base (wOff + measureAddImm64DeltaWords rd rn delta) ∧
        r (.GPR rd) s' = r (.GPR rn) s + (sext32To64 delta).toBitVec) := by
  obtain ⟨ws, hws⟩ := emitAddImm64DeltaToBuf_pushBytes rd rn delta
  have hszB : (emitAddImm64DeltaToBuf b rd rn delta).bytes.size - b.bytes.size = ws.length := by
    rw [hws b, CodeBuf.pushBytes_size]; omega
  have hsl : CodeBuf.SliceAt finalBuf (4 * wOff) ws := by
    refine ⟨by rw [← hszB]; exact hem.2.1, fun i hi => ?_⟩
    have h1 := hem.2.2 i (by omega)
    have h2 := (CodeBuf.sliceAt_pushBytes b.bytes ws).2 i hi
    rw [← hws b] at h2
    exact h1.trans h2
  have hoffLe : 4 * wOff ≤ finalBuf.size := by have := hsl.1; omega
  let b0 : CodeBuf := { bytes := prefixBytes finalBuf (4 * wOff), pcOffs := #[] }
  have hsz0 : b0.bytes.size = 4 * wOff := prefixBytes_size _ _ hoffLe
  have hpre0 : CodeBuf.IsPrefix (emitAddImm64DeltaToBuf b0 rd rn delta).bytes finalBuf := by
    rw [hws b0]; exact isPrefix_pushBytes_extract hsl
  exact emitAddImm64DeltaToBuf_spec zones base finalBuf b0 wOff rd rn delta h_rd h_rn h_rn_t1 hsz0 hpre0

/-- Lift `emitMovImm64ToBuf_spec` onto ANY patched `finalBuf` via `EmittedAt`. -/
theorem emitMovImm64ToBuf_spec_at (zones : ZoneMap) (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (rd : BitVec 5) (imm : UInt64) (h_rd : rd ≠ 31#5)
    (hem : EmittedAt b (emitMovImm64ToBuf b rd imm) finalBuf (4 * wOff)) :
    Arm64StepSpec stepi_arm64_ext zones (measureMovImm64Words imm) (regBit rd.toNat) 0
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
      (fun _ s' => CodeBuf.LoadedArm64 s' base finalBuf ∧
        r .PC s' = wordAddr base (wOff + measureMovImm64Words imm) ∧
        r (.GPR rd) s' = imm.toBitVec) := by
  obtain ⟨ws, hws⟩ := emitMovImm64ToBuf_pushBytes rd imm
  have hszB : (emitMovImm64ToBuf b rd imm).bytes.size - b.bytes.size = ws.length := by
    rw [hws b, CodeBuf.pushBytes_size]; omega
  have hsl : CodeBuf.SliceAt finalBuf (4 * wOff) ws := by
    refine ⟨by rw [← hszB]; exact hem.2.1, fun i hi => ?_⟩
    have h1 := hem.2.2 i (by omega)
    have h2 := (CodeBuf.sliceAt_pushBytes b.bytes ws).2 i hi
    rw [← hws b] at h2
    exact h1.trans h2
  have hoffLe : 4 * wOff ≤ finalBuf.size := by have := hsl.1; omega
  let b0 : CodeBuf := { bytes := prefixBytes finalBuf (4 * wOff), pcOffs := #[] }
  have hsz0 : b0.bytes.size = 4 * wOff := prefixBytes_size _ _ hoffLe
  have hpre0 : CodeBuf.IsPrefix (emitMovImm64ToBuf b0 rd imm).bytes finalBuf := by
    rw [hws b0]; exact isPrefix_pushBytes_extract hsl
  exact emitMovImm64ToBuf_spec zones base finalBuf b0 wOff rd imm h_rd hsz0 hpre0

/-- Single-word `fetch_inst` directly from `EmittedAt b (b.emitArm64Word w) finalBuf (4 * wOff)`. -/
theorem fetch_inst_of_emittedAt_word {s : ArmState} {base : BitVec 64} {finalBuf : ByteArray}
    {b : CodeBuf} {w : BitVec 32} {wOff : Nat}
    (hload : CodeBuf.LoadedArm64 s base finalBuf)
    (hem : EmittedAt b (b.emitArm64Word w) finalBuf (4 * wOff)) :
    fetch_inst (wordAddr base wOff) s = some w := by
  have hsz : (b.emitArm64Word w).bytes.size - b.bytes.size = 4 := by simp
  have hsl : CodeBuf.SliceAt finalBuf (4 * wOff) (CodeBuf.wordsToLEBytes [w]) := by
    have hself := CodeBuf.sliceAt_emitU32LE b (UInt32.ofBitVec w)
    refine ⟨by simpa [CodeBuf.wordsToLEBytes, CodeBuf.u32LEBytes, hsz] using hem.2.1, fun i hi => ?_⟩
    have hi4 : i < 4 := by simpa [CodeBuf.wordsToLEBytes, CodeBuf.u32LEBytes] using hi
    have h1 := hem.2.2 i (by omega)
    have h2 := hself.2 i (by simpa [CodeBuf.u32LEBytes] using hi4)
    simpa [CodeBuf.emitArm64Word, CodeBuf.wordsToLEBytes, List.append_nil] using h1.trans h2
  have hprog := CodeBuf.sliceAt_to_programLoadedAt hload hsl
  simpa [wordAddr] using hprog.fetch_zero

/-- Single-source `Arm64StepSpec` directly on `emitArm64SubSpanFlagsToBuf` across ALL 3 branches
    (`span < 4096`, 4 KiB-aligned `span < 16 MiB`, and arbitrary `span : UInt32`). -/
theorem emitArm64SubSpanFlagsToBuf_spec (zones : ZoneMap) (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff : Nat) (span : UInt32)
    (hem : EmittedAt b (emitArm64SubSpanFlagsToBuf b span) finalBuf (4 * wOff)) :
    Arm64StepSpec stepi_arm64_ext zones (measureArm64SubSpanWords span)
      (regBit xTmp2.toNat ||| regBit xTmp3.toNat ||| flagsBit) 0
      (fun s => CodeBuf.LoadedArm64 s base finalBuf ∧ r .PC s = wordAddr base wOff)
      (fun s s' => CodeBuf.LoadedArm64 s' base finalBuf ∧
        r .PC s' = wordAddr base (wOff + measureArm64SubSpanWords span) ∧
        r (.GPR xTmp3) s' = r (.GPR xTmp3) s - span.toUInt64.toBitVec ∧
        ConditionHolds Cond.cc s' = decide ((r (.GPR xTmp3) s).toNat < span.toNat)) := by
  unfold emitArm64SubSpanFlagsToBuf at hem
  unfold measureArm64SubSpanWords
  dsimp only at hem ⊢
  have hsubT3 : (((regBit xTmp3.toNat ||| flagsBit) &&&
      (regBit xTmp2.toNat ||| regBit xTmp3.toNat ||| flagsBit)) ==
      (regBit xTmp3.toNat ||| flagsBit)) = true := by decide
  have hspNat : span.toUInt64.toBitVec.toNat = span.toNat := by
    change span.toUInt64.toNat = span.toNat
    exact UInt32.toNat_toUInt64 span
  by_cases h1 : span.toNat < 4096
  · simp only [h1, ↓reduceIte] at hem ⊢
    have himm : BitVec.zeroExtend 64 (BitVec.ofNat 12 span.toNat) = span.toUInt64.toBitVec := by
      apply BitVec.eq_of_toNat_eq
      rw [hspNat, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hsp := stepSpec_subsImm64_sh zones (wordAddr base wOff) xTmp3 xTmp3
      (BitVec.ofNat 12 span.toNat) 0#1 (by decide)
    simp only [↓reduceIte, himm] at hsp
    refine weakenRegs (hsp.conseq
      (fun s ⟨hl, hpc⟩ => ⟨hpc, fetch_inst_of_emittedAt_word hl hem⟩)
      (fun s s' _ ⟨hl, _⟩ hf ⟨hpc', hval, hcc⟩ =>
        ⟨loadedArm64_of_program_eq hl hf.prog, by rw [hpc', wordAddr_succ], hval,
         by rw [hcc, hspNat]⟩)) hsubT3
  · simp only [h1, ↓reduceIte] at hem ⊢
    by_cases h2 : (span.toNat % 4096 == 0 && decide (span.toNat / 4096 < 4096)) = true
    · simp only [h2, ↓reduceIte] at hem ⊢
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
      have himm : (BitVec.zeroExtend 64 (BitVec.ofNat 12 (span.toNat / 4096))) <<< 12 =
          span.toUInt64.toBitVec := by
        apply BitVec.eq_of_toNat_eq
        rw [hspNat, BitVec.toNat_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : span.toNat / 4096 < 2 ^ 12),
            Nat.mod_eq_of_lt (by omega : span.toNat / 4096 < 2 ^ 64), Nat.shiftLeft_eq]
        have hmul : span.toNat / 4096 * 2 ^ 12 = span.toNat := by omega
        rw [hmul, Nat.mod_eq_of_lt (by omega)]
      have hsp := stepSpec_subsImm64_sh zones (wordAddr base wOff) xTmp3 xTmp3
        (BitVec.ofNat 12 (span.toNat / 4096)) 1#1 (by decide)
      simp only [show ¬ ((1#1 : BitVec 1) = 0#1) by decide, ↓reduceIte, himm] at hsp
      refine weakenRegs (hsp.conseq
        (fun s ⟨hl, hpc⟩ => ⟨hpc, fetch_inst_of_emittedAt_word hl hem⟩)
        (fun s s' _ ⟨hl, _⟩ hf ⟨hpc', hval, hcc⟩ =>
          ⟨loadedArm64_of_program_eq hl hf.prog, by rw [hpc', wordAddr_succ], hval,
           by rw [hcc, hspNat]⟩)) hsubT3
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hem ⊢
      let b1 := emitMovImm64ToBuf b xTmp2 span.toUInt64
      have hsz1 : b1.bytes.size - b.bytes.size = 4 * measureMovImm64Words span.toUInt64 := by
        simp [b1]
      obtain ⟨hem1, hem2⟩ := emittedAt_split (isPrefix_emitMovImm64ToBuf b xTmp2 span.toUInt64).1
        (isPrefix_emitArm64Word b1 _) hem
      rw [hsz1, show 4 * wOff + 4 * measureMovImm64Words span.toUInt64 =
            4 * (wOff + measureMovImm64Words span.toUInt64) by omega] at hem2
      have sp1 := emitMovImm64ToBuf_spec_at zones base finalBuf b wOff xTmp2 span.toUInt64 (by decide) hem1
      have sp2 := (stepSpec_subsReg64 zones (wordAddr base (wOff + measureMovImm64Words span.toUInt64))
          xTmp3 xTmp3 xTmp2 (by decide) (by decide) (by decide)).conseq
        (Pre' := fun s => CodeBuf.LoadedArm64 s base finalBuf ∧
          r .PC s = wordAddr base (wOff + measureMovImm64Words span.toUInt64))
        (Post' := fun s s' => CodeBuf.LoadedArm64 s' base finalBuf ∧
          r .PC s' = wordAddr base (wOff + measureMovImm64Words span.toUInt64 + 1) ∧
          r (.GPR xTmp3) s' = r (.GPR xTmp3) s - r (.GPR xTmp2) s ∧
          ConditionHolds Cond.cs s' = decide (r (.GPR xTmp2) s ≤ r (.GPR xTmp3) s))
        (fun s ⟨hl, hpc⟩ => ⟨hpc, fetch_inst_of_emittedAt_word hl hem2⟩)
        (fun s s' _ ⟨hl, _⟩ hf ⟨hpc', hval, _, hcs⟩ =>
          ⟨loadedArm64_of_program_eq hl hf.prog, by rw [hpc', wordAddr_succ], hval, hcs⟩)
      have hor : (regBit xTmp2.toNat ||| (regBit xTmp3.toNat ||| flagsBit)) =
          (regBit xTmp2.toNat ||| regBit xTmp3.toNat ||| flagsBit) := by decide
      rw [← hor]
      refine Arm64StepSpec.seq sp1 sp2 (fun _ _ _ _ _ h => ⟨h.1, h.2.1⟩) ?_
      intro s s1 s2 _ _ hf1 h1p _ h2p
      obtain ⟨_, _, ht2⟩ := h1p
      obtain ⟨hl2, hpc2, hval2, hcs2⟩ := h2p
      have ht3_1 : r (.GPR xTmp3) s1 = r (.GPR xTmp3) s := hf1.gpr xTmp3 (by decide)
      rw [ht2, ht3_1] at hval2 hcs2
      have hcc2 : ConditionHolds Cond.cc s2 = decide ((r (.GPR xTmp3) s).toNat < span.toNat) := by
        rw [condHolds_cc_eq_not_cs, hcs2]
        by_cases hlt : (r (.GPR xTmp3) s).toNat < span.toNat
        · have hnotle : ¬ (span.toUInt64.toBitVec ≤ r (.GPR xTmp3) s) := by
            rw [BitVec.le_def, hspNat]; omega
          simp only [decide_eq_true hlt, decide_eq_false hnotle]; rfl
        · have hle : span.toUInt64.toBitVec ≤ r (.GPR xTmp3) s := by
            rw [BitVec.le_def, hspNat]; omega
          simp only [decide_eq_false hlt, decide_eq_true hle]; rfl
      exact ⟨hl2, by rw [hpc2, Nat.add_assoc], hval2, hcc2⟩

/-! ### 2.5 Full `LNSym` WP Proof: `emitArm64IndexedWinGuard_spec` -/

/-- Memory predicate asserting that the 5-entry `(adj_base, eff_len)` table for `writable`
    resides at `[x29 + tblOff .. x29 + tblOff + 80)` inside ARMv8-A state `s` (anchored at
    permanent entry frame pointer `x29`, valid across all call depths!). -/
def Arm64IndexedTableLoaded (ver : Version) (cfg : AgaveConfig) (arena : NativeArena)
    (m : GuestMem) (writable : Bool) (tblOff : Nat) (s : ArmState) : Prop :=
  ∀ tag : Nat, tag ≤ 4 →
    let entry := mkRegionTableEntry ver cfg arena m writable tag
    let full := read_mem_bytes 16 (r (.GPR 29#5) s + BitVec.ofNat 64 (tblOff + tag * 16)) s
    (entry.effLen ≠ 0 → BitVec.extractLsb' 0 64 full = entry.adjBase) ∧
    BitVec.extractLsb' 64 64 full = entry.effLen.toBitVec

/-- Preservation of `Arm64IndexedTableLoaded` across any pure (`zoneMod = 0`) `Arm64Frame`
    that does not modify `x29` (`FP`). -/
theorem arm64IndexedTableLoaded_of_frame {ver : Version} {cfg : AgaveConfig} {arena : NativeArena}
    {m : GuestMem} {writable : Bool} {tblOff : Nat} {zones : ZoneMap} {rMod : UInt32}
    {s s' : ArmState} (hf : Arm64Frame zones rMod 0 s s')
    (h29 : ((rMod &&& regBit 29) == 0) = true)
    (htbl : Arm64IndexedTableLoaded ver cfg arena m writable tblOff s) :
    Arm64IndexedTableLoaded ver cfg arena m writable tblOff s' := by
  intro tag htag
  have h := htbl tag htag
  rw [hf.gpr 29#5 h29, read_mem_bytes_eq_of_mem_eq hf.mem_eq_of_pure]
  exact h

/-- Resolved conditional branch placement in a `patchArm64Word`-patched `finalBuf` for
    `emitBcondToTarget b cond missTarget near` at word offset `wOff` targeting word `missW`. -/
def Arm64PatchedBcondAt (finalBuf : ByteArray) (wOff missW : Nat) (cond : BitVec 4) (near : Bool) : Prop :=
  if near then
    CodeBuf.SliceAt finalBuf (4 * wOff)
      (CodeBuf.wordsToLEBytes
        [(patchArm64Word (UInt32.ofBitVec (encodeBcond cond 0#19)) fixupBcond19 (4 * wOff) (4 * missW)).toBitVec]) ∧
    -(2 ^ 18 : Int) ≤ (missW : Int) - (wOff : Int) ∧ (missW : Int) - (wOff : Int) < 2 ^ 18
  else
    CodeBuf.SliceAt finalBuf (4 * wOff) (CodeBuf.wordsToLEBytes [encodeBcond (cond ^^^ 1#4) 2#19]) ∧
    CodeBuf.SliceAt finalBuf (4 * (wOff + 1))
      (CodeBuf.wordsToLEBytes
        [(patchArm64Word (UInt32.ofBitVec (encodeB 0#26)) fixupB26 (4 * (wOff + 1)) (4 * missW)).toBitVec]) ∧
    -(2 ^ 25 : Int) ≤ (missW : Int) - ((wOff + 1 : Nat) : Int) ∧
    (missW : Int) - ((wOff + 1 : Nat) : Int) < 2 ^ 25

/-- Execute a patched `emitBcondToTarget` (`near = true` or `near = false`):
    - If `ConditionHolds cond s = true`: lands on `wordAddr base missW` in `1` (near) or `2` (far) steps!
    - If `ConditionHolds cond s = false`: lands on `wordAddr base (wOff + measureBcondWords near)` in `1` step! -/
theorem arm64PatchedBcond_exec (zones : ZoneMap) (base : BitVec 64) (finalBuf : ByteArray)
    (wOff missW : Nat) (cond : BitVec 4) (hc : cond = Cond.hi ∨ cond = Cond.lt) (near : Bool)
    (s : ArmState)
    (hbr : Arm64PatchedBcondAt finalBuf wOff missW cond near)
    (hload : CodeBuf.LoadedArm64 s base finalBuf)
    (herr : r .ERR s = .None) (hpc : r .PC s = wordAddr base wOff) :
    let k := if ConditionHolds cond s then (if near then 1 else 2) else 1
    Arm64Wp stepi_arm64_ext zones k 0 0
      (fun s' => CodeBuf.LoadedArm64 s' base finalBuf ∧
        r .PC s' = if ConditionHolds cond s then wordAddr base missW
                   else wordAddr base (wOff + measureBcondWords near)) s := by
  have fetchOfSlice : ∀ (st : ArmState) (wo : Nat) (w : BitVec 32),
      CodeBuf.LoadedArm64 st base finalBuf →
      CodeBuf.SliceAt finalBuf (4 * wo) (CodeBuf.wordsToLEBytes [w]) →
      fetch_inst (wordAddr base wo) st = some w := fun st wo w hl hsl => by
    simpa [wordAddr] using (CodeBuf.sliceAt_to_programLoadedAt hl hsl).fetch_zero
  cases near with
  | true =>
    obtain ⟨hsl, hlo, hhi⟩ := hbr
    have hsp := stepSpec_bcond_patched zones base cond wOff missW hlo hhi
    dsimp only [measureBcondWords]
    cases hcond : ConditionHolds cond s with
    | true =>
      simp only [↓reduceIte]
      refine Arm64Wp.of_spec hsp herr ⟨hpc, fetchOfSlice s wOff _ hload hsl⟩ ?_
      intro s' hf hpc'
      exact ⟨loadedArm64_of_program_eq hload hf.prog, by simpa [hcond] using hpc'⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Arm64Wp.of_spec hsp herr ⟨hpc, fetchOfSlice s wOff _ hload hsl⟩ ?_
      intro s' hf hpc'
      exact ⟨loadedArm64_of_program_eq hload hf.prog, by simpa [hcond] using hpc'⟩
  | false =>
    obtain ⟨hsl1, hsl2, hlo, hhi⟩ := hbr
    have hinv : ConditionHolds (cond ^^^ 1#4) s = !ConditionHolds cond s :=
      condHolds_invert_hi_lt cond hc s
    have hsp1 := stepSpec_bcond zones (wordAddr base wOff) (cond ^^^ 1#4) 2#19
    have h2 : wordAddr base wOff + BitVec.signExtend 64 (2#19 ++ 0b00#2) = wordAddr base (wOff + 2) := by
      have h8 : BitVec.signExtend 64 (2#19 ++ 0b00#2) = 8#64 := by decide
      rw [h8, wordAddr, wordAddr, BitVec.add_assoc]
      congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    dsimp only [measureBcondWords]
    cases hcond : ConditionHolds cond s with
    | true =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hinvF : ConditionHolds (cond ^^^ 1#4) s = false := by rw [hinv, hcond]; rfl
      refine Arm64Wp.step_weaken hsp1 herr ⟨hpc, fetchOfSlice s wOff _ hload hsl1⟩
        (k₂ := 1) (m₂ := 0) (z₂ := 0) (by omega) (by decide) (by decide) ?_
      intro s1 hf1 hpc1
      have hl1 := loadedArm64_of_program_eq hload hf1.prog
      have hpc1' : r .PC s1 = wordAddr base (wOff + 1) := by
        simpa [hinvF, wordAddr_succ] using hpc1
      have hsp2 := stepSpec_b_patched zones base (UInt32.ofBitVec (encodeB 0#26)) (wOff + 1) missW hlo hhi
      refine Arm64Wp.of_spec hsp2 hf1.err ⟨hpc1', fetchOfSlice s1 (wOff + 1) _ hl1 hsl2⟩ ?_
      intro s2 hf2 hpc2
      exact ⟨loadedArm64_of_program_eq hl1 hf2.prog, hpc2⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hinvT : ConditionHolds (cond ^^^ 1#4) s = true := by rw [hinv, hcond]; rfl
      refine Arm64Wp.of_spec hsp1 herr ⟨hpc, fetchOfSlice s wOff _ hload hsl1⟩ ?_
      intro s' hf hpc'
      exact ⟨loadedArm64_of_program_eq hload hf.prog, by simp only [hpc', hinvT, ↓reduceIte, h2]⟩

/-- Intermediate `CodeBuf` checkpoints along `emitArm64IndexedWinGuard` (purely for naming the
    exact emitted slices in `Arm64IndexedWinGuardLoaded`). -/
def arm64IdxGuardBufs (b : CodeBuf) (g : WindowGuardPlan) (tblOff : Nat) (missTarget : UInt32)
    (near : Bool) : CodeBuf × CodeBuf × CodeBuf × CodeBuf × CodeBuf × CodeBuf × CodeBuf × CodeBuf × CodeBuf :=
  let wReg := winRegOf g.winSlot
  let b1 := emitAddImm64DeltaToBuf b wReg (gprOf g.baseReg) g.minOff
  let b2 := b1.emitArm64Word (encodeLsrImm64 xTmp1 wReg 32#6)
  let b3 := b2.emitArm64Word (Arm64Emit.encodeCmpImm64 xTmp1 4#12)
  let b4 := emitBcondToTarget b3 Cond.hi missTarget near
  let b5 := b4.emitArm64Word (encodeAddReg64 xTmp2 29#5 xTmp1 0#2 4#6)
  let b6 := b5.emitArm64Word (encodeLdp64Signed xTmp1 xTmp3 xTmp2 (BitVec.ofNat 7 (tblOff / 8)))
  let b7 := emitArm64SubSpanFlagsToBuf b6 g.span
  let b8 := b7.emitArm64Word (encodeCmpUxtw xTmp3 wReg)
  let b9 := emitBcondToTarget b8 Cond.lt missTarget near
  (b1, b2, b3, b4, b5, b6, b7, b8, b9)

/-- Single-source placement of `emitArm64IndexedWinGuard b g tblOff missTarget near` inside a
    patched final ARMv8-A image `finalBuf` starting at word offset `wOff` with both conditional
    exit branches patched to word offset `missW`. -/
structure Arm64IndexedWinGuardLoaded (finalBuf : ByteArray) (b : CodeBuf) (wOff missW : Nat)
    (g : WindowGuardPlan) (tblOff : Nat) (missTarget : UInt32) (near : Bool) : Prop where
  emDelta : EmittedAt b (arm64IdxGuardBufs b g tblOff missTarget near).1 finalBuf (4 * wOff)
  emLsr   : EmittedAt (arm64IdxGuardBufs b g tblOff missTarget near).1
              (arm64IdxGuardBufs b g tblOff missTarget near).2.1
              finalBuf (4 * (wOff + measureAddImm64DeltaWords (winRegOf g.winSlot) (gprOf g.baseReg) g.minOff))
  emCmp4  : EmittedAt (arm64IdxGuardBufs b g tblOff missTarget near).2.1
              (arm64IdxGuardBufs b g tblOff missTarget near).2.2.1
              finalBuf (4 * (wOff + measureAddImm64DeltaWords (winRegOf g.winSlot) (gprOf g.baseReg) g.minOff + 1))
  br1     : Arm64PatchedBcondAt finalBuf (wOff + measureAddImm64DeltaWords (winRegOf g.winSlot) (gprOf g.baseReg) g.minOff + 2) missW Cond.hi near
  emAddSh : EmittedAt (arm64IdxGuardBufs b g tblOff missTarget near).2.2.2.1
              (arm64IdxGuardBufs b g tblOff missTarget near).2.2.2.2.1
              finalBuf (4 * (wOff + measureAddImm64DeltaWords (winRegOf g.winSlot) (gprOf g.baseReg) g.minOff + 2 + measureBcondWords near))
  emLdp   : EmittedAt (arm64IdxGuardBufs b g tblOff missTarget near).2.2.2.2.1
              (arm64IdxGuardBufs b g tblOff missTarget near).2.2.2.2.2.1
              finalBuf (4 * (wOff + measureAddImm64DeltaWords (winRegOf g.winSlot) (gprOf g.baseReg) g.minOff + 3 + measureBcondWords near))
  emSub   : EmittedAt (arm64IdxGuardBufs b g tblOff missTarget near).2.2.2.2.2.1
              (arm64IdxGuardBufs b g tblOff missTarget near).2.2.2.2.2.2.1
              finalBuf (4 * (wOff + measureAddImm64DeltaWords (winRegOf g.winSlot) (gprOf g.baseReg) g.minOff + 4 + measureBcondWords near))
  emCmpR  : EmittedAt (arm64IdxGuardBufs b g tblOff missTarget near).2.2.2.2.2.2.1
              (arm64IdxGuardBufs b g tblOff missTarget near).2.2.2.2.2.2.2.1
              finalBuf (4 * (wOff + measureAddImm64DeltaWords (winRegOf g.winSlot) (gprOf g.baseReg) g.minOff + 4 + measureBcondWords near + measureArm64SubSpanWords g.span))
  br2     : Arm64PatchedBcondAt finalBuf (wOff + measureAddImm64DeltaWords (winRegOf g.winSlot) (gprOf g.baseReg) g.minOff + 5 + measureBcondWords near + measureArm64SubSpanWords g.span) missW Cond.lt near
  emAddW  : EmittedAt (arm64IdxGuardBufs b g tblOff missTarget near).2.2.2.2.2.2.2.2
              ((arm64IdxGuardBufs b g tblOff missTarget near).2.2.2.2.2.2.2.2.emitArm64Word
                (encodeAddReg64 (winRegOf g.winSlot) (winRegOf g.winSlot) xTmp1))
              finalBuf (4 * (wOff + measureAddImm64DeltaWords (winRegOf g.winSlot) (gprOf g.baseReg) g.minOff + 5 + 2 * measureBcondWords near + measureArm64SubSpanWords g.span))


/-- The concrete extended compare uses a non-SP length and either window register. -/
theorem stepSpec_cmpWindow (zones : ZoneMap) (addr : BitVec 64) (slot : UInt8) :
    Arm64StepSpec stepi_arm64_ext zones 1 flagsBit 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeCmpUxtw xTmp3 (winRegOf slot)))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        ConditionHolds Cond.lt s' = decide ((r (.GPR xTmp3) s).toInt <
          (((r (.GPR (winRegOf slot)) s).setWidth 32).setWidth 64).toInt)) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have he : stepi_arm64_ext s =
        write_pstate (AddWithCarry (r (.GPR xTmp3) s)
          (~~~(((r (.GPR (winRegOf slot)) s).setWidth 32).setWidth 64)) 1#1).snd
            (w .PC (addr + 4#64) s) := by
      have hw : winRegOf slot = xWin0 ∨ winRegOf slot = xWin1 := by
        unfold winRegOf; split <;> simp
      rcases hw with h | h <;> rw [h] at hf ⊢ <;>
        simp only [stepi_arm64_ext, read_err, read_pc, herr, hpc, hf] <;> rfl
    rw [he]
    refine ⟨arm64Frame_write_pstate_w_pc zones _ _ herr, ?_, ?_⟩
    · rw [r_pc_write_pstate, r_of_w_same]
    · exact conditionHolds_cmp_eq_evalJcc64 .slt (by decide) _ _ _

theorem signedWindowMiss (len : UInt64) (span : UInt32) (off : BitVec 32)
    (hl : len.toNat ≤ 2 ^ 32) :
    decide ((len.toBitVec - span.toUInt64.toBitVec).toInt < (off.setWidth 64).toInt) =
      decide (len.toNat < span.toNat + off.toNat) := by
  trjitt_bv_arith

#trjitt_verify_axioms stepSpec_cmpWindow
#trjitt_verify_axioms signedWindowMiss

/-- Register footprint of `emitArm64IndexedWinGuard`: modifies ONLY `winRegOf slot`,
    `xTmp1`, `xTmp2`, `xTmp3`, and NZCV — leaving ALL 11 guest GPRs, sibling window reg,
    `xCtx`, `xCu`, `xFrameTop`, `xCallDepth`, `x30`, and `SP` 100% untouched! -/
@[inline] def arm64IndexedWinGuardMask (slot : UInt8) : UInt32 :=
  regBit (winRegOf slot).toNat ||| regBit xTmp1.toNat ||| regBit xTmp2.toNat |||
  regBit xTmp3.toNat ||| flagsBit

/-- Every guest GPR `r0..r10`, `xCu`, `xFrameTop`, `xCtx`, and the sibling window register are
    bitmask-disjoint from `arm64IndexedWinGuardMask`. -/
theorem arm64IndexedWinGuardMask_disj_gprOf {r : UInt8} (hr : r.toNat < 11) (slot : UInt8) :
    ((arm64IndexedWinGuardMask slot &&& regBit (gprOf r).toNat) == 0) = true := by
  unfold arm64IndexedWinGuardMask winRegOf
  split
  · exact forall_reg11_bool
      (P := fun x => ((regBit xWin0.toNat ||| regBit xTmp1.toNat ||| regBit xTmp2.toNat |||
        regBit xTmp3.toNat ||| flagsBit) &&& regBit (gprOf x).toNat) == 0) (by decide) hr
  · exact forall_reg11_bool
      (P := fun x => ((regBit xWin1.toNat ||| regBit xTmp1.toNat ||| regBit xTmp2.toNat |||
        regBit xTmp3.toNat ||| flagsBit) &&& regBit (gprOf x).toNat) == 0) (by decide) hr

theorem arm64IndexedWinGuardMask_disj_xCu (slot : UInt8) :
    ((arm64IndexedWinGuardMask slot &&& regBit xCu.toNat) == 0) = true := by
  unfold arm64IndexedWinGuardMask winRegOf; split <;> decide

theorem arm64IndexedWinGuardMask_disj_xFrameTop (slot : UInt8) :
    ((arm64IndexedWinGuardMask slot &&& regBit xFrameTop.toNat) == 0) = true := by
  unfold arm64IndexedWinGuardMask winRegOf; split <;> decide

theorem arm64IndexedWinGuardMask_disj_xCtx (slot : UInt8) :
    ((arm64IndexedWinGuardMask slot &&& regBit xCtx.toNat) == 0) = true := by
  unfold arm64IndexedWinGuardMask winRegOf; split <;> decide

theorem arm64IndexedWinGuardMask_disj_x29 (slot : UInt8) :
    ((arm64IndexedWinGuardMask slot &&& regBit 29) == 0) = true := by
  unfold arm64IndexedWinGuardMask winRegOf; split <;> decide

theorem arm64IndexedWinGuardMask_disj_sibling (slot : UInt8) :
    ((arm64IndexedWinGuardMask slot &&& regBit (if slot == 0 then xWin1 else xWin0).toNat) == 0) = true := by
  unfold arm64IndexedWinGuardMask winRegOf
  cases h : (slot == 0) <;> simp <;> decide

/-- Preservation of `Arm64RegRel vm` across `arm64IndexedWinGuardMask`. -/
theorem arm64RegRel_of_indexedGuardFrame {zones : ZoneMap} {vm : VmState} {slot : UInt8}
    {s s' : ArmState} (hf : Arm64Frame zones (arm64IndexedWinGuardMask slot) 0 s s')
    (hrel : Arm64RegRel vm s) : Arm64RegRel vm s' := by
  refine ⟨hf.err, hrel.2.1, fun reg => ?_⟩
  have hregU8 : reg.val.toUInt8.toNat = reg.val := by
    simp [Nat.toUInt8, Nat.mod_eq_of_lt (by omega : reg.val < 256)]
  have hd := arm64IndexedWinGuardMask_disj_gprOf (r := reg.val.toUInt8) (by rw [hregU8]; exact reg.isLt) slot
  have hcast : gprOf reg.val.toUInt8 = sbpfGpr reg.val := by
    unfold gprOf; rw [hregU8]
  rw [hcast] at hd
  rw [hf.gpr (sbpfGpr reg.val) hd]
  exact hrel.2.2 reg

/-- Helper: `(a >>> 32) <<< 4 = BitVec.ofNat 64 (tag * 16)` when `tag ≤ 4`. -/
private theorem tag_shl4_eq_mul16 (tag : BitVec 64) (_ht : tag.toNat ≤ 4) :
    tag <<< 4 = BitVec.ofNat 64 (tag.toNat * 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]

/-- **Full `LNSym` / `stepi_arm64_ext` Specification of `emitArm64IndexedWinGuard`:**
    Proves directly on the production ARMv8-A indexed `WinGuard` (zero mirror functions, zero
    4-region branch waterfall) that:
    - On fast-path HIT (`indexedWinHits`): lands at `wOff + measureArm64IndexedWinGuardWords g near`
      with `r (.GPR wReg) s' = host_ptr + off32` and full `CheckedWinPtrValid` (`WinValid` for
      `[minOff, minOff + span)`), while preserving ALL 11 guest GPRs (`Arm64RegRel`), `xCu`,
      `xFrameTop`, `xCtx`, sibling window reg, `SP`, `GuestMemMapped`, and `Arm64IndexedTableLoaded`!
    - On MISS (`¬ indexedWinHits`, i.e., `tag > 4` or `eff_len < span` or `off32 > eff_len - span`):
      branches cleanly to `wordAddr base missW` (`slow_or_deopt`) with `wReg = winStart` and ALL
      guest GPRs, `xCu`, `xFrameTop`, `xCtx`, sibling window reg, `SP`, and `GuestMemMapped` intact! -/
theorem emitArm64IndexedWinGuard_spec (zones : ZoneMap) (ver : Version) (cfg : AgaveConfig)
    (arena : NativeArena) (vm : VmState) (base : BitVec 64) (finalBuf : ByteArray)
    (b : CodeBuf) (wOff missW : Nat) (g : WindowGuardPlan) (tblOff : Nat)
    (missTarget : UInt32) (near : Bool) (s : ArmState)
    (hreg : g.baseReg.toNat < 11)
    (hspanPos : 0 < g.span.toNat)
    (htblOff : tblOff = 0 ∨ tblOff = 80)
    (hbands : CanonicalRegionBands vm.mem)
    (hrel : Arm64RegRel vm s)
    (hmem : GuestMemMapped arena vm.mem s)
    (htbl : Arm64IndexedTableLoaded ver cfg arena vm.mem g.writable tblOff s)
    (hcode : Arm64IndexedWinGuardLoaded finalBuf b wOff missW g tblOff missTarget near)
    (hload : CodeBuf.LoadedArm64 s base finalBuf)
    (hpc : r .PC s = wordAddr base wOff) :
    let winStart := vm.getReg g.baseReg + sext32To64 g.minOff
    ∃ k : Nat,
      let s' := runSteps stepi_arm64_ext k s
      Arm64Frame zones (arm64IndexedWinGuardMask g.winSlot) 0 s s' ∧
      CodeBuf.LoadedArm64 s' base finalBuf ∧
      Arm64RegRel vm s' ∧
      GuestMemMapped arena vm.mem s' ∧
      Arm64IndexedTableLoaded ver cfg arena vm.mem g.writable tblOff s' ∧
      r (.GPR xCu) s' = r (.GPR xCu) s ∧
      r (.GPR xFrameTop) s' = r (.GPR xFrameTop) s ∧
      r (.GPR 31#5) s' = r (.GPR 31#5) s ∧
      (indexedWinHits ver cfg arena vm.mem g winStart →
        r .PC s' = wordAddr base (wOff + measureArm64IndexedWinGuardWords g near) ∧
        CheckedWinPtrValid arena vm g (r (.GPR (winRegOf g.winSlot)) s')) ∧
      (¬ indexedWinHits ver cfg arena vm.mem g winStart →
        r .PC s' = wordAddr base missW ∧
        r (.GPR (winRegOf g.winSlot)) s' = winStart.toBitVec) := by
  dsimp only
  let wReg := winRegOf g.winSlot
  let winStart : UInt64 := vm.getReg g.baseReg + sext32To64 g.minOff
  let tag : Nat := (winStart.toBitVec >>> 32).toNat
  let off32 : Nat := (winStart.toBitVec.setWidth 32).toNat
  let entry := mkRegionTableEntry ver cfg arena vm.mem g.writable tag
  let mask := arm64IndexedWinGuardMask g.winSlot
  let nDelta := measureAddImm64DeltaWords wReg (gprOf g.baseReg) g.minOff
  let nBr := measureBcondWords near
  let nSub := measureArm64SubSpanWords g.span
  -- Helper: finish any intermediate `Arm64Wp` with frame mask `m ⊆ mask` and zone `0` into the existential goal.
  have finish : ∀ {k : Nat} {m : UInt32}
      (hm : ((m &&& mask) == m) = true)
      (hwp : Arm64Wp stepi_arm64_ext zones k m 0 (fun s' =>
        CodeBuf.LoadedArm64 s' base finalBuf ∧
        (indexedWinHits ver cfg arena vm.mem g winStart →
          r .PC s' = wordAddr base (wOff + measureArm64IndexedWinGuardWords g near) ∧
          CheckedWinPtrValid arena vm g (r (.GPR wReg) s')) ∧
        (¬ indexedWinHits ver cfg arena vm.mem g winStart →
          r .PC s' = wordAddr base missW ∧
          r (.GPR wReg) s' = winStart.toBitVec)) s),
      ∃ k' : Nat,
        let s' := runSteps stepi_arm64_ext k' s
        Arm64Frame zones mask 0 s s' ∧
        CodeBuf.LoadedArm64 s' base finalBuf ∧
        Arm64RegRel vm s' ∧
        GuestMemMapped arena vm.mem s' ∧
        Arm64IndexedTableLoaded ver cfg arena vm.mem g.writable tblOff s' ∧
        r (.GPR xCu) s' = r (.GPR xCu) s ∧
        r (.GPR xFrameTop) s' = r (.GPR xFrameTop) s ∧
        r (.GPR 31#5) s' = r (.GPR 31#5) s ∧
        (indexedWinHits ver cfg arena vm.mem g winStart →
          r .PC s' = wordAddr base (wOff + measureArm64IndexedWinGuardWords g near) ∧
          CheckedWinPtrValid arena vm g (r (.GPR wReg) s')) ∧
        (¬ indexedWinHits ver cfg arena vm.mem g winStart →
          r .PC s' = wordAddr base missW ∧
          r (.GPR wReg) s' = winStart.toBitVec) := by
    intro k m hm ⟨hf, hl', hhit', hmiss'⟩
    have hfw : Arm64Frame zones mask 0 s (runSteps stepi_arm64_ext k s) := hf.weaken hm (by decide)
    exact ⟨k, hfw, hl', arm64RegRel_of_indexedGuardFrame hfw hrel,
           hfw.preserve_guestMemMapped_pure hmem,
           arm64IndexedTableLoaded_of_frame hfw (arm64IndexedWinGuardMask_disj_x29 g.winSlot) htbl,
           hfw.gpr xCu (arm64IndexedWinGuardMask_disj_xCu g.winSlot),
           hfw.gpr xFrameTop (arm64IndexedWinGuardMask_disj_xFrameTop g.winSlot),
           hfw.sp, hhit', hmiss'⟩
  -- Mask subset lemmas (decidable over `g.winSlot == 0` split)
  have hm_delta : (((regBit wReg.toNat ||| regBit xTmp1.toNat) &&& mask) ==
      (regBit wReg.toNat ||| regBit xTmp1.toNat)) = true := by
    dsimp only [mask, arm64IndexedWinGuardMask, wReg, winRegOf]; split <;> decide
  have hm_t1 : ((regBit xTmp1.toNat &&& mask) == regBit xTmp1.toNat) = true := by
    dsimp only [mask, arm64IndexedWinGuardMask, wReg, winRegOf]; split <;> decide
  have hm_t2 : ((regBit xTmp2.toNat &&& mask) == regBit xTmp2.toNat) = true := by
    dsimp only [mask, arm64IndexedWinGuardMask, wReg, winRegOf]; split <;> decide
  have hm_fl : ((flagsBit &&& mask) == flagsBit) = true := by
    dsimp only [mask, arm64IndexedWinGuardMask, wReg, winRegOf]; split <;> decide
  have hm_t13 : (((regBit xTmp1.toNat ||| regBit xTmp3.toNat) &&& mask) ==
      (regBit xTmp1.toNat ||| regBit xTmp3.toNat)) = true := by
    dsimp only [mask, arm64IndexedWinGuardMask, wReg, winRegOf]; split <;> decide
  have hm_sub : (((regBit xTmp2.toNat ||| regBit xTmp3.toNat ||| flagsBit) &&& mask) ==
      (regBit xTmp2.toNat ||| regBit xTmp3.toNat ||| flagsBit)) = true := by
    dsimp only [mask, arm64IndexedWinGuardMask, wReg, winRegOf]; split <;> decide
  have hm_w : ((regBit wReg.toNat &&& mask) == regBit wReg.toNat) = true := by
    dsimp only [mask, arm64IndexedWinGuardMask, wReg, winRegOf]; split <;> decide
  have hwReg_ne_t1 : wReg ≠ xTmp1 := winRegOf_ne_xTmp1 g.winSlot
  have hwReg_ne_t2 : wReg ≠ xTmp2 := winRegOf_ne_xTmp2 g.winSlot
  have hwReg_ne_t3 : wReg ≠ xTmp3 := winRegOf_ne_xTmp3 g.winSlot
  have hwReg_ne_31 : wReg ≠ 31#5 := winRegOf_ne_31 g.winSlot
  -- Base register value at `s`
  have hbaseVal : r (.GPR (gprOf g.baseReg)) s = (vm.getReg g.baseReg).toBitVec := by
    have hr := arm64RegRel_read hrel hreg
    unfold gprOf; rw [hr]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (vm.getReg g.baseReg).toBitVec.isLt
  -- Helper to chain same-mask zero-zone WP steps cleanly
  have bindMask : ∀ {k₁ k₂ : Nat} {Q₁ Q₂ : ArmState → Prop},
      Arm64Wp stepi_arm64_ext zones k₁ mask 0 Q₁ s →
      (∀ s₁, Arm64Frame zones mask 0 s s₁ → Q₁ s₁ →
        Arm64Wp stepi_arm64_ext zones k₂ mask 0 Q₂ s₁) →
      Arm64Wp stepi_arm64_ext zones (k₁ + k₂) mask 0 Q₂ s :=
    fun wp k => Arm64Wp.weaken (Arm64Wp.bind wp k) (by simp) (by decide) (fun _ _ h => h)
  -- Step 1: `emitAddImm64DeltaToBuf` -> `wReg := winStart`
  have sp1 := emitAddImm64DeltaToBuf_spec_at zones base finalBuf b wOff wReg (gprOf g.baseReg) g.minOff
    hwReg_ne_31 (gprOf_ne_31 hreg) (gprOf_ne_xTmp1 hreg) hcode.emDelta
  have wp1 : Arm64Wp stepi_arm64_ext zones nDelta mask 0
      (fun s1 => CodeBuf.LoadedArm64 s1 base finalBuf ∧
        r .PC s1 = wordAddr base (wOff + nDelta) ∧
        r (.GPR wReg) s1 = winStart.toBitVec) s :=
    Arm64Wp.weaken
      (Arm64Wp.of_spec sp1 hrel.1 ⟨hload, hpc⟩ fun _ _ h => h)
      hm_delta (by decide) fun s1 _ ⟨hl1, hpc1, hw1⟩ =>
        ⟨hl1, hpc1, by rw [hw1, hbaseVal]; rfl⟩
  -- Step 2: `LSR xTmp1, wReg, #32`
  have wp2 : Arm64Wp stepi_arm64_ext zones (nDelta + 1) mask 0
      (fun s2 => CodeBuf.LoadedArm64 s2 base finalBuf ∧
        r .PC s2 = wordAddr base (wOff + nDelta + 1) ∧
        r (.GPR wReg) s2 = winStart.toBitVec ∧
        r (.GPR xTmp1) s2 = winStart.toBitVec >>> 32) s := by
    refine bindMask wp1 fun s1 hf1 ⟨hl1, hpc1, hw1⟩ => ?_
    refine Arm64Wp.weaken
      (Arm64Wp.of_spec (stepSpec_lsrImm64 zones (wordAddr base (wOff + nDelta)) xTmp1 wReg 32#6
          (by decide) hwReg_ne_31) hf1.err ⟨hpc1, fetch_inst_of_emittedAt_word hl1 hcode.emLsr⟩
        fun s2 hf2 ⟨hpc2, ht1⟩ =>
          ⟨loadedArm64_of_program_eq hl1 hf2.prog, by rw [hpc2, wordAddr_succ],
           by rw [hf2.gpr wReg (regBit_disj_of_ne hwReg_ne_t1.symm), hw1],
           by rw [ht1, hw1]; rfl⟩)
      hm_t1 (by decide) (fun _ _ h => h)
  -- Step 3: `CMP xTmp1, #4`
  have wp3 : Arm64Wp stepi_arm64_ext zones (nDelta + 1 + 1) mask 0
      (fun s3 => CodeBuf.LoadedArm64 s3 base finalBuf ∧
        r .PC s3 = wordAddr base (wOff + nDelta + 2) ∧
        r (.GPR wReg) s3 = winStart.toBitVec ∧
        r (.GPR xTmp1) s3 = winStart.toBitVec >>> 32 ∧
        ConditionHolds Cond.hi s3 = decide (4 < tag)) s := by
    refine bindMask wp2 fun s2 hf2 ⟨hl2, hpc2, hw2, ht1_2⟩ => ?_
    refine Arm64Wp.weaken
      (Arm64Wp.of_spec (stepSpec_cmpImm64 zones (wordAddr base (wOff + nDelta + 1)) xTmp1 4#12)
        hf2.err ⟨hpc2, fetch_inst_of_emittedAt_word hl2 hcode.emCmp4⟩
        fun s3 hf3 ⟨hpc3, hcmp3⟩ => ?_)
      hm_fl (by decide) (fun _ _ h => h)
    have hhi3 : ConditionHolds Cond.hi s3 = decide (4 < tag) := by
      have hc := hcmp3 .gt (by decide)
      rw [show jmpCondToArmCond .gt = Cond.hi from rfl] at hc
      rw [hc, ht1_2]
      unfold evalJcc64
      change decide (4 < (winStart.toBitVec >>> 32).toNat) = decide (4 < tag)
      rfl
    exact ⟨loadedArm64_of_program_eq hl2 hf3.prog,
           by rw [hpc3, wordAddr_succ, Nat.add_assoc],
           by rw [hf3.gpr wReg (flagsBit_disj_bv5 hwReg_ne_31), hw2],
           by rw [hf3.gpr xTmp1 (by decide), ht1_2],
           hhi3⟩
  -- Branch 1: `B.HI missTarget` (`tag > 4` -> MISS!)
  by_cases htagHi : 4 < tag
  · -- Miss at Branch 1: `tag > 4`
    have hnotHit : ¬ indexedWinHits ver cfg arena vm.mem g winStart := fun ⟨hle, _, _⟩ => by omega
    refine finish (by simp) (bindMask (k₂ := if near then 1 else 2) wp3 fun s3 hf3 ⟨hl3, hpc3, hw3, _, hhi3⟩ => ?_)
    have hcondT : ConditionHolds Cond.hi s3 = true := by rw [hhi3, decide_eq_true htagHi]
    have hbr := arm64PatchedBcond_exec zones base finalBuf (wOff + nDelta + 2) missW Cond.hi
      (Or.inl rfl) near s3 hcode.br1 hl3 hf3.err hpc3
    simp only [hcondT, ↓reduceIte] at hbr
    exact Arm64Wp.weaken hbr (by simp) (by decide) fun s4 hf4 ⟨hl4, hpc4⟩ =>
      ⟨hl4, fun hh => absurd hh hnotHit,
       fun _ => ⟨hpc4, by rw [hf4.gpr wReg (by simp), hw3]⟩⟩
  · -- Fallthrough Branch 1: `tag ≤ 4`
    have htagLe : tag ≤ 4 := by omega
    have wp4 : Arm64Wp stepi_arm64_ext zones (nDelta + 1 + 1 + 1) mask 0
        (fun s4 => CodeBuf.LoadedArm64 s4 base finalBuf ∧
          r .PC s4 = wordAddr base (wOff + nDelta + 2 + nBr) ∧
          r (.GPR wReg) s4 = winStart.toBitVec ∧
          r (.GPR xTmp1) s4 = winStart.toBitVec >>> 32) s := by
      refine bindMask wp3 fun s3 hf3 ⟨hl3, hpc3, hw3, ht1_3, hhi3⟩ => ?_
      have hcondF : ConditionHolds Cond.hi s3 = false := by rw [hhi3, decide_eq_false htagHi]
      have hbr := arm64PatchedBcond_exec zones base finalBuf (wOff + nDelta + 2) missW Cond.hi
        (Or.inl rfl) near s3 hcode.br1 hl3 hf3.err hpc3
      simp only [hcondF, Bool.false_eq_true, ↓reduceIte] at hbr
      exact Arm64Wp.weaken hbr (by simp) (by decide) fun s4 hf4 ⟨hl4, hpc4⟩ =>
        ⟨hl4, hpc4, by rw [hf4.gpr wReg (by simp), hw3], by rw [hf4.gpr xTmp1 (by simp), ht1_3]⟩
    -- Address the tag first, then select the table in the paired load.
    have wp6 : Arm64Wp stepi_arm64_ext zones (nDelta + 1 + 1 + 1 + 1) mask 0
        (fun s6 => CodeBuf.LoadedArm64 s6 base finalBuf ∧
          r .PC s6 = wordAddr base (wOff + nDelta + 3 + nBr) ∧
          r (.GPR wReg) s6 = winStart.toBitVec ∧
          r (.GPR xTmp2) s6 = r (.GPR 29#5) s + BitVec.ofNat 64 (tag * 16)) s := by
      refine bindMask wp4 fun s4 hf4 ⟨hl4, hpc4, hw4, ht1_4⟩ => ?_
      refine Arm64Wp.weaken
        (Arm64Wp.of_spec (stepSpec_addReg64Lsl zones (wordAddr base (wOff + nDelta + 2 + nBr))
            xTmp2 29#5 xTmp1 4#6 (by decide) (by decide) (by decide))
          hf4.err ⟨hpc4, fetch_inst_of_emittedAt_word hl4 hcode.emAddSh⟩
          fun s6 hf6 ⟨hpc6, ht2_6⟩ =>
            ⟨loadedArm64_of_program_eq hl4 hf6.prog,
             by rw [hpc6, wordAddr_succ]; congr 1; omega,
             by rw [hf6.gpr wReg (regBit_disj_of_ne hwReg_ne_t2.symm), hw4],
             by rw [ht2_6, hf4.gpr 29#5 (arm64IndexedWinGuardMask_disj_x29 g.winSlot), ht1_4,
                    show (4#6 : BitVec 6).toNat = 4 by decide,
                    tag_shl4_eq_mul16 (winStart.toBitVec >>> 32) htagLe]⟩)
        hm_t2 (by decide) (fun _ _ h => h)
    -- Step 4c: `LDP xTmp1, xTmp3, [xTmp2, #tblOff]` -> `xTmp1 = entry.adjBase`, `xTmp3 = entry.effLen`
    have wp7 : Arm64Wp stepi_arm64_ext zones (nDelta + 1 + 1 + 1 + 1 + 1) mask 0
        (fun s7 => CodeBuf.LoadedArm64 s7 base finalBuf ∧
          r .PC s7 = wordAddr base (wOff + nDelta + 4 + nBr) ∧
          r (.GPR wReg) s7 = winStart.toBitVec ∧
          (entry.effLen ≠ 0 → r (.GPR xTmp1) s7 = entry.adjBase) ∧
          r (.GPR xTmp3) s7 = entry.effLen.toBitVec) s := by
      refine bindMask wp6 fun s6 hf6 ⟨hl6, hpc6, hw6, ht2_6⟩ => ?_
      have hldpOff : (BitVec.signExtend 64 (BitVec.ofNat 7 (tblOff / 8)) <<< 3) =
          BitVec.ofNat 64 tblOff := by rcases htblOff with rfl | rfl <;> decide
      refine Arm64Wp.weaken
        (Arm64Wp.of_spec (stepSpec_ldp64Signed zones (wordAddr base (wOff + nDelta + 3 + nBr))
            xTmp1 xTmp3 xTmp2 (BitVec.ofNat 7 (tblOff / 8)) (by decide) (by decide) (by decide))
          hf6.err ⟨hpc6, fetch_inst_of_emittedAt_word hl6 hcode.emLdp, fun h => absurd h (by decide)⟩
          fun s7 hf7 ⟨hpc7, ht1_7, ht3_7⟩ => by
            have hmem6 : s6.mem = s.mem := hf6.mem_eq_of_pure
            have hread := htbl tag htagLe
            rw [ht2_6, hldpOff, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm (tag * 16), read_mem_bytes_eq_of_mem_eq hmem6] at ht1_7 ht3_7
            exact ⟨loadedArm64_of_program_eq hl6 hf7.prog,
                   by rw [hpc7, wordAddr_succ]; congr 1; omega,
                   by rw [hf7.gpr wReg (u32_disj_or_intro (regBit_disj_of_ne hwReg_ne_t1.symm)
                            (regBit_disj_of_ne hwReg_ne_t3.symm)), hw6],
                   fun hl => ht1_7.trans (hread.1 hl), ht3_7.trans hread.2⟩)
        hm_t13 (by decide) (fun _ _ h => h)
    -- Step 5: `SUBS xTmp3, xTmp3, #span`
    have wp8 : Arm64Wp stepi_arm64_ext zones (nDelta + 1 + 1 + 1 + 1 + 1 + nSub) mask 0
        (fun s8 => CodeBuf.LoadedArm64 s8 base finalBuf ∧
          r .PC s8 = wordAddr base (wOff + nDelta + 4 + nBr + nSub) ∧
          r (.GPR wReg) s8 = winStart.toBitVec ∧
          (entry.effLen ≠ 0 → r (.GPR xTmp1) s8 = entry.adjBase) ∧
          r (.GPR xTmp3) s8 = entry.effLen.toBitVec - g.span.toUInt64.toBitVec ∧
          ConditionHolds Cond.cc s8 = decide (entry.effLen.toNat < g.span.toNat)) s := by
      refine bindMask wp7 fun s7 hf7 ⟨hl7, hpc7, hw7, ht1_7, ht3_7⟩ => ?_
      have hspSub := emitArm64SubSpanFlagsToBuf_spec zones base finalBuf
        (arm64IdxGuardBufs b g tblOff missTarget near).2.2.2.2.2.1
        (wOff + nDelta + 4 + nBr) g.span hcode.emSub
      refine Arm64Wp.weaken
        (Arm64Wp.of_spec hspSub hf7.err ⟨hl7, hpc7⟩ fun s8 hf8 ⟨hl8, hpc8, ht3_8, hcc8⟩ => by
          have hw8 : r (.GPR wReg) s8 = winStart.toBitVec := by
            rw [hf8.gpr wReg (u32_disj_or_intro
              (u32_disj_or_intro (regBit_disj_of_ne hwReg_ne_t2.symm) (regBit_disj_of_ne hwReg_ne_t3.symm))
              (flagsBit_disj_bv5 hwReg_ne_31)), hw7]
          have ht1_8 : entry.effLen ≠ 0 → r (.GPR xTmp1) s8 = entry.adjBase := fun hl => by
            rw [hf8.gpr xTmp1 (by decide), ht1_7 hl]
          rw [ht3_7] at ht3_8 hcc8
          exact ⟨hl8, hpc8, hw8, ht1_8, ht3_8, hcc8⟩)
        hm_sub (by decide) (fun _ _ h => h)
    have wp11 : Arm64Wp stepi_arm64_ext zones (nDelta + 1 + 1 + 1 + 1 + 1 + nSub + 1) mask 0
        (fun s11 => CodeBuf.LoadedArm64 s11 base finalBuf ∧
          r .PC s11 = wordAddr base (wOff + nDelta + 5 + nBr + nSub) ∧
          r (.GPR wReg) s11 = winStart.toBitVec ∧
          (entry.effLen ≠ 0 → r (.GPR xTmp1) s11 = entry.adjBase) ∧
          ConditionHolds Cond.lt s11 = decide (entry.effLen.toNat < g.span.toNat + off32)) s := by
      refine bindMask wp8 fun s8 hf8 ⟨hl8, hpc8, hw8, ht1_8, ht3_8, _⟩ => ?_
      refine Arm64Wp.weaken
        (Arm64Wp.of_spec (stepSpec_cmpWindow zones (wordAddr base (wOff + nDelta + 4 + nBr + nSub))
            g.winSlot)
          hf8.err ⟨hpc8, fetch_inst_of_emittedAt_word hl8 hcode.emCmpR⟩
          fun s11 hf11 ⟨hpc11, hcmp11⟩ =>
            ⟨loadedArm64_of_program_eq hl8 hf11.prog,
             by rw [hpc11, wordAddr_succ]; congr 1; omega,
             by rw [hf11.gpr wReg (flagsBit_disj_bv5 hwReg_ne_31), hw8],
             fun hl => by rw [hf11.gpr xTmp1 (by decide), ht1_8 hl],
             by
               rw [hcmp11, ht3_8, hw8]
               exact signedWindowMiss _ _ _ (mkRegionTableEntry_effLen_le ver cfg arena vm.mem g.writable tag)⟩)
        hm_fl (by decide) (fun _ _ h => h)
    -- Branch 2: `B.LT missTarget` (`off32 > eff_len - span` -> MISS!)
    by_cases hoffHi : entry.effLen.toNat < g.span.toNat + off32
    · have hnotHit : ¬ indexedWinHits ver cfg arena vm.mem g winStart := by
        intro ⟨_, he, hle⟩
        dsimp only [entry, tag, off32] at hoffHi
        omega
      refine finish (by simp) (bindMask (k₂ := if near then 1 else 2) wp11 fun s11 hf11 ⟨hl11, hpc11, hw11, _, hhi11⟩ => ?_)
      have hcondT : ConditionHolds Cond.lt s11 = true := by rw [hhi11, decide_eq_true hoffHi]
      have hbr := arm64PatchedBcond_exec zones base finalBuf (wOff + nDelta + 5 + nBr + nSub)
        missW Cond.lt (Or.inr rfl) near s11 hcode.br2 hl11 hf11.err hpc11
      simp only [hcondT, ↓reduceIte] at hbr
      exact Arm64Wp.weaken hbr (by simp) (by decide) fun s12 hf12 ⟨hl12, hpc12⟩ =>
        ⟨hl12, fun hh => absurd hh hnotHit,
         fun _ => ⟨hpc12, by rw [hf12.gpr wReg (by simp), hw11]⟩⟩
    · -- FAST-PATH HIT!! Fallthrough Branch 2 -> `ADD wReg, wReg, xTmp1`!
      have hspanLe : g.span.toNat ≤ entry.effLen.toNat := by omega
      have hoffLe : off32 ≤ entry.effLen.toNat - g.span.toNat := by omega
      have hhit : indexedWinHits ver cfg arena vm.mem g winStart := ⟨htagLe, hspanLe, hoffLe⟩
      have hvalid := (indexedTableHit_sound ver cfg arena vm g hbands hspanPos hhit).1
      have wp12 : Arm64Wp stepi_arm64_ext zones (nDelta + 1 + 1 + 1 + 1 + 1 + nSub + 1 + 1) mask 0
          (fun s12 => CodeBuf.LoadedArm64 s12 base finalBuf ∧
            r .PC s12 = wordAddr base (wOff + nDelta + 5 + 2 * nBr + nSub) ∧
            r (.GPR wReg) s12 = winStart.toBitVec ∧
            r (.GPR xTmp1) s12 = entry.adjBase) s := by
        refine bindMask wp11 fun s11 hf11 ⟨hl11, hpc11, hw11, ht1_11, hhi11⟩ => ?_
        have hcondF : ConditionHolds Cond.lt s11 = false := by rw [hhi11, decide_eq_false hoffHi]
        have hbr := arm64PatchedBcond_exec zones base finalBuf (wOff + nDelta + 5 + nBr + nSub)
          missW Cond.lt (Or.inr rfl) near s11 hcode.br2 hl11 hf11.err hpc11
        simp only [hcondF, Bool.false_eq_true, ↓reduceIte] at hbr
        exact Arm64Wp.weaken hbr (by simp) (by decide) fun s12 hf12 ⟨hl12, hpc12⟩ =>
          ⟨hl12, by rw [hpc12]; congr 1; omega,
           by rw [hf12.gpr wReg (by simp), hw11],
           by rw [hf12.gpr xTmp1 (by simp), ht1_11 fun h0 => by rw [h0] at hspanLe; exact absurd (Nat.lt_of_lt_of_le hspanPos hspanLe) (Nat.lt_irrefl 0)]⟩
      -- Step 7: `ADD wReg, wReg, xTmp1` -> `wReg = winStart + adj_base = host_ptr + off32`!
      refine finish (by simp) (bindMask (k₂ := 1) wp12 fun s12 hf12 ⟨hl12, hpc12, hw12, ht1_12⟩ => ?_)
      refine Arm64Wp.weaken
        (Arm64Wp.of_spec (stepSpec_addReg64 zones (wordAddr base (wOff + nDelta + 5 + 2 * nBr + nSub))
            wReg wReg xTmp1 hwReg_ne_31 hwReg_ne_31 (by decide))
          hf12.err ⟨hpc12, fetch_inst_of_emittedAt_word hl12 hcode.emAddW⟩
          fun s13 hf13 ⟨hpc13, hw13⟩ =>
            ⟨loadedArm64_of_program_eq hl12 hf13.prog,
             fun _ => ⟨by rw [hpc13, wordAddr_succ]; unfold measureArm64IndexedWinGuardWords; dsimp only [nDelta, nBr, nSub, wReg]; congr 1; omega,
                       by rw [hw13, hw12, ht1_12]; exact hvalid⟩,
             fun hnh => absurd hhit hnh⟩)
        hm_w (by decide) (fun _ _ h => h)

end Arm64IndexedWinGuard

/-! ## Section 3: Zen 5 x86-64 Prologue-Initialized 5-Entry Indexed `WinGuard` + Full `ZellicX86` Proof -/

section X64IndexedWinGuard

/-! ### 3.1 `ADD r64, [base + disp]` & `ADD r64, [base + idx*scale + disp]` (`0x03`) Decode/Step Lemmas
    Single-source `add64rm`, `add64rmSib`, `emitAdd64rm`, and `emitAdd64rmSib` live in
    `Trjitt.Backend.X64EmitOps` (using `CodeBuf.withBytes` for `RC=1` FBIP mutation). -/

theorem emitMov64rmSib_bytes (b : CodeBuf) (dst base idx : X64Reg) (scaleLog2 : Fin 4)
    (disp : Int32 := 0) :
    (emitMov64rmSib b dst base idx scaleLog2 disp).bytes =
      CodeBuf.pushBytes b.bytes ((mov64rmSib dst base idx scaleLog2 disp).map byteToU8) := by
  simp only [emitMov64rmSib, mov64rmSib, pushSibRM_eq, ← pushByteList_eq_pushBytes,
             pushByteList_append, pushByteList, byteToU8]; rfl

theorem emitAdd64rm_bytes (b : CodeBuf) (dst base : X64Reg) (disp : Int32) :
    (emitAdd64rm b dst base disp).bytes =
      CodeBuf.pushBytes b.bytes ((add64rm dst base disp).map byteToU8) := by
  simp only [emitAdd64rm, add64rm, pushMemRM_eq, ← pushByteList_eq_pushBytes,
             pushByteList_append, pushByteList, byteToU8]; rfl

theorem emitAdd64rmSib_bytes (b : CodeBuf) (dst base idx : X64Reg) (scaleLog2 : Fin 4)
    (disp : Int32 := 0) :
    (emitAdd64rmSib b dst base idx scaleLog2 disp).bytes =
      CodeBuf.pushBytes b.bytes ((add64rmSib dst base idx scaleLog2 disp).map byteToU8) := by
  simp only [emitAdd64rmSib, add64rmSib, pushSibRM_eq, ← pushByteList_eq_pushBytes,
             pushByteList_append, pushByteList, byteToU8]; rfl

/-- Universal decode certification for `ADD r64, [base + disp]` (`REX.W 03 /r`). -/
theorem decode_add64rm (feat : Features) (fetch : Nat → Option Byte) (dst base : X64Reg) (disp : Int32)
    (hf : FetchMatches fetch (add64rm dst base disp)) :
    Decode.decode feat fetch =
      .ok ⟨.add, 64,
           [.reg ⟨64, dst.val, false⟩,
            .mem ⟨none, some base.val, none, 1, Decode.sext 32 64 disp.toUInt32.toNat, false, false, 64⟩],
           (add64rm dst base disp).length, none, false, none, false, 0⟩ := by
  have hlen := encodeMemRM_len_le dst.val base disp
  have hmlen : (add64rm dst base disp).length = 2 + (encodeMemRM dst.val base disp).length := by
    simp [add64rm]; omega
  have hb0 := hf 0 (by omega); have hb1 := hf 1 (by omega)
  simp only [add64rm, List.cons_append, List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
  have hrm_f : ∀ i (hi : i < (encodeMemRM dst.val base disp).length),
      fetch (2 + i) = some (encodeMemRM dst.val base disp)[i] := by
    intro i hi; have h2 := hf (i + 2) (by omega); simpa [add64rm, Nat.add_comm] using h2
  have hb2 := hrm_f 0 (by omega)
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  have ⟨hrm, hreg⟩ := decodeRM_encodeMemRM fetch { rex := (rexByte true (dst.val ≥ 8) false (base.val ≥ 8)).toNat }
    2 dst.val base disp rfl rfl (by simp [pfx_x_rexByte]) (by simp [pfx_b_rexByte]) (by omega) hrm_f
  trjitt_x86_decode
  simp [hreg, hmlen, reg_recombine_prop]

/-- Universal decode certification for `ADD r64, [base + idx * (1 << scaleLog2) + disp]` (`REX.W 03 /r`). -/
theorem decode_add64rmSib (feat : Features) (fetch : Nat → Option Byte)
    (dst base idx : X64Reg) (scaleLog2 : Fin 4) (disp : Int32) (hidx_ne : idx ≠ rsp)
    (hf : FetchMatches fetch (add64rmSib dst base idx scaleLog2 disp)) :
    Decode.decode feat fetch =
      .ok ⟨.add, 64,
           [.reg ⟨64, dst.val, false⟩,
            .mem ⟨none, some base.val, some idx.val, 2 ^ scaleLog2.val,
                  Decode.sext 32 64 disp.toUInt32.toNat, false, false, 64⟩],
           (add64rmSib dst base idx scaleLog2 disp).length, none, false, none, false, 0⟩ := by
  have hlen := encodeSibRM_len_le dst.val base idx scaleLog2 disp
  have hmlen : (add64rmSib dst base idx scaleLog2 disp).length =
      2 + (encodeSibRM dst.val base idx scaleLog2 disp).length := by
    simp [add64rmSib]; omega
  have hb0 := hf 0 (by omega); have hb1 := hf 1 (by omega)
  simp only [add64rmSib, List.cons_append, List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
  have hrm_f : ∀ i (hi : i < (encodeSibRM dst.val base idx scaleLog2 disp).length),
      fetch (2 + i) = some (encodeSibRM dst.val base idx scaleLog2 disp)[i] := by
    intro i hi; have h2 := hf (i + 2) (by omega); simpa [add64rmSib, Nat.add_comm] using h2
  have hb2 := hrm_f 0 (by omega)
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  have ⟨hrm, hreg⟩ := decodeRM_encodeSibRM fetch
    { rex := (rexByte true (dst.val ≥ 8) (idx.val ≥ 8) (base.val ≥ 8)).toNat }
    2 dst.val base idx scaleLog2 disp hidx_ne rfl rfl (by simp [pfx_x_rexByte])
    (by simp [pfx_b_rexByte]) (by omega) hrm_f
  trjitt_x86_decode
  simp [hreg, hmlen, reg_recombine_prop]

private theorem x86_checkAccess_rip_rf_idx (feat : Features) (s : State) (sp : HostSpan)
    (acc : Access) (stack : Bool) (off n : Nat) (rip' : Addr) (rf' : Bool)
    (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm feat s sp acc)
    (hin : off + n ≤ sp.len) :
    checkAccess feat
      { proc := s.proc,
        cpu := { gpr := s.cpu.gpr, rip := rip',
                 rflags := { cf := s.cpu.rflags.cf, pf := s.cpu.rflags.pf, af := s.cpu.rflags.af,
                             zf := s.cpu.rflags.zf, sf := s.cpu.rflags.sf, tf := s.cpu.rflags.tf,
                             if_ := s.cpu.rflags.if_, df := s.cpu.rflags.df, of := s.cpu.rflags.of,
                             iopl := s.cpu.rflags.iopl, nt := s.cpu.rflags.nt, rf := rf',
                             vm := s.cpu.rflags.vm, ac := s.cpu.rflags.ac, vif := s.cpu.rflags.vif,
                             vip := s.cpu.rflags.vip, id := s.cpu.rflags.id },
                 seg := s.cpu.seg, x87 := s.cpu.x87, vec := s.cpu.vec, pkru := s.cpu.pkru },
        thread := s.thread }
      ⟨Addr.add sp.base off, stack⟩ acc n = Pure.pure none :=
  x86_checkAccess_of_spanPerm feat _ sp acc stack off n hac hperm hin

/-! ### 3.2 `ac = false`-Preserving Single-Step `ZellicX86` Lemmas (Universal over ALL `QuietOracle`s) -/

theorem step_mov64rr_ac (prof : Profile) (s : State) (dst src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov64rr dst src)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add 3) (s.cpu.gpr.set dst (s.cpu.gpr.get src))
        (fun f' => f' = { s.cpu.rflags with rf := false })) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov64rr prof.feat f dst src) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩, rfl⟩⟩
  simp

theorem step_shift64imm_ac (prof : Profile) (s : State) (op : X64ShiftOp) (dst : X64Reg) (imm : UInt8)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (shift64imm op dst imm)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add 4)
        (s.cpu.gpr.set dst (evalX64Shift op (s.cpu.gpr.get dst) (imm.toNat % 64)))
        (fun f' => f'.ac = false)) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_shift64imm prof.feat f op dst imm) ?_
  have himm : (BitVec.ofNat 8 imm.toNat).toNat = imm.toNat := by
    have hlt : imm.toNat < 2 ^ 8 := imm.toBitVec.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  cases op <;> (
    simp only [X64ShiftOp.toMn, evalX64Shift]
    trjitt_x86_req
    by_cases hc0 : imm.toNat % 64 = 0
    · simp only [himm, hc0, ↓reduceIte]
      trjitt_x86_req
      refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩, hac⟩⟩
      simp
    · have hlt64 : imm.toNat % 64 < 64 := Nat.mod_lt _ (by omega)
      by_cases hc1 : imm.toNat % 64 = 1
      · simp only [himm, hc1, ↓reduceIte]
        trjitt_x86_req
        refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩, by simp [Rflags.arith, hac]⟩⟩
        simp [hc1]
      · simp only [himm, hc0, hc1, hlt64, ↓reduceIte]
        trjitt_x86_req
        refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩, by simp [Rflags.arith, hac]⟩⟩
        simp)

theorem step_shift32imm_ac (prof : Profile) (s : State) (op : X64ShiftOp) (dst : X64Reg) (imm : UInt8)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (shift32imm op dst imm)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add (shift32imm op dst imm).length)
        (s.cpu.gpr.set dst ((evalX64Shift op ((s.cpu.gpr.get dst).setWidth 32) (imm.toNat % 32)).setWidth 64))
        (fun f' => f'.ac = false)) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_shift32imm prof.feat f op dst imm) ?_
  have himm : (BitVec.ofNat 8 imm.toNat).toNat = imm.toNat := by
    have hlt : imm.toNat < 2 ^ 8 := imm.toBitVec.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  cases op <;> (
    simp only [X64ShiftOp.toMn, evalX64Shift]
    trjitt_x86_req
    by_cases hc0 : imm.toNat % 32 = 0
    · simp only [himm, hc0, ↓reduceIte]
      trjitt_x86_req
      refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩, hac⟩⟩
      simp
    · have hlt32 : imm.toNat % 32 < 32 := Nat.mod_lt _ (by omega)
      by_cases hc1 : imm.toNat % 32 = 1
      · simp only [himm, hc1, ↓reduceIte]
        trjitt_x86_req
        refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩, by simp [Rflags.arith, hac]⟩⟩
        simp [hc1]
      · simp only [himm, hc0, hc1, hlt32, ↓reduceIte]
        trjitt_x86_req
        refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩, by simp [Rflags.arith, hac]⟩⟩
        simp)

theorem step_sub64ri32_flags_ac (prof : Profile) (s : State) (dst : X64Reg) (imm : Int32)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (alu64ri32 .sub dst imm)) :
    ExecSteps prof 1 s (fun s' =>
      let x := s.cpu.gpr.get dst
      let y := imm.toBitVec.signExtend 64
      StateAtFlags s s' (s.cpu.rip.add (alu64ri32 .sub dst imm).length)
        (s.cpu.gpr.set dst (x - y))
        (fun f' => f' = { s.cpu.rflags with rf := false }.arith (x - y)
          (borrowSub x y false) (overflowSub x y (x - y)) (auxSub x y false))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_alu64ri32 prof.feat f .sub dst imm) ?_
  have hsext := decode_sext32_64_toNat imm.toUInt32
  have heq : imm.toUInt32.toBitVec = imm.toBitVec := rfl
  simp only [X64AluOp.toMn]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩, ?_⟩⟩
  · simp [hsext]
  · simp [hsext]

theorem step_jccRel32_ac (prof : Profile) (s : State) (cc : X64Cond) (off : Int32)
    (htf : s.cpu.rflags.tf = false)
    (hcan : ({ s.cpu.rflags with rf := false }.cond cc.code = true) →
      Addr.canonical prof.feat.la57 ((s.cpu.rip.add 6) + off.toBitVec.signExtend 64) = true)
    (hcode : BytesAt prof.feat s s.cpu.rip (jccRel32 cc off)) :
    ExecSteps prof 1 s (fun s' =>
      let taken := { s.cpu.rflags with rf := false }.cond cc.code
      StateAtFlags s s'
        (if taken then (s.cpu.rip.add 6) + off.toBitVec.signExtend 64 else s.cpu.rip.add 6)
        s.cpu.gpr (fun f' => f' = { s.cpu.rflags with rf := false })) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_jccRel32 prof.feat f cc off) ?_
  have hsext : BitVec.ofNat 64 (Decode.sext 32 64 off.toUInt32.toNat) = off.toBitVec.signExtend 64 := by
    simpa using decode_sext32_64_toNat off.toUInt32
  cases hcond : { s.cpu.rflags with rf := false }.cond cc.code with
  | true =>
    have hcan' := hcan hcond
    trjitt_x86_req
    simp only [hcond, hsext, hcan', ↓reduceIte]
    trjitt_x86_req
    exact ⟨_, rfl, ⟨⟨rfl, rfl, by simp [hsext], htf, rfl, rfl, rfl, rfl⟩, rfl⟩⟩
  | false =>
    trjitt_x86_req
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    trjitt_x86_req
    exact ⟨_, rfl, ⟨⟨rfl, rfl, rfl, htf, rfl, rfl, rfl, rfl⟩, rfl⟩⟩

theorem step_jccRel8_ac (prof : Profile) (s : State) (cc : X64Cond) (off : Int8)
    (htf : s.cpu.rflags.tf = false)
    (hcan : ({ s.cpu.rflags with rf := false }.cond cc.code = true) →
      Addr.canonical prof.feat.la57 ((s.cpu.rip.add 2) + off.toBitVec.signExtend 64) = true)
    (hcode : BytesAt prof.feat s s.cpu.rip (jccRel8 cc off)) :
    ExecSteps prof 1 s (fun s' =>
      let taken := { s.cpu.rflags with rf := false }.cond cc.code
      StateAtFlags s s'
        (if taken then (s.cpu.rip.add 2) + off.toBitVec.signExtend 64 else s.cpu.rip.add 2)
        s.cpu.gpr (fun f' => f' = { s.cpu.rflags with rf := false })) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_jccRel8 prof.feat f cc off) ?_
  have hsext : BitVec.ofNat 64 (Decode.sext 8 64 off.toUInt8.toNat) = off.toBitVec.signExtend 64 :=
    decode_sext8_64_toNat off.toBitVec
  cases hcond : { s.cpu.rflags with rf := false }.cond cc.code with
  | true =>
    have hcan' := hcan hcond
    trjitt_x86_req
    simp only [hcond, hsext, hcan', ↓reduceIte]
    trjitt_x86_req
    exact ⟨_, rfl, ⟨⟨rfl, rfl, by simp [hsext], htf, rfl, rfl, rfl, rfl⟩, rfl⟩⟩
  | false =>
    trjitt_x86_req
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    trjitt_x86_req
    exact ⟨_, rfl, ⟨⟨rfl, rfl, rfl, htf, rfl, rfl, rfl, rfl⟩, rfl⟩⟩

theorem step_mov64rmSib_ac (prof : Profile) (s : State) (dst base idx : X64Reg)
    (scaleLog2 : Fin 4) (disp : Int32) (hidx_ne : idx ≠ rsp)
    (sp : HostSpan) (off : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .read)
    (hin : off + 8 ≤ sp.len)
    (hea : s.cpu.gpr.get base + s.cpu.gpr.get idx * BitVec.ofNat 64 (2 ^ scaleLog2.val) +
      disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov64rmSib dst base idx scaleLog2 disp)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (Addr.add s.cpu.rip (mov64rmSib dst base idx scaleLog2 disp).length)
        (s.cpu.gpr.set dst (ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add sp.base off) 8)))
        (fun f' => f' = { s.cpu.rflags with rf := false })) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov64rmSib prof.feat f dst base idx scaleLog2 disp hidx_ne) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.mov, readOp, memRef, effOffset, Prog.read]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + s.cpu.gpr.get idx * BitVec.ofNat 64 (2 ^ scaleLog2.val) +
      BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) = Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (64 / 8 : Nat) = 8 by decide,
      x86_checkAccess_rip_rf_idx prof.feat s sp .read _ off 8 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩, rfl⟩⟩
  simp

theorem step_add64rm_ac (prof : Profile) (s : State) (dst base : X64Reg) (disp : Int32)
    (sp : HostSpan) (off : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .read)
    (hin : off + 8 ≤ sp.len)
    (hea : s.cpu.gpr.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hcode : BytesAt prof.feat s s.cpu.rip (add64rm dst base disp)) :
    ExecSteps prof 1 s (fun s' =>
      let rhs := ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add sp.base off) 8)
      StateAtFlags s s' (Addr.add s.cpu.rip (add64rm dst base disp).length)
        (s.cpu.gpr.set dst (s.cpu.gpr.get dst + rhs))
        (fun f' => f'.ac = false)) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_add64rm prof.feat f dst base disp) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.add, alu, readOp, memRef, effOffset, Prog.read]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) = Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (64 / 8 : Nat) = 8 by decide,
      x86_checkAccess_rip_rf_idx prof.feat s sp .read _ off 8 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩, by simp [Rflags.arith, hac]⟩⟩
  simp

theorem step_add64rmSib_ac (prof : Profile) (s : State) (dst base idx : X64Reg)
    (scaleLog2 : Fin 4) (disp : Int32) (hidx_ne : idx ≠ rsp)
    (sp : HostSpan) (off : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .read)
    (hin : off + 8 ≤ sp.len)
    (hea : s.cpu.gpr.get base + s.cpu.gpr.get idx * BitVec.ofNat 64 (2 ^ scaleLog2.val) +
      disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hcode : BytesAt prof.feat s s.cpu.rip (add64rmSib dst base idx scaleLog2 disp)) :
    ExecSteps prof 1 s (fun s' =>
      let rhs := ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add sp.base off) 8)
      StateAtFlags s s' (Addr.add s.cpu.rip (add64rmSib dst base idx scaleLog2 disp).length)
        (s.cpu.gpr.set dst (s.cpu.gpr.get dst + rhs))
        (fun f' => f'.ac = false)) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_add64rmSib prof.feat f dst base idx scaleLog2 disp hidx_ne) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.add, alu, readOp, memRef, effOffset, Prog.read]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + s.cpu.gpr.get idx * BitVec.ofNat 64 (2 ^ scaleLog2.val) +
      BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) = Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (64 / 8 : Nat) = 8 by decide,
      x86_checkAccess_rip_rf_idx prof.feat s sp .read _ off 8 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩, by simp [Rflags.arith, hac]⟩⟩
  simp

/-! ### 3.3 `RFLAGS` Condition Bridges for `JB` (`.b`) & `JA` (`.a`) -/

private theorem rflags_cond_b_sub {w : Nat} (f : Rflags) (x y : BitVec w) (ovf af : Bool) :
    ({ ({ f with rf := false }.arith (x - y) (borrowSub x y false) ovf af) with rf := false }).cond
      X64Cond.b.code = decide (x.toNat < y.toNat) := by
  simp [X64Cond.code, Rflags.cond, Rflags.arith, borrowSub]

private theorem rflags_cond_a_sub {w : Nat} (f : Rflags) (x y : BitVec w) (ovf af : Bool) :
    ({ ({ f with rf := false }.arith (x - y) (borrowSub x y false) ovf af) with rf := false }).cond
      X64Cond.a.code = decide (y.toNat < x.toNat) := by
  simp only [X64Cond.code, Rflags.cond, Rflags.arith, borrowSub, Bool.toNat_false, Nat.add_zero]
  by_cases hlt : y.toNat < x.toNat
  · have hnotlt : ¬ (x.toNat < y.toNat) := by omega
    have hne : x - y ≠ BitVec.ofNat w 0 := by
      intro heq
      have hxy : x = y := by rw [← BitVec.sub_add_cancel x y, heq]; simp
      rw [hxy] at hlt; omega
    have hbeq : (x - y == 0#w) = false := beq_eq_false_iff_ne.mpr (by simpa using hne)
    simp [hlt, hnotlt, hbeq]
  · by_cases heq : x.toNat = y.toNat
    · have hxy : x = y := BitVec.eq_of_toNat_eq heq
      have hzero : (x - y == 0#w) = true := by rw [hxy, BitVec.sub_self]; simp
      simp [hlt, hzero]
    · have hxlty : x.toNat < y.toNat := by omega
      simp [hlt, hxlty]

/-! ### 3.4 Single-Source Zen 5 Region Table Initializer & `emitX64IndexedWinGuard` Soundness
    `x64RegionTableBytes`, `x64RegionTablesTotalBytes`, `emitX64InitRegionSlot`,
    `emitX64InitRegionTables`, `x64SpanSubChunks`, `emitX64WinStart`, `emitX64SubSpanChunks`,
    and `emitX64IndexedWinGuard` are defined in `Trjitt.Backend.X64EmitOps`. -/

private theorem int32_ofUInt32_toInt_of_lt (u : UInt32) (hu : u.toNat < 2 ^ 31) :
    (Int32.ofUInt32 u).toInt = (u.toNat : Int) := by
  change u.toBitVec.toInt = (u.toNat : Int)
  rw [BitVec.toInt]
  simp; omega

theorem x64SpanSubChunks_nonneg (span : UInt32) :
    ∀ c ∈ x64SpanSubChunks span, 0 ≤ c.toInt := by
  have h80 : (0x80000000 : UInt32).toNat = 2 ^ 31 := by decide
  unfold x64SpanSubChunks
  dsimp only
  split
  · rename_i hlt
    intro c hc; simp only [List.mem_singleton] at hc; subst hc
    have hltNat : span.toNat < 2 ^ 31 := by
      have : span.toNat < (0x80000000 : UInt32).toNat := hlt; omega
    rw [int32_ofUInt32_toInt_of_lt span hltNat]; omega
  · rename_i hge
    have hgeNat : 2 ^ 31 ≤ span.toNat := by
      have : ¬ (span.toNat < (0x80000000 : UInt32).toNat) := hge; omega
    split
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> decide
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · decide
      · decide
      · have hremNat : (span - 0x80000000).toNat = span.toNat - 2 ^ 31 := by
          have hle : (0x80000000 : UInt32) ≤ span := by
            change (0x80000000 : UInt32).toNat ≤ span.toNat; omega
          rw [UInt32.toNat_sub_of_le span 0x80000000 hle, h80]
        have hremLt : (span - 0x80000000).toNat < 2 ^ 31 := by
          have hspLt : span.toNat < 2 ^ 32 := span.toBitVec.isLt; omega
        rw [int32_ofUInt32_toInt_of_lt _ hremLt]; omega

theorem x64SpanSubChunks_sum (span : UInt32) :
    (x64SpanSubChunks span).foldl (fun acc c => acc + c.toInt.toNat) 0 = span.toNat := by
  have h80 : (0x80000000 : UInt32).toNat = 2 ^ 31 := by decide
  have hnonneg_toNat : ∀ u : UInt32, u.toNat < 2 ^ 31 → (Int32.ofUInt32 u).toInt.toNat = u.toNat := by
    intro u hu; rw [int32_ofUInt32_toInt_of_lt u hu]; omega
  unfold x64SpanSubChunks
  dsimp only
  split
  · rename_i hlt
    have hltNat : span.toNat < 2 ^ 31 := by
      have : span.toNat < (0x80000000 : UInt32).toNat := hlt; omega
    simp only [List.foldl, Nat.zero_add]
    exact hnonneg_toNat span hltNat
  · rename_i hge
    have hgeNat : 2 ^ 31 ≤ span.toNat := by
      have : ¬ (span.toNat < (0x80000000 : UInt32).toNat) := hge; omega
    have hremNat : (span - 0x80000000).toNat = span.toNat - 2 ^ 31 := by
      have hle : (0x80000000 : UInt32) ≤ span := by
        change (0x80000000 : UInt32).toNat ≤ span.toNat; omega
      rw [UInt32.toNat_sub_of_le span 0x80000000 hle, h80]
    have h4 : (0x40000000 : Int32).toInt.toNat = 2 ^ 30 := by decide
    split
    · rename_i hrem0
      have hremZ : (span - 0x80000000).toNat = 0 := by
        have h := beq_iff_eq.mp hrem0; rw [h]; rfl
      simp only [List.foldl, Nat.zero_add, h4]; omega
    · simp only [List.foldl, Nat.zero_add, h4]
      have hremLt : (span - 0x80000000).toNat < 2 ^ 31 := by
        have hspLt : span.toNat < 2 ^ 32 := span.toBitVec.isLt; omega
      rw [hnonneg_toNat _ hremLt, hremNat]; omega

/-! ### 3.5 Exact Resolved-Branch & Table-Memory Predicates for `emitX64IndexedWinGuard_spec` -/

/-- A resolved x86-64 conditional branch (`jccRel32` before relaxation OR `jccRel8` after
    `finalizeX64CodeBuf`) at byte offset `off` inside `buf` targeting `missOff`. -/
def X64JccResolved (buf : ByteArray) (base : Addr) (feat : Features)
    (off jccLen missOff : Nat) (cc : X64Cond) : Prop :=
  (jccLen = 6 ∧ ∃ d : Int32,
      CodeBuf.SliceAt buf off ((jccRel32 cc d).map byteToU8) ∧
      Addr.add base (off + 6) + d.toBitVec.signExtend 64 = Addr.add base missOff ∧
      Addr.canonical feat.la57 (Addr.add base missOff) = true) ∨
  (jccLen = 2 ∧ ∃ d : Int8,
      CodeBuf.SliceAt buf off ((jccRel8 cc d).map byteToU8) ∧
      Addr.add base (off + 2) + d.toBitVec.signExtend 64 = Addr.add base missOff ∧
      Addr.canonical feat.la57 (Addr.add base missOff) = true)

theorem step_x64JccResolved_ac (prof : Profile) (s : State) (buf : ByteArray) (base : Addr)
    (off jccLen missOff : Nat) (cc : X64Cond)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (htf : s.cpu.rflags.tf = false)
    (hrip : s.cpu.rip = Addr.add base off)
    (hjcc : X64JccResolved buf base prof.feat off jccLen missOff cc) :
    ExecSteps prof 1 s (fun s' =>
      let taken := { s.cpu.rflags with rf := false }.cond cc.code
      StateAtFlags s s'
        (if taken then Addr.add base missOff else Addr.add base (off + jccLen))
        s.cpu.gpr (fun f' => f' = { s.cpu.rflags with rf := false })) := by
  rcases hjcc with ⟨rfl, d, hsl, htgt, hcan⟩ | ⟨rfl, d, hsl, htgt, hcan⟩
  · have hb : BytesAt prof.feat s s.cpu.rip (jccRel32 cc d) := by
      rw [hrip]; exact bytesAt_of_sliceAt_x64 hload hsl
    have hst := step_jccRel32_ac prof s cc d htf
      (fun _ => by rw [hrip, addr_add_add, htgt]; exact hcan) hb
    refine hst.mono fun s' h => ?_
    simpa only [hrip, addr_add_add, htgt] using h
  · have hb : BytesAt prof.feat s s.cpu.rip (jccRel8 cc d) := by
      rw [hrip]; exact bytesAt_of_sliceAt_x64 hload hsl
    have hst := step_jccRel8_ac prof s cc d htf
      (fun _ => by rw [hrip, addr_add_add, htgt]; exact hcan) hb
    refine hst.mono fun s' h => ?_
    simpa only [hrip, addr_add_add, htgt] using h

/-- Memory invariant asserting the 5-entry `(adj_base, eff_len)` table for `writable` resides at
    `[hostSpSpan.base + tblBaseOff + tblAdjOff .. +80)` in `ZellicX86` state `s`. -/
def X64IndexedTableLoaded (ver : Version) (cfg : AgaveConfig) (arena : NativeArena)
    (m : Sbpf.GuestMem) (writable : Bool) (tblBaseOff tblAdjOffNat : Nat) (mem : ZellicX86.Memory) : Prop :=
  ∀ tag : Nat, tag ≤ 4 →
    let entry := mkRegionTableEntry ver cfg arena m writable tag
    ZellicX86.ofBytesLE 64
      (readBytes mem (Addr.add arena.hostSpSpan.base (tblBaseOff + tblAdjOffNat + tag * 16)) 8) =
      entry.adjBase ∧
    ZellicX86.ofBytesLE 64
      (readBytes mem (Addr.add arena.hostSpSpan.base (tblBaseOff + tblAdjOffNat + tag * 16 + 8)) 8) =
      entry.effLen.toBitVec

/-- Placement predicate for `emitX64SubSpanChunks b chunks missTarget` inside `buf` starting at
    byte offset `startOff` and ending at `endOff` (allowing relaxed `rel8` or `rel32` `jb`). -/
inductive X64SubSpanChunksLoaded (buf : ByteArray) (base : Addr) (feat : Features)
    (missOff : Nat) (missTarget : UInt32) :
    CodeBuf → List Int32 → Nat → Nat → Prop where
  | nil (b : CodeBuf) (off : Nat) :
      X64SubSpanChunksLoaded buf base feat missOff missTarget b [] off off
  | cons (b : CodeBuf) (c : Int32) (cs : List Int32) (off jccLen endOff : Nat)
      (hemSub : X64Proofs.EmittedAt b (emitAlu64ri32 b .sub rax c) buf off)
      (hjcc : X64JccResolved buf base feat (off + (alu64ri32 .sub rax c).length) jccLen missOff .b)
      (hrest : X64SubSpanChunksLoaded buf base feat missOff missTarget
        (emitJccFixup (emitAlu64ri32 b .sub rax c) .b missTarget) cs
        (off + (alu64ri32 .sub rax c).length + jccLen) endOff) :
      X64SubSpanChunksLoaded buf base feat missOff missTarget b (c :: cs) off endOff

/-- Flat checkpoint record along `emitX64IndexedWinGuard` for O(1) projection without nested tuples. -/
structure X64IdxGuardBufs where
  b1  : CodeBuf
  b2  : CodeBuf
  b3  : CodeBuf
  b4  : CodeBuf
  b5  : CodeBuf
  b6  : CodeBuf
  b7  : CodeBuf
  b8  : CodeBuf
  b9  : CodeBuf
  b10 : CodeBuf
  b11 : CodeBuf
  b12 : CodeBuf
  b13 : CodeBuf
  b14 : CodeBuf

def mkX64IdxGuardBufs (b : CodeBuf) (g : WindowGuardPlan) (tblAdjOff : Int32) (missTarget : UInt32)
    (hasInternalCalls : Bool) : X64IdxGuardBufs :=
  let wReg := winHostReg g.winSlot
  let tblLenOff : Int32 := tblAdjOff + 8
  let b1  := emitX64WinStart b wReg g.baseReg g.minOff
  let b2  := emitMov64rr b1 rax wReg
  let b3  := emitShift64imm b2 .shr rax 32
  let b4  := emitAlu32ri32 b3 .cmp rax 4
  let b5  := emitJccFixup b4 .a missTarget
  let b6  := emitShift32imm b5 .shl rax 4
  let b7  := if hasInternalCalls then emitMov64rm (emitAdd64rm b6 rax rsp frameOffEntryRsp) rax rax tblLenOff
             else emitMov64rmSib b6 rax rsp rax ⟨0, by decide⟩ tblLenOff
  let b8  := emitX64SubSpanChunks b7 (x64SpanSubChunks g.span) missTarget
  let b9  := emitAlu32rr b8 .cmp wReg rax
  let b10 := emitJccFixup b9 .a missTarget
  let b11 := emitMov64rr b10 rax wReg
  let b12 := emitShift64imm b11 .shr rax 32
  let b13 := emitShift32imm b12 .shl rax 4
  let b14 := if hasInternalCalls then emitAdd64rm (emitAdd64rm b13 rax rsp frameOffEntryRsp) wReg rax tblAdjOff
             else emitAdd64rmSib b13 wReg rsp rax ⟨0, by decide⟩ tblAdjOff
  { b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14 }

/-- Identify the exact checkpoint covered by the no-spill trace and the
    separate register spill appended by the emitter. -/
theorem indexedGuardSuffix (b : CodeBuf) (g : WindowGuardPlan) (tbl : Int32)
    (miss : UInt32) (calls spill : Bool) :
    emitX64IndexedWinGuard b g tbl miss calls spill =
      let core := (mkX64IdxGuardBufs b g tbl miss calls).b14
      if spill then emitMovqXmmFromGpr core (winSpillXmm g.winSlot) (winHostReg g.winSlot)
      else core := by rfl

#trjitt_verify_axioms indexedGuardSuffix

/-- Resolved byte offsets and branch lengths for `emitX64IndexedWinGuard` inside a final image
    (supports both pre-relaxation `jccRel32` = 6 B and post-relaxation `jccRel8` = 2 B). -/
structure X64IndexedWinGuardOffsets where
  off1        : Nat
  jcc1L       : Nat
  offSubStart : Nat
  offSubEnd   : Nat
  jcc3L       : Nat
  offAddEnd   : Nat

/-- Placement of the indexed guard prefix and an optional legacy stack spill
    inside a resolved Zen 5 image `buf` starting at `startOff` and ending at `endOff`, with all
    conditional exit jumps resolved (`jccRel32` or relaxed `jccRel8`) to `missOff`. -/
structure X64IndexedWinGuardLoaded (buf : ByteArray) (base : Addr) (feat : Features)
    (b : CodeBuf) (startOff missOff endOff : Nat) (offs : X64IndexedWinGuardOffsets)
    (g : WindowGuardPlan) (tblAdjOff : Int32) (missTarget : UInt32)
    (hasInternalCalls needSpill : Bool) : Prop where
  emWinStart : X64Proofs.EmittedAt b (emitX64WinStart b (winHostReg g.winSlot) g.baseReg g.minOff) buf startOff
  hoff1 : offs.off1 = startOff + ((emitX64WinStart b (winHostReg g.winSlot) g.baseReg g.minOff).bytes.size - b.bytes.size)
  emMov1 : let b1 := (mkX64IdxGuardBufs b g tblAdjOff missTarget hasInternalCalls).b1
           X64Proofs.EmittedAt b1 (emitMov64rr b1 rax (winHostReg g.winSlot)) buf offs.off1
  emShr1 : let b2 := (mkX64IdxGuardBufs b g tblAdjOff missTarget hasInternalCalls).b2
           X64Proofs.EmittedAt b2 (emitShift64imm b2 .shr rax 32) buf (offs.off1 + 3)
  emCmp4 : let b3 := (mkX64IdxGuardBufs b g tblAdjOff missTarget hasInternalCalls).b3
           X64Proofs.EmittedAt b3 (emitAlu32ri32 b3 .cmp rax 4) buf (offs.off1 + 7)
  br1    : X64JccResolved buf base feat (offs.off1 + 7 + (alu32ri32 .cmp rax 4).length) offs.jcc1L missOff .a
  emShl1 : let b5 := (mkX64IdxGuardBufs b g tblAdjOff missTarget hasInternalCalls).b5
           X64Proofs.EmittedAt b5 (emitShift32imm b5 .shl rax 4)
             buf (offs.off1 + 7 + (alu32ri32 .cmp rax 4).length + offs.jcc1L)
  emLoadLen : let b6 := (mkX64IdxGuardBufs b g tblAdjOff missTarget hasInternalCalls).b6
              X64Proofs.EmittedAt b6
                (if hasInternalCalls then emitMov64rm (emitAdd64rm b6 rax rsp frameOffEntryRsp) rax rax (tblAdjOff + 8)
                 else emitMov64rmSib b6 rax rsp rax ⟨0, by decide⟩ (tblAdjOff + 8))
                buf (offs.off1 + 7 + (alu32ri32 .cmp rax 4).length + offs.jcc1L + (shift32imm .shl rax 4).length)
  hoffSubStart : let b6 := (mkX64IdxGuardBufs b g tblAdjOff missTarget hasInternalCalls).b6
                 let b7 := if hasInternalCalls then emitMov64rm (emitAdd64rm b6 rax rsp frameOffEntryRsp) rax rax (tblAdjOff + 8)
                           else emitMov64rmSib b6 rax rsp rax ⟨0, by decide⟩ (tblAdjOff + 8)
                 offs.offSubStart = offs.off1 + 7 + (alu32ri32 .cmp rax 4).length + offs.jcc1L +
                   (shift32imm .shl rax 4).length + (b7.bytes.size - b6.bytes.size)
  emSubChunks : X64SubSpanChunksLoaded buf base feat missOff missTarget
                  (mkX64IdxGuardBufs b g tblAdjOff missTarget hasInternalCalls).b7
                  (x64SpanSubChunks g.span) offs.offSubStart offs.offSubEnd
  emCmpOff : let b8 := (mkX64IdxGuardBufs b g tblAdjOff missTarget hasInternalCalls).b8
             X64Proofs.EmittedAt b8 (emitAlu32rr b8 .cmp (winHostReg g.winSlot) rax) buf offs.offSubEnd
  br3      : X64JccResolved buf base feat (offs.offSubEnd + (alu32rr .cmp (winHostReg g.winSlot) rax).length) offs.jcc3L missOff .a
  emMov2   : let b10 := (mkX64IdxGuardBufs b g tblAdjOff missTarget hasInternalCalls).b10
             X64Proofs.EmittedAt b10 (emitMov64rr b10 rax (winHostReg g.winSlot))
               buf (offs.offSubEnd + (alu32rr .cmp (winHostReg g.winSlot) rax).length + offs.jcc3L)
  emShr2   : let b11 := (mkX64IdxGuardBufs b g tblAdjOff missTarget hasInternalCalls).b11
             X64Proofs.EmittedAt b11 (emitShift64imm b11 .shr rax 32)
               buf (offs.offSubEnd + (alu32rr .cmp (winHostReg g.winSlot) rax).length + offs.jcc3L + 3)
  emShl2   : let b12 := (mkX64IdxGuardBufs b g tblAdjOff missTarget hasInternalCalls).b12
             X64Proofs.EmittedAt b12 (emitShift32imm b12 .shl rax 4)
               buf (offs.offSubEnd + (alu32rr .cmp (winHostReg g.winSlot) rax).length + offs.jcc3L + 7)
  emAddAdj : let b13 := (mkX64IdxGuardBufs b g tblAdjOff missTarget hasInternalCalls).b13
             X64Proofs.EmittedAt b13
               (if hasInternalCalls then emitAdd64rm (emitAdd64rm b13 rax rsp frameOffEntryRsp) (winHostReg g.winSlot) rax tblAdjOff
                else emitAdd64rmSib b13 (winHostReg g.winSlot) rsp rax ⟨0, by decide⟩ tblAdjOff)
               buf (offs.offSubEnd + (alu32rr .cmp (winHostReg g.winSlot) rax).length + offs.jcc3L + 7 + (shift32imm .shl rax 4).length)
  hoffAddEnd : let b13 := (mkX64IdxGuardBufs b g tblAdjOff missTarget hasInternalCalls).b13
               let b14 := if hasInternalCalls then emitAdd64rm (emitAdd64rm b13 rax rsp frameOffEntryRsp) (winHostReg g.winSlot) rax tblAdjOff
                          else emitAdd64rmSib b13 (winHostReg g.winSlot) rsp rax ⟨0, by decide⟩ tblAdjOff
               offs.offAddEnd = offs.offSubEnd + (alu32rr .cmp (winHostReg g.winSlot) rax).length + offs.jcc3L + 7 +
                 (shift32imm .shl rax 4).length + (b14.bytes.size - b13.bytes.size)
  emSpill  : if needSpill then
               let spillOff : Int32 := if g.winSlot == 0 then frameOffWin0Spill else frameOffWin1Spill
               let b14 := (mkX64IdxGuardBufs b g tblAdjOff missTarget hasInternalCalls).b14
               X64Proofs.EmittedAt b14 (emitMov64mr b14 rsp spillOff (winHostReg g.winSlot)) buf offs.offAddEnd ∧
               endOff = offs.offAddEnd + (mov64mr rsp spillOff (winHostReg g.winSlot)).length
             else
               endOff = offs.offAddEnd

/-! ### 3.6 Modular Step Proofs for `emitX64WinStart`, `emitX64SubSpanChunks`, & Table Lookups -/

private theorem x64_hostReg_ne_rax (i : Fin 10) : hostReg i ≠ rax := by revert i; decide
private theorem x64_hostReg_ne_rdx (i : Fin 10) : hostReg i ≠ rdx := by revert i; decide
private theorem x64_hostReg_ne_rcx (i : Fin 10) : hostReg i ≠ rcx := by revert i; decide
private theorem x64_hostReg_ne_rsp (i : Fin 10) : hostReg i ≠ rsp := by revert i; decide

private theorem x64_emittedAt_split {b0 b1 b2 : CodeBuf} {buf : ByteArray} {off : Nat}
    (hle1 : b0.bytes.size ≤ b1.bytes.size)
    (hle2 : b1.bytes.size ≤ b2.bytes.size)
    (hpre12 : CodeBuf.IsPrefix b1.bytes b2.bytes)
    (hem : X64Proofs.EmittedAt b0 b2 buf off) :
    X64Proofs.EmittedAt b0 b1 buf off ∧
    X64Proofs.EmittedAt b1 b2 buf (off + (b1.bytes.size - b0.bytes.size)) := by
  refine ⟨⟨hle1, by have := hem.2.1; omega, fun i hi => ?_⟩,
          ⟨hle2, by have := hem.2.1; omega, fun i hi => ?_⟩⟩
  · have h1 := hem.2.2 i (by omega)
    have h2 := hpre12.2 (b0.bytes.size + i) (by omega)
    exact h1.trans h2
  · have h1 := hem.2.2 ((b1.bytes.size - b0.bytes.size) + i) (by omega)
    have hadd1 : off + (b1.bytes.size - b0.bytes.size) + i = off + (b1.bytes.size - b0.bytes.size + i) := by omega
    have hadd2 : b0.bytes.size + (b1.bytes.size - b0.bytes.size + i) = b1.bytes.size + i := by omega
    rw [hadd1, h1, hadd2]

private theorem exec_x64WinStart (prof : Profile) (arena : NativeArena) (vm : VmState)
    (buf : ByteArray) (b : CodeBuf) (off spOff : Nat)
    (wReg : X64Reg) (baseReg : Sbpf.Reg) (minOff : Int32) (s : State)
    (hreg : baseReg.toNat < 11)
    (_hwNeRsp : wReg ≠ rsp)
    (hload : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf)
    (hrel : X64SimRel vm s)
    (hac : s.cpu.rflags.ac = false)
    (hspEq : s.cpu.gpr.get rsp = Addr.add arena.hostSpSpan.base spOff)
    (hpermSpR : X86SpanPerm prof.feat s arena.hostSpSpan .read)
    (hspR10 : spOff + 40 ≤ arena.hostSpSpan.len)
    (hr10 : baseReg.toNat = 10 →
      ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add arena.hostSpSpan.base (spOff + 32)) 8) =
        (vm.getReg baseReg).toBitVec)
    (hrip : s.cpu.rip = Addr.add arena.codeSpan.base off)
    (hem : X64Proofs.EmittedAt b (emitX64WinStart b wReg baseReg minOff) buf off) :
    ∃ k : Nat,
      ExecSteps prof k s (fun s' =>
        StateAtFlags s s'
          (Addr.add arena.codeSpan.base (off + ((emitX64WinStart b wReg baseReg minOff).bytes.size - b.bytes.size)))
          (s.cpu.gpr.set wReg (vm.getReg baseReg + sext32To64 minOff).toBitVec)
          (fun f' => f'.ac = false)) := by
  have hsextEq : minOff.toBitVec.signExtend 64 = (sext32To64 minOff).toBitVec := by
    rw [sext32To64_toBitVec]
  have haddEq : (vm.getReg baseReg).toBitVec + minOff.toBitVec.signExtend 64 =
      (vm.getReg baseReg + sext32To64 minOff).toBitVec := by
    rw [hsextEq]; rfl
  unfold emitX64WinStart at hem ⊢
  by_cases hlt10 : baseReg.toNat < 10
  · simp only [hlt10, ↓reduceIte] at hem ⊢
    have hbaseVal : s.cpu.gpr.get (hostRegOf baseReg) = (vm.getReg baseReg).toBitVec := by
      have h1 := x64SimRel_read hrel hlt10
      have h2 : hostRegOf baseReg = hostReg ⟨baseReg.toNat, hlt10⟩ := by
        unfold hostRegOf; simp [hlt10]
      rw [h2]; exact h1
    by_cases hm0 : minOff == 0
    · simp only [hm0, ↓reduceIte] at hem ⊢
      have hminZ : minOff = 0 := beq_iff_eq.mp hm0
      have hzero : sext32To64 minOff = 0 := by rw [hminZ]; decide
      obtain ⟨hb, hsz⟩ := hem.to_bytesAt hload (emitMov64rr_bytes b wReg (hostRegOf baseReg))
      have hlen3 : (mov64rr wReg (hostRegOf baseReg)).length = 3 := rfl
      refine ⟨1, (step_mov64rr_ac prof s wReg (hostRegOf baseReg) hrel.1 (by rw [hrip]; exact hb)).mono fun s' ⟨hst, hfl⟩ => ?_⟩
      refine ⟨?_, by rw [hfl]; exact hac⟩
      have hval : s.cpu.gpr.get (hostRegOf baseReg) = (vm.getReg baseReg + sext32To64 minOff).toBitVec := by
        rw [hbaseVal, hzero]; simp
      simpa only [hrip, addr_add_add, hsz, hlen3, hval] using hst
    · simp only [hm0, Bool.false_eq_true, ↓reduceIte] at hem ⊢
      obtain ⟨hb, hsz⟩ := hem.to_bytesAt hload (emitLea64Disp_bytes b wReg (hostRegOf baseReg) minOff)
      refine ⟨1, (step_lea64Disp prof s wReg (hostRegOf baseReg) minOff hrel.1 (by rw [hrip]; exact hb)).mono fun s' ⟨hst, hfl⟩ => ?_⟩
      refine ⟨?_, by rw [hfl]; exact hac⟩
      simpa only [hrip, addr_add_add, hsz, hbaseVal, haddEq] using hst
  · simp only [hlt10, ↓reduceIte] at hem ⊢
    have heq10 : baseReg.toNat = 10 := by omega
    have hr10' := hr10 heq10
    have hea32 : s.cpu.gpr.get rsp + frameOffGuestR10.toBitVec.signExtend 64 =
        Addr.add arena.hostSpSpan.base (spOff + 32) := by
      rw [hspEq, show frameOffGuestR10.toBitVec.signExtend 64 = BitVec.ofNat 64 32 by decide, addr_add_bv]
    by_cases hm0 : minOff == 0
    · simp only [hm0, ↓reduceIte] at hem ⊢
      have hminZ : minOff = 0 := beq_iff_eq.mp hm0
      have hzero : sext32To64 minOff = 0 := by rw [hminZ]; decide
      obtain ⟨hb, hsz⟩ := hem.to_bytesAt hload (emitMov64rm_bytes b wReg rsp frameOffGuestR10)
      refine ⟨1, (step_mov64rm_ac prof s wReg rsp frameOffGuestR10 arena.hostSpSpan (spOff + 32)
        hrel.1 hac hpermSpR (by omega) hea32 (by rw [hrip]; exact hb)).mono fun s' ⟨hst, hfl⟩ => ?_⟩
      refine ⟨?_, by rw [hfl]; exact hac⟩
      have hval : (vm.getReg baseReg).toBitVec = (vm.getReg baseReg + sext32To64 minOff).toBitVec := by
        rw [hzero]; simp
      simpa only [hrip, addr_add_add, hsz, hr10', hval] using hst
    · simp only [hm0, Bool.false_eq_true, ↓reduceIte] at hem ⊢
      let b1 := emitMov64rm b wReg rsp frameOffGuestR10
      have hpre1 : CodeBuf.IsPrefix b.bytes b1.bytes := by
        simp only [b1, emitMov64rm_bytes]; exact CodeBuf.isPrefix_pushBytes _ _
      have hpre2 : CodeBuf.IsPrefix b1.bytes (emitLea64Disp b1 wReg wReg minOff).bytes := by
        rw [emitLea64Disp_bytes]; exact CodeBuf.isPrefix_pushBytes _ _
      obtain ⟨hem1, hem2⟩ := x64_emittedAt_split hpre1.1 hpre2.1 hpre2 hem
      obtain ⟨hb1, hsz1⟩ := hem1.to_bytesAt hload (emitMov64rm_bytes b wReg rsp frameOffGuestR10)
      have hszAll : (emitLea64Disp b1 wReg wReg minOff).bytes.size - b.bytes.size =
          (mov64rm wReg rsp frameOffGuestR10).length + (lea64Disp wReg wReg minOff).length := by
        have h1 : b1.bytes.size = b.bytes.size + (mov64rm wReg rsp frameOffGuestR10).length := by
          simp [b1, emitMov64rm_bytes, CodeBuf.pushBytes_size]
        have h2 : (emitLea64Disp b1 wReg wReg minOff).bytes.size =
            b1.bytes.size + (lea64Disp wReg wReg minOff).length := by
          simp [emitLea64Disp_bytes, CodeBuf.pushBytes_size]
        omega
      refine ⟨2, ?_⟩
      refine ExecSteps.trans (n1 := 1) (n2 := 1)
        (step_mov64rm_ac prof s wReg rsp frameOffGuestR10 arena.hostSpSpan (spOff + 32)
          hrel.1 hac hpermSpR (by omega) hea32 (by rw [hrip]; exact hb1)) fun s1 ⟨hst1, hfl1⟩ => ?_
      have hload1 := loadedX64_of_same_mem_pkru hload (by rw [hst1.proc_eq]) hst1.pkru_eq
      obtain ⟨hb2, _⟩ := hem2.to_bytesAt hload1 (emitLea64Disp_bytes b1 wReg wReg minOff)
      have hrip1 : s1.cpu.rip = Addr.add arena.codeSpan.base (off + (mov64rm wReg rsp frameOffGuestR10).length) := by
        rw [hst1.rip_eq, hrip, addr_add_add]
      refine (step_lea64Disp prof s1 wReg wReg minOff hst1.tf_false (by rw [hrip1, ← hsz1]; exact hb2)).mono fun s2 ⟨hst2, hfl2⟩ => ?_
      have hgpr2 : s2.cpu.gpr = s.cpu.gpr.set wReg (vm.getReg baseReg + sext32To64 minOff).toBitVec := by
        rw [hst2.gprs_eq, hst1.gprs_eq, gprs_get_set_self, gprs_set_set_self, hr10', haddEq]
      have hrip2 : s2.cpu.rip = Addr.add arena.codeSpan.base
          (off + ((emitLea64Disp b1 wReg wReg minOff).bytes.size - b.bytes.size)) := by
        rw [hst2.rip_eq, hrip1, addr_add_add, hszAll, Nat.add_assoc]
      have hac2 : s2.cpu.rflags.ac = false := by rw [hfl2, hfl1]; exact hac
      exact ⟨⟨hst2.proc_eq.trans hst1.proc_eq, hst2.pkru_eq.trans hst1.pkru_eq, hrip2, hst2.tf_false, hgpr2, hst2.vec_eq.trans hst1.vec_eq, hst2.thread_eq.trans hst1.thread_eq, hst2.acdf_eq.trans hst1.acdf_eq⟩, hac2⟩

/-- Exact step count executed by `emitX64SubSpanChunks` starting with `rax = cur`. -/
def x64SubSpanSteps : List Int32 → Nat → Nat
  | [], _ => 0
  | c :: cs, cur =>
    if cur < c.toInt.toNat then 2
    else 2 + x64SubSpanSteps cs (cur - c.toInt.toNat)

private theorem exec_x64SubSpanChunks (prof : Profile) (buf : ByteArray) (base : Addr)
    (missOff : Nat) (missTarget : UInt32) :
    ∀ (chunks : List Int32) (b : CodeBuf) (startOff endOff : Nat) (s : State),
      (∀ c ∈ chunks, 0 ≤ c.toInt) →
      CodeBuf.LoadedX64 prof.feat s base buf →
      s.cpu.rflags.tf = false →
      s.cpu.rflags.ac = false →
      s.cpu.rip = Addr.add base startOff →
      X64SubSpanChunksLoaded buf base prof.feat missOff missTarget b chunks startOff endOff →
      let total := chunks.foldl (fun acc c => acc + c.toInt.toNat) 0
      ExecSteps prof (x64SubSpanSteps chunks (s.cpu.gpr.get rax).toNat) s (fun s' =>
        if (s.cpu.gpr.get rax).toNat < total then
          StateAtFlags s s' (Addr.add base missOff)
            (s.cpu.gpr.set rax (s'.cpu.gpr.get rax))
            (fun f' => f'.ac = false)
        else
          StateAtFlags s s' (Addr.add base endOff)
            (s.cpu.gpr.set rax (s.cpu.gpr.get rax - BitVec.ofNat 64 total))
            (fun f' => f'.ac = false)) := by
  intro chunks
  induction chunks with
  | nil =>
    intro b startOff endOff s _ _ htf hac hrip hcl
    cases hcl
    refine ExecSteps.zero ?_
    simp only [List.foldl, Nat.not_lt_zero, ↓reduceIte, BitVec.sub_zero]
    refine ⟨⟨rfl, rfl, hrip, htf, ?_, rfl, rfl, rfl⟩, hac⟩
    apply gprs_ext; intro r
    by_cases hr : r = rax
    · subst hr; rw [gprs_get_set_self]
    · rw [gprs_get_set_ne _ (Ne.symm hr)]
  | cons c cs ih =>
    intro b startOff endOff s hnn hload htf hac hrip hcl
    cases hcl with
    | cons _ _ _ _ jccLen _ hemSub hjcc hrest =>
      have hcNn : 0 ≤ c.toInt := hnn c (List.mem_cons_self ..)
      have hcLt : c.toInt.toNat < 2 ^ 31 := by
        have := c.toInt_lt; omega
      have hcSext : c.toBitVec.signExtend 64 = BitVec.ofNat 64 c.toInt.toNat := by
        have hci : c.toBitVec.toInt = (c.toInt.toNat : Int) := by
          change c.toInt = (c.toInt.toNat : Int); omega
        rw [← BitVec.ofInt_toInt (x := c.toBitVec.signExtend 64),
            BitVec.toInt_signExtend_of_le (by omega), hci, BitVec.ofInt_natCast]
      have hcNat : (c.toBitVec.signExtend 64).toNat = c.toInt.toNat := by
        rw [hcSext, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hfoldShift : ∀ (l : List Int32) (init : Nat),
          l.foldl (fun acc x => acc + x.toInt.toNat) init =
          init + l.foldl (fun acc x => acc + x.toInt.toNat) 0 := by
        intro l; induction l with
        | nil => intro init; simp
        | cons x xs ihx =>
          intro init; simp only [List.foldl]
          rw [ihx (init + x.toInt.toNat), ihx (0 + x.toInt.toNat)]; omega
      have htot : (c :: cs).foldl (fun acc x => acc + x.toInt.toNat) 0 =
          c.toInt.toNat + cs.foldl (fun acc x => acc + x.toInt.toNat) 0 := by
        simp only [List.foldl, Nat.zero_add]; exact hfoldShift cs c.toInt.toNat
      obtain ⟨hbSub, _⟩ := hemSub.to_bytesAt hload (emitAlu64ri32_bytes b .sub rax c)
      dsimp only [x64SubSpanSteps]
      by_cases hltC : (s.cpu.gpr.get rax).toNat < c.toInt.toNat
      · -- Borrow on chunk `c` -> `JB` taken -> jump to `missOff`!
        simp only [hltC, ↓reduceIte]
        refine ExecSteps.trans (n1 := 1) (n2 := 1)
          (step_sub64ri32_flags_ac prof s rax c htf (by rw [hrip]; exact hbSub)) fun s1 ⟨hst1, hfl1⟩ => ?_
        have hload1 := loadedX64_of_same_mem_pkru hload (by rw [hst1.proc_eq]) hst1.pkru_eq
        have hrip1 : s1.cpu.rip = Addr.add base (startOff + (alu64ri32 .sub rax c).length) := by
          rw [hst1.rip_eq, hrip, addr_add_add]
        have hcondT : ({ s1.cpu.rflags with rf := false }).cond X64Cond.b.code = true := by
          rw [hfl1, rflags_cond_b_sub, hcNat, decide_eq_true hltC]
        refine (step_x64JccResolved_ac prof s1 buf base (startOff + (alu64ri32 .sub rax c).length)
          jccLen missOff .b hload1 hst1.tf_false hrip1 hjcc).mono fun s2 ⟨hst2, hfl2⟩ => ?_
        have hltTot : (s.cpu.gpr.get rax).toNat < (c :: cs).foldl (fun acc x => acc + x.toInt.toNat) 0 := by
          rw [htot]; omega
        simp only [hltTot, ↓reduceIte]
        have hrip2 : s2.cpu.rip = Addr.add base missOff := by
          simpa only [hcondT, ↓reduceIte] using hst2.rip_eq
        have hac2 : s2.cpu.rflags.ac = false := by
          rw [hfl2, hfl1]; simp [Rflags.arith, hac]
        have hgpr2 : s2.cpu.gpr = s.cpu.gpr.set rax (s2.cpu.gpr.get rax) := by
          rw [hst2.gprs_eq, hst1.gprs_eq, gprs_get_set_self]
        exact ⟨⟨hst2.proc_eq.trans hst1.proc_eq, hst2.pkru_eq.trans hst1.pkru_eq, hrip2, hst2.tf_false, hgpr2, hst2.vec_eq.trans hst1.vec_eq, hst2.thread_eq.trans hst1.thread_eq, hst2.acdf_eq.trans hst1.acdf_eq⟩, hac2⟩
      · -- No borrow on chunk `c` -> fall through `JB` and recurse on `cs`!
        simp only [hltC, ↓reduceIte]
        have hgeC : c.toInt.toNat ≤ (s.cpu.gpr.get rax).toNat := by omega
        have hsubNat : (s.cpu.gpr.get rax - c.toBitVec.signExtend 64).toNat =
            (s.cpu.gpr.get rax).toNat - c.toInt.toNat := by
          have hleBv : c.toBitVec.signExtend 64 ≤ s.cpu.gpr.get rax := by
            rw [BitVec.le_def, hcNat]; exact hgeC
          rw [BitVec.toNat_sub_of_le hleBv, hcNat]
        have hstepEq : 2 + x64SubSpanSteps cs ((s.cpu.gpr.get rax).toNat - c.toInt.toNat) =
            1 + (1 + x64SubSpanSteps cs ((s.cpu.gpr.get rax).toNat - c.toInt.toNat)) := by omega
        rw [hstepEq]
        refine ExecSteps.trans (n1 := 1) (n2 := 1 + x64SubSpanSteps cs ((s.cpu.gpr.get rax).toNat - c.toInt.toNat))
          (step_sub64ri32_flags_ac prof s rax c htf (by rw [hrip]; exact hbSub)) fun s1 ⟨hst1, hfl1⟩ => ?_
        have hload1 := loadedX64_of_same_mem_pkru hload (by rw [hst1.proc_eq]) hst1.pkru_eq
        have hrip1 : s1.cpu.rip = Addr.add base (startOff + (alu64ri32 .sub rax c).length) := by
          rw [hst1.rip_eq, hrip, addr_add_add]
        have hcondF : ({ s1.cpu.rflags with rf := false }).cond X64Cond.b.code = false := by
          rw [hfl1, rflags_cond_b_sub, hcNat, decide_eq_false hltC]
        refine ExecSteps.trans (n1 := 1) (n2 := x64SubSpanSteps cs ((s.cpu.gpr.get rax).toNat - c.toInt.toNat))
          (step_x64JccResolved_ac prof s1 buf base (startOff + (alu64ri32 .sub rax c).length)
            jccLen missOff .b hload1 hst1.tf_false hrip1 hjcc) fun s2 ⟨hst2, hfl2⟩ => ?_
        have hload2 := loadedX64_of_same_mem_pkru hload1 (by rw [hst2.proc_eq]) hst2.pkru_eq
        have hrip2 : s2.cpu.rip = Addr.add base (startOff + (alu64ri32 .sub rax c).length + jccLen) := by
          simpa only [hcondF, Bool.false_eq_true, ↓reduceIte] using hst2.rip_eq
        have hac2 : s2.cpu.rflags.ac = false := by
          rw [hfl2, hfl1]; simp [Rflags.arith, hac]
        have hrax2 : s2.cpu.gpr.get rax = s.cpu.gpr.get rax - c.toBitVec.signExtend 64 := by
          rw [hst2.gprs_eq, hst1.gprs_eq, gprs_get_set_self]
        have hrax2Nat : (s2.cpu.gpr.get rax).toNat = (s.cpu.gpr.get rax).toNat - c.toInt.toNat := by
          rw [hrax2, hsubNat]
        have hrec := ih (emitJccFixup (emitAlu64ri32 b .sub rax c) .b missTarget)
          (startOff + (alu64ri32 .sub rax c).length + jccLen) endOff s2
          (fun x hx => hnn x (List.mem_cons_of_mem _ hx)) hload2 hst2.tf_false hac2 hrip2 hrest
        rw [hrax2Nat] at hrec
        refine hrec.mono fun s3 h3 => ?_
        by_cases hltRest : (s.cpu.gpr.get rax).toNat - c.toInt.toNat < cs.foldl (fun acc x => acc + x.toInt.toNat) 0
        · have hltTot : (s.cpu.gpr.get rax).toNat < (c :: cs).foldl (fun acc x => acc + x.toInt.toNat) 0 := by
            rw [htot]; omega
          simp only [hltRest, ↓reduceIte] at h3
          simp only [hltTot, ↓reduceIte]
          obtain ⟨hst3, hfl3⟩ := h3
          have hgpr3 : s3.cpu.gpr = s.cpu.gpr.set rax (s3.cpu.gpr.get rax) := by
            conv => lhs; rw [hst3.gprs_eq, hst2.gprs_eq, hst1.gprs_eq, gprs_set_set_self]
          exact ⟨⟨hst3.proc_eq.trans (hst2.proc_eq.trans hst1.proc_eq),
                  hst3.pkru_eq.trans (hst2.pkru_eq.trans hst1.pkru_eq),
                  hst3.rip_eq, hst3.tf_false, hgpr3, hst3.vec_eq.trans (hst2.vec_eq.trans hst1.vec_eq), hst3.thread_eq.trans (hst2.thread_eq.trans hst1.thread_eq), hst3.acdf_eq.trans (hst2.acdf_eq.trans hst1.acdf_eq)⟩, hfl3⟩
        · have hgeTot : ¬ ((s.cpu.gpr.get rax).toNat < (c :: cs).foldl (fun acc x => acc + x.toInt.toNat) 0) := by
            rw [htot]; omega
          simp only [hltRest, ↓reduceIte] at h3
          simp only [hgeTot, ↓reduceIte]
          obtain ⟨hst3, hfl3⟩ := h3
          have hgpr3 : s3.cpu.gpr = s.cpu.gpr.set rax
              (s.cpu.gpr.get rax - BitVec.ofNat 64 ((c :: cs).foldl (fun acc x => acc + x.toInt.toNat) 0)) := by
            rw [hst3.gprs_eq, hrax2, hst2.gprs_eq, hst1.gprs_eq, gprs_set_set_self, hcSext, htot,
                BitVec.ofNat_add, BitVec.sub_sub]
          exact ⟨⟨hst3.proc_eq.trans (hst2.proc_eq.trans hst1.proc_eq),
                  hst3.pkru_eq.trans (hst2.pkru_eq.trans hst1.pkru_eq),
                  hst3.rip_eq, hst3.tf_false, hgpr3, hst3.vec_eq.trans (hst2.vec_eq.trans hst1.vec_eq), hst3.thread_eq.trans (hst2.thread_eq.trans hst1.thread_eq), hst3.acdf_eq.trans (hst2.acdf_eq.trans hst1.acdf_eq)⟩, hfl3⟩

/-- Helper: Step 3 (`mov rax, [tblBase + tag*16 + tblLenOff]`) across BOTH leaf and call modes. -/
private theorem exec_x64LoadLen (prof : Profile) (arena : NativeArena) (buf : ByteArray)
    (b6 : CodeBuf) (off spOff tblBaseOff tblAdjOffNat tag : Nat) (tblAdjOff : Int32)
    (hasInternalCalls : Bool) (s : State)
    (htagLe : tag ≤ 4)
    (htblOffNat : tblAdjOff.toInt = (tblAdjOffNat : Int))
    (htblOffLt : tblAdjOffNat + 8 < 2 ^ 31)
    (htblIn : tblBaseOff + tblAdjOffNat + 80 ≤ arena.hostSpSpan.len)
    (hload : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hspEq : s.cpu.gpr.get rsp = Addr.add arena.hostSpSpan.base spOff)
    (hraxEq : s.cpu.gpr.get rax = BitVec.ofNat 64 (tag * 16))
    (hpermSpR : X86SpanPerm prof.feat s arena.hostSpSpan .read)
    (hcallBase : if hasInternalCalls then
        spOff + 56 ≤ arena.hostSpSpan.len ∧
        ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add arena.hostSpSpan.base (spOff + 48)) 8) =
          Addr.add arena.hostSpSpan.base tblBaseOff
      else tblBaseOff = spOff)
    (hrip : s.cpu.rip = Addr.add arena.codeSpan.base off)
    (hem : X64Proofs.EmittedAt b6
      (if hasInternalCalls then emitMov64rm (emitAdd64rm b6 rax rsp frameOffEntryRsp) rax rax (tblAdjOff + 8)
       else emitMov64rmSib b6 rax rsp rax ⟨0, by decide⟩ (tblAdjOff + 8)) buf off) :
    ExecSteps prof (if hasInternalCalls then 2 else 1) s (fun s' =>
      let b7 := if hasInternalCalls then emitMov64rm (emitAdd64rm b6 rax rsp frameOffEntryRsp) rax rax (tblAdjOff + 8)
                else emitMov64rmSib b6 rax rsp rax ⟨0, by decide⟩ (tblAdjOff + 8)
      StateAtFlags s s' (Addr.add arena.codeSpan.base (off + (b7.bytes.size - b6.bytes.size)))
        (s.cpu.gpr.set rax (ZellicX86.ofBytesLE 64
          (readBytes s.proc.mm.mem (Addr.add arena.hostSpSpan.base (tblBaseOff + tblAdjOffNat + tag * 16 + 8)) 8)))
        (fun f' => f'.ac = false)) := by
  have htblLenSext : (tblAdjOff + 8 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 (tblAdjOffNat + 8) := by
    have hbv : tblAdjOff = Int32.ofInt tblAdjOffNat := by
      apply Int32.toInt_inj.mp
      rw [htblOffNat]; change (tblAdjOffNat : Int) = (BitVec.ofInt 32 (tblAdjOffNat : Int)).toInt
      rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
    rw [hbv]
    exact int32_ofNat_add_sext64 tblAdjOffNat 8 htblOffLt
  cases hasInternalCalls with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hcallBase hem ⊢
    obtain ⟨hb, hsz⟩ := hem.to_bytesAt hload (emitMov64rmSib_bytes b6 rax rsp rax ⟨0, by decide⟩ (tblAdjOff + 8))
    have hea : s.cpu.gpr.get rsp + s.cpu.gpr.get rax * BitVec.ofNat 64 (2 ^ (0 : Nat)) +
        (tblAdjOff + 8 : Int32).toBitVec.signExtend 64 =
        Addr.add arena.hostSpSpan.base (tblBaseOff + tblAdjOffNat + tag * 16 + 8) := by
      rw [hspEq, hraxEq, htblLenSext, hcallBase]
      simp only [Nat.pow_zero, BitVec.mul_one, addr_add_bv]
      congr 1; omega
    refine (step_mov64rmSib_ac prof s rax rsp rax ⟨0, by decide⟩ (tblAdjOff + 8) (by decide)
      arena.hostSpSpan (tblBaseOff + tblAdjOffNat + tag * 16 + 8) htf hac hpermSpR (by omega) hea
      (by rw [hrip]; exact hb)).mono fun s' ⟨hst, hfl⟩ => ?_
    exact ⟨by simpa only [hrip, addr_add_add, hsz] using hst, by rw [hfl]; exact hac⟩
  | true =>
    simp only [↓reduceIte] at hcallBase hem ⊢
    obtain ⟨hsp56, hentry⟩ := hcallBase
    let b6a := emitAdd64rm b6 rax rsp frameOffEntryRsp
    have hpre1 : CodeBuf.IsPrefix b6.bytes b6a.bytes := by
      simp only [b6a, emitAdd64rm_bytes]; exact CodeBuf.isPrefix_pushBytes _ _
    have hpre2 : CodeBuf.IsPrefix b6a.bytes (emitMov64rm b6a rax rax (tblAdjOff + 8)).bytes := by
      rw [emitMov64rm_bytes]; exact CodeBuf.isPrefix_pushBytes _ _
    obtain ⟨hem1, hem2⟩ := x64_emittedAt_split hpre1.1 hpre2.1 hpre2 hem
    obtain ⟨hb1, hsz1⟩ := hem1.to_bytesAt hload (emitAdd64rm_bytes b6 rax rsp frameOffEntryRsp)
    have hszAll : (emitMov64rm b6a rax rax (tblAdjOff + 8)).bytes.size - b6.bytes.size =
        (add64rm rax rsp frameOffEntryRsp).length + (mov64rm rax rax (tblAdjOff + 8)).length := by
      have h1 : b6a.bytes.size = b6.bytes.size + (add64rm rax rsp frameOffEntryRsp).length := by
        simp [b6a, emitAdd64rm_bytes, CodeBuf.pushBytes_size]
      have h2 : (emitMov64rm b6a rax rax (tblAdjOff + 8)).bytes.size =
          b6a.bytes.size + (mov64rm rax rax (tblAdjOff + 8)).length := by
        simp [emitMov64rm_bytes, CodeBuf.pushBytes_size]
      omega
    have hea1 : s.cpu.gpr.get rsp + frameOffEntryRsp.toBitVec.signExtend 64 =
        Addr.add arena.hostSpSpan.base (spOff + 48) := by
      rw [hspEq, show frameOffEntryRsp.toBitVec.signExtend 64 = BitVec.ofNat 64 48 by decide, addr_add_bv]
    refine ExecSteps.trans (n1 := 1) (n2 := 1)
      (step_add64rm_ac prof s rax rsp frameOffEntryRsp arena.hostSpSpan (spOff + 48)
        htf hac hpermSpR (by omega) hea1 (by rw [hrip]; exact hb1)) fun s1 ⟨hst1, hfl1⟩ => ?_
    have hload1 := loadedX64_of_same_mem_pkru hload (by rw [hst1.proc_eq]) hst1.pkru_eq
    have hperm1 := x86_spanPerm_of_same_mem_pkru hpermSpR (by rw [hst1.proc_eq]) hst1.pkru_eq
    obtain ⟨hb2, _⟩ := hem2.to_bytesAt hload1 (emitMov64rm_bytes b6a rax rax (tblAdjOff + 8))
    have hrip1 : s1.cpu.rip = Addr.add arena.codeSpan.base (off + (add64rm rax rsp frameOffEntryRsp).length) := by
      rw [hst1.rip_eq, hrip, addr_add_add]
    have hea2 : s1.cpu.gpr.get rax + (tblAdjOff + 8 : Int32).toBitVec.signExtend 64 =
        Addr.add arena.hostSpSpan.base (tblBaseOff + tblAdjOffNat + tag * 16 + 8) := by
      rw [hst1.gprs_eq, gprs_get_set_self, hraxEq, hentry, htblLenSext]
      rw [BitVec.add_comm (BitVec.ofNat 64 (tag * 16)), addr_add_bv, addr_add_bv]
      congr 1; omega
    refine (step_mov64rm_ac prof s1 rax rax (tblAdjOff + 8) arena.hostSpSpan
      (tblBaseOff + tblAdjOffNat + tag * 16 + 8) hst1.tf_false hfl1 hperm1 (by omega) hea2
      (by rw [hrip1, ← hsz1]; exact hb2)).mono fun s2 ⟨hst2, hfl2⟩ => ?_
    have hmem1 : s1.proc.mm.mem = s.proc.mm.mem := by rw [hst1.proc_eq]
    have hgpr2 : s2.cpu.gpr = s.cpu.gpr.set rax (ZellicX86.ofBytesLE 64
        (readBytes s.proc.mm.mem (Addr.add arena.hostSpSpan.base (tblBaseOff + tblAdjOffNat + tag * 16 + 8)) 8)) := by
      rw [hst2.gprs_eq, hst1.gprs_eq, gprs_set_set_self, hmem1]
    have hrip2 : s2.cpu.rip = Addr.add arena.codeSpan.base
        (off + ((emitMov64rm b6a rax rax (tblAdjOff + 8)).bytes.size - b6.bytes.size)) := by
      rw [hst2.rip_eq, hrip1, addr_add_add, hszAll, Nat.add_assoc]
    have hac2 : s2.cpu.rflags.ac = false := by rw [hfl2]; exact hfl1
    exact ⟨⟨hst2.proc_eq.trans hst1.proc_eq, hst2.pkru_eq.trans hst1.pkru_eq, hrip2, hst2.tf_false, hgpr2, hst2.vec_eq.trans hst1.vec_eq, hst2.thread_eq.trans hst1.thread_eq, hst2.acdf_eq.trans hst1.acdf_eq⟩, hac2⟩

/-- Helper: Step 6 (`add wReg, [tblBase + tag*16 + tblAdjOff]`) across BOTH leaf and call modes. -/
private theorem exec_x64AddAdj (prof : Profile) (arena : NativeArena) (buf : ByteArray)
    (b13 : CodeBuf) (off spOff tblBaseOff tblAdjOffNat tag : Nat) (wReg : X64Reg) (tblAdjOff : Int32)
    (hasInternalCalls : Bool) (s : State)
    (hwNeRax : wReg ≠ rax) (htagLe : tag ≤ 4)
    (htblOffNat : tblAdjOff.toInt = (tblAdjOffNat : Int))
    (htblOffLt : tblAdjOffNat + 8 < 2 ^ 31)
    (htblIn : tblBaseOff + tblAdjOffNat + 80 ≤ arena.hostSpSpan.len)
    (hload : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hspEq : s.cpu.gpr.get rsp = Addr.add arena.hostSpSpan.base spOff)
    (hraxEq : s.cpu.gpr.get rax = BitVec.ofNat 64 (tag * 16))
    (hpermSpR : X86SpanPerm prof.feat s arena.hostSpSpan .read)
    (hcallBase : if hasInternalCalls then
        spOff + 56 ≤ arena.hostSpSpan.len ∧
        ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add arena.hostSpSpan.base (spOff + 48)) 8) =
          Addr.add arena.hostSpSpan.base tblBaseOff
      else tblBaseOff = spOff)
    (hrip : s.cpu.rip = Addr.add arena.codeSpan.base off)
    (hem : X64Proofs.EmittedAt b13
      (if hasInternalCalls then emitAdd64rm (emitAdd64rm b13 rax rsp frameOffEntryRsp) wReg rax tblAdjOff
       else emitAdd64rmSib b13 wReg rsp rax ⟨0, by decide⟩ tblAdjOff) buf off) :
    ExecSteps prof (if hasInternalCalls then 2 else 1) s (fun s' =>
      let b14 := if hasInternalCalls then emitAdd64rm (emitAdd64rm b13 rax rsp frameOffEntryRsp) wReg rax tblAdjOff
                 else emitAdd64rmSib b13 wReg rsp rax ⟨0, by decide⟩ tblAdjOff
      let adj := ZellicX86.ofBytesLE 64
        (readBytes s.proc.mm.mem (Addr.add arena.hostSpSpan.base (tblBaseOff + tblAdjOffNat + tag * 16)) 8)
      StateAtFlags s s' (Addr.add arena.codeSpan.base (off + (b14.bytes.size - b13.bytes.size)))
        ((s.cpu.gpr.set rax (s'.cpu.gpr.get rax)).set wReg (s.cpu.gpr.get wReg + adj))
        (fun f' => f'.ac = false)) := by
  have htblAdjSext : tblAdjOff.toBitVec.signExtend 64 = BitVec.ofNat 64 tblAdjOffNat := by
    have hbv : tblAdjOff = Int32.ofInt tblAdjOffNat := by
      apply Int32.toInt_inj.mp
      rw [htblOffNat]; change (tblAdjOffNat : Int) = (BitVec.ofInt 32 (tblAdjOffNat : Int)).toInt
      rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
    rw [hbv]
    exact int32_ofNat_lt31_sext64 tblAdjOffNat (by omega)
  cases hasInternalCalls with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hcallBase hem ⊢
    obtain ⟨hb, hsz⟩ := hem.to_bytesAt hload (emitAdd64rmSib_bytes b13 wReg rsp rax ⟨0, by decide⟩ tblAdjOff)
    have hea : s.cpu.gpr.get rsp + s.cpu.gpr.get rax * BitVec.ofNat 64 (2 ^ (0 : Nat)) +
        tblAdjOff.toBitVec.signExtend 64 =
        Addr.add arena.hostSpSpan.base (tblBaseOff + tblAdjOffNat + tag * 16) := by
      rw [hspEq, hraxEq, htblAdjSext, hcallBase]
      simp only [Nat.pow_zero, BitVec.mul_one, addr_add_bv]
      congr 1; omega
    refine (step_add64rmSib_ac prof s wReg rsp rax ⟨0, by decide⟩ tblAdjOff (by decide)
      arena.hostSpSpan (tblBaseOff + tblAdjOffNat + tag * 16) htf hac hpermSpR (by omega) hea
      (by rw [hrip]; exact hb)).mono fun s' ⟨hst, hfl⟩ => ?_
    have hgpr' : s'.cpu.gpr = (s.cpu.gpr.set rax (s'.cpu.gpr.get rax)).set wReg
        (s.cpu.gpr.get wReg + ZellicX86.ofBytesLE 64
          (readBytes s.proc.mm.mem (Addr.add arena.hostSpSpan.base (tblBaseOff + tblAdjOffNat + tag * 16)) 8)) := by
      rw [hst.gprs_eq, gprs_get_set_ne _ hwNeRax]
      apply gprs_ext; intro r
      by_cases hw : r = wReg
      · subst hw; rw [gprs_get_set_self, gprs_get_set_self]
      · by_cases ha : r = rax
        · subst ha; rw [gprs_get_set_ne _ (Ne.symm hw), gprs_get_set_ne _ (Ne.symm hw), gprs_get_set_self]
        · rw [gprs_get_set_ne _ (Ne.symm hw), gprs_get_set_ne _ (Ne.symm hw), gprs_get_set_ne _ (Ne.symm ha)]
    exact ⟨⟨hst.proc_eq, hst.pkru_eq, by simpa only [hrip, addr_add_add, hsz] using hst.rip_eq,
            hst.tf_false, hgpr', hst.vec_eq, hst.thread_eq, hst.acdf_eq⟩, hfl⟩
  | true =>
    simp only [↓reduceIte] at hcallBase hem ⊢
    obtain ⟨hsp56, hentry⟩ := hcallBase
    let b13a := emitAdd64rm b13 rax rsp frameOffEntryRsp
    have hpre1 : CodeBuf.IsPrefix b13.bytes b13a.bytes := by
      simp only [b13a, emitAdd64rm_bytes]; exact CodeBuf.isPrefix_pushBytes _ _
    have hpre2 : CodeBuf.IsPrefix b13a.bytes (emitAdd64rm b13a wReg rax tblAdjOff).bytes :=
      (emitAdd64rm_bytes b13a wReg rax tblAdjOff) ▸ CodeBuf.isPrefix_pushBytes b13a.bytes _
    obtain ⟨hem1, hem2⟩ := x64_emittedAt_split hpre1.1 hpre2.1 hpre2 hem
    obtain ⟨hb1, hsz1⟩ := hem1.to_bytesAt hload (emitAdd64rm_bytes b13 rax rsp frameOffEntryRsp)
    have hszAll : (emitAdd64rm b13a wReg rax tblAdjOff).bytes.size - b13.bytes.size =
        (add64rm rax rsp frameOffEntryRsp).length + (add64rm wReg rax tblAdjOff).length := by
      have h1 : b13a.bytes.size = b13.bytes.size + (add64rm rax rsp frameOffEntryRsp).length := by
        simp [b13a, emitAdd64rm_bytes, CodeBuf.pushBytes_size]
      have h2 : (emitAdd64rm b13a wReg rax tblAdjOff).bytes.size =
          b13a.bytes.size + (add64rm wReg rax tblAdjOff).length := by
        rw [emitAdd64rm_bytes, CodeBuf.pushBytes_size, List.length_map]
      omega
    have hea1 : s.cpu.gpr.get rsp + frameOffEntryRsp.toBitVec.signExtend 64 =
        Addr.add arena.hostSpSpan.base (spOff + 48) := by
      rw [hspEq, show frameOffEntryRsp.toBitVec.signExtend 64 = BitVec.ofNat 64 48 by decide, addr_add_bv]
    refine ExecSteps.trans (n1 := 1) (n2 := 1)
      (step_add64rm_ac prof s rax rsp frameOffEntryRsp arena.hostSpSpan (spOff + 48)
        htf hac hpermSpR (by omega) hea1 (by rw [hrip]; exact hb1)) fun s1 ⟨hst1, hfl1⟩ => ?_
    have hload1 := loadedX64_of_same_mem_pkru hload (by rw [hst1.proc_eq]) hst1.pkru_eq
    have hperm1 := x86_spanPerm_of_same_mem_pkru hpermSpR (by rw [hst1.proc_eq]) hst1.pkru_eq
    obtain ⟨hb2, _⟩ := hem2.to_bytesAt hload1 (emitAdd64rm_bytes b13a wReg rax tblAdjOff)
    have hrip1 : s1.cpu.rip = Addr.add arena.codeSpan.base (off + (add64rm rax rsp frameOffEntryRsp).length) := by
      rw [hst1.rip_eq, hrip, addr_add_add]
    have hea2 : s1.cpu.gpr.get rax + tblAdjOff.toBitVec.signExtend 64 =
        Addr.add arena.hostSpSpan.base (tblBaseOff + tblAdjOffNat + tag * 16) := by
      rw [hst1.gprs_eq, gprs_get_set_self, hraxEq, hentry, htblAdjSext]
      rw [BitVec.add_comm (BitVec.ofNat 64 (tag * 16)), addr_add_bv, addr_add_bv]
      congr 1; omega
    refine (step_add64rm_ac prof s1 wReg rax tblAdjOff arena.hostSpSpan
      (tblBaseOff + tblAdjOffNat + tag * 16) hst1.tf_false hfl1 hperm1 (by omega) hea2
      (by rw [hrip1, ← hsz1]; exact hb2)).mono fun s2 ⟨hst2, hfl2⟩ => ?_
    have hmem1 : s1.proc.mm.mem = s.proc.mm.mem := by rw [hst1.proc_eq]
    have hw1 : s1.cpu.gpr.get wReg = s.cpu.gpr.get wReg := by
      rw [hst1.gprs_eq, gprs_get_set_ne _ hwNeRax.symm]
    have hrax2 : s2.cpu.gpr.get rax = s1.cpu.gpr.get rax := by
      rw [hst2.gprs_eq, gprs_get_set_ne _ hwNeRax]
    have hgpr2 : s2.cpu.gpr = (s.cpu.gpr.set rax (s2.cpu.gpr.get rax)).set wReg
        (s.cpu.gpr.get wReg + ZellicX86.ofBytesLE 64
          (readBytes s.proc.mm.mem (Addr.add arena.hostSpSpan.base (tblBaseOff + tblAdjOffNat + tag * 16)) 8)) := by
      rw [hrax2, hst2.gprs_eq, hw1, hmem1, hst1.gprs_eq, gprs_get_set_self]
    have hrip2 : s2.cpu.rip = Addr.add arena.codeSpan.base
        (off + ((emitAdd64rm b13a wReg rax tblAdjOff).bytes.size - b13.bytes.size)) := by
      rw [hst2.rip_eq, hrip1, addr_add_add, hszAll, Nat.add_assoc]
    exact ⟨⟨hst2.proc_eq.trans hst1.proc_eq, hst2.pkru_eq.trans hst1.pkru_eq, hrip2, hst2.tf_false, hgpr2, hst2.vec_eq.trans hst1.vec_eq, hst2.thread_eq.trans hst1.thread_eq, hst2.acdf_eq.trans hst1.acdf_eq⟩, hfl2⟩

/-! ### 3.7 Master Theorem: Full `ZellicX86` Specification `emitX64IndexedWinGuard_spec` -/

/-- **Indexed guard prefix and legacy stack suffix (universal over quiet oracles).**
    The production XMM suffix lies outside this trace. The indexed guard (using ONLY `rax` + `wReg` = `rdx`/`rcx`,
    covering BOTH leaf and internal-call modes, BOTH `needSpill = false/true`, BOTH pre-relaxation
    `jccRel32` and relaxed `jccRel8`, and ALL `span : UInt32 > 0`) that:
    - **On fast-path HIT (`indexedWinHits`):** lands at `Addr.add arena.codeSpan.base endOff` with
      `wReg = host_ptr + off32` satisfying full `CheckedWinPtrValid` (`WinValid` for `[minOff, minOff + span)`),
      optional `[rsp + spillOff]` updated to `host_ptr + off32` when `needSpill = true`, while
      preserving ALL 10 guest GPRs (`X64SimRel`), sibling window reg, `x64Cu` (`r15`), `x64FrameTop`
      (`rbp`), `rsp`, `CodeBuf.LoadedX64`, `X86GuestMemMapped`, `X86PrivNoAlias`, and `ac = false`!
    - **On MISS (`¬ indexedWinHits`):** branches cleanly to `Addr.add arena.codeSpan.base missOff`
      (`slow_or_deopt`) with `wReg = winStart`, zero memory writes (`s'.proc = s.proc`), and ALL
      10 guest GPRs (`X64SimRel`), sibling window reg, `x64Cu`, `x64FrameTop`, `rsp`,
      `CodeBuf.LoadedX64`, `X86GuestMemMapped`, and `ac = false` intact! -/
theorem emitX64IndexedWinGuard_spec (prof : Profile) (ver : Version) (cfg : AgaveConfig)
    (arena : NativeArena) (vm : VmState) (buf : ByteArray)
    (b : CodeBuf) (startOff missOff endOff spOff tblBaseOff tblAdjOffNat : Nat)
    (offs : X64IndexedWinGuardOffsets)
    (g : WindowGuardPlan) (tblAdjOff : Int32) (missTarget : UInt32)
    (hasInternalCalls needSpill : Bool) (s : State)
    (hreg : g.baseReg.toNat < 11)
    (hslot : g.winSlot = 0 ∨ g.winSlot = 1)
    (hspanPos : 0 < g.span.toNat)
    (hdisj : NativeArenaDisjoint arena)
    (hbands : CanonicalRegionBands vm.mem)
    (hna : X86PrivNoAlias s.proc.mm.mem)
    (hbufLen : buf.size ≤ arena.codeSpan.len)
    (hload : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf)
    (hrel : X64SimRel vm s)
    (hac : s.cpu.rflags.ac = false)
    (hmap : X86GuestMemMapped arena vm.mem s.proc.mm.mem)
    (hspEq : s.cpu.gpr.get rsp = Addr.add arena.hostSpSpan.base spOff)
    (hpermSpR : X86SpanPerm prof.feat s arena.hostSpSpan .read)
    (hpermSpW : needSpill = true → X86SpanPerm prof.feat s arena.hostSpSpan .write)
    (hspR10 : spOff + 40 ≤ arena.hostSpSpan.len)
    (hr10 : g.baseReg.toNat = 10 →
      ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add arena.hostSpSpan.base (spOff + 32)) 8) =
        (vm.getReg g.baseReg).toBitVec)
    (htblOffNat : tblAdjOff.toInt = (tblAdjOffNat : Int))
    (htblOffLt : tblAdjOffNat + 8 < 2 ^ 31)
    (htblIn : tblBaseOff + tblAdjOffNat + 80 ≤ arena.hostSpSpan.len)
    (hcallBase : if hasInternalCalls then
        spOff + 56 ≤ arena.hostSpSpan.len ∧
        ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add arena.hostSpSpan.base (spOff + 48)) 8) =
          Addr.add arena.hostSpSpan.base tblBaseOff
      else tblBaseOff = spOff)
    (htbl : X64IndexedTableLoaded ver cfg arena vm.mem g.writable tblBaseOff tblAdjOffNat s.proc.mm.mem)
    (hcode : X64IndexedWinGuardLoaded buf arena.codeSpan.base prof.feat b startOff missOff endOff offs
      g tblAdjOff missTarget hasInternalCalls needSpill)
    (hrip : s.cpu.rip = Addr.add arena.codeSpan.base startOff) :
    let wReg := winHostReg g.winSlot
    let siblingWinReg := if g.winSlot == 0 then x64Win1 else x64Win0
    let spillOff : Int32 := if g.winSlot == 0 then frameOffWin0Spill else frameOffWin1Spill
    let winStart : UInt64 := vm.getReg g.baseReg + sext32To64 g.minOff
    ∃ steps : Nat,
      ExecSteps prof steps s (fun s' =>
        CodeBuf.LoadedX64 prof.feat s' arena.codeSpan.base buf ∧
        X64SimRel vm s' ∧
        s'.cpu.rflags.ac = false ∧
        X86PrivNoAlias s'.proc.mm.mem ∧
        X86GuestMemMapped arena vm.mem s'.proc.mm.mem ∧
        s'.cpu.gpr.get siblingWinReg = s.cpu.gpr.get siblingWinReg ∧
        s'.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu ∧
        s'.cpu.gpr.get x64FrameTop = s.cpu.gpr.get x64FrameTop ∧
        s'.cpu.gpr.get rsp = s.cpu.gpr.get rsp ∧
        (indexedWinHits ver cfg arena vm.mem g winStart →
          s'.cpu.rip = Addr.add arena.codeSpan.base endOff ∧
          CheckedWinPtrValid arena vm g (s'.cpu.gpr.get wReg) ∧
          (needSpill = true →
            ZellicX86.ofBytesLE 64
              (readBytes s'.proc.mm.mem (Addr.add arena.hostSpSpan.base (spOff + spillOff.toInt.toNat)) 8) =
              s'.cpu.gpr.get wReg)) ∧
        (¬ indexedWinHits ver cfg arena vm.mem g winStart →
          s'.cpu.rip = Addr.add arena.codeSpan.base missOff ∧
          s'.cpu.gpr.get wReg = winStart.toBitVec ∧
          s'.proc = s.proc)) := by
  dsimp only
  let wReg := winHostReg g.winSlot
  let siblingWinReg := if g.winSlot == 0 then x64Win1 else x64Win0
  let spillOff : Int32 := if g.winSlot == 0 then frameOffWin0Spill else frameOffWin1Spill
  let winStart : UInt64 := vm.getReg g.baseReg + sext32To64 g.minOff
  let tag : Nat := (winStart.toBitVec >>> 32).toNat
  let off32 : Nat := (winStart.toBitVec.setWidth 32).toNat
  let entry : RegionTableEntry := mkRegionTableEntry ver cfg arena vm.mem g.writable tag
  have hwReg_cases : (wReg = rdx ∧ siblingWinReg = rcx ∧ spillOff = frameOffWin0Spill) ∨
      (wReg = rcx ∧ siblingWinReg = rdx ∧ spillOff = frameOffWin1Spill) := by
    rcases hslot with h0 | h1
    · left; dsimp only [wReg, siblingWinReg, spillOff, winHostReg]; rw [h0]; exact ⟨rfl, rfl, rfl⟩
    · right; dsimp only [wReg, siblingWinReg, spillOff, winHostReg]; rw [h1]; exact ⟨rfl, rfl, rfl⟩
  have hwNeRax : wReg ≠ rax := by rcases hwReg_cases with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> rw [h] <;> decide
  have hwNeRsp : wReg ≠ rsp := by rcases hwReg_cases with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> rw [h] <;> decide
  have hwNeSib : wReg ≠ siblingWinReg := by rcases hwReg_cases with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> rw [h1, h2] <;> decide
  have hwNeCu  : wReg ≠ x64Cu := by rcases hwReg_cases with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> rw [h] <;> decide
  have hwNeFt  : wReg ≠ x64FrameTop := by rcases hwReg_cases with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> rw [h] <;> decide
  have hsibNeRax : siblingWinReg ≠ rax := by rcases hwReg_cases with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> rw [h] <;> decide
  have hwNeGuest : ∀ i : Fin 10, hostReg i ≠ wReg := by
    intro i; rcases hwReg_cases with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> rw [h]
    · exact x64_hostReg_ne_rdx i
    · exact x64_hostReg_ne_rcx i
  have purePres : ∀ s' : State,
      s'.proc = s.proc → s'.cpu.pkru = s.cpu.pkru →
      s'.cpu.rflags.tf = false → s'.cpu.rflags.ac = false →
      (∀ r : X64Reg, r ≠ rax → r ≠ wReg → s'.cpu.gpr.get r = s.cpu.gpr.get r) →
      CodeBuf.LoadedX64 prof.feat s' arena.codeSpan.base buf ∧
      X64SimRel vm s' ∧
      s'.cpu.rflags.ac = false ∧
      X86PrivNoAlias s'.proc.mm.mem ∧
      X86GuestMemMapped arena vm.mem s'.proc.mm.mem ∧
      s'.cpu.gpr.get siblingWinReg = s.cpu.gpr.get siblingWinReg ∧
      s'.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu ∧
      s'.cpu.gpr.get x64FrameTop = s.cpu.gpr.get x64FrameTop ∧
      s'.cpu.gpr.get rsp = s.cpu.gpr.get rsp := fun s' hp hpk htf' hac' hregEq =>
    ⟨loadedX64_of_same_mem_pkru hload (by rw [hp]) hpk,
     ⟨htf', hrel.2.1, fun i => by rw [hregEq (hostReg i) (x64_hostReg_ne_rax i) (hwNeGuest i)]; exact hrel.2.2 i⟩,
     hac', by rw [hp]; exact hna, by rw [hp]; exact hmap,
     hregEq siblingWinReg hsibNeRax hwNeSib.symm,
     hregEq x64Cu (by decide) hwNeCu.symm,
     hregEq x64FrameTop (by decide) hwNeFt.symm,
     hregEq rsp (by decide) hwNeRsp.symm⟩
  have gprOnlyRaxW : ∀ (vRax vW : BitVec 64) (r : X64Reg), r ≠ rax → r ≠ wReg →
      ((s.cpu.gpr.set wReg vW).set rax vRax).get r = s.cpu.gpr.get r := fun vRax vW r hra hrw => by
    rw [gprs_get_set_ne _ hra.symm, gprs_get_set_ne _ hrw.symm]
  obtain ⟨k1, hstep1⟩ := exec_x64WinStart prof arena vm buf b startOff spOff wReg g.baseReg g.minOff s
    hreg hwNeRsp hload hrel hac hspEq hpermSpR hspR10 hr10 hrip hcode.emWinStart
  have hsh32 : ((winStart.toBitVec >>> 32).setWidth 32).toNat = tag := by
    have hlt32 : (winStart.toBitVec >>> 32).toNat < 2 ^ 32 := by
      rw [BitVec.toNat_ushiftRight]; have := winStart.toBitVec.isLt; omega
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt32]
  have h4nat : (4 : Int32).toBitVec.toNat = 4 := by decide
  by_cases htagHi : 4 < tag
  · -- MISS at Branch 1 (`tag > 4`): `k1 + 4` steps total
    have hnotHit : ¬ indexedWinHits ver cfg arena vm.mem g winStart := fun ⟨hle, _, _⟩ => by omega
    refine ⟨k1 + 4, ?_⟩
    refine ExecSteps.trans (n1 := k1) (n2 := 4) hstep1 fun s1 ⟨hst1, hac1⟩ => ?_
    have hload1 := loadedX64_of_same_mem_pkru hload (by rw [hst1.proc_eq]) hst1.pkru_eq
    have hrip1 : s1.cpu.rip = Addr.add arena.codeSpan.base offs.off1 := by
      rw [hst1.rip_eq, hcode.hoff1]
    obtain ⟨hbMov1, _⟩ := hcode.emMov1.to_bytesAt hload1 (emitMov64rr_bytes _ rax wReg)
    refine ExecSteps.trans (n1 := 1) (n2 := 3)
      (step_mov64rr_ac prof s1 rax wReg hst1.tf_false (by rw [hrip1]; exact hbMov1)) fun s2 ⟨hst2, hfl2⟩ => ?_
    have hload2 := loadedX64_of_same_mem_pkru hload1 (by rw [hst2.proc_eq]) hst2.pkru_eq
    have hac2 : s2.cpu.rflags.ac = false := by rw [hfl2]; exact hac1
    have hrip2 : s2.cpu.rip = Addr.add arena.codeSpan.base (offs.off1 + 3) := by
      rw [hst2.rip_eq, hrip1, addr_add_add]
    obtain ⟨hbShr1, _⟩ := hcode.emShr1.to_bytesAt hload2 (emitShift64imm_bytes _ .shr rax 32)
    refine ExecSteps.trans (n1 := 1) (n2 := 2)
      (step_shift64imm_ac prof s2 .shr rax 32 hst2.tf_false hac2 (by rw [hrip2]; exact hbShr1)) fun s3 ⟨hst3, hac3⟩ => ?_
    have hload3 := loadedX64_of_same_mem_pkru hload2 (by rw [hst3.proc_eq]) hst3.pkru_eq
    have hrip3 : s3.cpu.rip = Addr.add arena.codeSpan.base (offs.off1 + 7) := by
      rw [hst3.rip_eq, hrip2, addr_add_add]
    obtain ⟨hbCmp4, _⟩ := hcode.emCmp4.to_bytesAt hload3 (emitAlu32ri32_bytes _ .cmp rax 4)
    refine ExecSteps.trans (n1 := 1) (n2 := 1)
      (step_cmp32ri32 prof s3 rax 4 hst3.tf_false (by rw [hrip3]; exact hbCmp4)) fun s4 ⟨hst4, hfl4⟩ => ?_
    have hload4 := loadedX64_of_same_mem_pkru hload3 (by rw [hst4.proc_eq]) hst4.pkru_eq
    have hrip4 : s4.cpu.rip = Addr.add arena.codeSpan.base (offs.off1 + 7 + (alu32ri32 .cmp rax 4).length) := by
      rw [hst4.rip_eq, hrip3, addr_add_add]
    have hrax3 : s3.cpu.gpr.get rax = winStart.toBitVec >>> 32 := by
      rw [hst3.gprs_eq, gprs_get_set_self, hst2.gprs_eq, gprs_get_set_self,
          hst1.gprs_eq, gprs_get_set_self]
      rfl
    have hcondT : ({ s4.cpu.rflags with rf := false }).cond X64Cond.a.code = true := by
      rw [hfl4, rflags_cond_a_sub, hrax3, hsh32, h4nat, decide_eq_true htagHi]
    refine (step_x64JccResolved_ac prof s4 buf arena.codeSpan.base
      (offs.off1 + 7 + (alu32ri32 .cmp rax 4).length) offs.jcc1L missOff .a
      hload4 hst4.tf_false hrip4 hcode.br1).mono fun s5 ⟨hst5, hfl5⟩ => ?_
    have hp5 : s5.proc = s.proc :=
      hst5.proc_eq.trans (hst4.proc_eq.trans (hst3.proc_eq.trans (hst2.proc_eq.trans hst1.proc_eq)))
    have hpk5 : s5.cpu.pkru = s.cpu.pkru :=
      hst5.pkru_eq.trans (hst4.pkru_eq.trans (hst3.pkru_eq.trans (hst2.pkru_eq.trans hst1.pkru_eq)))
    have hac5 : s5.cpu.rflags.ac = false := by rw [hfl5, hfl4]; simp [Rflags.arith, hac3]
    have hgpr5 : s5.cpu.gpr = (s.cpu.gpr.set wReg winStart.toBitVec).set rax (winStart.toBitVec >>> 32) := by
      rw [hst5.gprs_eq, hst4.gprs_eq, hst3.gprs_eq, hst2.gprs_eq, gprs_set_set_self,
          gprs_get_set_self, hst1.gprs_eq, gprs_get_set_self]; rfl
    have hpres := purePres s5 hp5 hpk5 hst5.tf_false hac5 (fun r hra hrw => by
      rw [hgpr5]; exact gprOnlyRaxW _ _ r hra hrw)
    refine ⟨hpres.1, hpres.2.1, hpres.2.2.1, hpres.2.2.2.1, hpres.2.2.2.2.1,
            hpres.2.2.2.2.2.1, hpres.2.2.2.2.2.2.1, hpres.2.2.2.2.2.2.2.1, hpres.2.2.2.2.2.2.2.2,
            fun hh => absurd hh hnotHit,
            fun _ => ⟨by simpa only [hcondT, ↓reduceIte] using hst5.rip_eq,
                      by rw [hgpr5, gprs_get_set_ne _ hwNeRax.symm, gprs_get_set_self], hp5⟩⟩
  · -- Fallthrough Branch 1 (`tag ≤ 4`)!
    have htagLe : tag ≤ 4 := by omega
    have hshlTag : (((winStart.toBitVec >>> 32).setWidth 32 <<< 4).setWidth 64) =
        BitVec.ofNat 64 (tag * 16) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, hsh32, Nat.shiftLeft_eq,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tag * 16 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : tag * 16 < 2 ^ 64)]
    let kLoadLen : Nat := if hasInternalCalls then 2 else 1
    let kSub : Nat := x64SubSpanSteps (x64SpanSubChunks g.span) entry.effLen.toNat
    let kAddAdj : Nat := if hasInternalCalls then 2 else 1
    let kSpill : Nat := if needSpill then 1 else 0
    have hchunksSum := x64SpanSubChunks_sum g.span
    -- Factor common prefix Steps 1..4b (`k1 + 5 + kLoadLen` steps -> state `s7` ready for `exec_x64SubSpanChunks`)
    have hprefixToS7 : ExecSteps prof (k1 + 5 + kLoadLen) s (fun s7 =>
        s7.proc = s.proc ∧
        s7.cpu.pkru = s.cpu.pkru ∧
        s7.cpu.rip = Addr.add arena.codeSpan.base offs.offSubStart ∧
        s7.cpu.rflags.tf = false ∧
        s7.cpu.rflags.ac = false ∧
        s7.cpu.gpr = (s.cpu.gpr.set wReg winStart.toBitVec).set rax entry.effLen.toBitVec) := by
      have hstp : k1 + 5 + kLoadLen = k1 + (1 + (1 + (1 + (1 + (1 + kLoadLen))))) := by omega
      rw [hstp]
      refine ExecSteps.trans (n1 := k1) (n2 := 1 + (1 + (1 + (1 + (1 + kLoadLen))))) hstep1 fun s1 ⟨hst1, hac1⟩ => ?_
      have hload1 := loadedX64_of_same_mem_pkru hload (by rw [hst1.proc_eq]) hst1.pkru_eq
      have hrip1 : s1.cpu.rip = Addr.add arena.codeSpan.base offs.off1 := by rw [hst1.rip_eq, hcode.hoff1]
      obtain ⟨hbMov1, _⟩ := hcode.emMov1.to_bytesAt hload1 (emitMov64rr_bytes _ rax wReg)
      refine ExecSteps.trans (n1 := 1) (n2 := 1 + (1 + (1 + (1 + kLoadLen))))
        (step_mov64rr_ac prof s1 rax wReg hst1.tf_false (by rw [hrip1]; exact hbMov1)) fun s2 ⟨hst2, hfl2⟩ => ?_
      have hload2 := loadedX64_of_same_mem_pkru hload1 (by rw [hst2.proc_eq]) hst2.pkru_eq
      have hac2 : s2.cpu.rflags.ac = false := by rw [hfl2]; exact hac1
      have hrip2 : s2.cpu.rip = Addr.add arena.codeSpan.base (offs.off1 + 3) := by rw [hst2.rip_eq, hrip1, addr_add_add]
      obtain ⟨hbShr1, _⟩ := hcode.emShr1.to_bytesAt hload2 (emitShift64imm_bytes _ .shr rax 32)
      refine ExecSteps.trans (n1 := 1) (n2 := 1 + (1 + (1 + kLoadLen)))
        (step_shift64imm_ac prof s2 .shr rax 32 hst2.tf_false hac2 (by rw [hrip2]; exact hbShr1)) fun s3 ⟨hst3, hac3⟩ => ?_
      have hload3 := loadedX64_of_same_mem_pkru hload2 (by rw [hst3.proc_eq]) hst3.pkru_eq
      have hrip3 : s3.cpu.rip = Addr.add arena.codeSpan.base (offs.off1 + 7) := by rw [hst3.rip_eq, hrip2, addr_add_add]
      obtain ⟨hbCmp4, _⟩ := hcode.emCmp4.to_bytesAt hload3 (emitAlu32ri32_bytes _ .cmp rax 4)
      refine ExecSteps.trans (n1 := 1) (n2 := 1 + (1 + kLoadLen))
        (step_cmp32ri32 prof s3 rax 4 hst3.tf_false (by rw [hrip3]; exact hbCmp4)) fun s4 ⟨hst4, hfl4⟩ => ?_
      have hload4 := loadedX64_of_same_mem_pkru hload3 (by rw [hst4.proc_eq]) hst4.pkru_eq
      have hrip4 : s4.cpu.rip = Addr.add arena.codeSpan.base (offs.off1 + 7 + (alu32ri32 .cmp rax 4).length) := by
        rw [hst4.rip_eq, hrip3, addr_add_add]
      have hrax3 : s3.cpu.gpr.get rax = winStart.toBitVec >>> 32 := by
        rw [hst3.gprs_eq, gprs_get_set_self, hst2.gprs_eq, gprs_get_set_self, hst1.gprs_eq, gprs_get_set_self]; rfl
      have hcondF1 : ({ s4.cpu.rflags with rf := false }).cond X64Cond.a.code = false := by
        rw [hfl4, rflags_cond_a_sub, hrax3, hsh32, h4nat, decide_eq_false htagHi]
      refine ExecSteps.trans (n1 := 1) (n2 := 1 + kLoadLen)
        (step_x64JccResolved_ac prof s4 buf arena.codeSpan.base
          (offs.off1 + 7 + (alu32ri32 .cmp rax 4).length) offs.jcc1L missOff .a
          hload4 hst4.tf_false hrip4 hcode.br1) fun s5 ⟨hst5, hfl5⟩ => ?_
      have hload5 := loadedX64_of_same_mem_pkru hload4 (by rw [hst5.proc_eq]) hst5.pkru_eq
      have hac5 : s5.cpu.rflags.ac = false := by rw [hfl5, hfl4]; simp [Rflags.arith, hac3]
      have hrip5 : s5.cpu.rip = Addr.add arena.codeSpan.base (offs.off1 + 7 + (alu32ri32 .cmp rax 4).length + offs.jcc1L) := by
        simpa only [hcondF1, Bool.false_eq_true, ↓reduceIte] using hst5.rip_eq
      obtain ⟨hbShl1, _⟩ := hcode.emShl1.to_bytesAt hload5 (emitShift32imm_bytes _ .shl rax 4)
      refine ExecSteps.trans (n1 := 1) (n2 := kLoadLen)
        (step_shift32imm_ac prof s5 .shl rax 4 hst5.tf_false hac5 (by rw [hrip5]; exact hbShl1)) fun s6 ⟨hst6, hac6⟩ => ?_
      have hp6 : s6.proc = s.proc :=
        hst6.proc_eq.trans (hst5.proc_eq.trans (hst4.proc_eq.trans (hst3.proc_eq.trans (hst2.proc_eq.trans hst1.proc_eq))))
      have hpk6 : s6.cpu.pkru = s.cpu.pkru :=
        hst6.pkru_eq.trans (hst5.pkru_eq.trans (hst4.pkru_eq.trans (hst3.pkru_eq.trans (hst2.pkru_eq.trans hst1.pkru_eq))))
      have hload6 := loadedX64_of_same_mem_pkru hload (by rw [hp6]) hpk6
      have hperm6 := x86_spanPerm_of_same_mem_pkru hpermSpR (by rw [hp6]) hpk6
      have hrip6 : s6.cpu.rip = Addr.add arena.codeSpan.base
          (offs.off1 + 7 + (alu32ri32 .cmp rax 4).length + offs.jcc1L + (shift32imm .shl rax 4).length) := by
        rw [hst6.rip_eq, hrip5, addr_add_add]
      have hgpr5 : s5.cpu.gpr = (s.cpu.gpr.set wReg winStart.toBitVec).set rax (winStart.toBitVec >>> 32) := by
        rw [hst5.gprs_eq, hst4.gprs_eq, hst3.gprs_eq, hst2.gprs_eq, gprs_set_set_self,
            gprs_get_set_self, hst1.gprs_eq, gprs_get_set_self]; rfl
      have hgpr6 : s6.cpu.gpr = (s.cpu.gpr.set wReg winStart.toBitVec).set rax (BitVec.ofNat 64 (tag * 16)) := by
        rw [hst6.gprs_eq, hgpr5, gprs_set_set_self, gprs_get_set_self]; exact congrArg _ hshlTag
      have hsp6 : s6.cpu.gpr.get rsp = Addr.add arena.hostSpSpan.base spOff := by
        rw [hgpr6, gprOnlyRaxW _ _ rsp (by decide) hwNeRsp.symm, hspEq]
      have hrax6 : s6.cpu.gpr.get rax = BitVec.ofNat 64 (tag * 16) := by rw [hgpr6, gprs_get_set_self]
      have hcallBase6 : if hasInternalCalls then
          spOff + 56 ≤ arena.hostSpSpan.len ∧
          ZellicX86.ofBytesLE 64 (readBytes s6.proc.mm.mem (Addr.add arena.hostSpSpan.base (spOff + 48)) 8) =
            Addr.add arena.hostSpSpan.base tblBaseOff
        else tblBaseOff = spOff := by rw [hp6]; exact hcallBase
      refine (exec_x64LoadLen prof arena buf _ _ spOff tblBaseOff tblAdjOffNat tag tblAdjOff hasInternalCalls s6
        htagLe htblOffNat htblOffLt htblIn hload6 hst6.tf_false hac6 hsp6 hrax6 hperm6 hcallBase6 hrip6 hcode.emLoadLen).mono
        fun s7 ⟨hst7, hac7⟩ => ?_
      refine ⟨hst7.proc_eq.trans hp6, hst7.pkru_eq.trans hpk6,
              by rw [hst7.rip_eq, hcode.hoffSubStart],
              hst7.tf_false, hac7,
              by rw [hst7.gprs_eq, hgpr6, gprs_set_set_self, hp6, (htbl tag htagLe).2]⟩
    -- Branch 2 split: `entry.effLen.toNat < g.span.toNat` (MISS) vs `g.span.toNat ≤ entry.effLen.toNat`
    by_cases hspanLt : entry.effLen.toNat < g.span.toNat
    · -- MISS at Branch 2 (`eff_len < span`): `k1 + 5 + kLoadLen + kSub` steps!
      have hnotHit : ¬ indexedWinHits ver cfg arena vm.mem g winStart := by
        intro ⟨_, hle, _⟩; dsimp only [entry, tag] at hspanLt; omega
      refine ⟨(k1 + 5 + kLoadLen) + kSub, ?_⟩
      refine ExecSteps.trans (n1 := k1 + 5 + kLoadLen) (n2 := kSub) hprefixToS7
        fun s7 ⟨hp7, hpk7, hrip7, htf7, hac7, hgpr7⟩ => ?_
      have hload7 := loadedX64_of_same_mem_pkru hload (by rw [hp7]) hpk7
      have hrax7 : s7.cpu.gpr.get rax = entry.effLen.toBitVec := by rw [hgpr7, gprs_get_set_self]
      have hsub := exec_x64SubSpanChunks prof buf arena.codeSpan.base missOff missTarget
        (x64SpanSubChunks g.span) _ offs.offSubStart offs.offSubEnd s7
        (x64SpanSubChunks_nonneg g.span) hload7 htf7 hac7 hrip7 hcode.emSubChunks
      rw [hrax7] at hsub
      refine hsub.mono fun s8 h8 => ?_
      have hlt8 : entry.effLen.toBitVec.toNat < (x64SpanSubChunks g.span).foldl (fun acc c => acc + c.toInt.toNat) 0 := by
        rw [hchunksSum]; exact hspanLt
      simp only [hlt8, ↓reduceIte] at h8
      obtain ⟨hst8, hac8⟩ := h8
      have hp8 : s8.proc = s.proc := hst8.proc_eq.trans hp7
      have hpk8 : s8.cpu.pkru = s.cpu.pkru := hst8.pkru_eq.trans hpk7
      have hgpr8 : s8.cpu.gpr = (s.cpu.gpr.set wReg winStart.toBitVec).set rax (s8.cpu.gpr.get rax) := by
        conv => lhs; rw [hst8.gprs_eq, hgpr7, gprs_set_set_self]
      have hpres := purePres s8 hp8 hpk8 hst8.tf_false hac8 (fun r hra hrw => by
        rw [hgpr8]; exact gprOnlyRaxW _ _ r hra hrw)
      refine ⟨hpres.1, hpres.2.1, hpres.2.2.1, hpres.2.2.2.1, hpres.2.2.2.2.1,
              hpres.2.2.2.2.2.1, hpres.2.2.2.2.2.2.1, hpres.2.2.2.2.2.2.2.1, hpres.2.2.2.2.2.2.2.2,
              fun hh => absurd hh hnotHit,
              fun _ => ⟨hst8.rip_eq,
                        by rw [hgpr8, gprs_get_set_ne _ hwNeRax.symm, gprs_get_set_self], hp8⟩⟩
    · -- Fallthrough Branch 2 (`g.span.toNat ≤ entry.effLen.toNat`)!
      have hspanLe : g.span.toNat ≤ entry.effLen.toNat := by omega
      have heffLe32 : entry.effLen.toNat ≤ 2 ^ 32 := mkRegionTableEntry_effLen_le ver cfg arena vm.mem g.writable tag
      have hrem32 : ((entry.effLen.toBitVec - BitVec.ofNat 64 g.span.toNat).setWidth 32).toNat =
          entry.effLen.toNat - g.span.toNat := by
        have heffBv : entry.effLen.toBitVec.toNat = entry.effLen.toNat := rfl
        have hspMod : g.span.toNat % 2 ^ 64 = g.span.toNat :=
          Nat.mod_eq_of_lt (by have := g.span.toBitVec.isLt; omega)
        have hleBv : BitVec.ofNat 64 g.span.toNat ≤ entry.effLen.toBitVec := by
          rw [BitVec.le_def, BitVec.toNat_ofNat, hspMod, heffBv]; exact hspanLe
        rw [BitVec.toNat_setWidth, BitVec.toNat_sub_of_le hleBv, BitVec.toNat_ofNat, hspMod, heffBv,
            Nat.mod_eq_of_lt (by omega : entry.effLen.toNat - g.span.toNat < 2 ^ 32)]
      -- Factor prefix through `cmp wReg_32, eax` (`(k1 + 5 + kLoadLen) + (kSub + 1)` steps -> `s9`)
      have hprefixToS9 : ExecSteps prof ((k1 + 5 + kLoadLen) + (kSub + 1)) s (fun s9 =>
          s9.proc = s.proc ∧
          s9.cpu.pkru = s.cpu.pkru ∧
          s9.cpu.rip = Addr.add arena.codeSpan.base (offs.offSubEnd + (alu32rr .cmp wReg rax).length) ∧
          s9.cpu.rflags.tf = false ∧
          s9.cpu.rflags.ac = false ∧
          ({ s9.cpu.rflags with rf := false }).cond X64Cond.a.code = decide (entry.effLen.toNat - g.span.toNat < off32) ∧
          s9.cpu.gpr = (s.cpu.gpr.set wReg winStart.toBitVec).set rax
            (entry.effLen.toBitVec - BitVec.ofNat 64 g.span.toNat)) := by
        refine ExecSteps.trans (n1 := k1 + 5 + kLoadLen) (n2 := kSub + 1) hprefixToS7
          fun s7 ⟨hp7, hpk7, hrip7, htf7, hac7, hgpr7⟩ => ?_
        have hload7 := loadedX64_of_same_mem_pkru hload (by rw [hp7]) hpk7
        have hrax7 : s7.cpu.gpr.get rax = entry.effLen.toBitVec := by rw [hgpr7, gprs_get_set_self]
        have hsub := exec_x64SubSpanChunks prof buf arena.codeSpan.base missOff missTarget
          (x64SpanSubChunks g.span) _ offs.offSubStart offs.offSubEnd s7
          (x64SpanSubChunks_nonneg g.span) hload7 htf7 hac7 hrip7 hcode.emSubChunks
        rw [hrax7] at hsub
        refine ExecSteps.trans (n1 := kSub) (n2 := 1) hsub fun s8 h8 => ?_
        have hge8 : ¬ (entry.effLen.toBitVec.toNat < (x64SpanSubChunks g.span).foldl (fun acc c => acc + c.toInt.toNat) 0) := by
          rw [hchunksSum]; change ¬ (entry.effLen.toNat < g.span.toNat); omega
        simp only [hge8, ↓reduceIte] at h8
        obtain ⟨hst8, hac8⟩ := h8
        have hp8 : s8.proc = s.proc := hst8.proc_eq.trans hp7
        have hpk8 : s8.cpu.pkru = s.cpu.pkru := hst8.pkru_eq.trans hpk7
        have hload8 := loadedX64_of_same_mem_pkru hload (by rw [hp8]) hpk8
        have hgpr8 : s8.cpu.gpr = (s.cpu.gpr.set wReg winStart.toBitVec).set rax
            (entry.effLen.toBitVec - BitVec.ofNat 64 g.span.toNat) := by
          rw [hst8.gprs_eq, hgpr7, gprs_set_set_self, hchunksSum]
        obtain ⟨hbCmpOff, _⟩ := hcode.emCmpOff.to_bytesAt hload8 (emitAlu32rr_bytes _ .cmp wReg rax)
        refine (step_cmp32rr prof s8 wReg rax hst8.tf_false (by rw [hst8.rip_eq]; exact hbCmpOff)).mono
          fun s9 ⟨hst9, hfl9⟩ => ?_
        refine ⟨hst9.proc_eq.trans hp8, hst9.pkru_eq.trans hpk8,
                by rw [hst9.rip_eq, hst8.rip_eq, addr_add_add],
                hst9.tf_false, by rw [hfl9]; simp [Rflags.arith, hac8],
                by rw [hfl9, rflags_cond_a_sub, hgpr8, gprs_get_set_self, gprs_get_set_ne _ hwNeRax.symm,
                       gprs_get_set_self, hrem32],
                by rw [hst9.gprs_eq, hgpr8]⟩
      -- Branch 3 split: `entry.effLen.toNat - g.span.toNat < off32` (MISS) vs HIT!
      by_cases hoffHi : entry.effLen.toNat - g.span.toNat < off32
      · -- MISS at Branch 3 (`off32 > eff_len - span`)!
        have hnotHit : ¬ indexedWinHits ver cfg arena vm.mem g winStart := by
          intro ⟨_, _, hle⟩; dsimp only [entry, tag, off32] at hoffHi; omega
        refine ⟨((k1 + 5 + kLoadLen) + (kSub + 1)) + 1, ?_⟩
        refine ExecSteps.trans (n1 := (k1 + 5 + kLoadLen) + (kSub + 1)) (n2 := 1) hprefixToS9
          fun s9 ⟨hp9, hpk9, hrip9, htf9, hac9, hcond9, hgpr9⟩ => ?_
        have hload9 := loadedX64_of_same_mem_pkru hload (by rw [hp9]) hpk9
        have hcondT3 : ({ s9.cpu.rflags with rf := false }).cond X64Cond.a.code = true := by
          rw [hcond9, decide_eq_true hoffHi]
        refine (step_x64JccResolved_ac prof s9 buf arena.codeSpan.base
          (offs.offSubEnd + (alu32rr .cmp wReg rax).length) offs.jcc3L missOff .a
          hload9 htf9 hrip9 hcode.br3).mono fun s10 ⟨hst10, hfl10⟩ => ?_
        have hp10 : s10.proc = s.proc := hst10.proc_eq.trans hp9
        have hpk10 : s10.cpu.pkru = s.cpu.pkru := hst10.pkru_eq.trans hpk9
        have hac10 : s10.cpu.rflags.ac = false := by rw [hfl10]; exact hac9
        have hgpr10 : s10.cpu.gpr = (s.cpu.gpr.set wReg winStart.toBitVec).set rax
            (entry.effLen.toBitVec - BitVec.ofNat 64 g.span.toNat) := by
          rw [hst10.gprs_eq, hgpr9]
        have hpres := purePres s10 hp10 hpk10 hst10.tf_false hac10 (fun r hra hrw => by
          rw [hgpr10]; exact gprOnlyRaxW _ _ r hra hrw)
        refine ⟨hpres.1, hpres.2.1, hpres.2.2.1, hpres.2.2.2.1, hpres.2.2.2.2.1,
                hpres.2.2.2.2.2.1, hpres.2.2.2.2.2.2.1, hpres.2.2.2.2.2.2.2.1, hpres.2.2.2.2.2.2.2.2,
                fun hh => absurd hh hnotHit,
                fun _ => ⟨by simpa only [hcondT3, ↓reduceIte] using hst10.rip_eq,
                          by rw [hgpr10, gprs_get_set_ne _ hwNeRax.symm, gprs_get_set_self], hp10⟩⟩
      · -- FAST-PATH HIT!! `indexedWinHits` holds -> `add wReg, [tblAdjOff]` (+ optional spill)!
        have hoffLe : off32 ≤ entry.effLen.toNat - g.span.toNat := by omega
        have hhit : indexedWinHits ver cfg arena vm.mem g winStart := ⟨htagLe, hspanLe, hoffLe⟩
        have hvalid := (indexedTableHit_sound ver cfg arena vm g hbands hspanPos hhit).1
        refine ⟨((k1 + 5 + kLoadLen) + (kSub + 1)) + (4 + kAddAdj + kSpill), ?_⟩
        refine ExecSteps.trans (n1 := (k1 + 5 + kLoadLen) + (kSub + 1)) (n2 := 4 + kAddAdj + kSpill) hprefixToS9
          fun s9 ⟨hp9, hpk9, hrip9, htf9, hac9, hcond9, hgpr9⟩ => ?_
        have hload9 := loadedX64_of_same_mem_pkru hload (by rw [hp9]) hpk9
        have hcondF3 : ({ s9.cpu.rflags with rf := false }).cond X64Cond.a.code = false := by
          rw [hcond9, decide_eq_false hoffHi]
        have hstp4 : 4 + kAddAdj + kSpill = 1 + (3 + kAddAdj + kSpill) := by omega
        rw [hstp4]
        refine ExecSteps.trans (n1 := 1) (n2 := 3 + kAddAdj + kSpill)
          (step_x64JccResolved_ac prof s9 buf arena.codeSpan.base
            (offs.offSubEnd + (alu32rr .cmp wReg rax).length) offs.jcc3L missOff .a
            hload9 htf9 hrip9 hcode.br3) fun s10 ⟨hst10, hfl10⟩ => ?_
        have hp10 : s10.proc = s.proc := hst10.proc_eq.trans hp9
        have hpk10 : s10.cpu.pkru = s.cpu.pkru := hst10.pkru_eq.trans hpk9
        have hload10 := loadedX64_of_same_mem_pkru hload (by rw [hp10]) hpk10
        have hac10 : s10.cpu.rflags.ac = false := by rw [hfl10]; exact hac9
        have hrip10 : s10.cpu.rip = Addr.add arena.codeSpan.base
            (offs.offSubEnd + (alu32rr .cmp wReg rax).length + offs.jcc3L) := by
          simpa only [hcondF3, Bool.false_eq_true, ↓reduceIte] using hst10.rip_eq
        obtain ⟨hbMov2, _⟩ := hcode.emMov2.to_bytesAt hload10 (emitMov64rr_bytes _ rax wReg)
        have hstp3 : 3 + kAddAdj + kSpill = 1 + (2 + kAddAdj + kSpill) := by omega
        rw [hstp3]
        refine ExecSteps.trans (n1 := 1) (n2 := 2 + kAddAdj + kSpill)
          (step_mov64rr_ac prof s10 rax wReg hst10.tf_false (by rw [hrip10]; exact hbMov2)) fun s11 ⟨hst11, hfl11⟩ => ?_
        have hload11 := loadedX64_of_same_mem_pkru hload10 (by rw [hst11.proc_eq]) hst11.pkru_eq
        have hac11 : s11.cpu.rflags.ac = false := by rw [hfl11]; exact hac10
        have hrip11 : s11.cpu.rip = Addr.add arena.codeSpan.base
            (offs.offSubEnd + (alu32rr .cmp wReg rax).length + offs.jcc3L + 3) := by
          rw [hst11.rip_eq, hrip10, addr_add_add]
        obtain ⟨hbShr2, _⟩ := hcode.emShr2.to_bytesAt hload11 (emitShift64imm_bytes _ .shr rax 32)
        have hstp2 : 2 + kAddAdj + kSpill = 1 + (1 + kAddAdj + kSpill) := by omega
        rw [hstp2]
        refine ExecSteps.trans (n1 := 1) (n2 := 1 + kAddAdj + kSpill)
          (step_shift64imm_ac prof s11 .shr rax 32 hst11.tf_false hac11 (by rw [hrip11]; exact hbShr2)) fun s12 ⟨hst12, hac12⟩ => ?_
        have hload12 := loadedX64_of_same_mem_pkru hload11 (by rw [hst12.proc_eq]) hst12.pkru_eq
        have hrip12 : s12.cpu.rip = Addr.add arena.codeSpan.base
            (offs.offSubEnd + (alu32rr .cmp wReg rax).length + offs.jcc3L + 7) := by
          rw [hst12.rip_eq, hrip11, addr_add_add]
        obtain ⟨hbShl2, _⟩ := hcode.emShl2.to_bytesAt hload12 (emitShift32imm_bytes _ .shl rax 4)
        have hstp1 : 1 + kAddAdj + kSpill = 1 + (kAddAdj + kSpill) := by omega
        rw [hstp1]
        refine ExecSteps.trans (n1 := 1) (n2 := kAddAdj + kSpill)
          (step_shift32imm_ac prof s12 .shl rax 4 hst12.tf_false hac12 (by rw [hrip12]; exact hbShl2)) fun s13 ⟨hst13, hac13⟩ => ?_
        have hp13 : s13.proc = s.proc := hst13.proc_eq.trans (hst12.proc_eq.trans (hst11.proc_eq.trans hp10))
        have hpk13 : s13.cpu.pkru = s.cpu.pkru := hst13.pkru_eq.trans (hst12.pkru_eq.trans (hst11.pkru_eq.trans hpk10))
        have hload13 := loadedX64_of_same_mem_pkru hload (by rw [hp13]) hpk13
        have hperm13 := x86_spanPerm_of_same_mem_pkru hpermSpR (by rw [hp13]) hpk13
        have hrip13 : s13.cpu.rip = Addr.add arena.codeSpan.base
            (offs.offSubEnd + (alu32rr .cmp wReg rax).length + offs.jcc3L + 7 + (shift32imm .shl rax 4).length) := by
          rw [hst13.rip_eq, hrip12, addr_add_add]
        have hgpr13 : s13.cpu.gpr = (s.cpu.gpr.set wReg winStart.toBitVec).set rax (BitVec.ofNat 64 (tag * 16)) := by
          rw [hst13.gprs_eq, hst12.gprs_eq, hst11.gprs_eq, hst10.gprs_eq, hgpr9,
              gprs_set_set_self, gprs_set_set_self, gprs_set_set_self,
              gprs_get_set_self, gprs_get_set_self, gprs_get_set_ne _ hwNeRax.symm, gprs_get_set_self]
          exact congrArg _ hshlTag
        have hsp13 : s13.cpu.gpr.get rsp = Addr.add arena.hostSpSpan.base spOff := by
          rw [hgpr13, gprOnlyRaxW _ _ rsp (by decide) hwNeRsp.symm, hspEq]
        have hrax13 : s13.cpu.gpr.get rax = BitVec.ofNat 64 (tag * 16) := by rw [hgpr13, gprs_get_set_self]
        have hcallBase13 : if hasInternalCalls then
            spOff + 56 ≤ arena.hostSpSpan.len ∧
            ZellicX86.ofBytesLE 64 (readBytes s13.proc.mm.mem (Addr.add arena.hostSpSpan.base (spOff + 48)) 8) =
              Addr.add arena.hostSpSpan.base tblBaseOff
          else tblBaseOff = spOff := by rw [hp13]; exact hcallBase
        refine ExecSteps.trans (n1 := kAddAdj) (n2 := kSpill)
          (exec_x64AddAdj prof arena buf _ _ spOff tblBaseOff tblAdjOffNat tag wReg tblAdjOff hasInternalCalls s13
            hwNeRax htagLe htblOffNat htblOffLt htblIn hload13 hst13.tf_false hac13 hsp13 hrax13 hperm13
            hcallBase13 hrip13 hcode.emAddAdj) fun s14 ⟨hst14, hac14⟩ => ?_
        have hp14 : s14.proc = s.proc := hst14.proc_eq.trans hp13
        have hpk14 : s14.cpu.pkru = s.cpu.pkru := hst14.pkru_eq.trans hpk13
        have hrip14 : s14.cpu.rip = Addr.add arena.codeSpan.base offs.offAddEnd := by
          rw [hst14.rip_eq, hcode.hoffAddEnd]
        have hw14 : s14.cpu.gpr.get wReg = winStart.toBitVec + entry.adjBase := by
          rw [hst14.gprs_eq, gprs_get_set_self, hgpr13, gprs_get_set_ne _ hwNeRax.symm, gprs_get_set_self, hp13]
          exact congrArg (winStart.toBitVec + ·) (htbl tag htagLe).1
        have hreg14 : ∀ r : X64Reg, r ≠ rax → r ≠ wReg → s14.cpu.gpr.get r = s.cpu.gpr.get r := by
          intro r hra hrw
          rw [hst14.gprs_eq, gprs_get_set_ne _ hrw.symm, gprs_get_set_ne _ hra.symm,
              hgpr13, gprOnlyRaxW _ _ r hra hrw]
        have hspOff_eq := hcode.emSpill
        cases needSpill with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hspOff_eq ⊢
          refine ExecSteps.zero ?_
          have hpres := purePres s14 hp14 hpk14 hst14.tf_false hac14 hreg14
          refine ⟨hpres.1, hpres.2.1, hpres.2.2.1, hpres.2.2.2.1, hpres.2.2.2.2.1,
                  hpres.2.2.2.2.2.1, hpres.2.2.2.2.2.2.1, hpres.2.2.2.2.2.2.2.1, hpres.2.2.2.2.2.2.2.2,
                  fun _ => ⟨by rw [hrip14, hspOff_eq], by rw [hw14]; exact hvalid, fun h => by cases h⟩,
                  fun hnh => absurd hhit hnh⟩
        | true =>
          simp only [↓reduceIte] at hspOff_eq ⊢
          obtain ⟨hemSp, hendEq⟩ := hspOff_eq
          have hload14 := loadedX64_of_same_mem_pkru hload (by rw [hp14]) hpk14
          have hpermW14 := x86_spanPerm_of_same_mem_pkru (hpermSpW rfl) (by rw [hp14]) hpk14
          have hspillSext : spillOff.toBitVec.signExtend 64 = BitVec.ofNat 64 spillOff.toInt.toNat := by
            rcases hwReg_cases with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [h] <;> decide
          have hspillBound : spOff + spillOff.toInt.toNat + 8 ≤ arena.hostSpSpan.len := by
            rcases hwReg_cases with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [h]
            · change spOff + 16 + 8 ≤ arena.hostSpSpan.len; omega
            · change spOff + 24 + 8 ≤ arena.hostSpSpan.len; omega
          have heaSp : s14.cpu.gpr.get rsp + spillOff.toBitVec.signExtend 64 =
              Addr.add arena.hostSpSpan.base (spOff + spillOff.toInt.toNat) := by
            rw [hreg14 rsp (by decide) hwNeRsp.symm, hspEq, hspillSext, addr_add_bv]
          obtain ⟨hbSp, _⟩ := hemSp.to_bytesAt hload14 (emitMov64mr_bytes _ rsp spillOff wReg)
          refine (step_mov64mr prof s14 rsp spillOff wReg arena.hostSpSpan (spOff + spillOff.toInt.toNat)
            hst14.tf_false hac14 hpermW14 hspillBound heaSp (by rw [hrip14]; exact hbSp)).mono
            fun s15 ⟨hproc15, hpk15, hrip15, htf15, hac15, hgpr15, _, _⟩ => ?_
          have hmem15 : s15.proc.mm.mem = writeBytes s.proc.mm.mem
              (Addr.add arena.hostSpSpan.base (spOff + spillOff.toInt.toNat))
              (ZellicX86.toBytesLE (s14.cpu.gpr.get wReg) 8) := by
            rw [hproc15]; dsimp only [State.withMem]; rw [hp14]
          have hpk15' : s15.cpu.pkru = s.cpu.pkru := hpk15.trans hpk14
          have hload15 : CodeBuf.LoadedX64 prof.feat s15 arena.codeSpan.base buf :=
            loadedX64_writeBytes_disjoint_span hmem15 hpk15' hna hdisj.hostSp_canonical hdisj.code_canonical
              (hostSp_disjoint_code hdisj) (by rw [zellicX86_toBytesLE_length]; exact hspillBound) hbufLen hload
          have hna15 : X86PrivNoAlias s15.proc.mm.mem := by
            rw [hmem15]; exact x86_writeBytes_preserves_noAlias _ _ _ hna
          have hmap15 : X86GuestMemMapped arena vm.mem s15.proc.mm.mem := by
            rw [hmem15]
            exact x86_guestMemMapped_writeHostSp arena vm.mem s.proc.mm.mem (spOff + spillOff.toInt.toNat)
              (ZellicX86.toBytesLE (s14.cpu.gpr.get wReg) 8) hdisj hna hmap
              (by rw [zellicX86_toBytesLE_length]; exact hspillBound)
          have hspRead : ZellicX86.ofBytesLE 64
              (readBytes s15.proc.mm.mem (Addr.add arena.hostSpSpan.base (spOff + spillOff.toInt.toNat)) 8) =
              s15.cpu.gpr.get wReg := by
            rw [hmem15, hgpr15]
            exact readBytes8_writeBytes8_roundtrip prof.feat s arena.hostSpSpan
              (spOff + spillOff.toInt.toNat) (s14.cpu.gpr.get wReg) hna hdisj.hostSp_canonical
              (hpermSpW rfl) hspillBound
          refine ⟨hload15,
                  ⟨htf15, hrel.2.1, fun i => by rw [hgpr15, hreg14 (hostReg i) (x64_hostReg_ne_rax i) (hwNeGuest i)]; exact hrel.2.2 i⟩,
                  hac15, hna15, hmap15,
                  by rw [hgpr15, hreg14 siblingWinReg hsibNeRax hwNeSib.symm],
                  by rw [hgpr15, hreg14 x64Cu (by decide) hwNeCu.symm],
                  by rw [hgpr15, hreg14 x64FrameTop (by decide) hwNeFt.symm],
                  by rw [hgpr15, hreg14 rsp (by decide) hwNeRsp.symm],
                  fun _ => ⟨by rw [hrip15, hrip14, addr_add_add, ← hendEq],
                            by rw [hgpr15, hw14]; exact hvalid,
                            fun _ => hspRead⟩,
                  fun hnh => absurd hhit hnh⟩

/-! ### First probe with a dead sibling -/

theorem emitCmp64rm_bytes (b : CodeBuf) (dst base : X64Reg) (disp : Int32) :
    (emitCmp64rm b dst base disp).bytes =
      CodeBuf.pushBytes b.bytes ((cmp64rm dst base disp).map byteToU8) := by
  simp only [emitCmp64rm, cmp64rm, pushMemRM_eq, ← pushByteList_eq_pushBytes,
             pushByteList_append, pushByteList, byteToU8]; rfl

theorem decode_cmp64rm (feat : Features) (fetch : Nat → Option Byte) (dst base : X64Reg) (disp : Int32)
    (hf : FetchMatches fetch (cmp64rm dst base disp)) :
    Decode.decode feat fetch =
      .ok ⟨.cmp, 64,
           [.reg ⟨64, dst.val, false⟩,
            .mem ⟨none, some base.val, none, 1, Decode.sext 32 64 disp.toUInt32.toNat, false, false, 64⟩],
           (cmp64rm dst base disp).length, none, false, none, false, 0⟩ := by
  have hlen := encodeMemRM_len_le dst.val base disp
  have hmlen : (cmp64rm dst base disp).length = 2 + (encodeMemRM dst.val base disp).length := by
    simp [cmp64rm]; omega
  have hb0 := hf 0 (by omega); have hb1 := hf 1 (by omega)
  simp only [cmp64rm, List.cons_append, List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
  have hrm_f : ∀ i (hi : i < (encodeMemRM dst.val base disp).length),
      fetch (2 + i) = some (encodeMemRM dst.val base disp)[i] := by
    intro i hi; have h2 := hf (i + 2) (by omega); simpa [cmp64rm, Nat.add_comm] using h2
  have hb2 := hrm_f 0 (by omega)
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  have ⟨hrm, hreg⟩ := decodeRM_encodeMemRM fetch { rex := (rexByte true (dst.val ≥ 8) false (base.val ≥ 8)).toNat }
    2 dst.val base disp rfl rfl (by simp [pfx_x_rexByte]) (by simp [pfx_b_rexByte]) (by omega) hrm_f
  trjitt_x86_decode
  simp [hreg, hmlen, reg_recombine_prop]

theorem step_cmp64rm_ac (prof : Profile) (s : State) (dst base : X64Reg) (disp : Int32)
    (sp : HostSpan) (off : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .read)
    (hin : off + 8 ≤ sp.len)
    (hea : s.cpu.gpr.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hcode : BytesAt prof.feat s s.cpu.rip (cmp64rm dst base disp)) :
    ExecSteps prof 1 s (fun s' =>
      let rhs := ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add sp.base off) 8)
      StateAtFlags s s' (Addr.add s.cpu.rip (cmp64rm dst base disp).length)
        s.cpu.gpr (fun f' =>
          let x := s.cpu.gpr.get dst
          f' = { s.cpu.rflags with rf := false }.arith (x - rhs)
            (borrowSub x rhs false) (overflowSub x rhs (x - rhs)) (auxSub x rhs false))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_cmp64rm prof.feat f dst base disp) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.cmp, alu, readOp, memRef, effOffset, Prog.read]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) = Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (64 / 8 : Nat) = 8 by decide,
      x86_checkAccess_rip_rf_idx prof.feat s sp .read _ off 8 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], rfl, rfl, rfl, rfl⟩, ?_⟩⟩
  simp

theorem step_mov32rr_ac (prof : Profile) (s : State) (dst src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov32rr dst src)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add (mov32rr dst src).length)
        (s.cpu.gpr.set dst (((s.cpu.gpr.get src).setWidth 32).setWidth 64))
        (fun f' => f' = { s.cpu.rflags with rf := false })) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov32rr prof.feat f dst src) ?_
  trjitt_x86_req
  exact ⟨_, rfl, ⟨⟨rfl, rfl, rfl, htf, rfl, rfl, rfl, rfl⟩, rfl⟩⟩

#trjitt_verify_axioms emitCmp64rm_bytes
#trjitt_verify_axioms decode_cmp64rm
#trjitt_verify_axioms step_cmp64rm_ac
#trjitt_verify_axioms step_mov32rr_ac

/-- Resolved placement. Each non-branch slice is taken from the same
    buffer chain as the emitter. Both branches may independently relax. -/
def DeadSiblingLoaded (buf : ByteArray) (base : Addr) (feat : Features)
    (b : CodeBuf) (g : WindowGuardPlan) (tbl : Int32) (miss : UInt32)
    (start missOff j1 j2 stop : Nat) : Prop :=
  let w := winHostReg g.winSlot
  let ptr := if g.winSlot == 0 then x64Win1 else x64Win0
  let b1 := emitX64WinStart b w g.baseReg g.minOff
  let b2 := emitMov64rr b1 ptr w
  let b3 := emitShift64imm b2 .shr ptr 32
  let b4 := emitAlu32ri32 b3 .cmp ptr 4
  let b5 := emitJccFixup b4 .a miss
  let b6 := emitShift32imm b5 .shl ptr 4
  let b7 := emitAdd64rm b6 ptr rsp frameOffEntryRsp
  let b8 := emitMov32rr b7 rax w
  let b9 := emitLea64Disp b8 rax rax (Int32.ofUInt32 g.span)
  let b10 := emitCmp64rm b9 rax ptr (tbl + 8)
  let b11 := emitJccFixup b10 .a miss
  let i := start + (b1.bytes.size - b.bytes.size)
  let m := i + 7 + (alu32ri32 .cmp ptr 4).length
  let u := m + j1
  let v := u + (shift32imm .shl ptr 4).length
  let z := v + (add64rm ptr rsp frameOffEntryRsp).length
  let a := z + (mov32rr rax w).length
  let c := a + (lea64Disp rax rax (Int32.ofUInt32 g.span)).length
  let d := c + (cmp64rm rax ptr (tbl + 8)).length
  X64Proofs.EmittedAt b b1 buf start ∧ X64Proofs.EmittedAt b1 b2 buf i ∧
  X64Proofs.EmittedAt b2 b3 buf (i+3) ∧ X64Proofs.EmittedAt b3 b4 buf (i+7) ∧
  X64JccResolved buf base feat m j1 missOff .a ∧
  X64Proofs.EmittedAt b5 b6 buf u ∧ X64Proofs.EmittedAt b6 b7 buf v ∧
  X64Proofs.EmittedAt b7 b8 buf z ∧ X64Proofs.EmittedAt b8 b9 buf a ∧
  X64Proofs.EmittedAt b9 b10 buf c ∧ X64JccResolved buf base feat d j2 missOff .a ∧
  X64Proofs.EmittedAt b11 (emitAdd64rm b11 w ptr tbl) buf (d+j2) ∧
  emitAdd64rm b11 w ptr tbl = emitX64DeadSiblingGuard b g tbl miss ∧
  stop = d+j2+(add64rm w ptr tbl).length

set_option maxHeartbeats 850000 in
/-- The first window consumes both scratch registers, preserving all guest
    registers, CU, frame top, stack and memory. Misses retain the virtual start. -/
theorem emitX64DeadSiblingGuard_spec (prof : Profile) (ver : Version) (cfg : AgaveConfig)
    (arena : NativeArena) (vm : VmState) (buf : ByteArray) (b : CodeBuf)
    (g : WindowGuardPlan) (tbl : Int32) (miss : UInt32)
    (start missOff j1 j2 stop sp top disp : Nat) (s : State)
    (hslot : g.winSlot = 0 ∨ g.winSlot = 1)
    (hr : g.baseReg.toNat < 11) (hs : 0 < g.span.toNat) (hs' : g.span.toNat < 2^31)
    (hbands : CanonicalRegionBands vm.mem)
    (hl : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf)
    (hv : X64SimRel vm s) (hac : s.cpu.rflags.ac = false)
    (hsp : s.cpu.gpr.get rsp = Addr.add arena.hostSpSpan.base sp)
    (hp : X86SpanPerm prof.feat s arena.hostSpSpan .read)
    (hbound : sp + 56 ≤ arena.hostSpSpan.len)
    (hr10 : g.baseReg.toNat = 10 →
      ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add arena.hostSpSpan.base (sp+32)) 8) =
        (vm.getReg g.baseReg).toBitVec)
    (he : ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add arena.hostSpSpan.base (sp+48)) 8) =
        Addr.add arena.hostSpSpan.base top)
    (ht : tbl = Int32.ofInt disp) (hd : disp + 8 < 2^31)
    (hin : top + disp + 80 ≤ arena.hostSpSpan.len)
    (htbl : X64IndexedTableLoaded ver cfg arena vm.mem g.writable top disp s.proc.mm.mem)
    (hc : DeadSiblingLoaded buf arena.codeSpan.base prof.feat b g tbl miss start missOff j1 j2 stop)
    (hip : s.cpu.rip = Addr.add arena.codeSpan.base start) :
    let w := winHostReg g.winSlot
    let va := vm.getReg g.baseReg + sext32To64 g.minOff
    ∃ k, ExecSteps prof k s (fun t =>
      X64SimRel vm t ∧ t.proc = s.proc ∧ t.cpu.pkru = s.cpu.pkru ∧ t.cpu.rflags.ac = false ∧
      t.cpu.gpr.get rsp = s.cpu.gpr.get rsp ∧ t.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu ∧
      t.cpu.gpr.get x64FrameTop = s.cpu.gpr.get x64FrameTop ∧
      (indexedWinHits ver cfg arena vm.mem g va →
        t.cpu.rip = Addr.add arena.codeSpan.base stop ∧ CheckedWinPtrValid arena vm g (t.cpu.gpr.get w)) ∧
      (¬ indexedWinHits ver cfg arena vm.mem g va →
        t.cpu.rip = Addr.add arena.codeSpan.base missOff ∧ t.cpu.gpr.get w = va.toBitVec)) := by
  dsimp only
  let w := winHostReg g.winSlot
  let ptr := if g.winSlot == 0 then x64Win1 else x64Win0
  let va := vm.getReg g.baseReg + sext32To64 g.minOff
  let tag := (va.toBitVec >>> 32).toNat
  let off := (va.toBitVec.setWidth 32).toNat
  let ent := mkRegionTableEntry ver cfg arena vm.mem g.writable tag
  have nw : w ≠ rsp := by unfold w winHostReg; rcases hslot with eq | eq <;> rw [eq] <;> decide
  have np : ptr ≠ rsp := by unfold ptr; split <;> decide
  have pw : ptr ≠ w := by unfold ptr w winHostReg; rcases hslot with eq | eq <;> rw [eq] <;> decide
  have ap : rax ≠ ptr := by unfold ptr; split <;> decide
  have aw : rax ≠ w := by unfold w winHostReg; rcases hslot with eq | eq <;> rw [eq] <;> decide
  have gw : ∀ i : Fin 10, w ≠ hostReg i := by unfold w winHostReg; rcases hslot with eq | eq <;> rw [eq] <;> decide
  have gp : ∀ i : Fin 10, ptr ≠ hostReg i := by unfold ptr; split <;> decide
  have ga : ∀ i : Fin 10, rax ≠ hostReg i := by decide
  have cw : w ≠ x64Cu := by unfold w winHostReg; rcases hslot with eq | eq <;> rw [eq] <;> decide
  have cp : ptr ≠ x64Cu := by unfold ptr; split <;> decide
  have fw : w ≠ x64FrameTop := by unfold w winHostReg; rcases hslot with eq | eq <;> rw [eq] <;> decide
  have fp : ptr ≠ x64FrameTop := by unfold ptr; split <;> decide
  obtain ⟨c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,_chain,hstop⟩ := hc
  obtain ⟨k,st1⟩ := exec_x64WinStart prof arena vm buf b start sp w g.baseReg g.minOff s
    hr nw hl hv hac hsp hp (by omega) hr10 hip c1
  let n := if 4 < tag then 0 else if ent.effLen.toNat < g.span.toNat + off then 6 else 7
  refine ⟨k+(1+(1+(1+(1+n)))), ExecSteps.trans st1 ?_⟩
  intro s1 ⟨h1,ac1⟩
  have l1 := loadedX64_of_same_mem_pkru hl (by rw [h1.proc_eq]) h1.pkru_eq
  obtain ⟨b2,_⟩ := c2.to_bytesAt l1 (emitMov64rr_bytes _ ptr w)
  refine ExecSteps.trans (step_mov64rr_ac prof s1 ptr w h1.tf_false
    (by rw [h1.rip_eq]; exact b2)) ?_
  intro s2 ⟨h2,f2⟩
  have ac2 : s2.cpu.rflags.ac = false := by rw [f2]; exact ac1
  have l2 := loadedX64_of_same_mem_pkru l1 (by rw [h2.proc_eq]) h2.pkru_eq
  obtain ⟨b3,_⟩ := c3.to_bytesAt l2 (emitShift64imm_bytes _ .shr ptr 32)
  refine ExecSteps.trans (step_shift64imm_ac prof s2 .shr ptr 32 h2.tf_false ac2
    (by rw [h2.rip_eq,h1.rip_eq,addr_add_add]; exact b3)) ?_
  intro s3 ⟨h3,ac3⟩
  have l3 := loadedX64_of_same_mem_pkru l2 (by rw [h3.proc_eq]) h3.pkru_eq
  obtain ⟨b4,_⟩ := c4.to_bytesAt l3 (emitAlu32ri32_bytes _ .cmp ptr 4)
  refine ExecSteps.trans (step_cmp32ri32 prof s3 ptr 4 h3.tf_false
    (by rw [h3.rip_eq,h2.rip_eq,h1.rip_eq,addr_add_add,addr_add_add]; exact b4)) ?_
  intro s4 ⟨h4,f4⟩
  have l4 := loadedX64_of_same_mem_pkru l3 (by rw [h4.proc_eq]) h4.pkru_eq
  have tag32 : ((va.toBitVec >>> 32).setWidth 32).toNat = tag := by
    have hlt : (va.toBitVec >>> 32).toNat < 2^32 := by
      rw [BitVec.toNat_ushiftRight]; have := va.toBitVec.isLt; omega
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]
  have v3 : s3.cpu.gpr.get ptr = va.toBitVec >>> 32 := by
    rw [h3.gprs_eq,gprs_get_set_self,h2.gprs_eq,gprs_get_set_self,h1.gprs_eq,gprs_get_set_self]; rfl
  have ctag : ({ s4.cpu.rflags with rf := false }).cond X64Cond.a.code = decide (4 < tag) := by
    rw [f4,rflags_cond_a_sub,v3,tag32, show (4 : Int32).toBitVec.toNat = 4 by decide]
  refine ExecSteps.trans (step_x64JccResolved_ac prof s4 _ _ _ _ _ _ l4 h4.tf_false
    (by simp only [h4.rip_eq,h3.rip_eq,h2.rip_eq,h1.rip_eq,addr_add_add,Nat.add_assoc,ptr,w,show 7 = 3+4 from rfl]) c5) ?_
  intro s5 ⟨h5,f5⟩
  have p5 := h5.proc_eq.trans (h4.proc_eq.trans (h3.proc_eq.trans (h2.proc_eq.trans h1.proc_eq)))
  have k5 := h5.pkru_eq.trans (h4.pkru_eq.trans (h3.pkru_eq.trans (h2.pkru_eq.trans h1.pkru_eq)))
  have ac5 : s5.cpu.rflags.ac = false := by rw [f5,f4]; simp [Rflags.arith,ac3]
  have g5 : s5.cpu.gpr = (s.cpu.gpr.set w va.toBitVec).set ptr (va.toBitVec >>> 32) := by
    rw [h5.gprs_eq,h4.gprs_eq,h3.gprs_eq,h2.gprs_eq,gprs_set_set_self,gprs_get_set_self,
      h1.gprs_eq,gprs_get_set_self]; rfl
  by_cases bad : 4 < tag
  · have no : ¬ indexedWinHits ver cfg arena vm.mem g va := fun h => Nat.not_lt.mpr h.1 bad
    simp only [n,bad,↓reduceIte]
    refine ExecSteps.zero ?_
    refine ⟨⟨h5.tf_false,hv.2.1,fun i => ?_⟩,p5,k5,ac5,?_,?_,?_,fun h => absurd h no,
      fun _ => ⟨by simpa only [ctag,decide_eq_true bad,↓reduceIte] using h5.rip_eq,?_⟩⟩
    · rw [g5,gprs_get_set_ne _ (gp i),gprs_get_set_ne _ (gw i)]; exact hv.2.2 i
    · rw [g5,gprs_get_set_ne _ np,gprs_get_set_ne _ nw]
    · rw [g5,gprs_get_set_ne _ cp,gprs_get_set_ne _ cw]
    · rw [g5,gprs_get_set_ne _ fp,gprs_get_set_ne _ fw]
    · rw [g5,gprs_get_set_ne _ pw,gprs_get_set_self]
  have good : tag ≤ 4 := by omega
  let m := if ent.effLen.toNat < g.span.toNat + off then 0 else 1
  have hn : n = 1+(1+(1+(1+(1+(1+m))))) := by simp only [n,m,bad,↓reduceIte]; split <;> rfl
  rw [hn]
  have l5 := loadedX64_of_same_mem_pkru hl (by rw [p5]) k5
  obtain ⟨b6,_⟩ := c6.to_bytesAt l5 (emitShift32imm_bytes _ .shl ptr 4)
  have r5 := h5.rip_eq
  simp only [ctag,decide_eq_false bad,Bool.false_eq_true,↓reduceIte] at r5
  refine ExecSteps.trans (step_shift32imm_ac prof s5 .shl ptr 4 h5.tf_false ac5
    (by rw [r5]; exact b6)) ?_
  intro s6 ⟨h6,ac6⟩
  have l6 := loadedX64_of_same_mem_pkru l5 (by rw [h6.proc_eq]) h6.pkru_eq
  have hp6 := x86_spanPerm_of_same_mem_pkru hp (by rw [h6.proc_eq,p5]) (h6.pkru_eq.trans k5)
  have scale : (((va.toBitVec >>> 32).setWidth 32 <<< 4).setWidth 64) = BitVec.ofNat 64 (tag*16) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.toNat_shiftLeft,tag32,Nat.shiftLeft_eq,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : tag * 16 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : tag * 16 < 2 ^ 64)]
  have g6 : s6.cpu.gpr = (s.cpu.gpr.set w va.toBitVec).set ptr (BitVec.ofNat 64 (tag*16)) := by
    rw [h6.gprs_eq,g5,gprs_set_set_self,gprs_get_set_self]; exact congrArg _ scale
  obtain ⟨b7,_⟩ := c7.to_bytesAt l6 (emitAdd64rm_bytes _ ptr rsp frameOffEntryRsp)
  refine ExecSteps.trans (step_add64rm_ac prof s6 ptr rsp frameOffEntryRsp arena.hostSpSpan (sp+48)
    h6.tf_false ac6 hp6 (by omega) (by rw [g6,gprs_get_set_ne _ np,gprs_get_set_ne _ nw,hsp,
      show frameOffEntryRsp.toBitVec.signExtend 64 = BitVec.ofNat 64 48 by decide,addr_add_bv])
    (by rw [h6.rip_eq,r5,addr_add_add]; exact b7)) ?_
  intro s7 ⟨h7,ac7⟩
  let pt := Addr.add arena.hostSpSpan.base (top+tag*16)
  have g7 : s7.cpu.gpr = (s.cpu.gpr.set w va.toBitVec).set ptr pt := by
    rw [h7.gprs_eq,g6,gprs_get_set_self,gprs_set_set_self,h6.proc_eq,p5,he,
      BitVec.add_comm,addr_add_bv]
  have l7 := loadedX64_of_same_mem_pkru l6 (by rw [h7.proc_eq]) h7.pkru_eq
  obtain ⟨b8,_⟩ := c8.to_bytesAt l7 (emitMov32rr_bytes _ rax w)
  refine ExecSteps.trans (step_mov32rr_ac prof s7 rax w h7.tf_false
    (by simp only [h7.rip_eq,h6.rip_eq,r5,addr_add_add]; exact b8)) ?_
  intro s8 ⟨h8,f8⟩
  have l8 := loadedX64_of_same_mem_pkru l7 (by rw [h8.proc_eq]) h8.pkru_eq
  obtain ⟨b9,_⟩ := c9.to_bytesAt l8 (emitLea64Disp_bytes _ rax rax (Int32.ofUInt32 g.span))
  have r8 := h8.rip_eq
  rw [h7.rip_eq,h6.rip_eq,r5] at r8
  simp only [addr_add_add] at r8
  refine ExecSteps.trans (step_lea64Disp prof s8 rax rax (Int32.ofUInt32 g.span)
    h8.tf_false (by rw [r8]; exact b9)) ?_
  intro s9 ⟨h9,f9⟩
  have p9 := h9.proc_eq.trans (h8.proc_eq.trans (h7.proc_eq.trans (h6.proc_eq.trans p5)))
  have k9 := h9.pkru_eq.trans (h8.pkru_eq.trans (h7.pkru_eq.trans (h6.pkru_eq.trans k5)))
  have ac9 : s9.cpu.rflags.ac = false := by rw [f9,f8]; exact ac7
  have l9 := loadedX64_of_same_mem_pkru hl (by rw [p9]) k9
  have hp9 := x86_spanPerm_of_same_mem_pkru hp (by rw [p9]) k9
  let limit := ((va.toBitVec.setWidth 32).setWidth 64) + BitVec.ofNat 64 g.span.toNat
  have g9 : s9.cpu.gpr = ((s.cpu.gpr.set w va.toBitVec).set ptr pt).set rax limit := by
    have eq : Int32.ofUInt32 g.span = Int32.ofInt g.span.toNat := by
      apply Int32.toInt_inj.mp
      rw [int32_ofUInt32_toInt_of_lt _ hs']
      change _ = (BitVec.ofInt 32 (g.span.toNat : Int)).toInt
      rw [BitVec.toInt_ofInt,Int.bmod_eq_of_le (by omega) (by omega)]
    rw [h9.gprs_eq,h8.gprs_eq,gprs_get_set_self,gprs_set_set_self,g7,
      gprs_get_set_ne _ pw,gprs_get_set_self,eq,int32_ofNat_lt31_sext64 _ hs']
  have hlim : limit.toNat = g.span.toNat + off := by
    have ho : off < 2^32 := (va.toBitVec.setWidth 32).isLt
    unfold limit
    rw [BitVec.toNat_add,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    change (off % _ + _ % _) % _ = _
    omega
  obtain ⟨b10,_⟩ := c10.to_bytesAt l9 (emitCmp64rm_bytes _ rax ptr (tbl+8))
  have r9 := h9.rip_eq
  rw [r8,addr_add_add] at r9
  refine ExecSteps.trans (step_cmp64rm_ac prof s9 rax ptr (tbl+8) arena.hostSpSpan
    (top+disp+tag*16+8) h9.tf_false ac9 hp9 (by omega)
    (by rw [g9,gprs_get_set_ne _ ap,gprs_get_set_self,ht, show (Int32.ofInt disp + 8 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 (disp+8) from int32_ofNat_add_sext64 disp 8 hd]
        unfold pt; rw [addr_add_bv]; congr 1; omega) (by rw [r9]; exact b10)) ?_
  intro s10 ⟨h10,f10⟩
  have l10 := loadedX64_of_same_mem_pkru l9 (by rw [h10.proc_eq]) h10.pkru_eq
  have flag : ({ s10.cpu.rflags with rf := false }).cond X64Cond.a.code =
      decide (ent.effLen.toNat < g.span.toNat + off) := by
    rw [f10,rflags_cond_a_sub,p9,(htbl tag good).2,g9,gprs_get_set_self,hlim]; rfl
  refine ExecSteps.trans (step_x64JccResolved_ac prof s10 _ _ _ _ _ _ l10 h10.tf_false
    (by rw [h10.rip_eq,r9,addr_add_add]) c11) ?_
  intro s11 ⟨h11,f11⟩
  have p11 := h11.proc_eq.trans (h10.proc_eq.trans p9)
  have k11 := h11.pkru_eq.trans (h10.pkru_eq.trans k9)
  have ac11 : s11.cpu.rflags.ac = false := by rw [f11,f10]; simp [Rflags.arith,ac9]
  have g11 := h11.gprs_eq.trans (h10.gprs_eq.trans g9)
  by_cases short : ent.effLen.toNat < g.span.toNat + off
  · have no : ¬ indexedWinHits ver cfg arena vm.mem g va := by
      rintro ⟨_,h1',h2'⟩; change g.span.toNat ≤ ent.effLen.toNat at h1'
      change off ≤ ent.effLen.toNat - g.span.toNat at h2'
      omega
    simp only [m,short,↓reduceIte]
    refine ExecSteps.zero ?_
    refine ⟨⟨h11.tf_false,hv.2.1,fun i => ?_⟩,p11,k11,ac11,?_,?_,?_,fun h => absurd h no,
      fun _ => ⟨by simpa only [flag,decide_eq_true short,↓reduceIte] using h11.rip_eq,?_⟩⟩
    · rw [g11,gprs_get_set_ne _ (ga i),gprs_get_set_ne _ (gp i),gprs_get_set_ne _ (gw i)]; exact hv.2.2 i
    · rw [g11,gprs_get_set_ne _ (by decide : rax ≠ rsp),gprs_get_set_ne _ np,gprs_get_set_ne _ nw]
    · rw [g11,gprs_get_set_ne _ (by decide : rax ≠ x64Cu),gprs_get_set_ne _ cp,gprs_get_set_ne _ cw]
    · rw [g11,gprs_get_set_ne _ (by decide : rax ≠ x64FrameTop),gprs_get_set_ne _ fp,gprs_get_set_ne _ fw]
    · rw [g11,gprs_get_set_ne _ aw,gprs_get_set_ne _ pw,gprs_get_set_self]
  have hit : indexedWinHits ver cfg arena vm.mem g va :=
    ⟨good, show g.span.toNat ≤ ent.effLen.toNat by omega,
      show off ≤ ent.effLen.toNat - g.span.toNat by omega⟩
  have l11 := loadedX64_of_same_mem_pkru hl (by rw [p11]) k11
  have hp11 := x86_spanPerm_of_same_mem_pkru hp (by rw [p11]) k11
  have r11 := h11.rip_eq
  simp only [flag,decide_eq_false short,Bool.false_eq_true,↓reduceIte] at r11
  obtain ⟨b12,_⟩ := c12.to_bytesAt l11 (emitAdd64rm_bytes _ w ptr tbl)
  simp only [m,short,↓reduceIte]
  refine (step_add64rm_ac prof s11 w ptr tbl arena.hostSpSpan (top+disp+tag*16)
    h11.tf_false ac11 hp11 (by omega)
    (by rw [g11,gprs_get_set_ne _ ap,gprs_get_set_self,ht,int32_ofNat_lt31_sext64 disp (by omega)]
        unfold pt; rw [addr_add_bv]; congr 1; omega)
    (by rw [r11]; exact b12)).mono ?_
  intro t ⟨ht',act⟩
  refine ⟨⟨ht'.tf_false,hv.2.1,fun i => ?_⟩,ht'.proc_eq.trans p11,ht'.pkru_eq.trans k11,
    act,?_,?_,?_,fun _ => ⟨?_,?_⟩,fun h => absurd hit h⟩
  · rw [ht'.gprs_eq,gprs_get_set_ne _ (gw i),g11,gprs_get_set_ne _ (ga i),
        gprs_get_set_ne _ (gp i),gprs_get_set_ne _ (gw i)]; exact hv.2.2 i
  · rw [ht'.gprs_eq,gprs_get_set_ne _ nw,g11,gprs_get_set_ne _ (by decide : rax ≠ rsp),
        gprs_get_set_ne _ np,gprs_get_set_ne _ nw]
  · rw [ht'.gprs_eq,gprs_get_set_ne _ cw,g11,gprs_get_set_ne _ (by decide : rax ≠ x64Cu),
        gprs_get_set_ne _ cp,gprs_get_set_ne _ cw]
  · rw [ht'.gprs_eq,gprs_get_set_ne _ fw,g11,gprs_get_set_ne _ (by decide : rax ≠ x64FrameTop),
        gprs_get_set_ne _ fp,gprs_get_set_ne _ fw]
  · rw [ht'.rip_eq,r11,addr_add_add,hstop]
  · rw [ht'.gprs_eq,gprs_get_set_self,g11,gprs_get_set_ne _ aw,gprs_get_set_ne _ pw,
        gprs_get_set_self,p11,(htbl tag good).1]
    exact (indexedTableHit_sound ver cfg arena vm g hbands hs hit).1

#trjitt_verify_axioms emitX64DeadSiblingGuard_spec


end X64IndexedWinGuard

/-! ## Section 4: Non-`rdx`-Clobbering 2-Op / 3-Op `IMUL` Proof (`x64EmitAlu_mul_preserves_rdx`) -/

section X64ImulPreservesRdx

theorem emitImul32rr_bytes (b : CodeBuf) (dst src : X64Reg) :
    (emitImul32rr b dst src).bytes = CodeBuf.pushBytes b.bytes ((imul32rr dst src).map byteToU8) := by
  simp only [emitImul32rr, imul32rr, pushRexOpt_eq, ← pushByteList_eq_pushBytes,
             pushByteList_append, pushByteList, byteToU8]; rfl

private theorem hostRegOf_eq_hostReg {r : Sbpf.Reg} (hr : r.toNat < 10) :
    hostRegOf r = hostReg ⟨r.toNat, hr⟩ := by
  unfold hostRegOf; simp [hr]

private theorem hostRegOf_ne_rdx {r : Sbpf.Reg} (hr : r.toNat < 10) : hostRegOf r ≠ x64Win0 := by
  rw [hostRegOf_eq_hostReg hr]; exact x64_hostReg_ne_rdx ⟨r.toNat, hr⟩

private theorem hostRegOf_ne_rcx {r : Sbpf.Reg} (hr : r.toNat < 10) : hostRegOf r ≠ x64Win1 := by
  rw [hostRegOf_eq_hostReg hr]; exact x64_hostReg_ne_rcx ⟨r.toNat, hr⟩

private theorem hostRegOf_ne_rax {r : Sbpf.Reg} (hr : r.toNat < 10) : hostRegOf r ≠ rax := by
  rw [hostRegOf_eq_hostReg hr]; exact x64_hostReg_ne_rax ⟨r.toNat, hr⟩

private theorem hostRegOf_ne_rsp {r : Sbpf.Reg} (hr : r.toNat < 10) : hostRegOf r ≠ rsp := by
  rw [hostRegOf_eq_hostReg hr]; exact x64_hostReg_ne_rsp ⟨r.toNat, hr⟩

private theorem hostRegOf_ne_cu {r : Sbpf.Reg} (hr : r.toNat < 10) : hostRegOf r ≠ x64Cu := by
  rw [hostRegOf_eq_hostReg hr]
  have : ∀ i : Fin 10, hostReg i ≠ x64Cu := by decide
  exact this ⟨r.toNat, hr⟩

private theorem hostRegOf_ne_frameTop {r : Sbpf.Reg} (hr : r.toNat < 10) : hostRegOf r ≠ x64FrameTop := by
  rw [hostRegOf_eq_hostReg hr]
  have : ∀ i : Fin 10, hostReg i ≠ x64FrameTop := by decide
  exact this ⟨r.toNat, hr⟩

/-- **1/4: 3-op `IMUL r64, r64, imm32`** (`emitX64Alu64Imm ver b .mul dst imm dz do`):
    Executes in 1 step across ALL `QuietOracle`s, computes `dst := dst * sext32(imm)`, reports
    `(clobbersWin0, clobbersWin1) = (false, false)`, and preserves `rdx` (`x64Win0`), `rcx`
    (`x64Win1`), `rbp` (`x64FrameTop`), `r15` (`x64Cu`), `rsp`, all other guest GPRs, and memory! -/
theorem x64EmitAlu64Imm_mul_preserves_rdx (prof : Profile) (ver : Version) (vm : VmState)
    (base : Addr) (buf : ByteArray) (b : CodeBuf) (off : Nat)
    (dst : Sbpf.Reg) (imm : Int32) (dz dovf : UInt32) (s : State)
    (hdst : dst.toNat < 10)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (hrel : X64SimRel vm s)
    (hrip : s.cpu.rip = Addr.add base off)
    (hem : X64Proofs.EmittedAt b (emitX64Alu64Imm ver b .mul dst imm dz dovf).1 buf off) :
    let res := emitX64Alu64Imm ver b .mul dst imm dz dovf
    res.2 = (false, false) ∧
    ExecSteps prof 1 s (fun s' =>
      s'.proc = s.proc ∧
      s'.cpu.pkru = s.cpu.pkru ∧
      s'.cpu.rip = Addr.add base (off + (res.1.bytes.size - b.bytes.size)) ∧
      CodeBuf.LoadedX64 prof.feat s' base buf ∧
      X64SimRel (vm.setReg dst (vm.getReg dst * sext32To64 imm)) s' ∧
      s'.cpu.gpr.get x64Win0 = s.cpu.gpr.get x64Win0 ∧
      s'.cpu.gpr.get x64Win1 = s.cpu.gpr.get x64Win1 ∧
      s'.cpu.gpr.get x64FrameTop = s.cpu.gpr.get x64FrameTop ∧
      s'.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu ∧
      s'.cpu.gpr.get rsp = s.cpu.gpr.get rsp) := by
  have hnotGe : ¬ (dst.toNat ≥ 10) := by omega
  have hdef : emitX64Alu64Imm ver b .mul dst imm dz dovf =
      (emitImul64rri32 b (hostRegOf dst) (hostRegOf dst) imm, false, false) := by
    unfold emitX64Alu64Imm emitX64Alu64ImmPure
    simp only [hnotGe, ↓reduceIte]
  rw [hdef] at hem ⊢
  refine ⟨rfl, ?_⟩
  obtain ⟨hb, hsz⟩ := hem.to_bytesAt hload (emitImul64rri32_bytes b (hostRegOf dst) (hostRegOf dst) imm)
  refine (step_imul64rri32 prof s (hostRegOf dst) (hostRegOf dst) imm hrel.1 (by rw [hrip]; exact hb)).mono
    fun s' hst => ?_
  have hdstVal : s'.cpu.gpr.get (hostReg ⟨dst.toNat, hdst⟩) = (vm.getReg dst * sext32To64 imm).toBitVec := by
    rw [hst.gprs_eq, ← hostRegOf_eq_hostReg hdst, gprs_get_set_self, hostRegOf_eq_hostReg hdst,
        x64SimRel_read hrel hdst, ← sext32To64_toBitVec]; rfl
  have hother : ∀ i : Fin 10, i.val ≠ dst.toNat →
      s'.cpu.gpr.get (hostReg i) = s.cpu.gpr.get (hostReg i) := by
    intro i hne
    have hrne : hostRegOf dst ≠ hostReg i := by
      rw [hostRegOf_eq_hostReg hdst]
      intro heq
      have hinj : ∀ a b : Fin 10, hostReg a = hostReg b → a = b := by decide
      have := hinj ⟨dst.toNat, hdst⟩ i heq
      exact hne (congrArg Fin.val this).symm
    rw [hst.gprs_eq, gprs_get_set_ne _ hrne]
  refine ⟨hst.proc_eq, hst.pkru_eq, by rw [hst.rip_eq, hrip, addr_add_add, hsz],
          loadedX64_of_same_mem_pkru hload (by rw [hst.proc_eq]) hst.pkru_eq,
          x64SimRel_setReg hrel hdst (vm.getReg dst * sext32To64 imm) hst.tf_false hdstVal hother,
          by rw [hst.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rdx hdst)],
          by rw [hst.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rcx hdst)],
          by rw [hst.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_frameTop hdst)],
          by rw [hst.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_cu hdst)],
          by rw [hst.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rsp hdst)]⟩

/-- **2/4: 2-op `IMUL r64, r64`** (`emitX64Alu64Reg b .mul dst src dz do`, for BOTH `src < 10`
    and `src = 10` materialized from `[rsp + 32]` into `rax`):
    Executes in 1 or 2 steps across ALL `QuietOracle`s, reports `(false, false)`, computes
    `dst := dst * src`, and preserves `rdx` (`x64Win0`), `rcx` (`x64Win1`), `rbp`, `r15`, `rsp`,
    all other guest GPRs, and memory! -/
theorem x64EmitAlu64Reg_mul_preserves_rdx (prof : Profile) (arena : NativeArena) (vm : VmState)
    (buf : ByteArray) (b : CodeBuf) (off spOff : Nat)
    (dst src : Sbpf.Reg) (dz dovf : UInt32) (s : State)
    (hdst : dst.toNat < 10) (hsrc : src.toNat < 11)
    (hload : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf)
    (hrel : X64SimRel vm s)
    (hac : s.cpu.rflags.ac = false)
    (hspEq : src.toNat = 10 → s.cpu.gpr.get rsp = Addr.add arena.hostSpSpan.base spOff)
    (hpermSpR : src.toNat = 10 → X86SpanPerm prof.feat s arena.hostSpSpan .read)
    (hspR10 : src.toNat = 10 → spOff + 40 ≤ arena.hostSpSpan.len)
    (hr10 : src.toNat = 10 →
      ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add arena.hostSpSpan.base (spOff + 32)) 8) =
        (vm.getReg src).toBitVec)
    (hrip : s.cpu.rip = Addr.add arena.codeSpan.base off)
    (hem : X64Proofs.EmittedAt b (emitX64Alu64Reg b .mul dst src dz dovf).1 buf off) :
    let res := emitX64Alu64Reg b .mul dst src dz dovf
    res.2 = (false, false) ∧
    ExecSteps prof (if src.toNat < 10 then 1 else 2) s (fun s' =>
      s'.proc = s.proc ∧
      s'.cpu.pkru = s.cpu.pkru ∧
      s'.cpu.rip = Addr.add arena.codeSpan.base (off + (res.1.bytes.size - b.bytes.size)) ∧
      CodeBuf.LoadedX64 prof.feat s' arena.codeSpan.base buf ∧
      X64SimRel (vm.setReg dst (vm.getReg dst * vm.getReg src)) s' ∧
      s'.cpu.gpr.get x64Win0 = s.cpu.gpr.get x64Win0 ∧
      s'.cpu.gpr.get x64Win1 = s.cpu.gpr.get x64Win1 ∧
      s'.cpu.gpr.get x64FrameTop = s.cpu.gpr.get x64FrameTop ∧
      s'.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu ∧
      s'.cpu.gpr.get rsp = s.cpu.gpr.get rsp) := by
  have hnotGe : ¬ (dst.toNat ≥ 10) := by omega
  have hinj : ∀ a b : Fin 10, hostReg a = hostReg b → a = b := by decide
  by_cases hsrc10 : src.toNat < 10
  · have hdef : emitX64Alu64Reg b .mul dst src dz dovf =
        (emitImul64rr b (hostRegOf dst) (hostRegOf src), false, false) := by
      unfold emitX64Alu64Reg resolveGuestSrc emitX64Alu64RegPure
      simp only [hnotGe, hsrc10, ↓reduceIte]
    rw [hdef] at hem ⊢
    refine ⟨rfl, ?_⟩
    simp only [hsrc10, ↓reduceIte]
    obtain ⟨hb, hsz⟩ := hem.to_bytesAt hload (emitImul64rr_bytes b (hostRegOf dst) (hostRegOf src))
    have hlen4 : (imul64rr (hostRegOf dst) (hostRegOf src)).length = 4 := rfl
    refine (step_imul64rr prof s (hostRegOf dst) (hostRegOf src) hrel.1 (by rw [hrip]; exact hb)).mono
      fun s' hst => ?_
    have hdstVal : s'.cpu.gpr.get (hostReg ⟨dst.toNat, hdst⟩) = (vm.getReg dst * vm.getReg src).toBitVec := by
      rw [hst.gprs_eq, ← hostRegOf_eq_hostReg hdst, gprs_get_set_self, hostRegOf_eq_hostReg hdst,
          hostRegOf_eq_hostReg hsrc10, x64SimRel_read hrel hdst, x64SimRel_read hrel hsrc10]; rfl
    have hother : ∀ i : Fin 10, i.val ≠ dst.toNat →
        s'.cpu.gpr.get (hostReg i) = s.cpu.gpr.get (hostReg i) := by
      intro i hne
      have hrne : hostRegOf dst ≠ hostReg i := by
        rw [hostRegOf_eq_hostReg hdst]
        intro heq; exact hne (congrArg Fin.val (hinj ⟨dst.toNat, hdst⟩ i heq)).symm
      rw [hst.gprs_eq, gprs_get_set_ne _ hrne]
    refine ⟨hst.proc_eq, hst.pkru_eq, by rw [hst.rip_eq, hrip, addr_add_add, hsz, hlen4],
            loadedX64_of_same_mem_pkru hload (by rw [hst.proc_eq]) hst.pkru_eq,
            x64SimRel_setReg hrel hdst (vm.getReg dst * vm.getReg src) hst.tf_false hdstVal hother,
            by rw [hst.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rdx hdst)],
            by rw [hst.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rcx hdst)],
            by rw [hst.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_frameTop hdst)],
            by rw [hst.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_cu hdst)],
            by rw [hst.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rsp hdst)]⟩
  · have hsrcEq : src.toNat = 10 := by omega
    let b1 := emitMov64rm b rax rsp frameOffGuestR10
    have hdef : emitX64Alu64Reg b .mul dst src dz dovf =
        (emitImul64rr b1 (hostRegOf dst) rax, false, false) := by
      unfold emitX64Alu64Reg resolveGuestSrc emitX64Alu64RegPure
      simp only [hnotGe, hsrc10, ↓reduceIte, b1]
    rw [hdef] at hem ⊢
    refine ⟨rfl, ?_⟩
    simp only [hsrc10, ↓reduceIte]
    have hpre1 : CodeBuf.IsPrefix b.bytes b1.bytes := by
      simp only [b1, emitMov64rm_bytes]; exact CodeBuf.isPrefix_pushBytes _ _
    have hpre2 : CodeBuf.IsPrefix b1.bytes (emitImul64rr b1 (hostRegOf dst) rax).bytes :=
      (emitImul64rr_bytes b1 (hostRegOf dst) rax) ▸ CodeBuf.isPrefix_pushBytes b1.bytes _
    obtain ⟨hem1, hem2⟩ := x64_emittedAt_split hpre1.1 hpre2.1 hpre2 hem
    obtain ⟨hb1, hsz1⟩ := hem1.to_bytesAt hload (emitMov64rm_bytes b rax rsp frameOffGuestR10)
    have hszAll : (emitImul64rr b1 (hostRegOf dst) rax).bytes.size - b.bytes.size =
        (mov64rm rax rsp frameOffGuestR10).length + 4 := by
      have h1 : b1.bytes.size = b.bytes.size + (mov64rm rax rsp frameOffGuestR10).length := by
        simp [b1, emitMov64rm_bytes, CodeBuf.pushBytes_size]
      have h2 : (emitImul64rr b1 (hostRegOf dst) rax).bytes.size = b1.bytes.size + 4 := by
        rw [emitImul64rr_bytes, CodeBuf.pushBytes_size, List.length_map]; rfl
      omega
    have hea32 : s.cpu.gpr.get rsp + frameOffGuestR10.toBitVec.signExtend 64 =
        Addr.add arena.hostSpSpan.base (spOff + 32) := by
      rw [hspEq hsrcEq, show frameOffGuestR10.toBitVec.signExtend 64 = BitVec.ofNat 64 32 by decide, addr_add_bv]
    refine ExecSteps.trans (n1 := 1) (n2 := 1)
      (step_mov64rm_ac prof s rax rsp frameOffGuestR10 arena.hostSpSpan (spOff + 32)
        hrel.1 hac (hpermSpR hsrcEq) (by have := hspR10 hsrcEq; omega) hea32 (by rw [hrip]; exact hb1))
      fun s1 ⟨hst1, _⟩ => ?_
    have hload1 := loadedX64_of_same_mem_pkru hload (by rw [hst1.proc_eq]) hst1.pkru_eq
    obtain ⟨hb2, _⟩ := hem2.to_bytesAt hload1 (emitImul64rr_bytes b1 (hostRegOf dst) rax)
    have hrip1 : s1.cpu.rip = Addr.add arena.codeSpan.base (off + (mov64rm rax rsp frameOffGuestR10).length) := by
      rw [hst1.rip_eq, hrip, addr_add_add]
    refine (step_imul64rr prof s1 (hostRegOf dst) rax hst1.tf_false (by rw [hrip1, ← hsz1]; exact hb2)).mono
      fun s2 hst2 => ?_
    have hdstVal : s2.cpu.gpr.get (hostReg ⟨dst.toNat, hdst⟩) = (vm.getReg dst * vm.getReg src).toBitVec := by
      rw [hst2.gprs_eq, ← hostRegOf_eq_hostReg hdst, gprs_get_set_self, hst1.gprs_eq,
          gprs_get_set_ne _ (hostRegOf_ne_rax hdst).symm, gprs_get_set_self,
          hostRegOf_eq_hostReg hdst, x64SimRel_read hrel hdst, hr10 hsrcEq]; rfl
    have hother : ∀ i : Fin 10, i.val ≠ dst.toNat →
        s2.cpu.gpr.get (hostReg i) = s.cpu.gpr.get (hostReg i) := by
      intro i hne
      have hrne : hostRegOf dst ≠ hostReg i := by
        rw [hostRegOf_eq_hostReg hdst]
        intro heq; exact hne (congrArg Fin.val (hinj ⟨dst.toNat, hdst⟩ i heq)).symm
      rw [hst2.gprs_eq, gprs_get_set_ne _ hrne, hst1.gprs_eq, gprs_get_set_ne _ (x64_hostReg_ne_rax i).symm]
    refine ⟨hst2.proc_eq.trans hst1.proc_eq, hst2.pkru_eq.trans hst1.pkru_eq,
            by rw [hst2.rip_eq, hrip1, addr_add_add, hszAll, Nat.add_assoc],
            loadedX64_of_same_mem_pkru hload1 (by rw [hst2.proc_eq]) hst2.pkru_eq,
            x64SimRel_setReg hrel hdst (vm.getReg dst * vm.getReg src) hst2.tf_false hdstVal hother,
            by rw [hst2.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rdx hdst), hst1.gprs_eq, gprs_get_set_ne _ (by decide)],
            by rw [hst2.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rcx hdst), hst1.gprs_eq, gprs_get_set_ne _ (by decide)],
            by rw [hst2.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_frameTop hdst), hst1.gprs_eq, gprs_get_set_ne _ (by decide)],
            by rw [hst2.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_cu hdst), hst1.gprs_eq, gprs_get_set_ne _ (by decide)],
            by rw [hst2.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rsp hdst), hst1.gprs_eq, gprs_get_set_ne _ (by decide)]⟩

/-- **3/4: 3-op `IMUL r32, r32, imm32` (+ optional `MOVSXD`)** (`emitX64Alu32Imm ver b .mul dst imm dz do`):
    Executes in 1 or 2 steps across ALL `QuietOracle`s, reports `(false, false)`, and preserves
    `rdx` (`x64Win0`), `rcx` (`x64Win1`), `rbp`, `r15`, `rsp`, all other guest GPRs, and memory! -/
theorem x64EmitAlu32Imm_mul_preserves_rdx (prof : Profile) (ver : Version) (vm : VmState)
    (base : Addr) (buf : ByteArray) (b : CodeBuf) (off : Nat)
    (dst : Sbpf.Reg) (imm : Int32) (dz dovf : UInt32) (s : State)
    (hdst : dst.toNat < 10)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (hrel : X64SimRel vm s)
    (hrip : s.cpu.rip = Addr.add base off)
    (hem : X64Proofs.EmittedAt b (emitX64Alu32Imm ver b .mul dst imm dz dovf).1 buf off) :
    let res := emitX64Alu32Imm ver b .mul dst imm dz dovf
    let prod32 : BitVec 32 := (vm.getReg dst).toBitVec.setWidth 32 * imm.toBitVec
    let outVal : UInt64 := UInt64.ofBitVec
      (if ver.enablePqr || ver.explicitSignExt then prod32.setWidth 64 else prod32.signExtend 64)
    res.2 = (false, false) ∧
    ExecSteps prof (if ver.enablePqr || ver.explicitSignExt then 1 else 2) s (fun s' =>
      s'.proc = s.proc ∧
      s'.cpu.pkru = s.cpu.pkru ∧
      s'.cpu.rip = Addr.add base (off + (res.1.bytes.size - b.bytes.size)) ∧
      CodeBuf.LoadedX64 prof.feat s' base buf ∧
      X64SimRel (vm.setReg dst outVal) s' ∧
      s'.cpu.gpr.get x64Win0 = s.cpu.gpr.get x64Win0 ∧
      s'.cpu.gpr.get x64Win1 = s.cpu.gpr.get x64Win1 ∧
      s'.cpu.gpr.get x64FrameTop = s.cpu.gpr.get x64FrameTop ∧
      s'.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu ∧
      s'.cpu.gpr.get rsp = s.cpu.gpr.get rsp) := by
  have hnotGe : ¬ (dst.toNat ≥ 10) := by omega
  have hinj : ∀ a b : Fin 10, hostReg a = hostReg b → a = b := by decide
  let b1 := emitImul32rri32 b (hostRegOf dst) (hostRegOf dst) imm
  have hdef : emitX64Alu32Imm ver b .mul dst imm dz dovf =
      (if ver.enablePqr || ver.explicitSignExt then b1 else emitMovsxd b1 (hostRegOf dst) (hostRegOf dst),
       false, false) := by
    unfold emitX64Alu32Imm
    cases ver <;> simp [hnotGe, b1, Version.enablePqr, Version.explicitSignExt]
  rw [hdef] at hem ⊢
  refine ⟨rfl, ?_⟩
  cases hze : (ver.enablePqr || ver.explicitSignExt) with
  | true =>
    simp only [hze, ↓reduceIte] at hem ⊢
    obtain ⟨hb, hsz⟩ := hem.to_bytesAt hload (emitImul32rri32_bytes b (hostRegOf dst) (hostRegOf dst) imm)
    refine (step_imul32rri32 prof s (hostRegOf dst) (hostRegOf dst) imm hrel.1 (by rw [hrip]; exact hb)).mono
      fun s' hst => ?_
    have hdstVal : s'.cpu.gpr.get (hostReg ⟨dst.toNat, hdst⟩) =
        (UInt64.ofBitVec (((vm.getReg dst).toBitVec.setWidth 32 * imm.toBitVec).setWidth 64)).toBitVec := by
      rw [hst.gprs_eq, ← hostRegOf_eq_hostReg hdst, gprs_get_set_self, hostRegOf_eq_hostReg hdst,
          x64SimRel_read hrel hdst]
    have hother : ∀ i : Fin 10, i.val ≠ dst.toNat →
        s'.cpu.gpr.get (hostReg i) = s.cpu.gpr.get (hostReg i) := by
      intro i hne
      have hrne : hostRegOf dst ≠ hostReg i := by
        rw [hostRegOf_eq_hostReg hdst]
        intro heq; exact hne (congrArg Fin.val (hinj ⟨dst.toNat, hdst⟩ i heq)).symm
      rw [hst.gprs_eq, gprs_get_set_ne _ hrne]
    refine ⟨hst.proc_eq, hst.pkru_eq, by rw [hst.rip_eq, hrip, addr_add_add, hsz],
            loadedX64_of_same_mem_pkru hload (by rw [hst.proc_eq]) hst.pkru_eq,
            x64SimRel_setReg hrel hdst _ hst.tf_false hdstVal hother,
            by rw [hst.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rdx hdst)],
            by rw [hst.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rcx hdst)],
            by rw [hst.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_frameTop hdst)],
            by rw [hst.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_cu hdst)],
            by rw [hst.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rsp hdst)]⟩
  | false =>
    simp only [hze, Bool.false_eq_true, ↓reduceIte] at hem ⊢
    have hpre1 : CodeBuf.IsPrefix b.bytes b1.bytes := by
      simp only [b1, emitImul32rri32_bytes]; exact CodeBuf.isPrefix_pushBytes _ _
    have hpre2 : CodeBuf.IsPrefix b1.bytes (emitMovsxd b1 (hostRegOf dst) (hostRegOf dst)).bytes :=
      (emitMovsxd_bytes b1 (hostRegOf dst) (hostRegOf dst)) ▸ CodeBuf.isPrefix_pushBytes b1.bytes _
    obtain ⟨hem1, hem2⟩ := x64_emittedAt_split hpre1.1 hpre2.1 hpre2 hem
    obtain ⟨hb1, hsz1⟩ := hem1.to_bytesAt hload (emitImul32rri32_bytes b (hostRegOf dst) (hostRegOf dst) imm)
    have hszAll : (emitMovsxd b1 (hostRegOf dst) (hostRegOf dst)).bytes.size - b.bytes.size =
        (imul32rri32 (hostRegOf dst) (hostRegOf dst) imm).length + 3 := by
      have h1 : b1.bytes.size = b.bytes.size + (imul32rri32 (hostRegOf dst) (hostRegOf dst) imm).length := by
        simp [b1, emitImul32rri32_bytes, CodeBuf.pushBytes_size]
      have h2 : (emitMovsxd b1 (hostRegOf dst) (hostRegOf dst)).bytes.size = b1.bytes.size + 3 := by
        rw [emitMovsxd_bytes, CodeBuf.pushBytes_size, List.length_map]; rfl
      omega
    refine ExecSteps.trans (n1 := 1) (n2 := 1)
      (step_imul32rri32 prof s (hostRegOf dst) (hostRegOf dst) imm hrel.1 (by rw [hrip]; exact hb1))
      fun s1 hst1 => ?_
    have hload1 := loadedX64_of_same_mem_pkru hload (by rw [hst1.proc_eq]) hst1.pkru_eq
    obtain ⟨hb2, _⟩ := hem2.to_bytesAt hload1 (emitMovsxd_bytes b1 (hostRegOf dst) (hostRegOf dst))
    have hrip1 : s1.cpu.rip = Addr.add base (off + (imul32rri32 (hostRegOf dst) (hostRegOf dst) imm).length) := by
      rw [hst1.rip_eq, hrip, addr_add_add]
    refine (step_movsxd prof s1 (hostRegOf dst) (hostRegOf dst) hst1.tf_false (by rw [hrip1, ← hsz1]; exact hb2)).mono
      fun s2 hst2 => ?_
    have hsw32 : ∀ v : BitVec 32, (v.setWidth 64).setWidth 32 = v := fun v => by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]; have hv := v.isLt; omega
    have hdstVal : s2.cpu.gpr.get (hostReg ⟨dst.toNat, hdst⟩) =
        (UInt64.ofBitVec (((vm.getReg dst).toBitVec.setWidth 32 * imm.toBitVec).signExtend 64)).toBitVec := by
      rw [hst2.gprs_eq, ← hostRegOf_eq_hostReg hdst, gprs_get_set_self, hst1.gprs_eq, gprs_get_set_self,
          hsw32, hostRegOf_eq_hostReg hdst, x64SimRel_read hrel hdst]
    have hother : ∀ i : Fin 10, i.val ≠ dst.toNat →
        s2.cpu.gpr.get (hostReg i) = s.cpu.gpr.get (hostReg i) := by
      intro i hne
      have hrne : hostRegOf dst ≠ hostReg i := by
        rw [hostRegOf_eq_hostReg hdst]
        intro heq; exact hne (congrArg Fin.val (hinj ⟨dst.toNat, hdst⟩ i heq)).symm
      rw [hst2.gprs_eq, gprs_get_set_ne _ hrne, hst1.gprs_eq, gprs_get_set_ne _ hrne]
    refine ⟨hst2.proc_eq.trans hst1.proc_eq, hst2.pkru_eq.trans hst1.pkru_eq,
            by rw [hst2.rip_eq, hrip1, addr_add_add, hszAll, Nat.add_assoc],
            loadedX64_of_same_mem_pkru hload1 (by rw [hst2.proc_eq]) hst2.pkru_eq,
            x64SimRel_setReg hrel hdst _ hst2.tf_false hdstVal hother,
            by rw [hst2.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rdx hdst), hst1.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rdx hdst)],
            by rw [hst2.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rcx hdst), hst1.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rcx hdst)],
            by rw [hst2.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_frameTop hdst), hst1.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_frameTop hdst)],
            by rw [hst2.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_cu hdst), hst1.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_cu hdst)],
            by rw [hst2.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rsp hdst), hst1.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rsp hdst)]⟩

/-- **4/4: 2-op `IMUL r32, r32` (+ optional `MOVSXD`)** (`emitX64Alu32Reg ver b .mul dst src dz do`,
    for BOTH `src < 10` and `src = 10`):
    Executes across ALL `QuietOracle`s, reports `(false, false)`, and preserves `rdx` (`x64Win0`),
    `rcx` (`x64Win1`), `rbp`, `r15`, `rsp`, all other guest GPRs, and memory! -/
theorem x64EmitAlu32Reg_mul_preserves_rdx (prof : Profile) (ver : Version) (arena : NativeArena)
    (vm : VmState) (buf : ByteArray) (b : CodeBuf) (off spOff : Nat)
    (dst src : Sbpf.Reg) (dz dovf : UInt32) (s : State)
    (hdst : dst.toNat < 10) (hsrc : src.toNat < 11)
    (hload : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf)
    (hrel : X64SimRel vm s)
    (hac : s.cpu.rflags.ac = false)
    (hspEq : src.toNat = 10 → s.cpu.gpr.get rsp = Addr.add arena.hostSpSpan.base spOff)
    (hpermSpR : src.toNat = 10 → X86SpanPerm prof.feat s arena.hostSpSpan .read)
    (hspR10 : src.toNat = 10 → spOff + 40 ≤ arena.hostSpSpan.len)
    (hr10 : src.toNat = 10 →
      ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add arena.hostSpSpan.base (spOff + 32)) 8) =
        (vm.getReg src).toBitVec)
    (hrip : s.cpu.rip = Addr.add arena.codeSpan.base off)
    (hem : X64Proofs.EmittedAt b (emitX64Alu32Reg ver b .mul dst src dz dovf).1 buf off) :
    let res := emitX64Alu32Reg ver b .mul dst src dz dovf
    let prod32 : BitVec 32 := (vm.getReg dst).toBitVec.setWidth 32 * (vm.getReg src).toBitVec.setWidth 32
    let outVal : UInt64 := UInt64.ofBitVec
      (if ver.enablePqr || ver.explicitSignExt then prod32.setWidth 64 else prod32.signExtend 64)
    res.2 = (false, false) ∧
    ∃ k : Nat,
      ExecSteps prof k s (fun s' =>
        s'.proc = s.proc ∧
        s'.cpu.pkru = s.cpu.pkru ∧
        s'.cpu.rip = Addr.add arena.codeSpan.base (off + (res.1.bytes.size - b.bytes.size)) ∧
        CodeBuf.LoadedX64 prof.feat s' arena.codeSpan.base buf ∧
        X64SimRel (vm.setReg dst outVal) s' ∧
        s'.cpu.gpr.get x64Win0 = s.cpu.gpr.get x64Win0 ∧
        s'.cpu.gpr.get x64Win1 = s.cpu.gpr.get x64Win1 ∧
        s'.cpu.gpr.get x64FrameTop = s.cpu.gpr.get x64FrameTop ∧
        s'.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu ∧
        s'.cpu.gpr.get rsp = s.cpu.gpr.get rsp) := by
  have hnotGe : ¬ (dst.toNat ≥ 10) := by omega
  have hinj : ∀ a b : Fin 10, hostReg a = hostReg b → a = b := by decide
  have hsw32 : ∀ v : BitVec 32, (v.setWidth 64).setWidth 32 = v := fun v => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]; have hv := v.isLt; omega
  -- Helper: finish from state `s1` where `hSrc` holds `(vm.getReg src).toBitVec` and `b1` emitted
  -- `emitImul32rr` (+ optional `emitMovsxd`) at `off1`
  have finishImul32 : ∀ (b1 : CodeBuf) (off1 : Nat) (hSrc : X64Reg) (s1 : State),
      s1.proc = s.proc → s1.cpu.pkru = s.cpu.pkru → s1.cpu.rflags.tf = false →
      s1.cpu.rip = Addr.add arena.codeSpan.base off1 →
      s1.cpu.gpr.get (hostRegOf dst) = (vm.getReg dst).toBitVec →
      s1.cpu.gpr.get hSrc = (vm.getReg src).toBitVec →
      (∀ r : X64Reg, r ≠ rax → s1.cpu.gpr.get r = s.cpu.gpr.get r) →
      let bEnd := if ver.enablePqr || ver.explicitSignExt then emitImul32rr b1 (hostRegOf dst) hSrc
                  else emitMovsxd (emitImul32rr b1 (hostRegOf dst) hSrc) (hostRegOf dst) (hostRegOf dst)
      X64Proofs.EmittedAt b1 bEnd buf off1 →
      ∃ k2 : Nat,
        ExecSteps prof k2 s1 (fun s' =>
          let prod32 : BitVec 32 := (vm.getReg dst).toBitVec.setWidth 32 * (vm.getReg src).toBitVec.setWidth 32
          let outVal : UInt64 := UInt64.ofBitVec
            (if ver.enablePqr || ver.explicitSignExt then prod32.setWidth 64 else prod32.signExtend 64)
          s'.proc = s.proc ∧
          s'.cpu.pkru = s.cpu.pkru ∧
          s'.cpu.rip = Addr.add arena.codeSpan.base (off1 + (bEnd.bytes.size - b1.bytes.size)) ∧
          CodeBuf.LoadedX64 prof.feat s' arena.codeSpan.base buf ∧
          X64SimRel (vm.setReg dst outVal) s' ∧
          s'.cpu.gpr.get x64Win0 = s.cpu.gpr.get x64Win0 ∧
          s'.cpu.gpr.get x64Win1 = s.cpu.gpr.get x64Win1 ∧
          s'.cpu.gpr.get x64FrameTop = s.cpu.gpr.get x64FrameTop ∧
          s'.cpu.gpr.get x64Cu = s.cpu.gpr.get x64Cu ∧
          s'.cpu.gpr.get rsp = s.cpu.gpr.get rsp) := by
    intro b1 off1 hSrc s1 hp1 hpk1 htf1 hrip1 hdst1 hsrc1 hreg1 bEnd hemEnd
    have hload1 := loadedX64_of_same_mem_pkru hload (by rw [hp1]) hpk1
    cases hze : (ver.enablePqr || ver.explicitSignExt) with
    | true =>
      simp only [bEnd, hze, ↓reduceIte] at hemEnd ⊢
      obtain ⟨hb, hsz⟩ := hemEnd.to_bytesAt hload1 (emitImul32rr_bytes b1 (hostRegOf dst) hSrc)
      refine ⟨1, (step_imul32rr prof s1 (hostRegOf dst) hSrc htf1 (by rw [hrip1]; exact hb)).mono fun s2 hst2 => ?_⟩
      have hdstVal : s2.cpu.gpr.get (hostReg ⟨dst.toNat, hdst⟩) =
          (UInt64.ofBitVec (((vm.getReg dst).toBitVec.setWidth 32 * (vm.getReg src).toBitVec.setWidth 32).setWidth 64)).toBitVec := by
        rw [hst2.gprs_eq, ← hostRegOf_eq_hostReg hdst, gprs_get_set_self, hdst1, hsrc1]
      have hother : ∀ i : Fin 10, i.val ≠ dst.toNat → s2.cpu.gpr.get (hostReg i) = s.cpu.gpr.get (hostReg i) := by
        intro i hne
        have hrne : hostRegOf dst ≠ hostReg i := by
          rw [hostRegOf_eq_hostReg hdst]
          intro heq; exact hne (congrArg Fin.val (hinj ⟨dst.toNat, hdst⟩ i heq)).symm
        rw [hst2.gprs_eq, gprs_get_set_ne _ hrne, hreg1 _ (x64_hostReg_ne_rax i)]
      refine ⟨hst2.proc_eq.trans hp1, hst2.pkru_eq.trans hpk1,
              by rw [hst2.rip_eq, hrip1, addr_add_add, hsz],
              loadedX64_of_same_mem_pkru hload1 (by rw [hst2.proc_eq]) hst2.pkru_eq,
              x64SimRel_setReg hrel hdst _ hst2.tf_false hdstVal hother,
              by rw [hst2.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rdx hdst), hreg1 _ (by decide)],
              by rw [hst2.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rcx hdst), hreg1 _ (by decide)],
              by rw [hst2.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_frameTop hdst), hreg1 _ (by decide)],
              by rw [hst2.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_cu hdst), hreg1 _ (by decide)],
              by rw [hst2.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rsp hdst), hreg1 _ (by decide)]⟩
    | false =>
      simp only [bEnd, hze, Bool.false_eq_true, ↓reduceIte] at hemEnd ⊢
      let b2 := emitImul32rr b1 (hostRegOf dst) hSrc
      have hpre1 : CodeBuf.IsPrefix b1.bytes b2.bytes := by
        simp only [b2, emitImul32rr_bytes]; exact CodeBuf.isPrefix_pushBytes _ _
      have hpre2 : CodeBuf.IsPrefix b2.bytes (emitMovsxd b2 (hostRegOf dst) (hostRegOf dst)).bytes :=
        (emitMovsxd_bytes b2 (hostRegOf dst) (hostRegOf dst)) ▸ CodeBuf.isPrefix_pushBytes b2.bytes _
      obtain ⟨hem2a, hem2b⟩ := x64_emittedAt_split hpre1.1 hpre2.1 hpre2 hemEnd
      obtain ⟨hb2a, hsz2a⟩ := hem2a.to_bytesAt hload1 (emitImul32rr_bytes b1 (hostRegOf dst) hSrc)
      have hszAll : (emitMovsxd b2 (hostRegOf dst) (hostRegOf dst)).bytes.size - b1.bytes.size =
          (imul32rr (hostRegOf dst) hSrc).length + 3 := by
        have h1 : b2.bytes.size = b1.bytes.size + (imul32rr (hostRegOf dst) hSrc).length := by
          simp [b2, emitImul32rr_bytes, CodeBuf.pushBytes_size]
        have h2 : (emitMovsxd b2 (hostRegOf dst) (hostRegOf dst)).bytes.size = b2.bytes.size + 3 := by
          rw [emitMovsxd_bytes, CodeBuf.pushBytes_size, List.length_map]; rfl
        omega
      refine ⟨2, ?_⟩
      refine ExecSteps.trans (n1 := 1) (n2 := 1)
        (step_imul32rr prof s1 (hostRegOf dst) hSrc htf1 (by rw [hrip1]; exact hb2a)) fun s2 hst2 => ?_
      have hload2 := loadedX64_of_same_mem_pkru hload1 (by rw [hst2.proc_eq]) hst2.pkru_eq
      obtain ⟨hb2b, _⟩ := hem2b.to_bytesAt hload2 (emitMovsxd_bytes b2 (hostRegOf dst) (hostRegOf dst))
      have hrip2 : s2.cpu.rip = Addr.add arena.codeSpan.base (off1 + (imul32rr (hostRegOf dst) hSrc).length) := by
        rw [hst2.rip_eq, hrip1, addr_add_add]
      refine (step_movsxd prof s2 (hostRegOf dst) (hostRegOf dst) hst2.tf_false (by rw [hrip2, ← hsz2a]; exact hb2b)).mono
        fun s3 hst3 => ?_
      have hdstVal : s3.cpu.gpr.get (hostReg ⟨dst.toNat, hdst⟩) =
          (UInt64.ofBitVec (((vm.getReg dst).toBitVec.setWidth 32 * (vm.getReg src).toBitVec.setWidth 32).signExtend 64)).toBitVec := by
        rw [hst3.gprs_eq, ← hostRegOf_eq_hostReg hdst, gprs_get_set_self, hst2.gprs_eq, gprs_get_set_self,
            hsw32, hdst1, hsrc1]
      have hother : ∀ i : Fin 10, i.val ≠ dst.toNat → s3.cpu.gpr.get (hostReg i) = s.cpu.gpr.get (hostReg i) := by
        intro i hne
        have hrne : hostRegOf dst ≠ hostReg i := by
          rw [hostRegOf_eq_hostReg hdst]
          intro heq; exact hne (congrArg Fin.val (hinj ⟨dst.toNat, hdst⟩ i heq)).symm
        rw [hst3.gprs_eq, gprs_get_set_ne _ hrne, hst2.gprs_eq, gprs_get_set_ne _ hrne, hreg1 _ (x64_hostReg_ne_rax i)]
      refine ⟨hst3.proc_eq.trans (hst2.proc_eq.trans hp1), hst3.pkru_eq.trans (hst2.pkru_eq.trans hpk1),
              by rw [hst3.rip_eq, hrip2, addr_add_add, hszAll, Nat.add_assoc],
              loadedX64_of_same_mem_pkru hload2 (by rw [hst3.proc_eq]) hst3.pkru_eq,
              x64SimRel_setReg hrel hdst _ hst3.tf_false hdstVal hother,
              by rw [hst3.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rdx hdst), hst2.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rdx hdst), hreg1 _ (by decide)],
              by rw [hst3.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rcx hdst), hst2.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rcx hdst), hreg1 _ (by decide)],
              by rw [hst3.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_frameTop hdst), hst2.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_frameTop hdst), hreg1 _ (by decide)],
              by rw [hst3.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_cu hdst), hst2.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_cu hdst), hreg1 _ (by decide)],
              by rw [hst3.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rsp hdst), hst2.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rsp hdst), hreg1 _ (by decide)]⟩
  by_cases hsrc10 : src.toNat < 10
  · have hdef : emitX64Alu32Reg ver b .mul dst src dz dovf =
        (if ver.enablePqr || ver.explicitSignExt then emitImul32rr b (hostRegOf dst) (hostRegOf src)
         else emitMovsxd (emitImul32rr b (hostRegOf dst) (hostRegOf src)) (hostRegOf dst) (hostRegOf dst),
         false, false) := by
      unfold emitX64Alu32Reg resolveGuestSrc
      cases ver <;> simp [hnotGe, hsrc10, Version.enablePqr, Version.explicitSignExt]
    rw [hdef] at hem ⊢
    refine ⟨rfl, finishImul32 b off (hostRegOf src) s rfl rfl hrel.1 hrip
      (by rw [hostRegOf_eq_hostReg hdst]; exact x64SimRel_read hrel hdst)
      (by rw [hostRegOf_eq_hostReg hsrc10]; exact x64SimRel_read hrel hsrc10)
      (fun _ _ => rfl) hem⟩
  · have hsrcEq : src.toNat = 10 := by omega
    let b1 := emitMov64rm b rax rsp frameOffGuestR10
    let bEnd := if ver.enablePqr || ver.explicitSignExt then emitImul32rr b1 (hostRegOf dst) rax
                else emitMovsxd (emitImul32rr b1 (hostRegOf dst) rax) (hostRegOf dst) (hostRegOf dst)
    have hdef : emitX64Alu32Reg ver b .mul dst src dz dovf = (bEnd, false, false) := by
      unfold emitX64Alu32Reg resolveGuestSrc
      cases ver <;> simp [hnotGe, hsrc10, bEnd, b1, Version.enablePqr, Version.explicitSignExt]
    rw [hdef] at hem ⊢
    refine ⟨rfl, ?_⟩
    have hpre1 : CodeBuf.IsPrefix b.bytes b1.bytes := by
      simp only [b1, emitMov64rm_bytes]; exact CodeBuf.isPrefix_pushBytes _ _
    have hpre2 : CodeBuf.IsPrefix b1.bytes bEnd.bytes := by
      dsimp only [bEnd]
      split
      · rw [emitImul32rr_bytes]; exact CodeBuf.isPrefix_pushBytes _ _
      · have hpA : CodeBuf.IsPrefix b1.bytes (emitImul32rr b1 (hostRegOf dst) rax).bytes :=
          (emitImul32rr_bytes b1 (hostRegOf dst) rax) ▸ CodeBuf.isPrefix_pushBytes _ _
        have hpB : CodeBuf.IsPrefix (emitImul32rr b1 (hostRegOf dst) rax).bytes
            (emitMovsxd (emitImul32rr b1 (hostRegOf dst) rax) (hostRegOf dst) (hostRegOf dst)).bytes :=
          (emitMovsxd_bytes _ (hostRegOf dst) (hostRegOf dst)) ▸ CodeBuf.isPrefix_pushBytes _ _
        exact ⟨by have := hpA.1; have := hpB.1; omega,
               fun i hi => (hpB.2 i (by have := hpA.1; omega)).trans (hpA.2 i hi)⟩
    obtain ⟨hem1, hem2⟩ := x64_emittedAt_split hpre1.1 hpre2.1 hpre2 hem
    obtain ⟨hb1, hsz1⟩ := hem1.to_bytesAt hload (emitMov64rm_bytes b rax rsp frameOffGuestR10)
    have hszAdd : bEnd.bytes.size - b.bytes.size =
        (b1.bytes.size - b.bytes.size) + (bEnd.bytes.size - b1.bytes.size) := by
      have := hpre1.1; have := hpre2.1; omega
    have hea32 : s.cpu.gpr.get rsp + frameOffGuestR10.toBitVec.signExtend 64 =
        Addr.add arena.hostSpSpan.base (spOff + 32) := by
      rw [hspEq hsrcEq, show frameOffGuestR10.toBitVec.signExtend 64 = BitVec.ofNat 64 32 by decide, addr_add_bv]
    -- Step count `k2` depends only on `ver.enablePqr || ver.explicitSignExt` (`1` or `2`), independent of `s1`!
    -- Extract the deterministic `k2 := if ver.enablePqr || ver.explicitSignExt then 1 else 2` via `finishImul32`?
    -- Wait: we can instantiate `k2` uniformly by running `1` step (`mov rax, [rsp+32]`) and matching the 2 cases of `ver.enablePqr || ver.explicitSignExt`!
    cases hze : (ver.enablePqr || ver.explicitSignExt) with
    | true =>
      refine ⟨2, ?_⟩
      refine ExecSteps.trans (n1 := 1) (n2 := 1)
        (step_mov64rm_ac prof s rax rsp frameOffGuestR10 arena.hostSpSpan (spOff + 32)
          hrel.1 hac (hpermSpR hsrcEq) (by have := hspR10 hsrcEq; omega) hea32 (by rw [hrip]; exact hb1))
        fun s1 ⟨hst1, _⟩ => ?_
      have hload1 := loadedX64_of_same_mem_pkru hload (by rw [hst1.proc_eq]) hst1.pkru_eq
      simp only [bEnd, hze, ↓reduceIte] at hem2 hszAdd ⊢
      obtain ⟨hb2, hsz2⟩ := hem2.to_bytesAt hload1 (emitImul32rr_bytes b1 (hostRegOf dst) rax)
      have hrip1 : s1.cpu.rip = Addr.add arena.codeSpan.base (off + (b1.bytes.size - b.bytes.size)) := by
        rw [hst1.rip_eq, hrip, addr_add_add, hsz1]
      refine (step_imul32rr prof s1 (hostRegOf dst) rax hst1.tf_false (by rw [hrip1]; exact hb2)).mono fun s2 hst2 => ?_
      have hdstVal : s2.cpu.gpr.get (hostReg ⟨dst.toNat, hdst⟩) =
          (UInt64.ofBitVec (((vm.getReg dst).toBitVec.setWidth 32 * (vm.getReg src).toBitVec.setWidth 32).setWidth 64)).toBitVec := by
        rw [hst2.gprs_eq, ← hostRegOf_eq_hostReg hdst, gprs_get_set_self, hst1.gprs_eq,
            gprs_get_set_ne _ (hostRegOf_ne_rax hdst).symm, gprs_get_set_self,
            hostRegOf_eq_hostReg hdst, x64SimRel_read hrel hdst, hr10 hsrcEq]
      have hother : ∀ i : Fin 10, i.val ≠ dst.toNat → s2.cpu.gpr.get (hostReg i) = s.cpu.gpr.get (hostReg i) := by
        intro i hne
        have hrne : hostRegOf dst ≠ hostReg i := by
          rw [hostRegOf_eq_hostReg hdst]
          intro heq; exact hne (congrArg Fin.val (hinj ⟨dst.toNat, hdst⟩ i heq)).symm
        rw [hst2.gprs_eq, gprs_get_set_ne _ hrne, hst1.gprs_eq, gprs_get_set_ne _ (x64_hostReg_ne_rax i).symm]
      refine ⟨hst2.proc_eq.trans hst1.proc_eq, hst2.pkru_eq.trans hst1.pkru_eq,
              by rw [hst2.rip_eq, hrip1, addr_add_add, ← hsz2, Nat.add_assoc, ← hszAdd],
              loadedX64_of_same_mem_pkru hload1 (by rw [hst2.proc_eq]) hst2.pkru_eq,
              x64SimRel_setReg hrel hdst _ hst2.tf_false hdstVal hother,
              by rw [hst2.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rdx hdst), hst1.gprs_eq, gprs_get_set_ne _ (by decide)],
              by rw [hst2.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rcx hdst), hst1.gprs_eq, gprs_get_set_ne _ (by decide)],
              by rw [hst2.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_frameTop hdst), hst1.gprs_eq, gprs_get_set_ne _ (by decide)],
              by rw [hst2.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_cu hdst), hst1.gprs_eq, gprs_get_set_ne _ (by decide)],
              by rw [hst2.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rsp hdst), hst1.gprs_eq, gprs_get_set_ne _ (by decide)]⟩
    | false =>
      refine ⟨3, ?_⟩
      refine ExecSteps.trans (n1 := 1) (n2 := 2)
        (step_mov64rm_ac prof s rax rsp frameOffGuestR10 arena.hostSpSpan (spOff + 32)
          hrel.1 hac (hpermSpR hsrcEq) (by have := hspR10 hsrcEq; omega) hea32 (by rw [hrip]; exact hb1))
        fun s1 ⟨hst1, _⟩ => ?_
      have hload1 := loadedX64_of_same_mem_pkru hload (by rw [hst1.proc_eq]) hst1.pkru_eq
      simp only [bEnd, hze, Bool.false_eq_true, ↓reduceIte] at hem2 hszAdd ⊢
      let b2 := emitImul32rr b1 (hostRegOf dst) rax
      have hpA : CodeBuf.IsPrefix b1.bytes b2.bytes := (emitImul32rr_bytes b1 (hostRegOf dst) rax) ▸ CodeBuf.isPrefix_pushBytes _ _
      have hpB : CodeBuf.IsPrefix b2.bytes (emitMovsxd b2 (hostRegOf dst) (hostRegOf dst)).bytes :=
        (emitMovsxd_bytes b2 (hostRegOf dst) (hostRegOf dst)) ▸ CodeBuf.isPrefix_pushBytes _ _
      obtain ⟨hem2a, hem2b⟩ := x64_emittedAt_split hpA.1 hpB.1 hpB hem2
      obtain ⟨hb2a, hsz2a⟩ := hem2a.to_bytesAt hload1 (emitImul32rr_bytes b1 (hostRegOf dst) rax)
      have hsz2All : (emitMovsxd b2 (hostRegOf dst) (hostRegOf dst)).bytes.size - b1.bytes.size =
          (imul32rr (hostRegOf dst) rax).length + 3 := by
        have h1 : b2.bytes.size = b1.bytes.size + (imul32rr (hostRegOf dst) rax).length := by
          simp [b2, emitImul32rr_bytes, CodeBuf.pushBytes_size]
        have h2 : (emitMovsxd b2 (hostRegOf dst) (hostRegOf dst)).bytes.size = b2.bytes.size + 3 := by
          rw [emitMovsxd_bytes, CodeBuf.pushBytes_size, List.length_map]; rfl
        omega
      have hrip1 : s1.cpu.rip = Addr.add arena.codeSpan.base (off + (b1.bytes.size - b.bytes.size)) := by
        rw [hst1.rip_eq, hrip, addr_add_add, hsz1]
      refine ExecSteps.trans (n1 := 1) (n2 := 1)
        (step_imul32rr prof s1 (hostRegOf dst) rax hst1.tf_false (by rw [hrip1]; exact hb2a)) fun s2 hst2 => ?_
      have hload2 := loadedX64_of_same_mem_pkru hload1 (by rw [hst2.proc_eq]) hst2.pkru_eq
      obtain ⟨hb2b, _⟩ := hem2b.to_bytesAt hload2 (emitMovsxd_bytes b2 (hostRegOf dst) (hostRegOf dst))
      have hrip2 : s2.cpu.rip = Addr.add arena.codeSpan.base
          (off + (b1.bytes.size - b.bytes.size) + (b2.bytes.size - b1.bytes.size)) := by
        rw [hst2.rip_eq, hrip1, addr_add_add, hsz2a]
      refine (step_movsxd prof s2 (hostRegOf dst) (hostRegOf dst) hst2.tf_false (by rw [hrip2]; exact hb2b)).mono
        fun s3 hst3 => ?_
      have hdstVal : s3.cpu.gpr.get (hostReg ⟨dst.toNat, hdst⟩) =
          (UInt64.ofBitVec (((vm.getReg dst).toBitVec.setWidth 32 * (vm.getReg src).toBitVec.setWidth 32).signExtend 64)).toBitVec := by
        rw [hst3.gprs_eq, ← hostRegOf_eq_hostReg hdst, gprs_get_set_self, hst2.gprs_eq, gprs_get_set_self,
            hsw32, hst1.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rax hdst).symm, gprs_get_set_self,
            hostRegOf_eq_hostReg hdst, x64SimRel_read hrel hdst, hr10 hsrcEq]
      have hother : ∀ i : Fin 10, i.val ≠ dst.toNat → s3.cpu.gpr.get (hostReg i) = s.cpu.gpr.get (hostReg i) := by
        intro i hne
        have hrne : hostRegOf dst ≠ hostReg i := by
          rw [hostRegOf_eq_hostReg hdst]
          intro heq; exact hne (congrArg Fin.val (hinj ⟨dst.toNat, hdst⟩ i heq)).symm
        rw [hst3.gprs_eq, gprs_get_set_ne _ hrne, hst2.gprs_eq, gprs_get_set_ne _ hrne,
            hst1.gprs_eq, gprs_get_set_ne _ (x64_hostReg_ne_rax i).symm]
      refine ⟨hst3.proc_eq.trans (hst2.proc_eq.trans hst1.proc_eq),
              hst3.pkru_eq.trans (hst2.pkru_eq.trans hst1.pkru_eq),
              by rw [hst3.rip_eq, hrip2, addr_add_add, hsz2a, Nat.add_assoc, Nat.add_assoc, ← hsz2All, ← hszAdd],
              loadedX64_of_same_mem_pkru hload2 (by rw [hst3.proc_eq]) hst3.pkru_eq,
              x64SimRel_setReg hrel hdst _ hst3.tf_false hdstVal hother,
              by rw [hst3.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rdx hdst), hst2.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rdx hdst), hst1.gprs_eq, gprs_get_set_ne _ (by decide)],
              by rw [hst3.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rcx hdst), hst2.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rcx hdst), hst1.gprs_eq, gprs_get_set_ne _ (by decide)],
              by rw [hst3.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_frameTop hdst), hst2.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_frameTop hdst), hst1.gprs_eq, gprs_get_set_ne _ (by decide)],
              by rw [hst3.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_cu hdst), hst2.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_cu hdst), hst1.gprs_eq, gprs_get_set_ne _ (by decide)],
              by rw [hst3.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rsp hdst), hst2.gprs_eq, gprs_get_set_ne _ (hostRegOf_ne_rsp hdst), hst1.gprs_eq, gprs_get_set_ne _ (by decide)]⟩

/-- **Master Non-`rdx`-Clobber Theorem (`x64EmitAlu_mul_preserves_rdx`):**
    Certifies across ALL 4 production `X64EmitOps` `.mul` emitters (`alu64Imm`, `alu64Reg`,
    `alu32Imm`, `alu32Reg`) and ALL `QuietOracle`s that 2-op/3-op `IMUL` NEVER modifies `rdx`
    (`x64Win0`) or `rcx` (`x64Win1`) when `dst` is any guest GPR (`dst.toNat < 10`), and always
    reports `(clobbersWin0, clobbersWin1) = (false, false)`! -/
theorem x64EmitAlu_mul_preserves_rdx (prof : Profile) (ver : Version) (arena : NativeArena)
    (vm : VmState) (buf : ByteArray) (b : CodeBuf) (off spOff : Nat)
    (dst src : Sbpf.Reg) (imm : Int32) (dz dovf : UInt32) (s : State)
    (hdst : dst.toNat < 10) (hsrc : src.toNat < 11)
    (hload : CodeBuf.LoadedX64 prof.feat s arena.codeSpan.base buf)
    (hrel : X64SimRel vm s)
    (hac : s.cpu.rflags.ac = false)
    (hspEq : src.toNat = 10 → s.cpu.gpr.get rsp = Addr.add arena.hostSpSpan.base spOff)
    (hpermSpR : src.toNat = 10 → X86SpanPerm prof.feat s arena.hostSpSpan .read)
    (hspR10 : src.toNat = 10 → spOff + 40 ≤ arena.hostSpSpan.len)
    (hr10 : src.toNat = 10 →
      ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add arena.hostSpSpan.base (spOff + 32)) 8) =
        (vm.getReg src).toBitVec)
    (hrip : s.cpu.rip = Addr.add arena.codeSpan.base off) :
    ((emitX64Alu64Imm ver b .mul dst imm dz dovf).2 = (false, false) ∧
     (emitX64Alu64Reg b .mul dst src dz dovf).2 = (false, false) ∧
     (emitX64Alu32Imm ver b .mul dst imm dz dovf).2 = (false, false) ∧
     (emitX64Alu32Reg ver b .mul dst src dz dovf).2 = (false, false)) ∧
    (X64Proofs.EmittedAt b (emitX64Alu64Imm ver b .mul dst imm dz dovf).1 buf off →
      ExecSteps prof 1 s (fun s' =>
        s'.cpu.gpr.get x64Win0 = s.cpu.gpr.get x64Win0 ∧
        s'.cpu.gpr.get x64Win1 = s.cpu.gpr.get x64Win1 ∧ s'.proc = s.proc)) ∧
    (X64Proofs.EmittedAt b (emitX64Alu64Reg b .mul dst src dz dovf).1 buf off →
      ExecSteps prof (if src.toNat < 10 then 1 else 2) s (fun s' =>
        s'.cpu.gpr.get x64Win0 = s.cpu.gpr.get x64Win0 ∧
        s'.cpu.gpr.get x64Win1 = s.cpu.gpr.get x64Win1 ∧ s'.proc = s.proc)) ∧
    (X64Proofs.EmittedAt b (emitX64Alu32Imm ver b .mul dst imm dz dovf).1 buf off →
      ExecSteps prof (if ver.enablePqr || ver.explicitSignExt then 1 else 2) s (fun s' =>
        s'.cpu.gpr.get x64Win0 = s.cpu.gpr.get x64Win0 ∧
        s'.cpu.gpr.get x64Win1 = s.cpu.gpr.get x64Win1 ∧ s'.proc = s.proc)) ∧
    (X64Proofs.EmittedAt b (emitX64Alu32Reg ver b .mul dst src dz dovf).1 buf off →
      ∃ k : Nat, ExecSteps prof k s (fun s' =>
        s'.cpu.gpr.get x64Win0 = s.cpu.gpr.get x64Win0 ∧
        s'.cpu.gpr.get x64Win1 = s.cpu.gpr.get x64Win1 ∧ s'.proc = s.proc)) := by
  have hnotGe : ¬ (dst.toNat ≥ 10) := by omega
  have hflags : (emitX64Alu64Imm ver b .mul dst imm dz dovf).2 = (false, false) ∧
      (emitX64Alu64Reg b .mul dst src dz dovf).2 = (false, false) ∧
      (emitX64Alu32Imm ver b .mul dst imm dz dovf).2 = (false, false) ∧
      (emitX64Alu32Reg ver b .mul dst src dz dovf).2 = (false, false) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold emitX64Alu64Imm emitX64Alu64ImmPure; simp [hnotGe]
    · unfold emitX64Alu64Reg resolveGuestSrc emitX64Alu64RegPure
      by_cases h : src.toNat < 10 <;> simp [hnotGe, h]
    · unfold emitX64Alu32Imm; cases ver <;> simp [hnotGe, Version.enablePqr, Version.explicitSignExt]
    · unfold emitX64Alu32Reg resolveGuestSrc
      by_cases h : src.toNat < 10 <;> cases ver <;> simp [hnotGe, h, Version.enablePqr, Version.explicitSignExt]
  refine ⟨hflags, ?_, ?_, ?_, ?_⟩
  · intro hem
    have h := (x64EmitAlu64Imm_mul_preserves_rdx prof ver vm arena.codeSpan.base buf b off dst imm dz dovf s
      hdst hload hrel hrip hem).2
    exact h.mono fun _ hp => ⟨hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.1⟩
  · intro hem
    have h := (x64EmitAlu64Reg_mul_preserves_rdx prof arena vm buf b off spOff dst src dz dovf s
      hdst hsrc hload hrel hac hspEq hpermSpR hspR10 hr10 hrip hem).2
    exact h.mono fun _ hp => ⟨hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.1⟩
  · intro hem
    have h := (x64EmitAlu32Imm_mul_preserves_rdx prof ver vm arena.codeSpan.base buf b off dst imm dz dovf s
      hdst hload hrel hrip hem).2
    exact h.mono fun _ hp => ⟨hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.1⟩
  · intro hem
    obtain ⟨k, hk⟩ := (x64EmitAlu32Reg_mul_preserves_rdx prof ver arena vm buf b off spOff dst src dz dovf s
      hdst hsrc hload hrel hac hspEq hpermSpR hspR10 hr10 hrip hem).2
    exact ⟨k, hk.mono fun _ hp => ⟨hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.1⟩⟩

end X64ImulPreservesRdx

#trjitt_verify_axioms bv64_hi32_lo32_decomp
#trjitt_verify_axioms adj_base_add_exact
#trjitt_verify_axioms adj_base_add_eq_addr_add
#trjitt_verify_axioms indexedTableHit_sound
#trjitt_verify_axioms emitArm64SubSpanFlagsToBuf_size
#trjitt_verify_axioms emitArm64IndexedWinGuard_size
#trjitt_verify_axioms emitArm64SubSpanFlagsToBuf_spec
#trjitt_verify_axioms emitArm64IndexedWinGuard_spec
#trjitt_verify_axioms decode_add64rm
#trjitt_verify_axioms decode_add64rmSib
#trjitt_verify_axioms step_mov64rmSib_ac
#trjitt_verify_axioms step_add64rm_ac
#trjitt_verify_axioms step_add64rmSib_ac
#trjitt_verify_axioms x64SpanSubChunks_nonneg
#trjitt_verify_axioms x64SpanSubChunks_sum
#trjitt_verify_axioms emitX64IndexedWinGuard_spec
#trjitt_verify_axioms x64EmitAlu64Imm_mul_preserves_rdx
#trjitt_verify_axioms x64EmitAlu64Reg_mul_preserves_rdx
#trjitt_verify_axioms x64EmitAlu32Imm_mul_preserves_rdx
#trjitt_verify_axioms x64EmitAlu32Reg_mul_preserves_rdx
#trjitt_verify_axioms x64EmitAlu_mul_preserves_rdx

end Trjitt.Backend.IndexedWinGuard
