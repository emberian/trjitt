import Trjitt.AxiomGate
import Trjitt.Tactics.FrameSpec
import Trjitt.Backend.BitVecBridges
import Trjitt.Backend.Arm64IsaLemmas
import Trjitt.Backend.Arm64EmitCore
import Trjitt.Backend.Arm64Emit
import Trjitt.Backend.Arm64ExtStepper
import Trjitt.Backend.HostSim

/-!
# Direct `CodeBuf` → `LNSym` `Arm64StepSpec` Proof Foundations (`Trjitt.Backend.Arm64ProofBase`)

Single-source `LNSym` verification bedrock (`0` mirror functions, `0 sorry`, `0 bv_decide`,
`0 native_decide`, strictly `[propext, Classical.choice, Quot.sound]`):

1. **Direct `CodeBuf` → `LNSym` Bridges & Fixup Soundness:**
   - `fetch_inst_of_emitArm64Word` & `programLoadedAt_of_emitArm64Words`: directly bridge
     `LoadedArm64 s base finalBuf` + `CodeBuf.IsPrefix (f b).bytes finalBuf` to `LNSym.fetch_inst`
     and `LnsymSim.ProgramLoadedAt` with zero intermediate mirror lists.
   - `sliceAt_applyArm64Fixups_disjoint`: every non-fixup instruction slice survives `applyArm64Fixups`
     byte-for-byte intact.
   - Exact bit-level `patchArm64Word` theorems for `B`, `BL`, `B.cond`, `CBZ`, `CBNZ`, and `ADR`.
2. **Composable 1-Step `Arm64StepSpec stepi_arm64_ext` Builders:**
   - Bitmask-footprint (`Arm64Frame`) single-instruction specs for `MOVZ`, `MOVN`, `MOVK`,
     `ADD/SUB` 64/32-bit, `ADDS/SUBS/ADC/SBC`, `CMP/TST`, `CSEL/CSINC/CSET`, `EOR/ORR`,
     `UXTB/UXTH/SXTB/SXTH/SXTW`, `UBFX`, `ROR64/32`, shifted `ADD`, `LDR/STR/LDUR/STUR`
     (all 4 widths), `LDP/STP`, `BL`, `RET`, `B`, `B.cond`, `CBZ`, and `CBNZ`.
3. **Single-Source `Arm64StepSpec` Directly on `Arm64EmitCore` Production Emitters:**
   - `emitMovImm64ToBuf_spec` (all 6 branches, including 1-word `MOVN` and 2-word `MOVN+MOVK`).
   - `emitAddImm64DeltaToBuf_spec`, `emitAlu64ImmToBuf_add_spec`, `emitAlu32ImmToBuf_add_spec`,
     `emitAlu32ImmToBuf_sub_spec`, `emitEndianToBuf_spec`.
   - Zero-check `xFrameTop` (`emitFastFrameLoadToBuf_spec`, `emitFastFrameStoreRegToBuf_spec`,
     `emitFastFrameStoreImmToBuf_spec`, `emitFrameBumpToBuf_spec`).
   - Windowed `emitFastWinLoadToBuf_spec`, `emitFastWinStoreRegToBuf_spec`.
   - `emitCmp64FlagsToBuf_spec` & `emitCuDeltaToBuf_spec` (`CSINC xCu` delta refund).
-/

namespace Trjitt.Backend.Arm64ProofBase

open BitVec
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics.LnsymSim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Emit.Arm64Stepper
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend
open Trjitt.Backend.BitVecBridges
open Trjitt.Backend.Arm64IsaLemmas
open Trjitt.Backend.Arm64Emit
open Trjitt.Backend.Arm64ExtStepper

/-! ## 1. `HostMachine` Bridge, `CodeBuf` → `LNSym` Fetch, & Fixup Soundness -/

/-- Authoritative ARMv8-A `HostMachine` transition system driven by `stepi_arm64_ext`. -/
def arm64HostMachine : HostMachine ArmState where
  step s s' := s' = stepi_arm64_ext s

theorem stepN_arm64HostMachine_of_runSteps (k : Nat) (s : ArmState) :
    StepN arm64HostMachine k s (runSteps stepi_arm64_ext k s) := by
  induction k generalizing s with
  | zero => exact StepN.zero s
  | succ n ih => exact StepN.succ rfl (ih (stepi_arm64_ext s))

theorem stepN_arm64HostMachine_iff_runSteps {k : Nat} {s s' : ArmState} :
    StepN arm64HostMachine k s s' ↔ s' = runSteps stepi_arm64_ext k s := by
  constructor
  · intro h
    induction h with
    | zero _ => rfl
    | succ hstep _ ih =>
      dsimp only [arm64HostMachine] at hstep
      subst hstep
      exact ih
  · intro h; subst h; exact stepN_arm64HostMachine_of_runSteps k s

/-- `stepi_arm64_ext` agrees with `LNSym.stepi` on every native upstream instruction. -/
theorem stepi_arm64_ext_eq_stepi_of_native {s : ArmState} {addr : BitVec 64} {w : BitVec 32}
    {ai : ArmInst} (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some w) (h_dec : decode_raw_inst w = some ai)
    (h_nat : IsLnsymNativeExt ai) :
    stepi_arm64_ext s = stepi s :=
  stepi_arm64_ext_eq_lnsym s addr w ai h_err h_pc h_fetch h_dec
    h_nat.1 h_nat.2.1 h_nat.2.2.1 h_nat.2.2.2

/-! ### 1.1 Direct `CodeBuf` Prefix & Fetch Bridges (Zero Mirror Functions) -/

theorem isPrefix_emitArm64Word (b : CodeBuf) (w : BitVec 32) :
    CodeBuf.IsPrefix b.bytes (b.emitArm64Word w).bytes :=
  CodeBuf.isPrefix_emitU32LE b (UInt32.ofBitVec w)

theorem isPrefix_emitFixupWord (b : CodeBuf) (w : BitVec 32) (tgt : UInt32) (kind : UInt8) :
    CodeBuf.IsPrefix b.bytes (emitFixupWord b w tgt kind).bytes :=
  CodeBuf.isPrefix_emitU32LE _ (UInt32.ofBitVec w)

theorem isPrefix_emitBToTarget (b : CodeBuf) (tgt : UInt32) :
    CodeBuf.IsPrefix b.bytes (emitBToTarget b tgt).bytes :=
  isPrefix_emitFixupWord b _ tgt fixupB26

theorem isPrefix_emitBlToTarget (b : CodeBuf) (tgt : UInt32) :
    CodeBuf.IsPrefix b.bytes (emitBlToTarget b tgt).bytes :=
  isPrefix_emitFixupWord b _ tgt fixupBl26

theorem isPrefix_emitBcondToTarget (b : CodeBuf) (c : BitVec 4) (tgt : UInt32) (near : Bool) :
    CodeBuf.IsPrefix b.bytes (emitBcondToTarget b c tgt near).bytes := by
  cases near
  · exact (isPrefix_emitArm64Word b _).trans (isPrefix_emitBToTarget _ tgt)
  · exact isPrefix_emitFixupWord b _ tgt fixupBcond19

theorem isPrefix_emitCbzToTarget (b : CodeBuf) (rt : BitVec 5) (tgt : UInt32) (near : Bool) :
    CodeBuf.IsPrefix b.bytes (emitCbzToTarget b rt tgt near).bytes := by
  cases near
  · exact (isPrefix_emitArm64Word b _).trans (isPrefix_emitBToTarget _ tgt)
  · exact isPrefix_emitFixupWord b _ tgt fixupCbz64

theorem isPrefix_emitCbnzToTarget (b : CodeBuf) (rt : BitVec 5) (tgt : UInt32) (near : Bool) :
    CodeBuf.IsPrefix b.bytes (emitCbnzToTarget b rt tgt near).bytes := by
  cases near
  · exact (isPrefix_emitArm64Word b _).trans (isPrefix_emitBToTarget _ tgt)
  · exact isPrefix_emitFixupWord b _ tgt fixupCbnz64

theorem isPrefix_emitMovImm64ToBuf (b : CodeBuf) (rd : BitVec 5) (imm : UInt64) :
    CodeBuf.IsPrefix b.bytes (emitMovImm64ToBuf b rd imm).bytes := by
  unfold emitMovImm64ToBuf; dsimp only
  split
  · exact isPrefix_emitArm64Word _ _
  · split
    · exact (isPrefix_emitArm64Word _ _).trans (isPrefix_emitArm64Word _ _)
    · split
      · exact isPrefix_emitArm64Word _ _
      · split
        · exact isPrefix_emitArm64Word _ _
        · split
          · exact isPrefix_emitArm64Word _ _
          · let b0 := b.emitArm64Word (encodeMovz64 rd (BitVec.ofNat 16 (imm.toNat % 65536)) 0#2)
            let b1 := if BitVec.ofNat 16 ((imm.toNat / 65536) % 65536) == 0#16 then b0
                      else b0.emitArm64Word (encodeMovk64 rd (BitVec.ofNat 16 ((imm.toNat / 65536) % 65536)) 1#2)
            let b2 := if BitVec.ofNat 16 ((imm.toNat / 4294967296) % 65536) == 0#16 then b1
                      else b1.emitArm64Word (encodeMovk64 rd (BitVec.ofNat 16 ((imm.toNat / 4294967296) % 65536)) 2#2)
            have h0 : CodeBuf.IsPrefix b.bytes b0.bytes := isPrefix_emitArm64Word _ _
            have h1 : CodeBuf.IsPrefix b0.bytes b1.bytes := by
              dsimp only [b1]; split
              · exact CodeBuf.IsPrefix.refl _
              · exact isPrefix_emitArm64Word _ _
            have h2 : CodeBuf.IsPrefix b1.bytes b2.bytes := by
              dsimp only [b2]; split
              · exact CodeBuf.IsPrefix.refl _
              · exact isPrefix_emitArm64Word _ _
            have h3 : CodeBuf.IsPrefix b2.bytes
                (if BitVec.ofNat 16 ((imm.toNat / 281474976710656) % 65536) == 0#16 then b2
                 else b2.emitArm64Word (encodeMovk64 rd (BitVec.ofNat 16 ((imm.toNat / 281474976710656) % 65536)) 3#2)).bytes := by
              split
              · exact CodeBuf.IsPrefix.refl _
              · exact isPrefix_emitArm64Word _ _
            exact h0.trans (h1.trans (h2.trans h3))

theorem isPrefix_emitAddFarToBuf (b : CodeBuf) (rd rn : BitVec 5) (delta : Int32) :
    CodeBuf.IsPrefix b.bytes (emitAddFarToBuf b rd rn delta).bytes := by
  unfold emitAddFarToBuf
  split
  · exact isPrefix_emitArm64Word _ _
  · exact (isPrefix_emitMovImm64ToBuf _ _ _).trans (isPrefix_emitArm64Word _ _)

theorem isPrefix_emitAddImm64DeltaToBuf (b : CodeBuf) (rd rn : BitVec 5) (delta : Int32) :
    CodeBuf.IsPrefix b.bytes (emitAddImm64DeltaToBuf b rd rn delta).bytes := by
  unfold emitAddImm64DeltaToBuf; dsimp only
  split
  · split
    · exact CodeBuf.IsPrefix.refl _
    · exact isPrefix_emitArm64Word _ _
  · split
    · exact isPrefix_emitArm64Word _ _
    · split
      · exact isPrefix_emitArm64Word _ _
      · exact isPrefix_emitAddFarToBuf _ _ _ _

theorem isPrefix_emitFastFrameLoadToBuf (b : CodeBuf) (w : MemWidth) (dst : Reg) (off : Int16) :
    CodeBuf.IsPrefix b.bytes (emitFastFrameLoadToBuf b w dst off).bytes := by
  unfold emitFastFrameLoadToBuf; dsimp only
  split
  · exact isPrefix_emitArm64Word _ _
  · split
    · exact (isPrefix_emitArm64Word _ _).trans (isPrefix_emitArm64Word _ _)
    · split
      · exact (isPrefix_emitArm64Word _ _).trans (isPrefix_emitArm64Word _ _)
      · exact ((isPrefix_emitMovImm64ToBuf _ _ _).trans (isPrefix_emitArm64Word _ _)).trans
          (isPrefix_emitArm64Word _ _)

theorem isPrefix_emitFastFrameStoreRegToBuf (b : CodeBuf) (w : MemWidth) (src : Reg) (off : Int16) :
    CodeBuf.IsPrefix b.bytes (emitFastFrameStoreRegToBuf b w src off).bytes := by
  unfold emitFastFrameStoreRegToBuf; dsimp only
  split
  · exact isPrefix_emitArm64Word _ _
  · split
    · exact (isPrefix_emitArm64Word _ _).trans (isPrefix_emitArm64Word _ _)
    · split
      · exact (isPrefix_emitArm64Word _ _).trans (isPrefix_emitArm64Word _ _)
      · exact ((isPrefix_emitMovImm64ToBuf _ _ _).trans (isPrefix_emitArm64Word _ _)).trans
          (isPrefix_emitArm64Word _ _)

theorem isPrefix_emitFastWinLoadToBuf (b : CodeBuf) (wr : BitVec 5) (w : MemWidth)
    (dst : BitVec 5) (delta : Nat) :
    CodeBuf.IsPrefix b.bytes (emitFastWinLoadToBuf b wr w dst delta).bytes := by
  unfold emitFastWinLoadToBuf; dsimp only
  split
  · exact isPrefix_emitArm64Word _ _
  split
  · exact isPrefix_emitArm64Word _ _
  · split
    · exact (isPrefix_emitArm64Word _ _).trans (isPrefix_emitArm64Word _ _)
    · exact ((isPrefix_emitMovImm64ToBuf _ _ _).trans (isPrefix_emitArm64Word _ _)).trans
        (isPrefix_emitArm64Word _ _)

theorem isPrefix_emitFastWinStoreRegToBuf (b : CodeBuf) (wr : BitVec 5) (w : MemWidth)
    (src : BitVec 5) (delta : Nat) :
    CodeBuf.IsPrefix b.bytes (emitFastWinStoreRegToBuf b wr w src delta).bytes := by
  unfold emitFastWinStoreRegToBuf; dsimp only
  split
  · exact isPrefix_emitArm64Word _ _
  split
  · exact isPrefix_emitArm64Word _ _
  · split
    · exact (isPrefix_emitArm64Word _ _).trans (isPrefix_emitArm64Word _ _)
    · exact ((isPrefix_emitMovImm64ToBuf _ _ _).trans (isPrefix_emitArm64Word _ _)).trans
        (isPrefix_emitArm64Word _ _)

theorem isPrefix_emitCmp64FlagsToBuf (b : CodeBuf) (cond : JmpCond) (lhs : BitVec 5)
    (isImm : Bool) (rhs : BitVec 5) (cmpImm : Int32) :
    CodeBuf.IsPrefix b.bytes (emitCmp64FlagsToBuf b cond lhs isImm rhs cmpImm).1.bytes := by
  unfold emitCmp64FlagsToBuf; dsimp only
  cases isImm
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split <;> exact isPrefix_emitArm64Word _ _
  · simp only [↓reduceIte]
    split
    · exact (isPrefix_emitMovImm64ToBuf _ _ _).trans (isPrefix_emitArm64Word _ _)
    · split
      · exact isPrefix_emitArm64Word _ _
      · exact (isPrefix_emitMovImm64ToBuf _ _ _).trans (isPrefix_emitArm64Word _ _)

theorem isPrefix_emitCuDeltaToBuf (b : CodeBuf) (armCond : BitVec 4) (ct ca : UInt8) :
    CodeBuf.IsPrefix b.bytes (emitCuDeltaToBuf b armCond ct ca).bytes := by
  unfold emitCuDeltaToBuf; dsimp only
  split
  · exact CodeBuf.IsPrefix.refl _
  · split
    · split
      · exact isPrefix_emitArm64Word _ _
      · exact (isPrefix_emitArm64Word _ _).trans (isPrefix_emitArm64Word _ _)
    · split
      · exact isPrefix_emitArm64Word _ _
      · exact (isPrefix_emitArm64Word _ _).trans (isPrefix_emitArm64Word _ _)

/-- **Direct Single-Word `CodeBuf` → `LNSym.fetch_inst` Bridge:**
    Whenever `b.emitArm64Word w` is a prefix of a `LoadedArm64` image `finalBuf` and `b` ends at
    word index `wOff`, `LNSym.fetch_inst (wordAddr base wOff) s = some w`! -/
theorem fetch_inst_of_emitArm64Word {s : ArmState} {base : BitVec 64} {finalBuf : ByteArray}
    {b : CodeBuf} {w : BitVec 32} {wOff : Nat}
    (hload : CodeBuf.LoadedArm64 s base finalBuf)
    (hpre : CodeBuf.IsPrefix (b.emitArm64Word w).bytes finalBuf)
    (hsz : b.bytes.size = 4 * wOff) :
    fetch_inst (wordAddr base wOff) s = some w := by
  have hsl : CodeBuf.SliceAt finalBuf (4 * wOff) (CodeBuf.wordsToLEBytes [w]) := by
    have hs0 : CodeBuf.SliceAt (b.emitArm64Word w).bytes (4 * wOff) (CodeBuf.wordsToLEBytes [w]) := by
      have h1 := CodeBuf.sliceAt_emitU32LE b (UInt32.ofBitVec w)
      rw [hsz] at h1
      simpa [CodeBuf.emitArm64Word, CodeBuf.wordsToLEBytes, List.append_nil] using h1
    exact CodeBuf.sliceAt_mono hpre hs0
  have hprog : ProgramLoadedAt s (wordAddr base wOff) [w] :=
    CodeBuf.sliceAt_to_programLoadedAt hload hsl
  simpa [wordAddr] using hprog.fetch_zero

/-- **Direct Multi-Word `CodeBuf` → `LnsymSim.ProgramLoadedAt` Bridge.** -/
theorem programLoadedAt_of_emitArm64Words {s : ArmState} {base : BitVec 64} {finalBuf : ByteArray}
    {b : CodeBuf} {ws : List (BitVec 32)} {wOff : Nat}
    (hload : CodeBuf.LoadedArm64 s base finalBuf)
    (hpre : CodeBuf.IsPrefix (b.emitArm64Words ws).bytes finalBuf)
    (hsz : b.bytes.size = 4 * wOff) :
    ProgramLoadedAt s (wordAddr base wOff) ws := by
  have hs0 := CodeBuf.sliceAt_emitArm64Words b ws
  rw [hsz] at hs0
  exact CodeBuf.sliceAt_to_programLoadedAt hload (CodeBuf.sliceAt_mono hpre hs0)

/-- Preserving `CodeBuf.LoadedArm64` whenever `s'.program = s.program`. -/
theorem loadedArm64_of_program_eq {s s' : ArmState} {base : BitVec 64} {buf : ByteArray}
    (hload : CodeBuf.LoadedArm64 s base buf) (hprog : s'.program = s.program) :
    CodeBuf.LoadedArm64 s' base buf := by
  intro wIdx hb
  have h := hload wIdx hb
  unfold fetch_inst at h ⊢
  rw [hprog]
  exact h

/-- **Universal Disjoint-Slice Preservation Across `applyArm64Fixups`:**
    Every emitted instruction slice `SliceAt buf.bytes off slice` disjoint from all 4-byte fixup
    patch positions survives `applyArm64Fixups buf offs` byte-for-byte intact! -/
theorem sliceAt_applyArm64Fixups_disjoint (buf : CodeBuf) (offs : Array UInt32)
    (off : Nat) (slice : List UInt8)
    (hs : CodeBuf.SliceAt buf.bytes off slice)
    (hdisj : ∀ f ∈ buf.fixups.toList, f.1.toNat + 4 ≤ off ∨ off + slice.length ≤ f.1.toNat) :
    CodeBuf.SliceAt (applyArm64Fixups buf offs) off slice := by
  unfold applyArm64Fixups
  unfold CodeBuf.foldFixups
  rw [← Array.foldl_toList]
  have hfold : ∀ (fs : List (UInt32 × UInt32 × UInt8)) (acc : ByteArray),
      CodeBuf.SliceAt acc off slice →
      (∀ f ∈ fs, f.1.toNat + 4 ≤ off ∨ off + slice.length ≤ f.1.toNat) →
      CodeBuf.SliceAt
        (fs.foldl (fun bytes (f : UInt32 × UInt32 × UInt8) =>
          let pos := f.1.toNat
          if pos + 4 ≤ bytes.size && f.2.1.toNat < offs.size then
            let tgtOff := offs[f.2.1.toNat]!.toNat
            let orig := Sbpf.readU32LE bytes pos
            let patched := patchArm64Word orig f.2.2 pos tgtOff
            CodeBuf.patchU32LE bytes pos patched
          else bytes) acc) off slice := by
    intro fs
    induction fs with
    | nil => intro acc h _; exact h
    | cons f rest ih =>
      intro acc h hd
      simp only [List.foldl_cons]
      apply ih
      · split
        · exact CodeBuf.sliceAt_patchU32LE_disjoint _ (hd f (List.mem_cons_self ..)).symm h
        · exact h
      · intro g hg; exact hd g (List.mem_cons_of_mem _ hg)
  exact hfold buf.fixups.toList buf.bytes hs hdisj

/-! ### 1.2 Exact Bit-Level `patchArm64Word` Soundness (`B`, `BL`, `B.cond`, `CBZ`, `CBNZ`, `ADR`) -/

private theorem wordDelta_aligned (fromW tgtW : Nat) :
    (((4 * tgtW : Nat) : Int) - ((4 * fromW : Nat) : Int)) / 4 = (tgtW : Int) - (fromW : Int) := by
  omega

theorem patchArm64Word_B_eq (orig : UInt32) (fromW tgtW : Nat) :
    (patchArm64Word orig fixupB26 (4 * fromW) (4 * tgtW)).toBitVec =
      encodeB (BitVec.ofInt 26 ((tgtW : Int) - (fromW : Int))) := by
  simp only [patchArm64Word, fixupB26, UInt32.toBitVec_ofBitVec]
  rw [wordDelta_aligned]

theorem patchArm64Word_Bl_eq (orig : UInt32) (fromW tgtW : Nat) :
    (patchArm64Word orig fixupBl26 (4 * fromW) (4 * tgtW)).toBitVec =
      encodeBl (BitVec.ofInt 26 ((tgtW : Int) - (fromW : Int))) := by
  simp only [patchArm64Word, fixupBl26, UInt32.toBitVec_ofBitVec]
  rw [wordDelta_aligned]

private theorem extractLsb0_4_encodeBcond (cond : BitVec 4) (imm19 : BitVec 19) :
    BitVec.extractLsb' 0 4 (encodeBcond cond imm19) = cond := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encodeBcond, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
             BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, Nat.zero_add]
  have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi4 with rfl | rfl | rfl | rfl <;>
    simp [show Nat.testBit (0x54000000 : Nat) 0 = false by decide,
          show Nat.testBit (0x54000000 : Nat) 1 = false by decide,
          show Nat.testBit (0x54000000 : Nat) 2 = false by decide,
          show Nat.testBit (0x54000000 : Nat) 3 = false by decide]

private theorem extractLsb0_5_encodeCbz64 (rt : BitVec 5) (imm19 : BitVec 19) :
    BitVec.extractLsb' 0 5 (encodeCbz64 rt imm19) = rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encodeCbz64, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
             BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, Nat.zero_add]
  have hi5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hi5 with rfl | rfl | rfl | rfl | rfl <;>
    simp [show Nat.testBit (0xB4000000 : Nat) 0 = false by decide,
          show Nat.testBit (0xB4000000 : Nat) 1 = false by decide,
          show Nat.testBit (0xB4000000 : Nat) 2 = false by decide,
          show Nat.testBit (0xB4000000 : Nat) 3 = false by decide,
          show Nat.testBit (0xB4000000 : Nat) 4 = false by decide]

private theorem extractLsb0_5_encodeCbnz64 (rt : BitVec 5) (imm19 : BitVec 19) :
    BitVec.extractLsb' 0 5 (encodeCbnz64 rt imm19) = rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encodeCbnz64, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
             BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, Nat.zero_add]
  have hi5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hi5 with rfl | rfl | rfl | rfl | rfl <;>
    simp [show Nat.testBit (0xB5000000 : Nat) 0 = false by decide,
          show Nat.testBit (0xB5000000 : Nat) 1 = false by decide,
          show Nat.testBit (0xB5000000 : Nat) 2 = false by decide,
          show Nat.testBit (0xB5000000 : Nat) 3 = false by decide,
          show Nat.testBit (0xB5000000 : Nat) 4 = false by decide]

private theorem extractLsb0_5_encodeAdr (rd : BitVec 5) (imm21 : BitVec 21) :
    BitVec.extractLsb' 0 5 (Arm64Emit.encodeAdr rd imm21) = rd := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Arm64Emit.encodeAdr, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
             BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, Nat.zero_add]
  have hi5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hi5 with rfl | rfl | rfl | rfl | rfl <;>
    simp [show Nat.testBit (0x10000000 : Nat) 0 = false by decide,
          show Nat.testBit (0x10000000 : Nat) 1 = false by decide,
          show Nat.testBit (0x10000000 : Nat) 2 = false by decide,
          show Nat.testBit (0x10000000 : Nat) 3 = false by decide,
          show Nat.testBit (0x10000000 : Nat) 4 = false by decide]

theorem patchArm64Word_Bcond_eq (cond : BitVec 4) (fromW tgtW : Nat) :
    (patchArm64Word (UInt32.ofBitVec (encodeBcond cond 0#19)) fixupBcond19 (4 * fromW) (4 * tgtW)).toBitVec =
      encodeBcond cond (BitVec.ofInt 19 ((tgtW : Int) - (fromW : Int))) := by
  simp only [patchArm64Word, fixupBcond19, UInt32.toBitVec_ofBitVec, extractLsb0_4_encodeBcond]
  rw [wordDelta_aligned]

theorem patchArm64Word_Cbz64_eq (rt : BitVec 5) (fromW tgtW : Nat) :
    (patchArm64Word (UInt32.ofBitVec (encodeCbz64 rt 0#19)) fixupCbz64 (4 * fromW) (4 * tgtW)).toBitVec =
      encodeCbz64 rt (BitVec.ofInt 19 ((tgtW : Int) - (fromW : Int))) := by
  simp only [patchArm64Word, fixupCbz64, UInt32.toBitVec_ofBitVec, extractLsb0_5_encodeCbz64]
  rw [wordDelta_aligned]

theorem patchArm64Word_Cbnz64_eq (rt : BitVec 5) (fromW tgtW : Nat) :
    (patchArm64Word (UInt32.ofBitVec (encodeCbnz64 rt 0#19)) fixupCbnz64 (4 * fromW) (4 * tgtW)).toBitVec =
      encodeCbnz64 rt (BitVec.ofInt 19 ((tgtW : Int) - (fromW : Int))) := by
  simp only [patchArm64Word, fixupCbnz64, UInt32.toBitVec_ofBitVec, extractLsb0_5_encodeCbnz64]
  rw [wordDelta_aligned]

theorem patchArm64Word_Adr_eq (rd : BitVec 5) (fromOff tgtOff : Nat) :
    (patchArm64Word (UInt32.ofBitVec (Arm64Emit.encodeAdr rd 0#21)) fixupAdr21 fromOff tgtOff).toBitVec =
      Arm64Emit.encodeAdr rd (BitVec.ofInt 21 ((tgtOff : Int) - (fromOff : Int))) := by
  simp only [patchArm64Word, fixupAdr21, UInt32.toBitVec_ofBitVec, extractLsb0_5_encodeAdr]

/-! ## 2. Elementary `Arm64Frame` & 1-Step `Arm64StepSpec stepi_arm64_ext` Builders -/

/-- Pure GPR + PC update frame (`w (.GPR rd) v (w .PC pc' s)`). -/
theorem arm64Frame_w_gpr_w_pc (zones : ZoneMap) {s : ArmState}
    (rd : BitVec 5) (h_rd : rd ≠ 31#5) (v pc' : BitVec 64) (herr : r .ERR s = .None) :
    Arm64Frame zones (regBit rd.toNat) 0 s (w (.GPR rd) v (w .PC pc' s)) := by
  have h1 := Arm64Frame.of_w_pc zones pc' herr
  have h2 := Arm64Frame.of_w_gpr zones rd h_rd v h1.err
  simpa using h1.trans h2

/-- Pure PC + GPR update frame (`w .PC pc' (w (.GPR rd) v s)`). -/
theorem arm64Frame_w_pc_w_gpr (zones : ZoneMap) {s : ArmState}
    (rd : BitVec 5) (h_rd : rd ≠ 31#5) (v pc' : BitVec 64) (herr : r .ERR s = .None) :
    Arm64Frame zones (regBit rd.toNat) 0 s (w .PC pc' (w (.GPR rd) v s)) := by
  have h1 := Arm64Frame.of_w_gpr zones rd h_rd v herr
  have h2 := Arm64Frame.of_w_pc zones pc' h1.err
  simpa using h1.trans h2

/-- Pure PState + PC update frame (`write_pstate ps (w .PC pc' s)`). -/
theorem arm64Frame_write_pstate_w_pc (zones : ZoneMap) {s : ArmState}
    (ps : PState) (pc' : BitVec 64) (herr : r .ERR s = .None) :
    Arm64Frame zones flagsBit 0 s (write_pstate ps (w .PC pc' s)) := by
  have h1 := Arm64Frame.of_w_pc zones pc' herr
  have h2 := Arm64Frame.of_write_pstate zones ps h1.err
  simpa using h1.trans h2

/-- Pure GPR + PState + PC update frame (`w (.GPR rd) v (write_pstate ps (w .PC pc' s))`). -/
theorem arm64Frame_w_gpr_pstate_pc (zones : ZoneMap) {s : ArmState}
    (rd : BitVec 5) (h_rd : rd ≠ 31#5) (v : BitVec 64) (ps : PState) (pc' : BitVec 64)
    (herr : r .ERR s = .None) :
    Arm64Frame zones (regBit rd.toNat ||| flagsBit) 0 s
      (w (.GPR rd) v (write_pstate ps (w .PC pc' s))) := by
  have h1 := arm64Frame_write_pstate_w_pc zones ps pc' herr
  have h2 := Arm64Frame.of_w_gpr zones rd h_rd v h1.err
  have h3 := h1.trans h2
  have hcomm : (flagsBit ||| regBit rd.toNat) = (regBit rd.toNat ||| flagsBit) := by
    apply UInt32.toBitVec_inj.mp; simp [UInt32.toBitVec_or, BitVec.or_comm]
  rwa [hcomm] at h3

/-- Memory write + PC update frame (`w .PC pc' (write_mem_bytes n addr v s)`), assuming every byte
    in `[addr, addr + n)` lies inside zone `zMod`. -/
theorem arm64Frame_w_pc_write_mem (zones : ZoneMap) (zMod : UInt8) {s : ArmState}
    {n : Nat} {addr pc' : BitVec 64} {v : BitVec (n * 8)}
    (herr : r .ERR s = .None)
    (hz : ∀ (a : BitVec 64), (zMod &&& zones a == 0) = true →
      (write_mem_bytes n addr v s).mem a = s.mem a) :
    Arm64Frame zones 0 zMod s (w .PC pc' (write_mem_bytes n addr v s)) where
  err   := by rw [r_of_w_different (by decide), r_of_write_mem_bytes]; exact herr
  prog  := by rw [w_program, write_mem_bytes_program]
  sp    := by rw [r_of_w_different (by decide), r_of_write_mem_bytes]
  gpr   := fun _ _ => by rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_write_mem_bytes]
  flags := fun _ =>
    ⟨by unfold read_flag; rw [r_of_w_different (by decide), r_of_write_mem_bytes],
     by unfold read_flag; rw [r_of_w_different (by decide), r_of_write_mem_bytes],
     by unfold read_flag; rw [r_of_w_different (by decide), r_of_write_mem_bytes],
     by unfold read_flag; rw [r_of_w_different (by decide), r_of_write_mem_bytes]⟩
  mem   := fun a ha => by rw [ArmState.mem_w_eq_mem]; exact hz a ha

/-- Helper lifting any `LNSym.stepi` 1-step theorem on a native non-ext instruction to `stepi_arm64_ext`. -/
theorem stepi_ext_eq_stepi_of_decode {s : ArmState} {addr : BitVec 64} {w : BitVec 32} {ai : ArmInst}
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some w) (h_dec : decode_raw_inst w = some ai)
    (hfull : IsLnsymNativeFull ai)
    (h2 : ∀ i, ai = .DPR (.Conditional_select i) → ¬ (i.op = 0#1 ∧ i.S = 0#1 ∧ i.op2 = 0b01#2))
    (h3 : ∀ i, ai = .LDST (.Reg_unscaled_imm i) → ¬ (i.VR = 0#1 ∧ (i.opc = 0b00#2 ∨ i.opc = 0b01#2)))
    (h4 : ∀ i, ai = .DPR (.Data_processing_three_source i) → ¬ (i.sf = 1#1 ∧ i.op54 = 0b00#2 ∧ i.op31 = 0b010#3 ∧ i.o0 = 0#1 ∧ i.Ra = 31#5)) :
    stepi_arm64_ext s = stepi s :=
  stepi_arm64_ext_eq_lnsym s addr w ai h_err h_pc h_fetch h_dec hfull h2 h3 h4

/-- Pure-kernel disjointness of `regBit a.toNat` and `regBit b.toNat` for distinct 5-bit register IDs. -/
theorem regBit_disj_of_ne {a b : BitVec 5} (hne : a ≠ b) :
    ((regBit a.toNat &&& regBit b.toNat) == 0) = true := by
  have ha : a.toNat < 32 := a.isLt
  have hb : b.toNat < 32 := b.isLt
  have hneN : a.toNat ≠ b.toNat := fun hc => hne (BitVec.eq_of_toNat_eq hc)
  have hbit : ∀ k : Nat, k < 32 → ∀ i : Nat, (regBit k).toBitVec.getLsbD i = decide (i = k) := by
    intro k hk i
    unfold regBit
    have htn : k.toUInt32.toNat = k := by
      simp [Nat.toUInt32, UInt32.toNat_ofNat']
      omega
    rw [Trjitt.Tactics.u32_toBitVec_shiftLeft_lt (1 : UInt32) k.toUInt32 (by omega), htn, BitVec.getLsbD_shiftLeft]
    by_cases hi32 : i < 32
    · by_cases hik : i = k
      · subst hik; simp [hi32]
      · by_cases hlt : i < k
        · simp [hi32, hlt, hik]
        · simp [hi32, hlt, hik]; omega
    · simp [hi32, show i ≠ k by omega]
  rw [u32_and_eq_zero_iff]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hbit a.toNat ha i, hbit b.toNat hb i]
  by_cases hia : i = a.toNat
  · subst hia; simp [hneN]
  · simp [hia]

/-! ### 2.1 Reusable 1-Step `Arm64StepSpec` Specs for Core Instructions -/

private theorem partInstall_zero_eq_shl16 (imm16 : BitVec 16) (hw : BitVec 2) :
    BitVec.zeroExtend 64 imm16 <<< (hw.toNat * 16) =
      BitVec.partInstall (hw ++ 0b0000#4).toNat 16 imm16 0#64 := by
  have hpos : (hw ++ 0b0000#4).toNat = hw.toNat * 16 := by revert hw; decide
  rw [hpos]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold BitVec.partInstall
  simp only [BitVec.getLsbD_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
             BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_allOnes,
             BitVec.getLsbD_zero, hi, decide_true, Bool.true_and, Bool.false_and, Bool.false_or]

theorem stepSpec_movz64 (zones : ZoneMap) (addr : BitVec 64)
    (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2) (h_rd : rd ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeMovz64 rd imm16 hw))
      (fun _ s' => r .PC s' = addr + 4#64 ∧
        r (.GPR rd) s' = BitVec.partInstall (hw ++ 0b0000#4).toNat 16 imm16 0#64) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeMovz64 rd imm16 hw)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_encodeMovz64 s addr rd imm16 hw h_rd herr hpc hf]
    refine ⟨arm64Frame_w_pc_w_gpr zones rd h_rd _ _ herr, r_of_w_same, ?_⟩
    rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]; rfl

theorem stepSpec_movn64 (zones : ZoneMap) (addr : BitVec 64)
    (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2) (h_rd : rd ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeMovn64 rd imm16 hw))
      (fun _ s' => r .PC s' = addr + 4#64 ∧
        r (.GPR rd) s' = ~~~(BitVec.partInstall (hw ++ 0b0000#4).toNat 16 imm16 0#64)) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeMovn64 rd imm16 hw)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_encodeMovn64 s addr rd imm16 hw h_rd herr hpc hf]
    refine ⟨arm64Frame_w_pc_w_gpr zones rd h_rd _ _ herr, r_of_w_same, ?_⟩
    rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same, partInstall_zero_eq_shl16]

theorem stepSpec_movk64 (zones : ZoneMap) (addr : BitVec 64)
    (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2) (h_rd : rd ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeMovk64 rd imm16 hw))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        r (.GPR rd) s' = BitVec.partInstall (hw ++ 0b0000#4).toNat 16 imm16 (r (.GPR rd) s)) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeMovk64 rd imm16 hw)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_encodeMovk64 s addr rd imm16 hw h_rd herr hpc hf]
    refine ⟨arm64Frame_w_pc_w_gpr zones rd h_rd _ _ herr, r_of_w_same, ?_⟩
    rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]

theorem stepSpec_movReg64 (zones : ZoneMap) (addr : BitVec 64)
    (rd rn : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeMovReg64 rd rn))
      (fun s s' => r .PC s' = addr + 4#64 ∧ r (.GPR rd) s' = r (.GPR rn) s) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeOrrReg64 rd 31#5 rn 0#2 0#6)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_encodeMovReg64 s addr rd rn h_rd h_rn herr hpc hf]
    refine ⟨arm64Frame_w_gpr_w_pc zones rd h_rd _ _ herr, ?_, r_of_w_same⟩
    rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]

theorem stepSpec_movReg32 (zones : ZoneMap) (addr : BitVec 64)
    (rd rn : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeMovReg32 rd rn))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        r (.GPR rd) s' = BitVec.setWidth 64 (BitVec.setWidth 32 (r (.GPR rn) s))) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeOrrReg32 rd 31#5 rn 0#2 0#6)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_encodeMovReg32 s addr rd rn h_rd h_rn herr hpc hf]
    refine ⟨arm64Frame_w_gpr_w_pc zones rd h_rd _ _ herr, ?_, r_of_w_same⟩
    rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]

theorem stepSpec_addImm64 (zones : ZoneMap) (addr : BitVec 64)
    (rd rn : BitVec 5) (imm12 : BitVec 12) (h_rd : rd ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeAddImm64 rd rn imm12 0#1))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        r (.GPR rd) s' = r (.GPR rn) s + BitVec.zeroExtend 64 imm12) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeAddImm64 rd rn imm12 0#1)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_encodeAddImm64 s addr rd rn imm12 h_rd herr hpc hf]
    refine ⟨arm64Frame_w_gpr_w_pc zones rd h_rd _ _ herr, ?_, r_of_w_same⟩
    rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]

theorem stepSpec_subImm64 (zones : ZoneMap) (addr : BitVec 64)
    (rd rn : BitVec 5) (imm12 : BitVec 12) (h_rd : rd ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeSubImm64 rd rn imm12 0#1))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        r (.GPR rd) s' = r (.GPR rn) s - BitVec.zeroExtend 64 imm12) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeSubImm64 rd rn imm12 0#1)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_encodeSubImm64 s addr rd rn imm12 h_rd herr hpc hf]
    refine ⟨arm64Frame_w_gpr_w_pc zones rd h_rd _ _ herr, ?_, r_of_w_same⟩
    rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]

/-- The 12-bit field of a page step, shifted, is its size. -/
theorem page_size (v : Int) (h : isPageStep v = true) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 12 (v.natAbs / 4096)) <<< 12 : BitVec 64) = BitVec.ofNat 64 v.natAbs := by
  simp only [isPageStep, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem stepSpec_addPage (zones : ZoneMap) (addr : BitVec 64)
    (rd rn : BitVec 5) (v : Int) (h_rd : rd ≠ 31#5) (h : isPageStep v = true) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeAddPage rd rn v))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        r (.GPR rd) s' = r (.GPR rn) s + BitVec.ofInt 64 v) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    unfold encodeAddPage at hf
    split at hf <;> rename_i hv
    · have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeSubImm64 rd rn _ 1#1)
        ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      rw [heq, stepi_encodeSubImm64_sh1 s addr rd rn _ h_rd herr hpc hf, page_size v h]
      refine ⟨arm64Frame_w_gpr_w_pc zones rd h_rd _ _ herr, ?_, ?_⟩
      · rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]
      · rw [r_of_w_same, BitVec.sub_eq_add_neg, show v = -(v.natAbs : Int) by omega, BitVec.ofInt_neg, BitVec.ofInt_natCast, Int.natAbs_neg,
          Int.natAbs_natCast]
    · have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeAddImm64 rd rn _ 1#1)
        ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      rw [heq, stepi_encodeAddImm64_sh1 s addr rd rn _ h_rd herr hpc hf, page_size v h]
      refine ⟨arm64Frame_w_gpr_w_pc zones rd h_rd _ _ herr, ?_, ?_⟩
      · rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]
      · rw [r_of_w_same, show v = (v.natAbs : Int) by omega, BitVec.ofInt_natCast, Int.natAbs_natCast]

theorem stepSpec_addImm32 (zones : ZoneMap) (addr : BitVec 64)
    (rd rn : BitVec 5) (imm12 : BitVec 12) (h_rd : rd ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeAddImm32 rd rn imm12 0#1))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        r (.GPR rd) s' = BitVec.zeroExtend 64 (BitVec.setWidth 32 (r (.GPR rn) s) + BitVec.zeroExtend 32 imm12)) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeAddImm32 rd rn imm12 0#1)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, Arm64ExtStepper.stepi_encodeAddImm32 s addr rd rn imm12 h_rd herr hpc hf]
    refine ⟨arm64Frame_w_gpr_w_pc zones rd h_rd _ _ herr, ?_, r_of_w_same⟩
    rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]

theorem stepSpec_subImm32 (zones : ZoneMap) (addr : BitVec 64)
    (rd rn : BitVec 5) (imm12 : BitVec 12) (h_rd : rd ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeSubImm32 rd rn imm12 0#1))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        r (.GPR rd) s' = BitVec.zeroExtend 64 (BitVec.setWidth 32 (r (.GPR rn) s) - BitVec.zeroExtend 32 imm12)) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeSubImm32 rd rn imm12 0#1)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_encodeSubImm32 s addr rd rn imm12 h_rd herr hpc hf]
    refine ⟨arm64Frame_w_gpr_w_pc zones rd h_rd _ _ herr, ?_, r_of_w_same⟩
    rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]

theorem stepSpec_addReg64 (zones : ZoneMap) (addr : BitVec 64)
    (rd rn rm : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeAddReg64 rd rn rm 0#2 0#6))
      (fun s s' => r .PC s' = addr + 4#64 ∧ r (.GPR rd) s' = r (.GPR rn) s + r (.GPR rm) s) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeAddReg64 rd rn rm 0#2 0#6)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_encodeAddReg64 s addr rd rn rm h_rd h_rn h_rm herr hpc hf]
    refine ⟨arm64Frame_w_gpr_w_pc zones rd h_rd _ _ herr, ?_, r_of_w_same⟩
    rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]

theorem stepSpec_subReg64 (zones : ZoneMap) (addr : BitVec 64)
    (rd rn rm : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeSubReg64 rd rn rm 0#2 0#6))
      (fun s s' => r .PC s' = addr + 4#64 ∧ r (.GPR rd) s' = r (.GPR rn) s - r (.GPR rm) s) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeSubReg64 rd rn rm 0#2 0#6)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_encodeSubReg64 s addr rd rn rm h_rd h_rn h_rm herr hpc hf]
    refine ⟨arm64Frame_w_gpr_w_pc zones rd h_rd _ _ herr, ?_, r_of_w_same⟩
    rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]

theorem stepSpec_addsReg64 (zones : ZoneMap) (addr : BitVec 64)
    (rd rn rm : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat ||| flagsBit) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeAddsReg64 rd rn rm 0#2 0#6))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        r (.GPR rd) s' = r (.GPR rn) s + r (.GPR rm) s ∧
        read_flag .C s' = if 2 ^ 64 ≤ (r (.GPR rn) s).toNat + (r (.GPR rm) s).toNat then 1#1 else 0#1) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeAddsReg64 rd rn rm 0#2 0#6)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_encodeAddsReg64 s addr rd rn rm h_rd h_rn h_rm herr hpc hf]
    refine ⟨arm64Frame_w_gpr_pstate_pc zones rd h_rd _ _ _ herr, ?_, ?_, ?_⟩
    · rw [r_of_w_different (fun h => StateField.noConfusion h), r_pc_write_pstate, r_of_w_same]
    · rw [r_of_w_same, fst_AddWithCarry_eq_add]
    · rw [read_flag, r_of_w_different (fun h => StateField.noConfusion h)]
      change read_flag .C (write_pstate _ _) = _
      rw [read_flag_C_write_pstate, addWithCarry_add_carry_flag]

theorem stepSpec_subsReg64 (zones : ZoneMap) (addr : BitVec 64)
    (rd rn rm : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat ||| flagsBit) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeSubsReg64 rd rn rm 0#2 0#6))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        r (.GPR rd) s' = r (.GPR rn) s - r (.GPR rm) s ∧
        read_flag .C s' = (if (r (.GPR rm) s).toNat ≤ (r (.GPR rn) s).toNat then 1#1 else 0#1) ∧
        ConditionHolds Cond.cs s' = decide ((r (.GPR rm) s).toNat ≤ (r (.GPR rn) s).toNat)) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeSubsReg64 rd rn rm 0#2 0#6)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_encodeSubsReg64 s addr rd rn rm h_rd h_rn h_rm herr hpc hf]
    refine ⟨arm64Frame_w_gpr_pstate_pc zones rd h_rd _ _ _ herr, ?_, ?_, ?_, ?_⟩
    · rw [r_of_w_different (fun h => StateField.noConfusion h), r_pc_write_pstate, r_of_w_same]
    · rw [r_of_w_same]
    · rw [read_flag, r_of_w_different (fun h => StateField.noConfusion h)]
      change read_flag .C (write_pstate _ _) = _
      rw [read_flag_C_write_pstate, addWithCarry_sub_carry_flag]
    · have hc : read_flag .C (w (.GPR rd) (r (.GPR rn) s - r (.GPR rm) s)
          (write_pstate (AddWithCarry (r (.GPR rn) s) (~~~r (.GPR rm) s) 1#1).snd
            (w .PC (addr + 4#64) s))) =
          if (r (.GPR rm) s).toNat ≤ (r (.GPR rn) s).toNat then 1#1 else 0#1 := by
        rw [read_flag, r_of_w_different (fun h => StateField.noConfusion h)]
        change read_flag .C (write_pstate _ _) = _
        rw [read_flag_C_write_pstate, addWithCarry_sub_carry_flag]
      have h1 : extractLsb' 1 3 Cond.cs = 0b001#3 := by decide
      have h2 : ¬ (lsb Cond.cs 0 = 1#1) := by decide
      simp only [ConditionHolds, h1, h2, false_and, ↓reduceIte, hc]
      by_cases hle : (r (.GPR rm) s).toNat ≤ (r (.GPR rn) s).toNat <;> simp [hle]

theorem stepSpec_adc64 (zones : ZoneMap) (addr : BitVec 64)
    (rd rn rm : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeAdc64 rd rn rm))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        r (.GPR rd) s' = r (.GPR rn) s + r (.GPR rm) s + BitVec.zeroExtend 64 (read_flag .C s)) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeAdc64 rd rn rm)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_encodeAdc64 s addr rd rn rm h_rd h_rn h_rm herr hpc hf]
    refine ⟨arm64Frame_w_gpr_w_pc zones rd h_rd _ _ herr, ?_, ?_⟩
    · rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]
    · rw [r_of_w_same, addWithCarry_fst_add]

theorem stepSpec_sbc64 (zones : ZoneMap) (addr : BitVec 64)
    (rd rn rm : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeSbc64 rd rn rm))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        r (.GPR rd) s' = r (.GPR rn) s - r (.GPR rm) s - (if read_flag .C s = 1#1 then 0#64 else 1#64)) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeSbc64 rd rn rm)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_encodeSbc64 s addr rd rn rm h_rd h_rn h_rm herr hpc hf]
    refine ⟨arm64Frame_w_gpr_w_pc zones rd h_rd _ _ herr, ?_, ?_⟩
    · rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]
    · rw [r_of_w_same, addWithCarry_fst_sub]

theorem stepSpec_cmpReg64 (zones : ZoneMap) (addr : BitVec 64)
    (rn rm : BitVec 5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 flagsBit 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeCmpReg64 rn rm))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        ∀ cond : JmpCond, cond ≠ .set →
          ConditionHolds (jmpCondToArmCond cond) s' =
            evalJcc64 cond (UInt64.ofBitVec (r (.GPR rn) s)) (UInt64.ofBitVec (r (.GPR rm) s))) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeSubsReg64 31#5 rn rm 0#2 0#6)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_encodeCmpReg64 s addr rn rm h_rn h_rm herr hpc hf]
    refine ⟨arm64Frame_write_pstate_w_pc zones _ _ herr, ?_, fun cond hns => ?_⟩
    · rw [r_pc_write_pstate, r_of_w_same]
    · exact conditionHolds_cmp_eq_evalJcc64 cond hns _ _ _

theorem stepSpec_cmpImm64 (zones : ZoneMap) (addr : BitVec 64)
    (rn : BitVec 5) (imm12 : BitVec 12) :
    Arm64StepSpec stepi_arm64_ext zones 1 flagsBit 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeCmpImm64 rn imm12 0#1))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        ∀ cond : JmpCond, cond ≠ .set →
          ConditionHolds (jmpCondToArmCond cond) s' =
            evalJcc64 cond (UInt64.ofBitVec (r (.GPR rn) s)) (UInt64.ofBitVec (BitVec.zeroExtend 64 imm12))) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeSubsImm64 31#5 rn imm12 0#1)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_encodeCmpImm64 s addr rn imm12 herr hpc hf]
    refine ⟨arm64Frame_write_pstate_w_pc zones _ _ herr, ?_, fun cond hns => ?_⟩
    · rw [r_pc_write_pstate, r_of_w_same]
    · exact conditionHolds_cmp_eq_evalJcc64 cond hns _ _ _

theorem stepSpec_tstReg64 (zones : ZoneMap) (addr : BitVec 64)
    (rn rm : BitVec 5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 flagsBit 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeTstReg64 rn rm))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        ConditionHolds Cond.ne s' =
          evalJcc64 .set (UInt64.ofBitVec (r (.GPR rn) s)) (UInt64.ofBitVec (r (.GPR rm) s))) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeAndsReg64 31#5 rn rm 0#2 0#6)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_encodeTstReg64 s addr rn rm h_rn h_rm herr hpc hf]
    refine ⟨arm64Frame_write_pstate_w_pc zones _ _ herr, ?_, ?_⟩
    · rw [r_pc_write_pstate, r_of_w_same]
    · exact conditionHolds_tst_eq_evalJcc64_set _ _ _

theorem stepSpec_csel64 (zones : ZoneMap) (addr : BitVec 64)
    (rd rn rm : BitVec 5) (cond : BitVec 4) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeCsel64 rd rn rm cond))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        r (.GPR rd) s' = if ConditionHolds cond s then r (.GPR rn) s else r (.GPR rm) s) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeCsel64 rd rn rm cond)
      ⟨trivial, trivial⟩ (fun _ h => by injection h with h; injection h with h; subst h; intro ⟨_, _, h2⟩; exact absurd h2 (by dsimp only; decide))
      (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_encodeCsel64 s addr rd rn rm cond h_rd h_rn h_rm herr hpc hf]
    refine ⟨arm64Frame_w_gpr_w_pc zones rd h_rd _ _ herr, ?_, r_of_w_same⟩
    rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]

theorem stepSpec_csel64_zr (zones : ZoneMap) (addr : BitVec 64)
    (rd rn : BitVec 5) (cond : BitVec 4) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeCsel64 rd rn 31#5 cond))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        r (.GPR rd) s' = if ConditionHolds cond s then r (.GPR rn) s else 0#64) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeCsel64 rd rn 31#5 cond)
      ⟨trivial, trivial⟩ (fun _ h => by injection h with h; injection h with h; subst h; intro ⟨_, _, h2⟩; exact absurd h2 (by dsimp only; decide))
      (fun _ h => by cases h) (fun _ h => by cases h)
    have hstep : stepi s =
        w (.GPR rd) (if ConditionHolds cond s then r (.GPR rn) s else 0#64) (w .PC (addr + 4#64) s) := by
      rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ herr hpc hf (decode_encodeCsel64 rd rn 31#5 cond)]
      dsimp only [exec_inst, DPR.exec_conditional_select]
      change write_gpr_zr 64 rd
        (if ConditionHolds cond s = true then read_gpr_zr 64 rn s else read_gpr_zr 64 31#5 s)
        (write_pc (read_pc s + 4#64) s) = _
      simp [write_gpr_zr, write_gpr, read_gpr_zr, read_gpr, write_pc, read_pc, h_rd, h_rn, hpc]
    rw [heq, hstep]
    refine ⟨arm64Frame_w_gpr_w_pc zones rd h_rd _ _ herr, ?_, r_of_w_same⟩
    rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]

theorem stepSpec_csinc64 (zones : ZoneMap) (addr : BitVec 64)
    (rd rn rm : BitVec 5) (cond : BitVec 4) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeCsinc64 rd rn rm cond))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        r (.GPR rd) s' = if ConditionHolds cond s then r (.GPR rn) s else r (.GPR rm) s + 1#64) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    rw [stepi_ext_encodeCsinc64 s addr rd rn rm cond h_rd h_rn h_rm herr hpc hf]
    refine ⟨arm64Frame_w_gpr_w_pc zones rd h_rd _ _ herr, ?_, r_of_w_same⟩
    rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]

theorem stepSpec_cset64 (zones : ZoneMap) (addr : BitVec 64)
    (rd : BitVec 5) (cond : BitVec 4) (h_rd : rd ≠ 31#5) (h14 : cond ≠ 14#4) (h15 : cond ≠ 15#4) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeCset64 rd cond))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        r (.GPR rd) s' = if ConditionHolds cond s then 1#64 else 0#64) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    rw [stepi_ext_encodeCset64 s addr rd cond h_rd h14 h15 herr hpc hf]
    refine ⟨arm64Frame_w_gpr_w_pc zones rd h_rd _ _ herr, ?_, r_of_w_same⟩
    rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]

theorem stepSpec_eorReg64 (zones : ZoneMap) (addr : BitVec 64)
    (rd rn rm : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeEorReg64 rd rn rm 0#2 0#6))
      (fun s s' => r .PC s' = addr + 4#64 ∧ r (.GPR rd) s' = r (.GPR rn) s ^^^ r (.GPR rm) s) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeEorReg64 rd rn rm 0#2 0#6)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_encodeEorReg64 s addr rd rn rm h_rd h_rn h_rm herr hpc hf]
    refine ⟨arm64Frame_w_gpr_w_pc zones rd h_rd _ _ herr, ?_, r_of_w_same⟩
    rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]

theorem stepSpec_orrReg64 (zones : ZoneMap) (addr : BitVec 64)
    (rd rn rm : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeOrrReg64 rd rn rm 0#2 0#6))
      (fun s s' => r .PC s' = addr + 4#64 ∧ r (.GPR rd) s' = r (.GPR rn) s ||| r (.GPR rm) s) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeOrrReg64 rd rn rm 0#2 0#6)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_encodeOrrReg64 s addr rd rn rm h_rd h_rn h_rm herr hpc hf]
    refine ⟨arm64Frame_w_gpr_w_pc zones rd h_rd _ _ herr, ?_, r_of_w_same⟩
    rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]

private theorem and_0xff_eq_setWidth8 (x : BitVec 64) :
    x &&& 0xFF#64 = BitVec.setWidth 64 (BitVec.setWidth 8 x) := by
  trjitt_bv_arith

private theorem and_0xffff_eq_setWidth16 (x : BitVec 64) :
    x &&& 0xFFFF#64 = BitVec.setWidth 64 (BitVec.setWidth 16 x) := by
  trjitt_bv_arith

theorem stepSpec_uxtb64 (zones : ZoneMap) (addr : BitVec 64)
    (rd rn : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeUxtb64 rd rn))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        r (.GPR rd) s' = BitVec.setWidth 64 (BitVec.setWidth 8 (r (.GPR rn) s))) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeUxtb64 rd rn)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_encodeUxtb64 s addr rd rn h_rd h_rn herr hpc hf]
    refine ⟨arm64Frame_w_pc_w_gpr zones rd h_rd _ _ herr, r_of_w_same, ?_⟩
    rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same, and_0xff_eq_setWidth8]

theorem stepSpec_uxth64 (zones : ZoneMap) (addr : BitVec 64)
    (rd rn : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeUxth64 rd rn))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        r (.GPR rd) s' = BitVec.setWidth 64 (BitVec.setWidth 16 (r (.GPR rn) s))) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeUbfm64 rd rn 0#6 15#6)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, Arm64ExtStepper.stepi_encodeUxth64 s addr rd rn h_rd h_rn herr hpc hf]
    refine ⟨arm64Frame_w_pc_w_gpr zones rd h_rd _ _ herr, r_of_w_same, ?_⟩
    rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same, and_0xffff_eq_setWidth16]

theorem stepSpec_sxtb64 (zones : ZoneMap) (addr : BitVec 64)
    (rd rn : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeSxtb64 rd rn))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        r (.GPR rd) s' = BitVec.signExtend 64 (BitVec.setWidth 8 (r (.GPR rn) s))) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeSxtb64 rd rn)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_encodeSxtb64 s addr rd rn h_rd h_rn herr hpc hf]
    refine ⟨arm64Frame_w_pc_w_gpr zones rd h_rd _ _ herr, r_of_w_same, ?_⟩
    rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]

theorem stepSpec_sxth64 (zones : ZoneMap) (addr : BitVec 64)
    (rd rn : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeSxth64 rd rn))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        r (.GPR rd) s' = BitVec.signExtend 64 (BitVec.setWidth 16 (r (.GPR rn) s))) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeSxth64 rd rn)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_encodeSxth64 s addr rd rn h_rd h_rn herr hpc hf]
    refine ⟨arm64Frame_w_pc_w_gpr zones rd h_rd _ _ herr, r_of_w_same, ?_⟩
    rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]

theorem stepSpec_sxtw (zones : ZoneMap) (addr : BitVec 64)
    (rd rn : BitVec 5) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeSxtw rd rn))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        r (.GPR rd) s' = BitVec.signExtend 64 (BitVec.setWidth 32 (r (.GPR rn) s))) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeSbfm64 rd rn 0#6 31#6)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, Arm64ExtStepper.stepi_encodeSxtw s addr rd rn h_rd h_rn herr hpc hf]
    refine ⟨arm64Frame_w_pc_w_gpr zones rd h_rd _ _ herr, r_of_w_same, ?_⟩
    rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]

/-- Width-indexed 1-step `Arm64StepSpec` for `LDURB`/`LDURH`/`LDUR W`/`LDUR X`. -/
theorem stepSpec_ldurWidth (zones : ZoneMap) (addr : BitVec 64)
    (mw : MemWidth) (rt rn : BitVec 5) (imm9 : BitVec 9)
    (h_rt : rt ≠ 31#5) (h_rn : rn ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rt.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeLdurWidth mw rt rn imm9))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        r (.GPR rt) s' = BitVec.setWidth 64
          (read_mem_bytes mw.bytes.toNat (r (.GPR rn) s + BitVec.signExtend 64 imm9) s)) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    cases mw with
    | b1 =>
      rw [stepi_ext_encodeLdurb s addr rt rn imm9 h_rt h_rn herr hpc hf]
      refine ⟨arm64Frame_w_pc_w_gpr zones rt h_rt _ _ herr, r_of_w_same, ?_⟩
      rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]; rfl
    | b2 =>
      rw [stepi_ext_encodeLdurh s addr rt rn imm9 h_rt h_rn herr hpc hf]
      refine ⟨arm64Frame_w_pc_w_gpr zones rt h_rt _ _ herr, r_of_w_same, ?_⟩
      rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]; rfl
    | b4 =>
      rw [stepi_ext_encodeLdur32 s addr rt rn imm9 h_rt h_rn herr hpc hf]
      refine ⟨arm64Frame_w_pc_w_gpr zones rt h_rt _ _ herr, r_of_w_same, ?_⟩
      rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]; rfl
    | b8 =>
      rw [stepi_ext_encodeLdur64 s addr rt rn imm9 h_rt h_rn herr hpc hf]
      refine ⟨arm64Frame_w_pc_w_gpr zones rt h_rt _ _ herr, r_of_w_same, ?_⟩
      rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]
      simp

/-- Width-indexed 1-step `Arm64StepSpec` for `LDRB`/`LDRH`/`LDR W`/`LDR X` (unsigned scaled offset). -/
theorem stepSpec_loadWidth (zones : ZoneMap) (addr : BitVec 64)
    (mw : MemWidth) (rt rn : BitVec 5) (imm12 : BitVec 12)
    (h_rt : rt ≠ 31#5) (h_rn : rn ≠ 31#5) :
    let byteOff := BitVec.zeroExtend 64 imm12 <<<
      (match mw with | .b1 => 0 | .b2 => 1 | .b4 => 2 | .b8 => 3)
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rt.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeLoadWidth mw rt rn imm12))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        r (.GPR rt) s' = BitVec.setWidth 64 (read_mem_bytes mw.bytes.toNat (r (.GPR rn) s + byteOff) s)) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    cases mw with
    | b1 =>
      have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeLdrb rt rn imm12)
        ⟨trivial, fun ⟨h0, _⟩ => absurd h0 (by dsimp only; decide)⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      rw [heq, stepi_encodeLdrb s addr rt rn imm12 h_rt h_rn herr hpc hf]
      refine ⟨arm64Frame_w_pc_w_gpr zones rt h_rt _ _ herr, r_of_w_same, ?_⟩
      rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]
      simp [BitVec.shiftLeft_zero]
    | b2 =>
      have hfull : stepi_arm64_ext s = stepi_arm64_full s := by
        rw [stepi_arm64_ext_eq_of_fetch_decode s addr _ _ herr hpc hf (decode_encodeLdrh rt rn imm12),
            stepi_arm64_full_eq_of_fetch_decode s addr _ _ herr hpc hf (decode_encodeLdrh rt rn imm12)]
        rfl
      rw [hfull, stepi_arm64_full_encodeLdrh s addr rt rn imm12 h_rt h_rn herr hpc hf]
      refine ⟨arm64Frame_w_pc_w_gpr zones rt h_rt _ _ herr, r_of_w_same, ?_⟩
      rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]; rfl
    | b4 =>
      have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeLdr32 rt rn imm12)
        ⟨trivial, fun ⟨h0, _⟩ => absurd h0 (by dsimp only; decide)⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      rw [heq, stepi_encodeLdr32 s addr rt rn imm12 h_rt h_rn herr hpc hf]
      refine ⟨arm64Frame_w_pc_w_gpr zones rt h_rt _ _ herr, r_of_w_same, ?_⟩
      rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]; rfl
    | b8 =>
      have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeLdr64 rt rn imm12)
        ⟨trivial, fun ⟨h0, _⟩ => absurd h0 (by dsimp only; decide)⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      rw [heq, Emit.MemAndCallSim.stepi_encodeLdr64 s addr rt rn imm12 h_rt h_rn herr hpc hf]
      refine ⟨arm64Frame_w_pc_w_gpr zones rt h_rt _ _ herr, r_of_w_same, ?_⟩
      rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]
      simp

/-- Width-indexed 1-step `Arm64StepSpec` for `STURB`/`STURH`/`STUR W`/`STUR X`. -/
theorem stepSpec_sturWidth (zones : ZoneMap) (zMod : UInt8) (addr : BitVec 64)
    (mw : MemWidth) (rt rn : BitVec 5) (imm9 : BitVec 9)
    (h_rt : rt ≠ 31#5) (h_rn : rn ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 0 zMod
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeSturWidth mw rt rn imm9) ∧
        ∀ a : BitVec 64, (zMod &&& zones a == 0) = true →
          (write_mem_bytes mw.bytes.toNat (r (.GPR rn) s + BitVec.signExtend 64 imm9)
            (BitVec.setWidth (mw.bytes.toNat * 8) (r (.GPR rt) s)) s).mem a = s.mem a)
      (fun s s' => r .PC s' = addr + 4#64 ∧
        s' = w .PC (addr + 4#64)
          (write_mem_bytes mw.bytes.toNat (r (.GPR rn) s + BitVec.signExtend 64 imm9)
            (BitVec.setWidth (mw.bytes.toNat * 8) (r (.GPR rt) s)) s)) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf, hz⟩ => by
    cases mw with
    | b1 =>
      rw [stepi_ext_encodeSturb s addr rt rn imm9 h_rt h_rn herr hpc hf]
      exact ⟨arm64Frame_w_pc_write_mem zones zMod herr hz, r_of_w_same, rfl⟩
    | b2 =>
      rw [stepi_ext_encodeSturh s addr rt rn imm9 h_rt h_rn herr hpc hf]
      exact ⟨arm64Frame_w_pc_write_mem zones zMod herr hz, r_of_w_same, rfl⟩
    | b4 =>
      rw [stepi_ext_encodeStur32 s addr rt rn imm9 h_rt h_rn herr hpc hf]
      exact ⟨arm64Frame_w_pc_write_mem zones zMod herr hz, r_of_w_same, rfl⟩
    | b8 =>
      rw [stepi_ext_encodeStur64 s addr rt rn imm9 h_rt h_rn herr hpc hf]
      simp only [MemWidth.bytes] at hz ⊢
      exact ⟨arm64Frame_w_pc_write_mem zones zMod herr hz, r_of_w_same, rfl⟩

/-- Width-indexed 1-step `Arm64StepSpec` for `STRB`/`STRH`/`STR W`/`STR X` (unsigned scaled offset). -/
theorem stepSpec_storeWidth (zones : ZoneMap) (zMod : UInt8) (addr : BitVec 64)
    (mw : MemWidth) (rt rn : BitVec 5) (imm12 : BitVec 12)
    (h_rt : rt ≠ 31#5) (h_rn : rn ≠ 31#5) :
    let byteOff := BitVec.zeroExtend 64 imm12 <<<
      (match mw with | .b1 => 0 | .b2 => 1 | .b4 => 2 | .b8 => 3)
    Arm64StepSpec stepi_arm64_ext zones 1 0 zMod
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeStoreWidth mw rt rn imm12) ∧
        ∀ a : BitVec 64, (zMod &&& zones a == 0) = true →
          (write_mem_bytes mw.bytes.toNat (r (.GPR rn) s + byteOff)
            (BitVec.setWidth (mw.bytes.toNat * 8) (r (.GPR rt) s)) s).mem a = s.mem a)
      (fun s s' => r .PC s' = addr + 4#64 ∧
        s' = w .PC (addr + 4#64)
          (write_mem_bytes mw.bytes.toNat (r (.GPR rn) s + byteOff)
            (BitVec.setWidth (mw.bytes.toNat * 8) (r (.GPR rt) s)) s)) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf, hz⟩ => by
    cases mw with
    | b1 =>
      have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeStrb rt rn imm12)
        ⟨trivial, fun ⟨h0, _⟩ => absurd h0 (by dsimp only; decide)⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      rw [heq, stepi_encodeStrb s addr rt rn imm12 h_rt h_rn herr hpc hf]
      simp only [BitVec.shiftLeft_zero] at hz ⊢
      exact ⟨arm64Frame_w_pc_write_mem zones zMod herr hz, r_of_w_same, rfl⟩
    | b2 =>
      have hfull : stepi_arm64_ext s = stepi_arm64_full s := by
        rw [stepi_arm64_ext_eq_of_fetch_decode s addr _ _ herr hpc hf (decode_encodeStrh rt rn imm12),
            stepi_arm64_full_eq_of_fetch_decode s addr _ _ herr hpc hf (decode_encodeStrh rt rn imm12)]
        rfl
      rw [hfull, stepi_arm64_full_encodeStrh s addr rt rn imm12 h_rt h_rn herr hpc hf]
      exact ⟨arm64Frame_w_pc_write_mem zones zMod herr hz, r_of_w_same, rfl⟩
    | b4 =>
      have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeStr32 rt rn imm12)
        ⟨trivial, fun ⟨h0, _⟩ => absurd h0 (by dsimp only; decide)⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      rw [heq, stepi_encodeStr32 s addr rt rn imm12 h_rt h_rn herr hpc hf]
      exact ⟨arm64Frame_w_pc_write_mem zones zMod herr hz, r_of_w_same, rfl⟩
    | b8 =>
      have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeStr64 rt rn imm12)
        ⟨trivial, fun ⟨h0, _⟩ => absurd h0 (by dsimp only; decide)⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      rw [heq, Emit.MemAndCallSim.stepi_encodeStr64 s addr rt rn imm12 h_rt h_rn herr hpc hf]
      simp only [MemWidth.bytes] at hz ⊢
      exact ⟨arm64Frame_w_pc_write_mem zones zMod herr hz, r_of_w_same, rfl⟩

/-! ### 2.2 Frame & 1-Step `Arm64StepSpec` Builders for `LDP`/`STP`, Branches, `RET`, & Idioms -/

/-- Pure PC-only update frame (`w .PC pc' s`). -/
theorem arm64Frame_w_pc (zones : ZoneMap) {s : ArmState} (pc' : BitVec 64)
    (herr : r .ERR s = .None) :
    Arm64Frame zones 0 0 s (w .PC pc' s) :=
  Arm64Frame.of_w_pc zones pc' herr

/-- Two-GPR + PC update frame (`w .PC pc' (w (.GPR rt2) v2 (w (.GPR rt) v1 s))`). -/
theorem arm64Frame_w_pc_w_gpr2 (zones : ZoneMap) {s : ArmState}
    (rt rt2 : BitVec 5) (h_rt : rt ≠ 31#5) (h_rt2 : rt2 ≠ 31#5)
    (v1 v2 pc' : BitVec 64) (herr : r .ERR s = .None) :
    Arm64Frame zones (regBit rt.toNat ||| regBit rt2.toNat) 0 s
      (w .PC pc' (w (.GPR rt2) v2 (w (.GPR rt) v1 s))) := by
  have h1 := Arm64Frame.of_w_gpr zones rt h_rt v1 herr
  have h2 := Arm64Frame.of_w_gpr zones rt2 h_rt2 v2 h1.err
  have h3 := Arm64Frame.of_w_pc zones pc' h2.err
  simpa using (h1.trans h2).trans h3

theorem stepi_ext_encodeLdp64Post_sp (s : ArmState) (addr : BitVec 64)
    (rt rt2 : BitVec 5) (imm7 : BitVec 7)
    (h_rt : rt ≠ 31#5) (h_rt2 : rt2 ≠ 31#5) (h_ne : rt ≠ rt2) (h_sp : CheckSPAlignment s)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeLdp64Post rt rt2 31#5 imm7)) :
    let oldSp := r (.GPR 31#5) s
    let full := read_mem_bytes 16 oldSp s
    stepi_arm64_ext s =
      w .PC (addr + 4#64)
        (w (.GPR 31#5) (oldSp + ((BitVec.signExtend 64 imm7) <<< 3))
          (w (.GPR rt2) (BitVec.extractLsb' 64 64 full)
            (w (.GPR rt) (BitVec.extractLsb' 0 64 full) s))) := by
  have heq := stepi_ext_eq_stepi_of_decode h_err h_pc h_fetch (decode_encodeLdp64Post rt rt2 31#5 imm7)
    ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  rw [heq, stepi_encodeLdp64Post_sp s addr rt rt2 imm7 h_rt h_rt2 h_ne h_sp h_err h_pc h_fetch]

theorem stepi_ext_encodeStp64Pre_sp (s : ArmState) (addr : BitVec 64)
    (rt rt2 : BitVec 5) (imm7 : BitVec 7)
    (h_rt : rt ≠ 31#5) (h_rt2 : rt2 ≠ 31#5) (h_sp : CheckSPAlignment s)
    (h_err : r .ERR s = .None) (h_pc : r .PC s = addr)
    (h_fetch : fetch_inst addr s = some (encodeStp64Pre rt rt2 31#5 imm7)) :
    let newSp := r (.GPR 31#5) s + ((BitVec.signExtend 64 imm7) <<< 3)
    stepi_arm64_ext s =
      w .PC (addr + 4#64)
        (w (.GPR 31#5) newSp
          (write_mem_bytes 16 newSp
            ((r (.GPR rt2) s ++ r (.GPR rt) s).cast (by decide)) s)) := by
  have heq := stepi_ext_eq_stepi_of_decode h_err h_pc h_fetch (decode_encodeStp64Pre rt rt2 31#5 imm7)
    ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  rw [heq, stepi_encodeStp64Pre_sp s addr rt rt2 imm7 h_rt h_rt2 h_sp h_err h_pc h_fetch]

theorem stepSpec_b (zones : ZoneMap) (addr : BitVec 64) (imm26 : BitVec 26) :
    Arm64StepSpec stepi_arm64_ext zones 1 0 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeB imm26))
      (fun _ s' => r .PC s' = addr + BitVec.signExtend 64 (imm26 ++ 0b00#2)) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeB imm26)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_encodeB s addr imm26 herr hpc hf]
    exact ⟨arm64Frame_w_pc zones _ herr, r_of_w_same⟩

theorem stepSpec_bl (zones : ZoneMap) (addr : BitVec 64) (imm26 : BitVec 26) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit 30) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeBl imm26))
      (fun _ s' => r .PC s' = addr + BitVec.signExtend 64 (imm26 ++ 0b00#2) ∧
        r (.GPR 30#5) s' = addr + 4#64) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeBl imm26)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_encodeBl s addr imm26 herr hpc hf]
    refine ⟨arm64Frame_w_pc_w_gpr zones 30#5 (by decide) _ _ herr, r_of_w_same, ?_⟩
    rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]

theorem stepSpec_bcond (zones : ZoneMap) (addr : BitVec 64) (cond : BitVec 4) (imm19 : BitVec 19) :
    Arm64StepSpec stepi_arm64_ext zones 1 0 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeBcond cond imm19))
      (fun s s' => r .PC s' =
        if ConditionHolds cond s then addr + BitVec.signExtend 64 (imm19 ++ 0b00#2) else addr + 4#64) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeBcond cond imm19)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_encodeBcond_gen s addr cond imm19 herr hpc hf]
    exact ⟨arm64Frame_w_pc zones _ herr, r_of_w_same⟩

theorem stepSpec_cbz64 (zones : ZoneMap) (addr : BitVec 64)
    (rt : BitVec 5) (imm19 : BitVec 19) (h_rt : rt ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 0 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeCbz64 rt imm19))
      (fun s s' => r .PC s' =
        if r (.GPR rt) s = 0#64 then addr + BitVec.signExtend 64 (imm19 ++ 0b00#2) else addr + 4#64) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeCbz64 rt imm19)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_encodeCbz64 s addr rt imm19 h_rt herr hpc hf]
    exact ⟨arm64Frame_w_pc zones _ herr, r_of_w_same⟩

theorem stepSpec_cbnz64 (zones : ZoneMap) (addr : BitVec 64)
    (rt : BitVec 5) (imm19 : BitVec 19) (h_rt : rt ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 0 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeCbnz64 rt imm19))
      (fun s s' => r .PC s' =
        if r (.GPR rt) s ≠ 0#64 then addr + BitVec.signExtend 64 (imm19 ++ 0b00#2) else addr + 4#64) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeCbnz64 rt imm19)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_encodeCbnz64 s addr rt imm19 h_rt herr hpc hf]
    exact ⟨arm64Frame_w_pc zones _ herr, r_of_w_same⟩

theorem stepSpec_ret (zones : ZoneMap) (addr : BitVec 64) (rn : BitVec 5 := 30#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 0 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeRet rn))
      (fun s s' => r .PC s' = r (.GPR rn) s) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeRet rn)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_encodeRet s addr rn herr hpc hf]
    exact ⟨arm64Frame_w_pc zones _ herr, r_of_w_same⟩

theorem stepSpec_ldp64Signed (zones : ZoneMap) (addr : BitVec 64)
    (rt rt2 rn : BitVec 5) (imm7 : BitVec 7)
    (h_rt : rt ≠ 31#5) (h_rt2 : rt2 ≠ 31#5) (h_ne : rt ≠ rt2) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rt.toNat ||| regBit rt2.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeLdp64Signed rt rt2 rn imm7) ∧
        (rn = 31#5 → CheckSPAlignment s))
      (fun s s' =>
        let full := read_mem_bytes 16 (r (.GPR rn) s + ((BitVec.signExtend 64 imm7) <<< 3)) s
        r .PC s' = addr + 4#64 ∧
        r (.GPR rt) s' = BitVec.extractLsb' 0 64 full ∧
        r (.GPR rt2) s' = BitVec.extractLsb' 64 64 full) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf, hsp⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeLdp64Signed rt rt2 rn imm7)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, Emit.MemAndCallSim.stepi_encodeLdp64Signed s addr rt rt2 rn imm7 h_rt h_rt2 h_ne hsp herr hpc hf]
    refine ⟨arm64Frame_w_pc_w_gpr2 zones rt rt2 h_rt h_rt2 _ _ _ herr, r_of_w_same, ?_, ?_⟩
    · rw [r_of_w_different (fun h => StateField.noConfusion h),
          r_of_w_different (fun h => by injection h with h; exact h_ne h), r_of_w_same]
    · rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]

theorem stepSpec_stp64Signed (zones : ZoneMap) (zMod : UInt8) (addr : BitVec 64)
    (rt rt2 rn : BitVec 5) (imm7 : BitVec 7)
    (h_rt : rt ≠ 31#5) (h_rt2 : rt2 ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 0 zMod
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeStp64Signed rt rt2 rn imm7) ∧
        (rn = 31#5 → CheckSPAlignment s) ∧
        ∀ a : BitVec 64, (zMod &&& zones a == 0) = true →
          (write_mem_bytes 16 (r (.GPR rn) s + ((BitVec.signExtend 64 imm7) <<< 3))
            ((r (.GPR rt2) s ++ r (.GPR rt) s).cast (by decide)) s).mem a = s.mem a)
      (fun s s' => r .PC s' = addr + 4#64 ∧
        s' = w .PC (addr + 4#64)
          (write_mem_bytes 16 (r (.GPR rn) s + ((BitVec.signExtend 64 imm7) <<< 3))
            ((r (.GPR rt2) s ++ r (.GPR rt) s).cast (by decide)) s)) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf, hsp, hz⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeStp64Signed rt rt2 rn imm7)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, Emit.MemAndCallSim.stepi_encodeStp64Signed s addr rt rt2 rn imm7 h_rt h_rt2 hsp herr hpc hf]
    exact ⟨arm64Frame_w_pc_write_mem zones zMod herr hz, r_of_w_same, rfl⟩

theorem stepSpec_ror64 (zones : ZoneMap) (addr : BitVec 64)
    (rd rm : BitVec 5) (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < 64)
    (h_rd : rd ≠ 31#5) (h_rm : rm ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeRorImm64 rd rm (BitVec.ofNat 6 (64 - k))))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        r (.GPR rd) s' = (evalRotl64 (UInt64.ofBitVec (r (.GPR rm) s)) k).toBitVec) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeRorImm64 rd rm (BitVec.ofNat 6 (64 - k)))
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_superRot64_sound s addr rd rm k hk1 hk2 h_rd h_rm herr hpc hf]
    refine ⟨arm64Frame_w_gpr_w_pc zones rd h_rd _ _ herr, ?_, r_of_w_same⟩
    rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]

theorem stepSpec_ror32 (zones : ZoneMap) (addr : BitVec 64)
    (rd rm : BitVec 5) (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < 32)
    (h_rd : rd ≠ 31#5) (h_rm : rm ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeRorImm32 rd rm (BitVec.ofNat 5 (32 - k))))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        r (.GPR rd) s' = (evalRotl32 (UInt64.ofBitVec (r (.GPR rm) s)) k).toBitVec) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeRorImm32 rd rm (BitVec.ofNat 5 (32 - k)))
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_superRot32_sound s addr rd rm k hk1 hk2 h_rd h_rm herr hpc hf]
    refine ⟨arm64Frame_w_gpr_w_pc zones rd h_rd _ _ herr, ?_, r_of_w_same⟩
    rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]

theorem stepSpec_ubfx64 (zones : ZoneMap) (addr : BitVec 64)
    (rd rn : BitVec 5) (lsb width : Nat) (hw1 : 1 ≤ width) (hw2 : width < 64) (hb : lsb + width ≤ 64)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeUbfx64 rd rn lsb width))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        r (.GPR rd) s' = (evalUbfx64 (UInt64.ofBitVec (r (.GPR rn) s)) lsb width).toBitVec) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf
      (decode_encodeUbfm64 rd rn (BitVec.ofNat 6 lsb) (BitVec.ofNat 6 (lsb + width - 1)))
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_superUbfx64_sound s addr rd rn lsb width hw1 hw2 hb h_rd h_rn herr hpc hf]
    refine ⟨arm64Frame_w_pc_w_gpr zones rd h_rd _ _ herr, r_of_w_same, ?_⟩
    rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]

theorem stepSpec_shiftAdd64 (zones : ZoneMap) (addr : BitVec 64)
    (rd rn rm : BitVec 5) (sh : Nat) (hsh : sh < 64)
    (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeAddReg64 rd rn rm 0#2 (BitVec.ofNat 6 sh)))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        r (.GPR rd) s' = (evalShiftAdd64 (UInt64.ofBitVec (r (.GPR rn) s)) (UInt64.ofBitVec (r (.GPR rm) s)) sh).toBitVec) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf
      (decode_encodeAddReg64 rd rn rm 0#2 (BitVec.ofNat 6 sh))
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_superShiftAdd64_sound s addr rd rn rm sh hsh h_rd h_rn h_rm herr hpc hf]
    refine ⟨arm64Frame_w_gpr_w_pc zones rd h_rd _ _ herr, ?_, r_of_w_same⟩
    rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]

#trjitt_verify_axioms stepN_arm64HostMachine_iff_runSteps
#trjitt_verify_axioms fetch_inst_of_emitArm64Word
#trjitt_verify_axioms programLoadedAt_of_emitArm64Words
#trjitt_verify_axioms sliceAt_applyArm64Fixups_disjoint
#trjitt_verify_axioms patchArm64Word_B_eq
#trjitt_verify_axioms patchArm64Word_Bl_eq
#trjitt_verify_axioms patchArm64Word_Bcond_eq
#trjitt_verify_axioms patchArm64Word_Cbz64_eq
#trjitt_verify_axioms patchArm64Word_Cbnz64_eq
#trjitt_verify_axioms patchArm64Word_Adr_eq
#trjitt_verify_axioms stepSpec_ldurWidth
#trjitt_verify_axioms stepSpec_loadWidth
#trjitt_verify_axioms stepSpec_sturWidth
#trjitt_verify_axioms stepSpec_storeWidth
#trjitt_verify_axioms stepSpec_ldp64Signed
#trjitt_verify_axioms stepSpec_stp64Signed
#trjitt_verify_axioms stepi_ext_encodeLdp64Post_sp
#trjitt_verify_axioms stepi_ext_encodeStp64Pre_sp
#trjitt_verify_axioms stepSpec_b
#trjitt_verify_axioms stepSpec_bl
#trjitt_verify_axioms stepSpec_bcond
#trjitt_verify_axioms stepSpec_cbz64
#trjitt_verify_axioms stepSpec_cbnz64
#trjitt_verify_axioms stepSpec_ret
#trjitt_verify_axioms stepSpec_ror64
#trjitt_verify_axioms stepSpec_ror32
#trjitt_verify_axioms stepSpec_ubfx64
#trjitt_verify_axioms stepSpec_shiftAdd64

end Trjitt.Backend.Arm64ProofBase
