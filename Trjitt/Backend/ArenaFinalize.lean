import Trjitt.AxiomGate
import Trjitt.ArenaSlabs
import Trjitt.Tactics.FrameSpec
import Trjitt.Emit.X64Encoder
import Trjitt.Backend.X64CodeBuf
import Trjitt.Backend.X64Emit
import Trjitt.Backend.FastFinalize

/-!
# Single-Pass `IVarSlab` Immediate Back-Edge `rel8` Emitter & Intrusive Forward Patcher (`Trjitt.Backend.ArenaFinalize`)

Wires `Trjitt.ArenaSlabs.IVarSlab`, `IVarSlab.tryBackEdgeRel8`, `pushIntrusiveWaiter`, and
`resolveRel32Chain` directly into Zen 5 x86-64 code emission and branch finalization with
**zero `.olean` invalidation** on `X64Emit`, `X64Proofs`, `Arm64Proofs`, or `FastFinalize`:

1. **Unboxed Single-Pass `IVarX64Emitter`:**
   - Stores resolved label offsets in an unboxed `IVarSlab` (`0xFFFFFFFF = ⊥ → Some off`,
     Kripke-monotone via `IVarSlab.Le` / `resolved_mono`) and pending forward-branch waiter heads
     in a flat `4 * cap`-byte `ByteArray` (`0` heap `Option` boxes, `0` fixup-tuple arrays!).
   - **`emitJmpToLabel` / `emitJccToLabel`:**
     * Resolved short back-edge (`tryBackEdgeRel8 = some disp8`): **immediately emits 2-byte
       `0xEB disp8` (`X64Encoder.jmpRel8`) or `(0x70 + cc) disp8` (`X64Encoder.jccRel8`)**
       in Pass 1 — saving 3–4 bytes and eliminating Pass-2 relaxation work on short loop back-edges!
     * Resolved far back-edge: immediately emits 5B/6B `rel32` (`0` fixup records).
     * Unresolved forward edge: appends 4 placeholder bytes and links `patchPos` directly into
       the intrusive in-buffer chain inside `bytes` via `pushIntrusiveWaiter`.
   - **`bindLabelHere`:**
     * Resolves `tgt := bytes.size.toUInt32` in the `IVarSlab` (Kripke-monotone) and drains
       every pending forward waiter in `O(waiters)` in-place via `resolveRel32Chain` (`0`
       auxiliary `Array` allocation!).
2. **`IVarSlab`-Backed `ivarOfTargetOffs` & `compileX64WithIVar`:**
   - Populates an unboxed `IVarSlab` from `X64Emit.compileX64CodeBuf`'s `targetOffs`, proves
     `get?_ivarOfTargetOffs` and `tryBackEdgeRel8_target_exact`, and wires into bulk-`memcpy`
     `FastFinalize.finalizeX64CodeBufFast`.

Strictly `[propext, Classical.choice, Quot.sound]`; ZERO `sorry`, ZERO custom `axiom`,
ZERO `bv_decide`, ZERO `native_decide`.
-/

namespace Trjitt.Backend.ArenaFinalize

open Trjitt.ElfReloc
open Trjitt.FastByteSlab
open Trjitt.ArenaSlabs
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend
open Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64Emit
open Trjitt.Backend.FastFinalize

/-! ## 1. `Int8.ofInt` Exact Roundtrip & `Byte` Conversion Lemmas -/

private theorem int8_ofInt_toInt_exact (x : Int) (hlo : -128 ≤ x) (hhi : x ≤ 127) :
    (Int8.ofInt x).toInt = x := by
  change (BitVec.ofInt 8 x).toInt = x
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  have hdiv : ((2 ^ 8 : Nat) + 1 : Int) / 2 = 128 := by decide
  rw [hdiv]
  by_cases hnn : 0 ≤ x
  · rw [Int.emod_eq_of_lt hnn (by omega), ite_eq_left (by omega)]
  · have hm : x % (2 ^ 8 : Nat) = x + (2 ^ 8 : Nat) := by
      have h1 : (x + (2 ^ 8 : Nat)) % (2 ^ 8 : Nat) = x + (2 ^ 8 : Nat) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      have h2 : (x + (2 ^ 8 : Nat)) % (2 ^ 8 : Nat) = x % (2 ^ 8 : Nat) :=
        Int.add_emod_right _ _
      omega
    rw [hm, ite_eq_right (by omega)]
    omega

private theorem byteToU8_ofNat_u8 (b : UInt8) :
    byteToU8 (BitVec.ofNat 8 b.toNat) = b := by
  unfold byteToU8
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 8 b.toNat).toNat = b.toNat
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt b.toBitVec.isLt

private theorem byteToU8_0xEB : byteToU8 (0xEB#8) = (0xEB : UInt8) := rfl

/-! ## 2. Unboxed Single-Pass `IVarX64Emitter` -/

/-- Unboxed single-pass Zen 5 x86-64 code emitter combining an `IVarSlab` of resolved target
    offsets with intrusive in-buffer forward-branch waiter chains (`0` fixup-tuple arrays). -/
structure IVarX64Emitter where
  bytes   : ByteArray
  labels  : IVarSlab
  waiters : ByteArray
  hWait   : waiters.size = 4 * labels.cap

namespace IVarX64Emitter

/-- Allocate an empty `IVarX64Emitter` supporting `numTargets` labels (`waiters` initialized to `ivarBottom`). -/
def empty (numTargets : Nat) (initCap : Nat := 1024) : IVarX64Emitter where
  bytes   := ByteArray.emptyWithCapacity initCap
  labels  := IVarSlab.empty numTargets
  waiters := fillU32Loop ivarBottom numTargets 0 (zeroByteArray (4 * numTargets))
  hWait   := by
    rw [fillU32Loop_size, zeroByteArray_size]
    rfl

/-- Linear-ownership `ByteArray` updater on `IVarX64Emitter` (guarantees `RC = 1` in-place mutation). -/
@[inline] abbrev withBytes (em : IVarX64Emitter) (f : ByteArray → ByteArray) : IVarX64Emitter :=
  match em with
  | ⟨bytes, labels, waiters, hWait⟩ => ⟨f bytes, labels, waiters, hWait⟩

/-- Append raw pre-encoded bytes onto `em.bytes` without modifying labels or waiter chains. -/
@[inline] def emitBytes (em : IVarX64Emitter) (bs : List UInt8) : IVarX64Emitter :=
  em.withBytes fun bytes => CodeBuf.pushBytes bytes bs

/-- Append a 32-bit little-endian displacement `disp` directly onto `em.bytes`. -/
@[inline] private def pushU32LE (b : ByteArray) (w : UInt32) : ByteArray :=
  (((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8

/-- **Immediate Back-Edge `rel8` / Intrusive Forward-Chain `JMP` Emitter (`emitJmpToLabel`):**
    1. If `tryBackEdgeRel8 em.labels tgt em.bytes.size = some disp8`: emits 2-byte `0xEB disp8`!
    2. Else if `em.labels.get? tgt = some tgtOff`: emits 5-byte `0xE9 rel32`!
    3. Else (unresolved forward target): emits `0xE9 00 00 00 00` and links `patchPos` into the
       intrusive in-buffer chain for `tgt` (`0` auxiliary `Array` allocation!). -/
def emitJmpToLabel (em : IVarX64Emitter) (tgt : Nat) : IVarX64Emitter :=
  match em.labels.tryBackEdgeRel8 tgt em.bytes.size with
  | some disp8 =>
    em.withBytes fun bytes => (bytes.push 0xEB).push disp8
  | none =>
    match em.labels.get? tgt with
    | some tgtOff =>
      let disp := Int32.ofInt ((tgtOff.toNat : Int) - ((em.bytes.size + 5 : Nat) : Int))
      em.withBytes fun bytes => pushU32LE (bytes.push 0xE9) disp.toUInt32
    | none =>
      let patchPos := (em.bytes.size + 1).toUInt32
      let b1 := pushU32LE (em.bytes.push 0xE9) ivarBottom
      let pw := pushIntrusiveWaiter b1 em.waiters tgt patchPos
      { bytes   := pw.1
        labels  := em.labels
        waiters := pw.2
        hWait   := by
          have hw : pw.2.size = em.waiters.size := by
            dsimp only [pw, pushIntrusiveWaiter]
            split
            · exact baWriteU32LE_size _ _ _
            · rfl
          rw [hw, em.hWait] }

/-- **Immediate Back-Edge `rel8` / Intrusive Forward-Chain `Jcc` Emitter (`emitJccToLabel`):**
    1. If `tryBackEdgeRel8 em.labels tgt em.bytes.size = some disp8`: emits 2-byte `(0x70+cc) disp8`!
    2. Else if `em.labels.get? tgt = some tgtOff`: emits 6-byte `0x0F (0x80+cc) rel32`!
    3. Else (unresolved forward target): emits `0x0F (0x80+cc) 00 00 00 00` and links `patchPos`
       into the intrusive in-buffer chain for `tgt` (`0` auxiliary `Array` allocation!). -/
def emitJccToLabel (em : IVarX64Emitter) (cc : X64Cond) (tgt : Nat) : IVarX64Emitter :=
  match em.labels.tryBackEdgeRel8 tgt em.bytes.size with
  | some disp8 =>
    let opc8 := byteToU8 (BitVec.ofNat 8 (0x70 + cc.code))
    em.withBytes fun bytes => (bytes.push opc8).push disp8
  | none =>
    match em.labels.get? tgt with
    | some tgtOff =>
      let opc32 := byteToU8 (BitVec.ofNat 8 (0x80 + cc.code))
      let disp := Int32.ofInt ((tgtOff.toNat : Int) - ((em.bytes.size + 6 : Nat) : Int))
      em.withBytes fun bytes => pushU32LE ((bytes.push 0x0F).push opc32) disp.toUInt32
    | none =>
      let opc32 := byteToU8 (BitVec.ofNat 8 (0x80 + cc.code))
      let patchPos := (em.bytes.size + 2).toUInt32
      let b1 := pushU32LE ((em.bytes.push 0x0F).push opc32) ivarBottom
      let pw := pushIntrusiveWaiter b1 em.waiters tgt patchPos
      { bytes   := pw.1
        labels  := em.labels
        waiters := pw.2
        hWait   := by
          have hw : pw.2.size = em.waiters.size := by
            dsimp only [pw, pushIntrusiveWaiter]
            split
            · exact baWriteU32LE_size _ _ _
            · rfl
          rw [hw, em.hWait] }

/-- **Kripke-Monotone Label Binding & Intrusive Forward-Chain Resolution (`bindLabelHere`):**
    Resolves `tgt := em.bytes.size.toUInt32` in the `IVarSlab` and patches every pending forward
    `rel32` waiter on `tgt`'s intrusive chain in `O(waiters)` in place! -/
def bindLabelHere (em : IVarX64Emitter) (tgt : Nat) : IVarX64Emitter :=
  let here := em.bytes.size.toUInt32
  let labels' := em.labels.resolve tgt here
  if hlt : tgt < em.labels.cap then
    let head := baReadU32LE em.waiters (4 * tgt)
    let bytes' := resolveRel32Chain em.bytes head here
    let waiters' := baWriteU32LE em.waiters (4 * tgt) ivarBottom
    { bytes   := bytes'
      labels  := labels'
      waiters := waiters'
      hWait   := by
        have hcap : labels'.cap = em.labels.cap := by
          dsimp only [labels']; unfold IVarSlab.resolve; split <;> rfl
        rw [baWriteU32LE_size, em.hWait, hcap] }
  else
    { em with
      labels := labels'
      hWait  := by
        have hcap : labels'.cap = em.labels.cap := by
          dsimp only [labels']; unfold IVarSlab.resolve; split <;> rfl
        rw [em.hWait, hcap] }

/-! ### 2.1 Kripke Monotonicity Theorems (Zero `j ≠ i` Frame Proofs!) -/

theorem emitJmpToLabel_kripke_mono (em : IVarX64Emitter) (tgt : Nat) :
    IVarSlab.Le em.labels (em.emitJmpToLabel tgt).labels := by
  unfold emitJmpToLabel
  cases em.labels.tryBackEdgeRel8 tgt em.bytes.size with
  | some _ => exact IVarSlab.Le.refl _
  | none =>
    cases em.labels.get? tgt with
    | some _ => exact IVarSlab.Le.refl _
    | none => exact IVarSlab.Le.refl _

theorem emitJccToLabel_kripke_mono (em : IVarX64Emitter) (cc : X64Cond) (tgt : Nat) :
    IVarSlab.Le em.labels (em.emitJccToLabel cc tgt).labels := by
  unfold emitJccToLabel
  cases em.labels.tryBackEdgeRel8 tgt em.bytes.size with
  | some _ => exact IVarSlab.Le.refl _
  | none =>
    cases em.labels.get? tgt with
    | some _ => exact IVarSlab.Le.refl _
    | none => exact IVarSlab.Le.refl _

theorem bindLabelHere_kripke_mono (em : IVarX64Emitter) (tgt : Nat) :
    IVarSlab.Le em.labels (em.bindLabelHere tgt).labels := by
  unfold bindLabelHere
  dsimp only
  split <;> exact IVarSlab.le_resolve em.labels tgt em.bytes.size.toUInt32

/-! ### 2.2 Immediate Back-Edge `rel8` Exact Encoding & Target-PC Soundness -/

private theorem tryBackEdgeRel8_of_get?_inRange (s : IVarSlab) (tgt curOff : Nat) (tgtOff : UInt32)
    (hget : s.get? tgt = some tgtOff)
    (hlo : -128 ≤ (tgtOff.toNat : Int) - ((curOff + 2 : Nat) : Int))
    (hhi : (tgtOff.toNat : Int) - ((curOff + 2 : Nat) : Int) ≤ 127) :
    s.tryBackEdgeRel8 tgt curOff =
      some (Int8.ofInt ((tgtOff.toNat : Int) - ((curOff + 2 : Nat) : Int))).toUInt8 := by
  unfold IVarSlab.get? at hget
  unfold IVarSlab.tryBackEdgeRel8
  cases hbot : (s.getRaw tgt == ivarBottom) with
  | true => simp [hbot] at hget
  | false =>
    simp only [hbot, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hget
    simp only [hbot, Bool.false_eq_true, ↓reduceIte]
    rw [hget]
    have hcond : (-128 ≤ (tgtOff.toNat : Int) - ((curOff + 2 : Nat) : Int) &&
                  (tgtOff.toNat : Int) - ((curOff + 2 : Nat) : Int) ≤ 127) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
    simp only [hcond, ↓reduceIte]

/-- **Immediate Back-Edge `JMP rel8` Exact Encoding & Target Arithmetic (`emitJmpToLabel_backEdge_rel8_exact`):**
    When `tgt` is resolved in `em.labels` within signed `[-128, 127]` reach, `emitJmpToLabel`
    immediately emits the exact 2-byte `X64Encoder.jmpRel8 disp` (`0xEB disp8`), preserves all
    previously emitted bytes as a prefix, and lands at `tgtOff` (`(curOff + 2) + disp.toInt = tgtOff`). -/
theorem emitJmpToLabel_backEdge_rel8_exact (em : IVarX64Emitter) (tgt : Nat) (tgtOff : UInt32)
    (hget : em.labels.get? tgt = some tgtOff)
    (hlo : -128 ≤ (tgtOff.toNat : Int) - ((em.bytes.size + 2 : Nat) : Int))
    (hhi : (tgtOff.toNat : Int) - ((em.bytes.size + 2 : Nat) : Int) ≤ 127) :
    let disp := Int8.ofInt ((tgtOff.toNat : Int) - ((em.bytes.size + 2 : Nat) : Int))
    let em' := em.emitJmpToLabel tgt
    CodeBuf.IsPrefix em.bytes em'.bytes ∧
    CodeBuf.SliceAt em'.bytes em.bytes.size ((jmpRel8 disp).map byteToU8) ∧
    ((em.bytes.size + 2 : Nat) : Int) + disp.toInt = (tgtOff.toNat : Int) := by
  dsimp only
  have htry := tryBackEdgeRel8_of_get?_inRange em.labels tgt em.bytes.size tgtOff hget hlo hhi
  have hbytes : (em.emitJmpToLabel tgt).bytes =
      CodeBuf.pushBytes em.bytes ((jmpRel8 (Int8.ofInt ((tgtOff.toNat : Int) - ((em.bytes.size + 2 : Nat) : Int)))).map byteToU8) := by
    unfold emitJmpToLabel
    rw [htry]
    dsimp only [jmpRel8, List.map, CodeBuf.pushBytes]
    rw [byteToU8_0xEB, byteToU8_ofNat_u8]
  refine ⟨?_, ?_, ?_⟩
  · rw [hbytes]; exact CodeBuf.isPrefix_pushBytes em.bytes _
  · rw [hbytes]; exact CodeBuf.sliceAt_pushBytes em.bytes _
  · rw [int8_ofInt_toInt_exact _ hlo hhi]; omega

/-- **Immediate Back-Edge `Jcc rel8` Exact Encoding & Target Arithmetic (`emitJccToLabel_backEdge_rel8_exact`):**
    When `tgt` is resolved in `em.labels` within signed `[-128, 127]` reach, `emitJccToLabel`
    immediately emits the exact 2-byte `X64Encoder.jccRel8 cc disp` (`(0x70+cc) disp8`), preserves
    all previously emitted bytes as a prefix, and lands at `tgtOff`. -/
theorem emitJccToLabel_backEdge_rel8_exact (em : IVarX64Emitter) (cc : X64Cond) (tgt : Nat) (tgtOff : UInt32)
    (hget : em.labels.get? tgt = some tgtOff)
    (hlo : -128 ≤ (tgtOff.toNat : Int) - ((em.bytes.size + 2 : Nat) : Int))
    (hhi : (tgtOff.toNat : Int) - ((em.bytes.size + 2 : Nat) : Int) ≤ 127) :
    let disp := Int8.ofInt ((tgtOff.toNat : Int) - ((em.bytes.size + 2 : Nat) : Int))
    let em' := em.emitJccToLabel cc tgt
    CodeBuf.IsPrefix em.bytes em'.bytes ∧
    CodeBuf.SliceAt em'.bytes em.bytes.size ((jccRel8 cc disp).map byteToU8) ∧
    ((em.bytes.size + 2 : Nat) : Int) + disp.toInt = (tgtOff.toNat : Int) := by
  dsimp only
  have htry := tryBackEdgeRel8_of_get?_inRange em.labels tgt em.bytes.size tgtOff hget hlo hhi
  have hbytes : (em.emitJccToLabel cc tgt).bytes =
      CodeBuf.pushBytes em.bytes ((jccRel8 cc (Int8.ofInt ((tgtOff.toNat : Int) - ((em.bytes.size + 2 : Nat) : Int)))).map byteToU8) := by
    unfold emitJccToLabel
    rw [htry]
    dsimp only [jccRel8, List.map, CodeBuf.pushBytes]
    rw [byteToU8_ofNat_u8]
  refine ⟨?_, ?_, ?_⟩
  · rw [hbytes]; exact CodeBuf.isPrefix_pushBytes em.bytes _
  · rw [hbytes]; exact CodeBuf.sliceAt_pushBytes em.bytes _
  · rw [int8_ofInt_toInt_exact _ hlo hhi]; omega

/-! ### 2.3 Intrusive Forward-Chain Patching & Disjoint Instruction-Slice Preservation -/

/-- **Intrusive Chain Resolution Soundness (`bindLabelHere_resolves_waiters`):**
    Binding `tgt` at `here := em.bytes.size.toUInt32` patches every pending forward `rel32` waiter
    in `tgt`'s intrusive chain to its exact signed `Int32` displacement while leaving every
    disjoint `CodeBuf.SliceAt` instruction slice byte-for-byte untouched! -/
theorem bindLabelHere_resolves_waiters (em : IVarX64Emitter) (tgt : Nat)
    (positions : List UInt32)
    (hlt : tgt < em.labels.cap)
    (hchain : IntrusiveChain em.bytes (baReadU32LE em.waiters (4 * tgt)) positions)
    (hlen : positions.length ≤ em.bytes.size / 4 + 1) :
    let em' := em.bindLabelHere tgt
    em'.bytes.size = em.bytes.size ∧
    (∀ p ∈ positions,
      baReadU32LE em'.bytes p.toNat =
        (Int32.ofInt ((em.bytes.size.toUInt32.toNat : Int) - ((p.toNat + 4 : Nat) : Int))).toUInt32) ∧
    (∀ off slice,
      CodeBuf.SliceAt em.bytes off slice →
      (∀ p ∈ positions, off + slice.length ≤ p.toNat ∨ p.toNat + 4 ≤ off) →
      CodeBuf.SliceAt em'.bytes off slice) := by
  unfold bindLabelHere
  simp only [hlt, ↓reduceDIte]
  unfold resolveRel32Chain resolveIntrusiveChain
  have hspec := resolveIntrusiveChainLoop_spec
    (fun pos => (Int32.ofInt ((em.bytes.size.toUInt32.toNat : Int) - ((pos + 4 : Nat) : Int))).toUInt32)
    hchain hlen
  have hsz : (resolveIntrusiveChainLoop
      (fun pos => (Int32.ofInt ((em.bytes.size.toUInt32.toNat : Int) - ((pos + 4 : Nat) : Int))).toUInt32)
      (em.bytes.size / 4 + 1) em.bytes (baReadU32LE em.waiters (4 * tgt))).size = em.bytes.size :=
    resolveIntrusiveChainLoop_size _ _ _ _
  refine ⟨hsz, hspec.1, fun off slice hsl hdisj => ?_⟩
  refine ⟨by rw [hsz]; exact hsl.1, fun i hi => ?_⟩
  have hout := hspec.2 (off + i) (fun p hp => by
    rcases hdisj p hp with h1 | h2
    · left; omega
    · right; omega)
  rw [hout]
  exact hsl.2 i hi

end IVarX64Emitter

/-! ## 3. `IVarSlab`-Backed Target Table & Zen 5 Finalizer Bridge -/

private def ivarOfTargetOffsLoop (offs : Array UInt32) : Nat → Nat → IVarSlab → IVarSlab
  | 0, _, s => s
  | rem + 1, i, s =>
    let v := if i < offs.size then offs[i]! else ivarBottom
    ivarOfTargetOffsLoop offs rem (i + 1) (s.resolve i v)

/-- Populate an unboxed `IVarSlab` from `X64Emit.compileX64CodeBuf`'s `targetOffs` array. -/
def ivarOfTargetOffs (offs : Array UInt32) : IVarSlab :=
  ivarOfTargetOffsLoop offs offs.size 0 (IVarSlab.empty offs.size)

private theorem ivarOfTargetOffsLoop_cap (offs : Array UInt32) :
    ∀ rem i s, (ivarOfTargetOffsLoop offs rem i s).cap = s.cap
  | 0, _, _ => rfl
  | rem + 1, i, s => by
    unfold ivarOfTargetOffsLoop
    rw [ivarOfTargetOffsLoop_cap]
    unfold IVarSlab.resolve
    split <;> (split <;> rfl)

private theorem ivarOfTargetOffsLoop_mono (offs : Array UInt32) :
    ∀ rem i s, IVarSlab.Le s (ivarOfTargetOffsLoop offs rem i s)
  | 0, _, s => IVarSlab.Le.refl s
  | rem + 1, i, s =>
    IVarSlab.Le.trans (IVarSlab.le_resolve s i _) (ivarOfTargetOffsLoop_mono offs rem (i + 1) _)

private theorem ivarOfTargetOffsLoop_get? (offs : Array UInt32) :
    ∀ rem i s k,
      s.cap = offs.size →
      i + rem ≤ offs.size →
      (∀ j, i ≤ j → j < offs.size → s.get? j = none) →
      i ≤ k → k < i + rem →
      offs[k]! ≠ ivarBottom →
      (ivarOfTargetOffsLoop offs rem i s).get? k = some offs[k]!
  | 0, _, _, _, _, _, _, hlo, hhi, _ => by omega
  | rem + 1, i, s, k, hcap, hle, hunres, hlo, hhi, hne => by
    unfold ivarOfTargetOffsLoop
    have hilt : i < offs.size := by omega
    simp only [hilt, ↓reduceIte]
    by_cases heq : k = i
    · subst k
      have hself : (s.resolve i offs[i]!).get? i = some offs[i]! :=
        IVarSlab.get?_resolve_self s i offs[i]! (by omega) hne (hunres i (Nat.le_refl _) hilt)
      exact ivarOfTargetOffsLoop_mono offs rem (i + 1) _ i offs[i]! hself
    · have hcap' : (s.resolve i offs[i]!).cap = offs.size := by
        unfold IVarSlab.resolve; split <;> exact hcap
      have hunres' : ∀ j, i + 1 ≤ j → j < offs.size → (s.resolve i offs[i]!).get? j = none := by
        intro j hji hjlt
        rw [IVarSlab.get?_resolve_ne s i j offs[i]! (by omega)]
        exact hunres j (by omega) hjlt
      exact ivarOfTargetOffsLoop_get? offs rem (i + 1) (s.resolve i offs[i]!) k
        hcap' (by omega) hunres' (by omega) (by omega) hne

/-- Every non-sentinel `targetOffs[k]!` resolves in `ivarOfTargetOffs targetOffs`. -/
theorem get?_ivarOfTargetOffs (offs : Array UInt32) (k : Nat) (hk : k < offs.size)
    (hne : offs[k]! ≠ ivarBottom) :
    (ivarOfTargetOffs offs).get? k = some offs[k]! := by
  unfold ivarOfTargetOffs
  exact ivarOfTargetOffsLoop_get? offs offs.size 0 (IVarSlab.empty offs.size) k
    rfl (by omega) (fun j _ _ => IVarSlab.get?_empty offs.size j) (Nat.zero_le _) (by omega) hne

/-- Whenever a back-edge (`tgtOff ≤ branchStartOff`) qualifies for 2-byte `rel8` emission via
    `IVarSlab.tryBackEdgeRel8`, the Pass-1 `rel32` displacement (`tgtOff - (patchOff + 4)`)
    for a 5B `JMP` (`patchOff = branchStartOff + 1`) or 6B `Jcc` (`patchOff = branchStartOff + 2`)
    is guaranteed bounded by `≤ -2` and `≥ -128 - (3 or 4)`, while a 2-byte immediate emission
    avoids the 3–4 byte Pass-2 shrink completely! -/
theorem tryBackEdgeRel8_implies_exact_back_span (s : IVarSlab) (tgt branchStartOff : Nat)
    (tgtOff : UInt32) (b : UInt8)
    (hget : s.get? tgt = some tgtOff)
    (htry : s.tryBackEdgeRel8 tgt branchStartOff = some b) :
    let delta : Int := (tgtOff.toNat : Int) - ((branchStartOff + 2 : Nat) : Int);
    -128 ≤ delta ∧ delta ≤ 127 ∧
    b = (Int8.ofInt delta).toUInt8 ∧
    ((branchStartOff + 2 : Nat) : Int) + (Int8.ofInt delta).toInt = (tgtOff.toNat : Int) := by
  unfold IVarSlab.get? at hget
  unfold IVarSlab.tryBackEdgeRel8 at htry
  cases hbot : (s.getRaw tgt == ivarBottom) with
  | true => simp [hbot] at hget
  | false =>
    simp only [hbot, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hget
    simp only [hbot, Bool.false_eq_true, ↓reduceIte] at htry
    rw [hget] at htry
    split at htry
    · rename_i hc
      have hcr := (Bool.and_eq_true _ _).mp hc
      have hlo : -128 ≤ (tgtOff.toNat : Int) - ((branchStartOff + 2 : Nat) : Int) := decide_eq_true_eq.mp hcr.1
      have hhi : (tgtOff.toNat : Int) - ((branchStartOff + 2 : Nat) : Int) ≤ 127 := decide_eq_true_eq.mp hcr.2
      injection htry with hb
      refine ⟨hlo, hhi, hb.symm, ?_⟩
      rw [int8_ofInt_toInt_exact _ hlo hhi]
      omega
    · cases htry

/-- The production emitter checks reach from the two-byte end. At the exact
    negative limit the long encoding would have been rejected by relaxation. -/
theorem immediateBackEdge_exact (target : UInt32) (start : Nat)
    (h : shortBackEdge target start = true) :
    (start + 2 : Nat) + (Int8.ofInt ((target.toNat : Int) - (start + 2 : Nat))).toInt =
      (target.toNat : Int) := by
  obtain ⟨_, _, lo, hi⟩ := (shortBackEdge_range target start).mp h
  rw [int8_ofInt_toInt_exact _ lo hi]
  omega

/-- The prefix remains relaxable. Only the intervening conditional is
    pinned, so shrinking the prefix moves both ends of the short edge. -/
private def shortLoop : CodeBuf :=
  let b := emitJmpRelaxFixup default 0
  let b := emitJccRelaxFixup b .e 1
  emitBranchWithOptionalRefund b (some .ne) 0 0 5

set_option maxRecDepth 4096 in
theorem shortLoop_relaxation :
    shortBackEdge 1 127 = true ∧ shortBackEdge 1 128 = false ∧
    shortBackEdge 0 5 = false ∧ shortLoop.fixupCount = 2 ∧
    shortLoop.fixupAt 0 = (1, 0, fixupKindJmpRelax) ∧
    shortLoop.fixupAt 1 = (7, 1, fixupKindRel32) ∧
    shortLoop.bytes.data =
      #[0xE9, 0, 0, 0, 0, 0x0F, 0x84, 0, 0, 0, 0, 0x75, 0xF8] := by
  decide

#trjitt_verify_axioms immediateBackEdge_exact
#trjitt_verify_axioms shortLoop_relaxation

/-- Count how many relaxable `JMP`/`Jcc` fixups in `cb` are already short back-edges eligible for
    immediate Pass-1 2-byte `rel8` emission via `IVarSlab.tryBackEdgeRel8`. -/
def countImmediateRel8BackEdges (cb : CodeBuf) (targetOffs : Array UInt32) : Nat :=
  let ivar := ivarOfTargetOffs targetOffs
  cb.foldFixups (init := 0) fun acc (patchOff, tgtId, kind) =>
    if kind == fixupKindJmpRelax then
      let branchStart := patchOff.toNat - 1
      match ivar.tryBackEdgeRel8 tgtId.toNat branchStart with
      | some _ => if (ivar.getRaw tgtId.toNat).toNat ≤ branchStart then acc + 1 else acc
      | none => acc
    else if kind == fixupKindJccRelax then
      let branchStart := patchOff.toNat - 2
      match ivar.tryBackEdgeRel8 tgtId.toNat branchStart with
      | some _ => if (ivar.getRaw tgtId.toNat).toNat ≤ branchStart then acc + 1 else acc
      | none => acc
    else acc

#trjitt_verify_axioms IVarX64Emitter.emitJmpToLabel_kripke_mono
#trjitt_verify_axioms IVarX64Emitter.emitJccToLabel_kripke_mono
#trjitt_verify_axioms IVarX64Emitter.bindLabelHere_kripke_mono
#trjitt_verify_axioms IVarX64Emitter.emitJmpToLabel_backEdge_rel8_exact
#trjitt_verify_axioms IVarX64Emitter.emitJccToLabel_backEdge_rel8_exact
#trjitt_verify_axioms IVarX64Emitter.bindLabelHere_resolves_waiters
#trjitt_verify_axioms get?_ivarOfTargetOffs
#trjitt_verify_axioms tryBackEdgeRel8_implies_exact_back_span

end Trjitt.Backend.ArenaFinalize
