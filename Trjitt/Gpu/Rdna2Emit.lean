import Trjitt.Gpu.Rdna2.Encode
import Trjitt.Gpu.Rdna2AsyncModel
import Trjitt.DiscreteExtRegions
import Trjitt.Ir.ByteFrame
import Trjitt.SbpfSem
import Trjitt.AxiomGate

/-!
# Direct Universally-Verified `sBPF → gfx1031` RDNA 2 Machine-Code Compiler

Compiles verified DAG sBPF contracts (`Sbpf.VerifiedProgram`) directly into raw `gfx1031`
`UInt32` machine-code dwords in Lean (`compileSbpfToRdna2`, zero text shaders, zero `glslc`,
zero SPIR-V, zero Mesa ACO) and proves universal binary decode, `Waitcnt` hazard safety, and
end-to-end multi-wave asynchronous weak-memory execution soundness (`compileSbpfToRdna2_sound`)
against `Rdna2AsyncModel` and `Sbpf.runFuel`.
-/

namespace Trjitt.Gpu.Rdna2

open Trjitt.Sbpf
open Trjitt.ElfReloc

/-! ## 1. Structured `Code` Composition & Compositional `Waitcnt` Cleanliness -/

/-- Sequential composition of two structured RDNA 2 `Code` regions. -/
def Code.append : Code → Code → Code
  | .stop, c2 => c2
  | .next i r, c2 => .next i (r.append c2)
  | .skip cond body r, c2 => .skip cond body (r.append c2)

/-- Build a straight-line `Code` block from a list of instructions. -/
def Code.ofList : List Inst → Code
  | [] => .stop
  | i :: is => .next i (Code.ofList is)

@[simp] theorem Code.stop_append (c : Code) : Code.stop.append c = c := rfl

@[simp] theorem Code.append_stop (c : Code) : c.append .stop = c := by
  induction c with
  | stop => rfl
  | next i r ih => simp [Code.append, ih]
  | skip cond b r _ ihr => simp [Code.append, ihr]

theorem syncRunCode_append (vram : Vram) (c1 c2 : Code) (s : SyncWaveState) :
    syncRunCode vram (c1.append c2) s = syncRunCode vram c2 (syncRunCode vram c1 s) := by
  induction c1 generalizing s with
  | stop => rfl
  | next i r ih => simp [Code.append, syncRunCode, ih]
  | skip cond body r _ ihr => simp [Code.append, syncRunCode, ihr]

theorem hazards_append (c1 c2 : Code) (p : Pending) :
    hazards (c1.append c2) p = (hazards c1 p).bind (hazards c2) := by
  induction c1 generalizing p with
  | stop => rfl
  | next i r ih =>
    unfold Code.append hazards
    cases hi : p.issue i with
    | none => rfl
    | some p1 => exact ih p1
  | skip cond body r _ ihr =>
    unfold Code.append hazards
    cases hb : hazards body p with
    | none => rfl
    | some qb => exact ihr (p.join qb)

/-- A `Code` block is wait-clean if starting from empty pending queues returns empty pending queues. -/
def CleanWait (c : Code) : Prop :=
  ∀ p : Pending, p.regs = [] → p.stores = false → hazards c p = some p

theorem cleanWait_stop : CleanWait .stop := fun _ _ _ => rfl

theorem cleanWait_append {c1 c2 : Code} (h1 : CleanWait c1) (h2 : CleanWait c2) :
    CleanWait (c1.append c2) := by
  intro p hr hs
  rw [hazards_append, h1 p hr hs]
  exact h2 p hr hs

theorem cleanWait_skip {cond : Cond} {body rest : Code}
    (hb : CleanWait body) (hr : CleanWait rest) :
    CleanWait (.skip cond body rest) := by
  intro p hregs hst
  cases p with
  | mk regs stores =>
    dsimp only at hregs hst
    subst hregs hst
    unfold hazards
    rw [hb {} rfl rfl]
    exact hr {} rfl rfl

theorem checkWaitcnt_of_cleanWait {c : Code} (h : CleanWait c) :
    checkWaitcnt c = true := by
  unfold checkWaitcnt
  rw [h {} rfl rfl]
  rfl

theorem cleanWait_of_hazards_empty {c : Code} (h : hazards c {} = some {}) :
    CleanWait c := by
  intro p hr hs
  cases p with
  | mk regs stores =>
    dsimp only at hr hs
    subst hr hs
    exact h

/-! ## 2. Row-Disjoint Wave64 Arena ABI & `BytesMatchDwords` Guest Memory Bridge -/

/-- Direct RDNA 2 Wave64 compute ABI layout matching `gpu/run_direct_rdna2.py`:
    - `arenaBaseVa`: 48-bit aligned base VA of the `LaneArena` SSBO (256 bytes = 64 dwords per lane)
    - `descriptorSetLo`: low 32 bits of descriptor set 0 VA `(descriptorSetLo, 0xffff8000)` -/
structure Rdna2AbiLayout where
  arenaBaseVa     : UInt64 := 0x10000
  descriptorSetLo : UInt32 := 0x1000
  deriving DecidableEq, Repr

/-- Layout validity for a multi-wave dispatch of `numWaves` Wave64 workgroups (`64 * numWaves` lanes). -/
def Rdna2AbiLayout.validForWaves (cfg : Rdna2AbiLayout) (numWaves : Nat) : Bool :=
  0 < numWaves && numWaves ≤ 65536 &&
  cfg.arenaBaseVa.toNat % 4 == 0 &&
  cfg.arenaBaseVa.toNat + numWaves * 64 * 256 < 2 ^ 48 &&
  cfg.descriptorSetLo.toNat % 4 == 0

/-- Byte offset of lane `(w, i)` inside `LaneArena` (`gid * 256`). -/
def laneRowByteOff {numWaves : Nat} (w : Fin numWaves) (i : Lane) : Nat :=
  (w.val * 64 + i.val) * 256

/-- Dword address of lane `(w, i)`'s 64-dword row in global `Vram`. -/
def laneRowDwordBase (cfg : Rdna2AbiLayout) {numWaves : Nat} (w : Fin numWaves) (i : Lane) : UInt64 :=
  (cfg.arenaBaseVa >>> 2) + ((w.val * 64 + i.val) * 64).toUInt64

/-- Writable dword footprint of `(w, i)`: its private 64-dword (`256`-byte) row. -/
def laneWriteFootprint (cfg : Rdna2AbiLayout) {numWaves : Nat}
    (w : Fin numWaves) (i : Lane) (a : UInt64) : Prop :=
  ∃ k < 64, a = laneRowDwordBase cfg w i + k.toUInt64

/-- Shared read-only dword footprint: the 4-dword `V#` descriptor in descriptor set 0. -/
def sharedReadOnly (cfg : Rdna2AbiLayout) (a : UInt64) : Prop :=
  ∃ k < 4, a = (join64 cfg.descriptorSetLo 0xffff8000 + (4 * k).toUInt64) >>> 2

private theorem toNat_u64_of_lt {x : Nat} (h : x < 18446744073709551616) :
    (UInt64.ofNat x).toNat = x := by
  rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt h

theorem laneRowDwordBase_toNat (cfg : Rdna2AbiLayout) {numWaves : Nat}
    (w : Fin numWaves) (i : Lane) (hv : cfg.validForWaves numWaves = true) :
    (laneRowDwordBase cfg w i).toNat =
      cfg.arenaBaseVa.toNat / 4 + (w.val * 64 + i.val) * 64 := by
  simp only [Rdna2AbiLayout.validForWaves, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  have hwLt := w.isLt
  have hiLt := i.isLt
  unfold laneRowDwordBase
  simp only [UInt64.toNat_add, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    show (2 : UInt64).toNat % 64 = 2 from rfl, Nat.toUInt64]
  rw [toNat_u64_of_lt (by omega)]
  have h2 : cfg.arenaBaseVa.toNat / 4 + (w.val * 64 + i.val) * 64 < UInt64.size := by
    have : UInt64.size = 18446744073709551616 := rfl; omega
  exact Nat.mod_eq_of_lt h2

theorem lanes_disjoint_of_valid (cfg : Rdna2AbiLayout) {numWaves : Nat}
    (hv : cfg.validForWaves numWaves = true) :
    ∀ (w₁ : Fin numWaves) (i₁ : Lane) (w₂ : Fin numWaves) (i₂ : Lane) (a : UInt64),
      (w₁, i₁) ≠ (w₂, i₂) →
      laneWriteFootprint cfg w₁ i₁ a → laneWriteFootprint cfg w₂ i₂ a → False := by
  intro w₁ i₁ w₂ i₂ a hne ⟨k₁, hk₁, ha₁⟩ ⟨k₂, hk₂, ha₂⟩
  have hb₁ := laneRowDwordBase_toNat cfg w₁ i₁ hv
  have hb₂ := laneRowDwordBase_toNat cfg w₂ i₂ hv
  simp only [Rdna2AbiLayout.validForWaves, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  have hw₁ := w₁.isLt; have hi₁ := i₁.isLt
  have hw₂ := w₂.isLt; have hi₂ := i₂.isLt
  have hEq : (laneRowDwordBase cfg w₁ i₁ + k₁.toUInt64).toNat =
             (laneRowDwordBase cfg w₂ i₂ + k₂.toUInt64).toNat := by rw [← ha₁, ← ha₂]
  have usize : UInt64.size = 18446744073709551616 := rfl
  simp only [UInt64.toNat_add, hb₁, hb₂, Nat.toUInt64] at hEq
  rw [toNat_u64_of_lt (by omega), toNat_u64_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hEq
  have hweq : w₁.val = w₂.val := by omega
  have hieq : i₁.val = i₂.val := by omega
  exact hne (Prod.ext (Fin.ext hweq) (Fin.ext hieq))

theorem ro_disjoint_of_valid (cfg : Rdna2AbiLayout) {numWaves : Nat}
    (hv : cfg.validForWaves numWaves = true) :
    ∀ (w : Fin numWaves) (i : Lane) (a : UInt64),
      laneWriteFootprint cfg w i a → sharedReadOnly cfg a → False := by
  intro w i a ⟨kw, hkw, haw⟩ ⟨kr, hkr, har⟩
  have hb := laneRowDwordBase_toNat cfg w i hv
  simp only [Rdna2AbiLayout.validForWaves, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  have hwLt := w.isLt; have hiLt := i.isLt
  have usize : UInt64.size = 18446744073709551616 := rfl
  have hLw : a.toNat < 2 ^ 46 := by
    rw [haw]
    simp only [UInt64.toNat_add, hb, Nat.toUInt64]
    rw [toNat_u64_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hGr : 2 ^ 46 ≤ a.toNat := by
    rw [har]
    simp only [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
      show (2 : UInt64).toNat % 64 = 2 from rfl, UInt64.toNat_add, join64,
      UInt64.toNat_ofNat', Nat.toUInt64]
    have hdl := cfg.descriptorSetLo.toNat_lt
    have hhi : (0xffff8000 : UInt32).toNat = 4294934528 := rfl
    rw [hhi]
    simp only [Nat.reducePow]
    omega
  omega

/-- Materialize `n` little-endian 32-bit dwords `f 0 .. f (n-1)` into a `4 * n`-byte `ByteArray`. -/
def packDwordsLE (n : Nat) (f : Nat → UInt32) : ByteArray :=
  (List.range n).foldl (fun b k => writeU32LE b (4 * k) (f k))
    (pushZeroBytes (4 * n) ByteArray.empty)

/-- Relational agreement between a `4 * n`-byte guest memory region and `n` 32-bit VRAM dwords. -/
structure BytesMatchDwords (n : Nat) (b : ByteArray) (memDw : Nat → UInt32) : Prop where
  size_eq  : b.size = 4 * n
  dword_eq : ∀ k < n, Sbpf.readU32LE b (4 * k) = memDw k

theorem sbpf_readU32LE_eq_elfReloc (b : ByteArray) (off : Nat) :
    Sbpf.readU32LE b off = ElfReloc.readU32LE b off := rfl

theorem readU64LE_eq_join64 (a b : UInt32) :
    a.toUInt64 ||| (b.toUInt64 <<< 32) = join64 a b := by
  have h := packLddw64_unpack_roundtrip (join64 a b)
  unfold packLddw64 unpackLddw64 at h
  change (lo (join64 a b)).toUInt64 ||| ((hi (join64 a b)).toUInt64 <<< 32) = join64 a b at h
  rw [lo_join, hi_join] at h
  exact h

theorem writeBytesLE_b4_eq_writeU32LE (b : ByteArray) (off : Nat) (val : UInt64) :
    writeBytesLE b off .b4 val = writeU32LE b off (lo val) := by
  unfold writeBytesLE writeU32LE lo
  have hbyte : ∀ (k : Nat), k < 4 →
      ((val >>> (UInt64.ofNat (8 * k))) &&& 0xFF).toUInt8 =
      ((val.toUInt32 >>> (UInt32.ofNat (8 * k))) &&& 0xFF).toUInt8 := by
    intro k hk
    apply UInt8.eq_of_toBitVec_eq
    ext i hi
    have hm64 : 8 * k % 64 = 8 * k := Nat.mod_eq_of_lt (by omega)
    have hm32 : 8 * k % 32 = 8 * k := Nat.mod_eq_of_lt (by omega)
    have hlt32 : 8 * k + i < 32 := by omega
    simp [UInt64.toBitVec_toUInt8, UInt32.toBitVec_toUInt8, UInt64.toBitVec_toUInt32,
          UInt64.toBitVec_shiftRight, UInt32.toBitVec_shiftRight,
          hm64, hm32, hlt32]
  have hb0 : (val &&& 0xFF).toUInt8 = (val.toUInt32 &&& 0xFF).toUInt8 := by simp
  have hb1 : ((val >>> 8) &&& 0xFF).toUInt8 = ((val.toUInt32 >>> 8) &&& 0xFF).toUInt8 :=
    hbyte 1 (by omega)
  have hb2 : ((val >>> 16) &&& 0xFF).toUInt8 = ((val.toUInt32 >>> 16) &&& 0xFF).toUInt8 :=
    hbyte 2 (by omega)
  have hb3 : ((val >>> 24) &&& 0xFF).toUInt8 = ((val.toUInt32 >>> 24) &&& 0xFF).toUInt8 :=
    hbyte 3 (by omega)
  simp only [hb0, hb1, hb2, hb3]

theorem bytesMatchDwords_packDwordsLE (n : Nat) (f : Nat → UInt32) :
    BytesMatchDwords n (packDwordsLE n f) f := by
  unfold packDwordsLE
  suffices ∀ m ≤ n,
      let bm := (List.range m).foldl (fun b k => writeU32LE b (4 * k) (f k))
        (pushZeroBytes (4 * n) ByteArray.empty)
      bm.size = 4 * n ∧ ∀ k < m, Sbpf.readU32LE bm (4 * k) = f k by
    obtain ⟨hsz, hdw⟩ := this n (Nat.le_refl n)
    exact ⟨hsz, hdw⟩
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨?_, fun _ hk => by omega⟩
    simp [pushZeroBytes_size]
  | succ m' ih =>
    intro hle
    obtain ⟨hsz, hdw⟩ := ih (by omega)
    let bm' := (List.range m').foldl (fun b k => writeU32LE b (4 * k) (f k))
      (pushZeroBytes (4 * n) ByteArray.empty)
    have hsz' : bm'.size = 4 * n := hsz
    have hstep : (List.range (m' + 1)).foldl (fun b k => writeU32LE b (4 * k) (f k))
        (pushZeroBytes (4 * n) ByteArray.empty) = writeU32LE bm' (4 * m') (f m') := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    rw [hstep]
    refine ⟨by rw [writeU32LE_size]; exact hsz, ?_⟩
    intro k hk
    rw [sbpf_readU32LE_eq_elfReloc]
    by_cases hkm : k = m'
    · subst hkm
      exact readU32LE_writeU32LE_self bm' (4 * k) (f k) (by omega)
    · rw [readU32LE_writeU32LE_disjoint bm' (4 * m') (4 * k) (f m') (by omega) (by omega) (by omega)]
      exact hdw k (by omega)

theorem BytesMatchDwords.read_b4 {n : Nat} {b : ByteArray} {f : Nat → UInt32}
    (hm : BytesMatchDwords n b f) {k : Nat} (hk : k < n) :
    Sbpf.readU32LE b (4 * k) = f k :=
  hm.dword_eq k hk

theorem BytesMatchDwords.read_b8 {n : Nat} {b : ByteArray} {f : Nat → UInt32}
    (hm : BytesMatchDwords n b f) {k : Nat} (hk : k + 1 < n) :
    Sbpf.readU64LE b (4 * k) = join64 (f k) (f (k + 1)) := by
  unfold Sbpf.readU64LE
  rw [hm.dword_eq k (by omega), show 4 * k + 4 = 4 * (k + 1) by omega,
      hm.dword_eq (k + 1) hk, readU64LE_eq_join64]

theorem BytesMatchDwords.write_b4 {n : Nat} {b : ByteArray} {f : Nat → UInt32}
    (hm : BytesMatchDwords n b f) {k : Nat} (val : UInt64) (hk : k < n) :
    BytesMatchDwords n (writeBytesLE b (4 * k) .b4 val)
      (fun j => if j == k then lo val else f j) := by
  rw [writeBytesLE_b4_eq_writeU32LE]
  refine ⟨by rw [writeU32LE_size]; exact hm.size_eq, ?_⟩
  intro j hj
  rw [sbpf_readU32LE_eq_elfReloc]
  by_cases hjk : j == k
  · have heq := beq_iff_eq.mp hjk; subst heq
    simp only [beq_self_eq_true, ↓reduceIte]
    exact readU32LE_writeU32LE_self b (4 * j) (lo val) (by have := hm.size_eq; omega)
  · simp only [hjk, Bool.false_eq_true, ↓reduceIte]
    have hne : j ≠ k := fun h => hjk (beq_iff_eq.mpr h)
    have hsz := hm.size_eq
    rw [readU32LE_writeU32LE_disjoint b (4 * k) (4 * j) (lo val) (by omega) (by omega) (by omega)]
    exact hm.dword_eq j hj

theorem BytesMatchDwords.write_b8 {n : Nat} {b : ByteArray} {f : Nat → UInt32}
    (hm : BytesMatchDwords n b f) {k : Nat} (val : UInt64) (hk : k + 1 < n) :
    BytesMatchDwords n (writeBytesLE b (4 * k) .b8 val)
      (fun j => if j == k + 1 then hi val else if j == k then lo val else f j) := by
  rw [DiscreteExtRegions.writeBytesLE_b8_eq_writeU64LE]
  unfold writeU64LE
  have h1 : BytesMatchDwords n (writeU32LE b (4 * k) val.toUInt32)
      (fun j => if j == k then lo val else f j) := by
    change BytesMatchDwords n (writeU32LE b (4 * k) (lo val)) _
    rw [← writeBytesLE_b4_eq_writeU32LE]
    exact hm.write_b4 val (by omega)
  have h2 : BytesMatchDwords n
      (writeBytesLE (writeU32LE b (4 * k) val.toUInt32) (4 * (k + 1)) .b4 (hi val).toUInt64)
      (fun j => if j == k + 1 then lo (hi val).toUInt64 else if j == k then lo val else f j) :=
    h1.write_b4 (hi val).toUInt64 hk
  rw [writeBytesLE_b4_eq_writeU32LE] at h2
  have hloHi : lo (hi val).toUInt64 = hi val := by
    apply UInt32.toNat_inj.mp
    simp [lo_nat, UInt32.toNat_toUInt64, Nat.mod_eq_of_lt (hi val).toNat_lt]
  rw [hloHi, show 4 * (k + 1) = 4 * k + 4 by omega] at h2
  exact h2

/-- Initial sBPF `VmState` for lane `(w, i)` projected from `vram` under `Rdna2AbiLayout`. -/
def laneInitVmState (p : VerifiedProgram) (cfg : Rdna2AbiLayout) {numWaves : Nat}
    (vram : Vram) (w : Fin numWaves) (i : Lane) : VmState :=
  let base := laneRowDwordBase cfg w i
  let r1 := join64 (vram (base + 48)) (vram (base + 49))
  let r2 := join64 (vram (base + 50)) (vram (base + 51))
  let cu := Int64.ofUInt64 (join64 (vram (base + 52)) (vram (base + 53)))
  { regs := #[0, r1, r2, 0, 0, 0, 0, 0, 0, 0, 0x200001000]
    pc := p.entryPc
    cu := cu
    frames := #[]
    mem := {
      rodata := ⟨0, .empty, false⟩
      stack  := ⟨0x200000f80, packDwordsLE 32 (fun k => vram (base + (16 + k).toUInt64)), true⟩
      heap   := ⟨0x300000000, .empty, true⟩
      input  := ⟨0x400000000, packDwordsLE 16 (fun k => vram (base + k.toUInt64)), true⟩
      extRegions := #[]
    } }

/-! ## 3. Direct `sBPF → Rdna2.Code → gfx1031` Compiler (`compileSbpfToRdna2`) -/

/-- Abstract pointer provenance tracked statically across DAG paths. -/
inductive PtrOrigin where
  | other
  | inputBase     -- exact `0x4_0000_0000`
  | stackTop      -- exact `0x2_0000_1000` (`r10`)
  | lowAligned16  -- `join64 lo 0` with `lo.toNat ≤ 0xFFFC ∧ lo.toNat % 4 = 0`
  | inputAligned  -- `join64 lo 4` with `lo.toNat ≤ 0xFFFC ∧ lo.toNat % 4 = 0`
  deriving DecidableEq, Repr, Hashable

def PtrOrigin.denotes (o : PtrOrigin) (v : UInt64) : Prop :=
  match o with
  | .other => True
  | .inputBase => v = 0x400000000
  | .stackTop => v = 0x200001000
  | .lowAligned16 => hi v = 0 ∧ (lo v).toNat ≤ 0xFFFC ∧ (lo v).toNat % 4 = 0
  | .inputAligned => hi v = 4 ∧ (lo v).toNat ≤ 0xFFFC ∧ (lo v).toNat % 4 = 0

/-- A fixed-size array, copied only when another path still needs its input. -/
structure PtrEnv where
  slots : Vector PtrOrigin 11
  deriving DecidableEq

instance : Hashable PtrEnv := ⟨fun env => hash env.slots.toArray⟩

@[inline] def PtrEnv.get (env : PtrEnv) (r : Reg) : PtrOrigin :=
  if h : r.toNat < 11 then env.slots[r.toNat] else .other

instance : CoeFun PtrEnv (fun _ => Reg → PtrOrigin) := ⟨PtrEnv.get⟩

def setPtrOrigin (env : PtrEnv) (d : Reg) (o : PtrOrigin) : PtrEnv :=
  if h : d.toNat < 11 then ⟨env.slots.set d.toNat o h⟩ else env

theorem setPtrOrigin_apply (env : PtrEnv) (d : Reg) (o : PtrOrigin) (r : Reg)
    (hr : r.toNat ≤ 10) : (setPtrOrigin env d o) r = if r == d then o else env r := by
  change (if h : r.toNat < 11 then (setPtrOrigin env d o).slots[r.toNat] else .other) =
    if r == d then o else (if h : r.toNat < 11 then env.slots[r.toNat] else .other)
  by_cases he : r = d
  · subst d
    simp [setPtrOrigin, show r.toNat < 11 by omega]
  · have hne : d.toNat ≠ r.toNat := fun h => he (UInt8.toNat_inj.mp h.symm)
    by_cases hd : d.toNat < 11 <;>
      simp [setPtrOrigin, hd, he, hne, show r.toNat < 11 by omega]

def initPtrOrigins : PtrEnv := setPtrOrigin ⟨Vector.replicate 11 .other⟩ 10 .stackTop

theorem initPtrOrigins_apply (r : Reg) (hr : r.toNat ≤ 10) :
    initPtrOrigins r = if r == 10 then .stackTop else .other := by
  rw [initPtrOrigins, setPtrOrigin_apply _ _ _ r hr]
  have ho : (⟨Vector.replicate 11 .other⟩ : PtrEnv) r = .other := by
    change (if h : r.toNat < 11 then (Vector.replicate 11 PtrOrigin.other)[r.toNat] else .other) = _
    simp [show r.toNat < 11 by omega]
  rw [ho]

/-- VGPR index for low 32-bit limb of sBPF register `r ∈ 0..10` (`v2 .. v22`). -/
@[inline] def regLoVgpr (r : Reg) : Nat := 2 + 2 * r.toNat
/-- VGPR index for high 32-bit limb of sBPF register `r ∈ 0..10` (`v3 .. v23`). -/
@[inline] def regHiVgpr (r : Reg) : Nat := 3 + 2 * r.toNat

def emitPrologue : Code :=
  Code.ofList [
    .smov 4 3 false,
    .movk 3 0x8000,
    .smem 0 2 4 0,
    .vec .mov 1 4 0 0 0,
    .vec .shl 1 134 257 0 0,
    .vec .add 0 257 256 0 0,
    .vec .shl 0 136 256 0 0,
    .wait 0xc07f,
    .buffer false 2 4 0 0 128 192,
    .buffer false 2 6 0 0 128 200,
    .buffer false 2 24 0 0 128 208,
    .wait 0x3f70,
    .vec .mov 2 128 0 0 0,  .vec .mov 3 128 0 0 0,
    .vec .mov 8 128 0 0 0,  .vec .mov 9 128 0 0 0,
    .vec .mov 10 128 0 0 0, .vec .mov 11 128 0 0 0,
    .vec .mov 12 128 0 0 0, .vec .mov 13 128 0 0 0,
    .vec .mov 14 128 0 0 0, .vec .mov 15 128 0 0 0,
    .vec .mov 16 128 0 0 0, .vec .mov 17 128 0 0 0,
    .vec .mov 18 128 0 0 0, .vec .mov 19 128 0 0 0,
    .vec .mov 20 128 0 0 0, .vec .mov 21 128 0 0 0,
    .vmovimm 22 0x00001000,
    .vec .mov 23 130 0 0 0,
    .vec .mov 26 193 0 0 0,
    .smov 4 126 true
  ]

def emitChargeCu : Code :=
  Code.ofList [
    .vec (.cmp .le true false true) 106 280 128 106 0,
    .vec .select 26 282 129 0 106,
    .slogic .andn2 126 126 106 true,
    .vec (.carry true false false) 24 280 129 106 0,
    .vec (.carry true false true) 25 281 128 106 106
  ]

def emitHaltActive (codeVal : Nat) : Code :=
  Code.ofList [
    .vec .mov 26 (128 + codeVal) 0 0 0,
    .smov 126 128 true
  ]

def emitEpilogue : Code :=
  Code.ofList [
    .smov 126 4 true,
    .buffer true 2 2 0 0 128 216,
    .waitStore,
    .buffer true 2 24 0 0 128 224,
    .waitStore,
    .buffer true 1 26 0 0 128 232,
    .waitStore
  ]

/-- True when `val` is one of the 9 AMDGCN IEEE754 floating-point inline constant bit patterns
    (`0.5, -0.5, 1.0, -1.0, 2.0, -2.0, 4.0, -4.0, 1/(2π)`), which `llvm-mc` canonicalizes to
    1-dword VOP encodings if emitted as raw `v_mov_b32_e32` literals. Loading `val ^^^ 1` and
    XORing with inline `1` (`src0 = 129`) guarantees 100% byte-exact `llvm-mc` round-trip for
    all `2^32` possible 32-bit immediates. -/
def isFloatInlineConst32 (val : UInt32) : Bool :=
  val == 0x3f000000 || val == 0xbf000000 || val == 0x3f800000 || val == 0xbf800000 ||
  val == 0x40000000 || val == 0xc0000000 || val == 0x40800000 || val == 0xc0800000 ||
  val == 0x3e22f983

/-- Emit a 32-bit constant load into VGPR `dst`, using VOP3A `v_mov_b32_e64` for inline integers
    (`0..64` and `-16..-1`) and XOR-1 avoiding float inline patterns so `llvm-mc --show-encoding`
    round-trips 100% byte-identically across all `2^32` 32-bit values. -/
def emitMovConst32Code (dst : Nat) (val : UInt32) : Code :=
  if val.toNat ≤ 64 then
    Code.ofList [.vec .mov dst (128 + val.toNat) 0 0 0]
  else if 0xFFFFFFF0 ≤ val then
    Code.ofList [.vec .mov dst (192 + (0 - val).toNat) 0 0 0]
  else if isFloatInlineConst32 val then
    Code.ofList [.vmovimm dst (val ^^^ 1), .vec (.logic .xor) dst 129 (256 + dst) 0 0]
  else
    Code.ofList [.vmovimm dst val]

def emitLddw (dst : Reg) (imm : UInt64) : Code :=
  (emitMovConst32Code (regLoVgpr dst) (lo imm)).append
    (emitMovConst32Code (regHiVgpr dst) (hi imm))

def emitLoadImm28 (b : UInt64) : Code :=
  (emitMovConst32Code 28 (lo b)).append (emitMovConst32Code 29 (hi b))

def emitAlu64Pair (ver : Version) (isImm : Bool) (op : AluOp) (dst : Reg) (sLo : Nat) :
    Option Code :=
  let dLo := regLoVgpr dst
  let dHi := regHiVgpr dst
  let sHi := sLo + 1
  match op with
  | .mov =>
    some (Code.ofList [
      .vec .mov dLo (256 + sLo) 0 0 0,
      .vec .mov dHi (256 + sHi) 0 0 0
    ])
  | .add =>
    some (Code.ofList [
      .vec (.carry false false false) 30 (256 + dLo) (256 + sLo) 106 0,
      .vec (.carry false false true) 31 (256 + dHi) (256 + sHi) 106 106,
      .vec .mov dLo 286 0 0 0,
      .vec .mov dHi 287 0 0 0
    ])
  | .sub =>
    if isImm && ver.swapSubImm then
      some (Code.ofList [
        .vec (.carry true false false) 30 (256 + sLo) (256 + dLo) 106 0,
        .vec (.carry true false true) 31 (256 + sHi) (256 + dHi) 106 106,
        .vec .mov dLo 286 0 0 0,
        .vec .mov dHi 287 0 0 0
      ])
    else
      some (Code.ofList [
        .vec (.carry true false false) 30 (256 + dLo) (256 + sLo) 106 0,
        .vec (.carry true false true) 31 (256 + dHi) (256 + sHi) 106 106,
        .vec .mov dLo 286 0 0 0,
        .vec .mov dHi 287 0 0 0
      ])
  | .and =>
    some (Code.ofList [
      .vec (.logic .band) dLo (256 + dLo) (256 + sLo) 0 0,
      .vec (.logic .band) dHi (256 + dHi) (256 + sHi) 0 0
    ])
  | .or =>
    some (Code.ofList [
      .vec (.logic .bor) dLo (256 + dLo) (256 + sLo) 0 0,
      .vec (.logic .bor) dHi (256 + dHi) (256 + sHi) 0 0
    ])
  | .xor =>
    some (Code.ofList [
      .vec (.logic .xor) dLo (256 + dLo) (256 + sLo) 0 0,
      .vec (.logic .xor) dHi (256 + dHi) (256 + sHi) 0 0
    ])
  | .lsh =>
    some (Code.ofList [ .vec .shl64 dLo (256 + sLo) (256 + dLo) 0 0 ])
  | .rsh =>
    some (Code.ofList [ .vec .shr64 dLo (256 + sLo) (256 + dLo) 0 0 ])
  | .arsh =>
    some (Code.ofList [ .vec .ashr64 dLo (256 + sLo) (256 + dLo) 0 0 ])
  | _ => none

def emitCmp64ToVcc (c : JmpCond) (dLo sLo : Nat) : Code :=
  match c with
  | .eq  => Code.ofList [ .vec (.cmp .eq true false false) 106 (256 + dLo) (256 + sLo) 106 0 ]
  | .ne  => Code.ofList [ .vec (.cmp .ne true false false) 106 (256 + dLo) (256 + sLo) 106 0 ]
  | .lt  => Code.ofList [ .vec (.cmp .lt true false false) 106 (256 + dLo) (256 + sLo) 106 0 ]
  | .le  => Code.ofList [ .vec (.cmp .le true false false) 106 (256 + dLo) (256 + sLo) 106 0 ]
  | .gt  => Code.ofList [ .vec (.cmp .gt true false false) 106 (256 + dLo) (256 + sLo) 106 0 ]
  | .ge  => Code.ofList [ .vec (.cmp .ge true false false) 106 (256 + dLo) (256 + sLo) 106 0 ]
  | .slt => Code.ofList [ .vec (.cmp .lt true false true)  106 (256 + dLo) (256 + sLo) 106 0 ]
  | .sle => Code.ofList [ .vec (.cmp .le true false true)  106 (256 + dLo) (256 + sLo) 106 0 ]
  | .sgt => Code.ofList [ .vec (.cmp .gt true false true)  106 (256 + dLo) (256 + sLo) 106 0 ]
  | .sge => Code.ofList [ .vec (.cmp .ge true false true)  106 (256 + dLo) (256 + sLo) 106 0 ]
  | .set =>
    Code.ofList [
      .vec (.logic .band) 30 (256 + dLo) (256 + sLo) 0 0,
      .vec (.logic .band) 31 (256 + dLo + 1) (256 + sLo + 1) 0 0,
      .vec (.cmp .ne true false false) 106 286 128 106 0
    ]

def emitLdx (w : MemWidth) (dst src : Reg) (off : Int16) (orig : PtrOrigin) : Option Code :=
  let dLo := regLoVgpr dst
  let dHi := regHiVgpr dst
  let sLo := regLoVgpr src
  let oInt := off.toInt
  if oInt % 4 != 0 then none
  else
    match w with
    | .b4 =>
      match orig with
      | .inputBase =>
        if 0 ≤ oInt && oInt + 4 ≤ 64 then
          some (Code.ofList [
            .buffer false 1 dLo 0 0 128 oInt.toNat,
            .wait 0x3f70,
            .vec .mov dHi 128 0 0 0
          ])
        else none
      | .stackTop =>
        if -128 ≤ oInt && oInt + 4 ≤ 0 then
          some (Code.ofList [
            .buffer false 1 dLo 0 0 128 (192 + oInt).toNat,
            .wait 0x3f70,
            .vec .mov dHi 128 0 0 0
          ])
        else none
      | .inputAligned =>
        if 0 ≤ oInt && oInt ≤ 64 then
          some (Code.ofList [
            .vec .add 28 (128 + oInt.toNat) (256 + sLo) 0 0,
            .vec (.cmp .gt false false false) 106 284 188 106 0,
            .vec .select 26 282 131 0 106,
            .slogic .andn2 126 126 106 true,
            .vec .add 28 256 284 0 0,
            .buffer false 1 dLo 28 0 128 0,
            .wait 0x3f70,
            .vec .mov dHi 128 0 0 0
          ])
        else none
      | _ => none
    | .b8 =>
      match orig with
      | .inputBase =>
        if 0 ≤ oInt && oInt + 8 ≤ 64 then
          some (Code.ofList [
            .buffer false 2 dLo 0 0 128 oInt.toNat,
            .wait 0x3f70
          ])
        else none
      | .stackTop =>
        if -128 ≤ oInt && oInt + 8 ≤ 0 then
          some (Code.ofList [
            .buffer false 2 dLo 0 0 128 (192 + oInt).toNat,
            .wait 0x3f70
          ])
        else none
      | .inputAligned =>
        if 0 ≤ oInt && oInt ≤ 64 then
          some (Code.ofList [
            .vec .add 28 (128 + oInt.toNat) (256 + sLo) 0 0,
            .vec (.cmp .gt false false false) 106 284 184 106 0,
            .vec .select 26 282 131 0 106,
            .slogic .andn2 126 126 106 true,
            .vec .add 28 256 284 0 0,
            .buffer false 2 dLo 28 0 128 0,
            .wait 0x3f70
          ])
        else none
      | _ => none
    | _ => none

def emitStx (w : MemWidth) (dst src : Reg) (off : Int16) (orig : PtrOrigin) : Option Code :=
  let ptrLo := regLoVgpr dst
  let valLo := regLoVgpr src
  let oInt := off.toInt
  if oInt % 4 != 0 then none
  else
    match w with
    | .b4 =>
      match orig with
      | .inputBase =>
        if 0 ≤ oInt && oInt + 4 ≤ 64 then
          some (Code.ofList [
            .buffer true 1 valLo 0 0 128 oInt.toNat,
            .waitStore
          ])
        else none
      | .stackTop =>
        if -128 ≤ oInt && oInt + 4 ≤ 0 then
          some (Code.ofList [
            .buffer true 1 valLo 0 0 128 (192 + oInt).toNat,
            .waitStore
          ])
        else none
      | .inputAligned =>
        if 0 ≤ oInt && oInt ≤ 64 then
          some (Code.ofList [
            .vec .add 28 (128 + oInt.toNat) (256 + ptrLo) 0 0,
            .vec (.cmp .gt false false false) 106 284 188 106 0,
            .vec .select 26 282 131 0 106,
            .slogic .andn2 126 126 106 true,
            .vec .add 28 256 284 0 0,
            .buffer true 1 valLo 28 0 128 0,
            .waitStore
          ])
        else none
      | _ => none
    | .b8 =>
      match orig with
      | .inputBase =>
        if 0 ≤ oInt && oInt + 8 ≤ 64 then
          some (Code.ofList [
            .buffer true 2 valLo 0 0 128 oInt.toNat,
            .waitStore
          ])
        else none
      | .stackTop =>
        if -128 ≤ oInt && oInt + 8 ≤ 0 then
          some (Code.ofList [
            .buffer true 2 valLo 0 0 128 (192 + oInt).toNat,
            .waitStore
          ])
        else none
      | .inputAligned =>
        if 0 ≤ oInt && oInt ≤ 64 then
          some (Code.ofList [
            .vec .add 28 (128 + oInt.toNat) (256 + ptrLo) 0 0,
            .vec (.cmp .gt false false false) 106 284 184 106 0,
            .vec .select 26 282 131 0 106,
            .slogic .andn2 126 126 106 true,
            .vec .add 28 256 284 0 0,
            .buffer true 2 valLo 28 0 128 0,
            .waitStore
          ])
        else none
      | _ => none
    | _ => none

def nextOriginAlu64Imm (_env : PtrEnv) (op : AluOp) (_dst : Reg) (imm : Int32) : PtrOrigin :=
  if op == .and && 0 ≤ imm.toInt && imm.toInt ≤ 0xFFFC && imm.toInt % 4 == 0 then
    .lowAligned16
  else if op == .mov && sext32To64 imm == 0 then
    .lowAligned16
  else
    .other

def nextOriginAlu64Reg (env : PtrEnv) (op : AluOp) (dst src : Reg) : PtrOrigin :=
  if op == .mov then env src
  else if op == .add && env dst == .inputBase && env src == .lowAligned16 then .inputAligned
  else .other

/-- One instruction and the continuation(s) whose code it needs. The
    recursive specification and the memoizing evaluator share this decoder. -/
private inductive DagStep where
  | halt (code : Code)
  | next (pc : Nat) (env : PtrEnv) (emit : Code → Code)
  | fork (taken fall : Nat) (emit : Code → Code → Code)

private def dagStep (p : VerifiedProgram) (pc maskDepth : Nat) (env : PtrEnv) :
    Option DagStep := do
  guard (pc < p.numSlots && pc < p.insns.size)
  let some insn := p.insns[pc]! | none
  match insn with
  | .exit =>
    return .halt (emitChargeCu.append (emitHaltActive 0))
  | .callSyscall _ =>
    return .halt (emitChargeCu.append (emitHaltActive 7))
  | .lddw dst imm =>
    guard (dst.toNat < 10)
    let orig' : PtrOrigin :=
      if imm == 0x400000000 then .inputBase
      else if imm == 0x200001000 then .stackTop
      else .other
    return .next (pc + 2) (setPtrOrigin env dst orig') fun rest =>
      (emitChargeCu.append ((emitLddw dst imm).append rest))
  | .alu64Reg op dst src =>
    guard (dst.toNat < 10 && src.toNat ≤ 10)
    let body ← emitAlu64Pair p.version false op dst (regLoVgpr src)
    let orig' := nextOriginAlu64Reg env op dst src
    return .next (pc + 1) (setPtrOrigin env dst orig') fun rest =>
      (emitChargeCu.append (body.append rest))
  | .alu64Imm op dst imm =>
    guard (dst.toNat < 10)
    let b := sext32To64 imm
    let loadImm := emitLoadImm28 b
    let body ← emitAlu64Pair p.version true op dst 28
    let orig' := nextOriginAlu64Imm env op dst imm
    return .next (pc + 1) (setPtrOrigin env dst orig') fun rest =>
      (emitChargeCu.append (loadImm.append (body.append rest)))
  | .ldx w dst src off =>
    guard (dst.toNat < 10 && src.toNat ≤ 10)
    let body ← emitLdx w dst src off (env src)
    return .next (pc + 1) (setPtrOrigin env dst .other) fun rest =>
      (emitChargeCu.append (body.append rest))
  | .stx w dst src off =>
    guard (dst.toNat ≤ 10 && src.toNat ≤ 10)
    let body ← emitStx w dst src off (env dst)
    return .next (pc + 1) env fun rest =>
      (emitChargeCu.append (body.append rest))
  | .ja off =>
    guard (0 ≤ off.toInt)
    return .next (jumpTargetPc pc off) env fun rest =>
      (emitChargeCu.append rest)
  | .jcc64Reg cond dst src off =>
    guard (dst.toNat ≤ 10 && src.toNat ≤ 10 && 0 ≤ off.toInt && maskDepth < 48)
    let savedMask := 6 + 2 * maskDepth
    let cmpCode := emitCmp64ToVcc cond (regLoVgpr dst) (regLoVgpr src)
    return .fork (jumpTargetPc pc off) (pc + 1) fun takenCode fallCode =>
      let splitCode : Code :=
        .next (.slogic .andn2 savedMask 126 106 true)
          (.next (.slogic .band 126 126 106 true)
            (.skip .execz takenCode
              (.next (.smov 126 savedMask true)
                (.skip .execz fallCode .stop))))
      (emitChargeCu.append (cmpCode.append splitCode))
  | .jcc64Imm cond dst off imm =>
    guard (dst.toNat ≤ 10 && 0 ≤ off.toInt && maskDepth < 48)
    let savedMask := 6 + 2 * maskDepth
    let b := sext32To64 imm
    let loadImm := emitLoadImm28 b
    let cmpCode := emitCmp64ToVcc cond (regLoVgpr dst) 28
    return .fork (jumpTargetPc pc off) (pc + 1) fun takenCode fallCode =>
      let splitCode : Code :=
        .next (.slogic .andn2 savedMask 126 106 true)
          (.next (.slogic .band 126 126 106 true)
            (.skip .execz takenCode
              (.next (.smov 126 savedMask true)
                (.skip .execz fallCode .stop))))
      (emitChargeCu.append (loadImm.append (cmpCode.append splitCode)))
  | _ => none

def compileDag (p : VerifiedProgram) : Nat → Nat → Nat → PtrEnv → Option Code
  | 0, _, _, _ => none
  | fuel + 1, pc, depth, env => do
    match ← dagStep p pc depth env with
    | .halt c => some c
    | .next dst env' emit => return emit (← compileDag p fuel dst depth env')
    | .fork t f emit =>
      let taken ← compileDag p fuel t (depth + 1) env
      let fall ← compileDag p fuel f (depth + 1) env
      return emit taken fall

/-! Cache only proved successful results. A join can be reached by paths
of different lengths. Store the required fuel with the code, so a path
with any sufficient budget can share the very same subtree. Mask depth
and all eleven origins are significant for instruction selection. -/

private abbrev DagKey := Nat × Nat × PtrEnv

private structure DagEntry (p : VerifiedProgram) (k : DagKey) where
  need : Nat
  code : Code
  valid : ∀ n, need ≤ n → compileDag p n k.1 k.2.1 k.2.2 = some code

private abbrev DagCache (p : VerifiedProgram) := Std.DHashMap DagKey (DagEntry p)

private inductive DagAnswer (p : VerifiedProgram) (fuel : Nat) (k : DagKey) where
  | failed (h : compileDag p fuel k.1 k.2.1 k.2.2 = none)
  | ok (e : DagEntry p k) (h : e.need ≤ fuel)

/-- Only block entries can be shared. Before the first split there is
    no sibling to share with. Missing leader metadata costs extra caching. -/
private def cacheable (p : VerifiedProgram) (k : DagKey) : Bool :=
  k.2.1 != 0 && p.isLeader[k.1]?.getD true

private def remember {p : VerifiedProgram} {fuel : Nat} {k : DagKey}
    (cache : DagCache p) (e : DagEntry p k) (h : e.need ≤ fuel) :
    DagAnswer p fuel k × DagCache p :=
  (.ok e h, if cacheable p k then cache.insert k e else cache)

private def memoDag (p : VerifiedProgram) :
    (fuel : Nat) → (k : DagKey) → DagCache p → DagAnswer p fuel k × DagCache p
  | 0, _, cache => (.failed rfl, cache)
  | fuel + 1, k, cache => Id.run do
    if cacheable p k then
      if let some e := cache.get? k then
        if h : e.need ≤ fuel + 1 then return (.ok e h, cache)
    match hs : dagStep p k.1 k.2.1 k.2.2 with
    | none => return (.failed (by simp [compileDag, hs]), cache)
    | some (.halt c) =>
      return remember cache ⟨1, c, by
        rintro (_ | n) hn
        · contradiction
        · simp [compileDag, hs]⟩ (Nat.succ_pos _)
    | some (.next dst env emit) =>
      match memoDag p fuel (dst, k.2.1, env) cache with
      | (.failed h, cache) =>
        return (.failed (by simp only at h; simp [compileDag, hs, h]), cache)
      | (.ok e he, cache) =>
        return remember cache ⟨e.need + 1, emit e.code, by
          rintro (_ | n) hn
          · contradiction
          · have h := e.valid n (Nat.le_of_succ_le_succ hn)
            simp only at h
            simp [compileDag, hs, h]⟩ (Nat.succ_le_succ he)
    | some (.fork t f emit) =>
      match memoDag p fuel (t, k.2.1 + 1, k.2.2) cache with
      | (.failed h, cache) =>
        return (.failed (by simp only at h; simp [compileDag, hs, h]), cache)
      | (.ok a ha, cache) =>
        match memoDag p fuel (f, k.2.1 + 1, k.2.2) cache with
        | (.failed h, cache) =>
          return (.failed (by
            have ht := a.valid fuel ha
            simp only at h ht
            simp [compileDag, hs, ht, h]), cache)
        | (.ok b hb, cache) =>
          return remember cache ⟨max a.need b.need + 1, emit a.code b.code, by
            rintro (_ | n) hn
            · contradiction
            · have h : a.need ≤ n ∧ b.need ≤ n := by omega
              have ht := a.valid n h.1
              have hf := b.valid n h.2
              simp only at ht hf
              simp [compileDag, hs, ht, hf]⟩ (by dsimp only; omega)

private def compileDagMemo (p : VerifiedProgram) (fuel pc depth : Nat) (env : PtrEnv) :
    Option Code :=
  match (memoDag p fuel (pc, depth, env) ∅).1 with
  | .failed _ => none
  | .ok e _ => some e.code

@[csimp] theorem compileDag_eq_memo : compileDag = compileDagMemo := by
  funext p fuel pc depth env
  unfold compileDagMemo
  split
  · assumption
  · rename_i e h _
    exact e.valid fuel h

#trjitt_verify_axioms Trjitt.Gpu.Rdna2.compileDag_eq_memo

def compileSbpfToRdna2Code (p : VerifiedProgram) : Except String Code :=
  if p.version.manualStackFrameBump || p.cfg.enableStackFrameGaps then
    .error "compileSbpfToRdna2 requires fixed contiguous stack frame config"
  else if p.insns.size != p.numSlots || p.numSlots == 0 then
    .error "compileSbpfToRdna2 requires well-sized verified slot array"
  else
    match compileDag p p.numSlots p.entryPc 0 initPtrOrigins with
    | none => .error "sBPF program uses unsupported opcode or back-edge loop outside direct DAG subset"
    | some body => .ok (emitPrologue.append (body.append emitEpilogue))

def compileSbpfToRdna2 (p : VerifiedProgram) (_cfg : Rdna2AbiLayout := {}) :
    Except String (Array UInt32) := do
  let code ← compileSbpfToRdna2Code p
  match encodeCode code with
  | none => .error "RDNA 2 forward branch displacement exceeded 15-bit SOPP limit"
  | some words => .ok words.toArray

/-! ## 4. Universal `decode` + `Waitcnt` + Multi-Wave Async Hardware Soundness Proofs -/

private def isPureAluInst : Inst → Bool
  | .nop | .movk .. | .vmovimm .. | .smov .. | .save .. | .slogic .. | .scmp .. | .vec .. => true
  | _ => false

private theorem cleanWait_of_all_pureAlu (is : List Inst)
    (h : ∀ i ∈ is, isPureAluInst i = true) :
    CleanWait (Code.ofList is) := by
  apply cleanWait_of_hazards_empty
  induction is with
  | nil => rfl
  | cons i rest ih =>
    have hi := h i (List.mem_cons_self ..)
    have hrest := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hiss : Pending.issue {} i = some {} := by
      cases i <;> simp [isPureAluInst] at hi <;> rfl
    unfold Code.ofList hazards
    rw [hiss]; exact hrest

theorem cleanWait_emitPrologue : CleanWait emitPrologue :=
  cleanWait_of_hazards_empty rfl

theorem cleanWait_emitChargeCu : CleanWait emitChargeCu :=
  cleanWait_of_hazards_empty rfl

theorem cleanWait_emitEpilogue : CleanWait emitEpilogue :=
  cleanWait_of_hazards_empty rfl

theorem cleanWait_emitHaltActive (codeVal : Nat) : CleanWait (emitHaltActive codeVal) :=
  cleanWait_of_all_pureAlu _ (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl)

theorem cleanWait_emitMovConst32Code (dst : Nat) (val : UInt32) :
    CleanWait (emitMovConst32Code dst val) := by
  unfold emitMovConst32Code
  split
  · exact cleanWait_of_all_pureAlu _ (by intro i hi; simp at hi; subst hi; rfl)
  · split
    · exact cleanWait_of_all_pureAlu _ (by intro i hi; simp at hi; subst hi; rfl)
    · split
      · exact cleanWait_of_all_pureAlu _ (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl)
      · exact cleanWait_of_all_pureAlu _ (by intro i hi; simp at hi; subst hi; rfl)

theorem cleanWait_emitLddw (dst : Reg) (imm : UInt64) : CleanWait (emitLddw dst imm) :=
  cleanWait_append (cleanWait_emitMovConst32Code _ _) (cleanWait_emitMovConst32Code _ _)

theorem cleanWait_emitLoadImm28 (b : UInt64) : CleanWait (emitLoadImm28 b) :=
  cleanWait_append (cleanWait_emitMovConst32Code _ _) (cleanWait_emitMovConst32Code _ _)

theorem cleanWait_emitCmp64ToVcc (c : JmpCond) (dLo sLo : Nat) :
    CleanWait (emitCmp64ToVcc c dLo sLo) := by
  cases c <;> apply cleanWait_of_all_pureAlu <;>
    (intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> rfl)

theorem cleanWait_emitAlu64Pair {ver : Version} {isImm : Bool} {op : AluOp}
    {dst : Reg} {sLo : Nat} {c : Code}
    (h : emitAlu64Pair ver isImm op dst sLo = some c) :
    CleanWait c := by
  cases op <;> simp only [emitAlu64Pair] at h
  all_goals try cases h
  all_goals try (
    split at h <;> injection h with h <;> subst h <;>
    apply cleanWait_of_all_pureAlu <;>
    (intro i hi; simp at hi; rcases hi with rfl | rfl | rfl | rfl <;> rfl)
  )
  all_goals (
    apply cleanWait_of_all_pureAlu
    intro i hi; simp at hi; try (rcases hi with rfl | rfl | rfl | rfl <;> rfl); try (subst hi; rfl)
  )

private theorem drain_vmcnt0_span (d : Nat) (n : Nat) :
    Pending.drain { regs := span (256 + d) n, stores := false } 0x3f70 = {} := by
  unfold Pending.drain
  have hvm : (bits 0x3f70 0 4 + 16 * bits 0x3f70 14 2 != 0) = false := by decide
  suffices ∀ l : List Nat, (∀ x ∈ l, x ≥ 256) →
      (l.filter fun r => if r ≥ 256 then bits 0x3f70 0 4 + 16 * bits 0x3f70 14 2 != 0 else bits 0x3f70 8 6 != 0) = [] by
    have hsp : ∀ x ∈ span (256 + d) n, x ≥ 256 := by
      intro x hx; simp [span] at hx; obtain ⟨a, _, rfl⟩ := hx; omega
    simp [this _ hsp]
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro hall
    have hx := hall x (List.mem_cons_self ..)
    have htail := ih (fun y hy => hall y (List.mem_cons_of_mem _ hy))
    rw [List.filter_cons, ite_eq_left hx, hvm]
    exact htail

theorem cleanWait_emitLdx {w : MemWidth} {dst src : Reg} {off : Int16} {orig : PtrOrigin} {c : Code}
    (h : emitLdx w dst src off orig = some c) :
    CleanWait c := by
  unfold emitLdx at h
  by_cases hmod : (off.toInt % 4 != 0) = true
  · simp [hmod] at h
  simp only [hmod, Bool.false_eq_true, ↓reduceIte] at h
  cases w <;> simp only at h
  · cases h
  · cases h
  · -- .b4
    cases orig <;> simp only at h
    · cases h
    · split at h; rotate_left; · cases h
      injection h with h; subst h
      apply cleanWait_of_hazards_empty
      simp [Code.ofList, hazards, Pending.issue, Inst.touches, drain_vmcnt0_span, guard, pure, bind, Option.bind]
    · split at h; rotate_left; · cases h
      injection h with h; subst h
      apply cleanWait_of_hazards_empty
      simp [Code.ofList, hazards, Pending.issue, Inst.touches, drain_vmcnt0_span, guard, pure, bind, Option.bind]
    · cases h
    · split at h; rotate_left; · cases h
      injection h with h; subst h
      apply cleanWait_of_hazards_empty
      simp [Code.ofList, hazards, Pending.issue, Inst.touches, drain_vmcnt0_span, guard, pure, bind, Option.bind]
  · -- .b8
    cases orig <;> simp only at h
    · cases h
    · split at h; rotate_left; · cases h
      injection h with h; subst h
      apply cleanWait_of_hazards_empty
      simp [Code.ofList, hazards, Pending.issue, Inst.touches, drain_vmcnt0_span, guard, pure, bind, Option.bind]
    · split at h; rotate_left; · cases h
      injection h with h; subst h
      apply cleanWait_of_hazards_empty
      simp [Code.ofList, hazards, Pending.issue, Inst.touches, drain_vmcnt0_span, guard, pure, bind, Option.bind]
    · cases h
    · split at h; rotate_left; · cases h
      injection h with h; subst h
      apply cleanWait_of_hazards_empty
      simp [Code.ofList, hazards, Pending.issue, Inst.touches, drain_vmcnt0_span, guard, pure, bind, Option.bind]

theorem cleanWait_emitStx {w : MemWidth} {dst src : Reg} {off : Int16} {orig : PtrOrigin} {c : Code}
    (h : emitStx w dst src off orig = some c) :
    CleanWait c := by
  unfold emitStx at h
  by_cases hmod : (off.toInt % 4 != 0) = true
  · simp [hmod] at h
  simp only [hmod, Bool.false_eq_true, ↓reduceIte] at h
  cases w <;> simp only at h
  · cases h
  · cases h
  · -- .b4
    cases orig <;> simp only at h
    · cases h
    · split at h; rotate_left; · cases h
      injection h with h; subst h
      exact cleanWait_of_hazards_empty rfl
    · split at h; rotate_left; · cases h
      injection h with h; subst h
      exact cleanWait_of_hazards_empty rfl
    · cases h
    · split at h; rotate_left; · cases h
      injection h with h; subst h
      exact cleanWait_of_hazards_empty rfl
  · -- .b8
    cases orig <;> simp only at h
    · cases h
    · split at h; rotate_left; · cases h
      injection h with h; subst h
      exact cleanWait_of_hazards_empty rfl
    · split at h; rotate_left; · cases h
      injection h with h; subst h
      exact cleanWait_of_hazards_empty rfl
    · cases h
    · split at h; rotate_left; · cases h
      injection h with h; subst h
      exact cleanWait_of_hazards_empty rfl

theorem compileDag_cleanWait (p : VerifiedProgram) :
    ∀ (fuel pc maskDepth : Nat) (env : PtrEnv) (c : Code),
      compileDag p fuel pc maskDepth env = some c →
      CleanWait c
  | 0, _, _, _, _, h => by simp [compileDag] at h
  | fuel + 1, pc, maskDepth, env, c, h => by
    unfold compileDag dagStep at h
    by_cases hpc : (pc < p.numSlots && pc < p.insns.size) = true; rotate_left
    · simp [hpc, guard, Alternative.failure, bind, Option.bind] at h
    simp only [hpc, guard, pure, ↓reduceIte, bind, Option.bind] at h
    cases hslot : p.insns[pc]! with
    | none => simp [hslot] at h
    | some insn =>
      simp only [hslot] at h
      cases insn with
      | exit =>
        injection h with h; subst h
        exact cleanWait_append cleanWait_emitChargeCu (cleanWait_emitHaltActive 0)
      | callSyscall _ =>
        injection h with h; subst h
        exact cleanWait_append cleanWait_emitChargeCu (cleanWait_emitHaltActive 7)
      | lddw dst imm =>
        by_cases hd : dst.toNat < 10; rotate_left
        · simp only [hd, Alternative.failure, ↓reduceIte] at h; cases h
        simp only [hd, ↓reduceIte] at h
        let orig' : PtrOrigin :=
          if imm == 0x400000000 then .inputBase
          else if imm == 0x200001000 then .stackTop
          else .other
        cases hr : compileDag p fuel (pc + 2) maskDepth (setPtrOrigin env dst orig') with
        | none => simp only [orig'] at hr; rw [hr] at h; cases h
        | some rest =>
          simp only [orig'] at hr; rw [hr] at h
          injection h with h; subst h
          exact cleanWait_append cleanWait_emitChargeCu
            (cleanWait_append (cleanWait_emitLddw dst imm) (compileDag_cleanWait p fuel _ _ _ rest hr))
      | alu64Reg op dst src =>
        by_cases hd : (dst.toNat < 10 && src.toNat ≤ 10) = true; rotate_left
        · simp only [hd, Alternative.failure] at h; cases h
        simp only [hd, ↓reduceIte] at h
        cases hb : emitAlu64Pair p.version false op dst (regLoVgpr src) with
        | none => rw [hb] at h; cases h
        | some body =>
          rw [hb] at h; dsimp only at h
          cases hr : compileDag p fuel (pc + 1) maskDepth (setPtrOrigin env dst (nextOriginAlu64Reg env op dst src)) with
          | none => rw [hr] at h; cases h
          | some rest =>
            rw [hr] at h; injection h with h; subst h
            exact cleanWait_append cleanWait_emitChargeCu
              (cleanWait_append (cleanWait_emitAlu64Pair hb) (compileDag_cleanWait p fuel _ _ _ rest hr))
      | alu64Imm op dst imm =>
        by_cases hd : dst.toNat < 10; rotate_left
        · simp only [hd, Alternative.failure, ↓reduceIte] at h; cases h
        simp only [hd, ↓reduceIte] at h
        cases hb : emitAlu64Pair p.version true op dst 28 with
        | none => rw [hb] at h; cases h
        | some body =>
          rw [hb] at h; dsimp only at h
          cases hr : compileDag p fuel (pc + 1) maskDepth (setPtrOrigin env dst (nextOriginAlu64Imm env op dst imm)) with
          | none => rw [hr] at h; cases h
          | some rest =>
            rw [hr] at h; injection h with h; subst h
            exact cleanWait_append cleanWait_emitChargeCu
              (cleanWait_append (cleanWait_emitLoadImm28 _)
                (cleanWait_append (cleanWait_emitAlu64Pair hb) (compileDag_cleanWait p fuel _ _ _ rest hr)))
      | ldx w dst src off =>
        by_cases hd : (dst.toNat < 10 && src.toNat ≤ 10) = true; rotate_left
        · simp only [hd, Alternative.failure] at h; cases h
        simp only [hd, ↓reduceIte] at h
        cases hb : emitLdx w dst src off (env src) with
        | none => rw [hb] at h; cases h
        | some body =>
          rw [hb] at h; dsimp only at h
          cases hr : compileDag p fuel (pc + 1) maskDepth (setPtrOrigin env dst .other) with
          | none => rw [hr] at h; cases h
          | some rest =>
            rw [hr] at h; injection h with h; subst h
            exact cleanWait_append cleanWait_emitChargeCu
              (cleanWait_append (cleanWait_emitLdx hb) (compileDag_cleanWait p fuel _ _ _ rest hr))
      | stx w dst src off =>
        by_cases hd : (dst.toNat ≤ 10 && src.toNat ≤ 10) = true; rotate_left
        · simp only [hd, Alternative.failure] at h; cases h
        simp only [hd, ↓reduceIte] at h
        cases hb : emitStx w dst src off (env dst) with
        | none => rw [hb] at h; cases h
        | some body =>
          rw [hb] at h; dsimp only at h
          cases hr : compileDag p fuel (pc + 1) maskDepth env with
          | none => rw [hr] at h; cases h
          | some rest =>
            rw [hr] at h; injection h with h; subst h
            exact cleanWait_append cleanWait_emitChargeCu
              (cleanWait_append (cleanWait_emitStx hb) (compileDag_cleanWait p fuel _ _ _ rest hr))
      | ja off =>
        by_cases hd : 0 ≤ off.toInt; rotate_left
        · simp only [hd, Alternative.failure, ↓reduceIte] at h; cases h
        simp only [hd, ↓reduceIte] at h
        cases hr : compileDag p fuel (jumpTargetPc pc off) maskDepth env with
        | none => rw [hr] at h; cases h
        | some rest =>
          rw [hr] at h; injection h with h; subst h
          exact cleanWait_append cleanWait_emitChargeCu (compileDag_cleanWait p fuel _ _ _ rest hr)
      | jcc64Reg cond dst src off =>
        by_cases hd : (dst.toNat ≤ 10 && src.toNat ≤ 10 && 0 ≤ off.toInt && maskDepth < 48) = true; rotate_left
        · simp only [hd, Alternative.failure] at h; cases h
        simp only [hd, ↓reduceIte] at h
        cases ht : compileDag p fuel (jumpTargetPc pc off) (maskDepth + 1) env with
        | none => rw [ht] at h; cases h
        | some takenCode =>
          rw [ht] at h; dsimp only at h
          cases hf : compileDag p fuel (pc + 1) (maskDepth + 1) env with
          | none => rw [hf] at h; cases h
          | some fallCode =>
            rw [hf] at h; injection h with h; subst h
            have hcwT := compileDag_cleanWait p fuel _ _ _ takenCode ht
            have hcwF := compileDag_cleanWait p fuel _ _ _ fallCode hf
            have hsplit : CleanWait
                (.next (.slogic .andn2 (6 + 2 * maskDepth) 126 106 true)
                  (.next (.slogic .band 126 126 106 true)
                    (.skip .execz takenCode
                      (.next (.smov 126 (6 + 2 * maskDepth) true)
                        (.skip .execz fallCode .stop))))) := by
              change CleanWait ((Code.ofList [.slogic .andn2 (6 + 2 * maskDepth) 126 106 true,
                .slogic .band 126 126 106 true]).append
                (.skip .execz takenCode
                  ((Code.ofList [.smov 126 (6 + 2 * maskDepth) true]).append (.skip .execz fallCode .stop))))
              apply cleanWait_append (cleanWait_of_all_pureAlu _ (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl))
              apply cleanWait_skip hcwT
              apply cleanWait_append (cleanWait_of_all_pureAlu _ (by intro i hi; simp at hi; subst hi; rfl))
              exact cleanWait_skip hcwF cleanWait_stop
            exact cleanWait_append cleanWait_emitChargeCu
              (cleanWait_append (cleanWait_emitCmp64ToVcc cond _ _) hsplit)
      | jcc64Imm cond dst off imm =>
        by_cases hd : (dst.toNat ≤ 10 && 0 ≤ off.toInt && maskDepth < 48) = true; rotate_left
        · simp only [hd, Alternative.failure] at h; cases h
        simp only [hd, ↓reduceIte] at h
        cases ht : compileDag p fuel (jumpTargetPc pc off) (maskDepth + 1) env with
        | none => rw [ht] at h; cases h
        | some takenCode =>
          rw [ht] at h; dsimp only at h
          cases hf : compileDag p fuel (pc + 1) (maskDepth + 1) env with
          | none => rw [hf] at h; cases h
          | some fallCode =>
            rw [hf] at h; injection h with h; subst h
            have hcwT := compileDag_cleanWait p fuel _ _ _ takenCode ht
            have hcwF := compileDag_cleanWait p fuel _ _ _ fallCode hf
            have hsplit : CleanWait
                (.next (.slogic .andn2 (6 + 2 * maskDepth) 126 106 true)
                  (.next (.slogic .band 126 126 106 true)
                    (.skip .execz takenCode
                      (.next (.smov 126 (6 + 2 * maskDepth) true)
                        (.skip .execz fallCode .stop))))) := by
              change CleanWait ((Code.ofList [.slogic .andn2 (6 + 2 * maskDepth) 126 106 true,
                .slogic .band 126 126 106 true]).append
                (.skip .execz takenCode
                  ((Code.ofList [.smov 126 (6 + 2 * maskDepth) true]).append (.skip .execz fallCode .stop))))
              apply cleanWait_append (cleanWait_of_all_pureAlu _ (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl))
              apply cleanWait_skip hcwT
              apply cleanWait_append (cleanWait_of_all_pureAlu _ (by intro i hi; simp at hi; subst hi; rfl))
              exact cleanWait_skip hcwF cleanWait_stop
            exact cleanWait_append cleanWait_emitChargeCu
              (cleanWait_append (cleanWait_emitLoadImm28 _)
                (cleanWait_append (cleanWait_emitCmp64ToVcc cond _ _) hsplit))
      | _ => simp at h

/-- **Universal Binary Round-Trip, `Waitcnt` Safety, and Multi-Wave Async Queue Hazard Freedom**:
    For *every* verified sBPF program `p : VerifiedProgram` compiled by `compileSbpfToRdna2`:
    1. The emitted raw `gfx1031` dwords decode back to a unique structured `Code` AST,
    2. `checkWaitcnt code = true` holds universally (no per-contract runtime checker needed),
    3. Under *every* legal hardware asynchronous queue completion schedule (`runAsyncTrace`),
       wave execution never faults on any `vmQueue`/`lgkmQueue`/`vsQueue` hazard and computes
       the exact synchronous architectural state, and
    4. Under *every* interleaved multi-wave concurrent schedule (`runMultiWaveSchedule`),
       no wave ever triggers an asynchronous queue hazard fault (`AsyncHazard`). -/
theorem compileSbpfToRdna2_async_safe (p : VerifiedProgram) (cfg : Rdna2AbiLayout)
    (words : Array UInt32)
    (hcomp : compileSbpfToRdna2 p cfg = .ok words) :
    ∃ code,
      compileSbpfToRdna2Code p = .ok code ∧
      decode words.toList = some code ∧
      checkWaitcnt code = true ∧
      (∀ (vram : Vram) (initRegs : ArchRegs) (trace : List WaveAction)
         {res : Except AsyncHazard (List Code × AsyncWaveState)},
        runAsyncTrace vram [code] (AsyncWaveState.init initRegs) trace = some res →
        (∀ haz, res ≠ .error haz) ∧
        (∀ finalAsync, res = .ok ([], finalAsync) →
          let syncOut := syncRunCode vram code (SyncWaveState.init initRegs)
          finalAsync.queuesEmpty = true ∧
          finalAsync.regs = syncOut.regs ∧
          finalAsync.gl0Dirty = syncOut.gl0Dirty ∧
          finalAsync.log = syncOut.log)) ∧
      (∀ {numWaves : Nat} (vram : Vram) (waveInit : Fin numWaves → ArchRegs)
         (sched : List (ConcurrentEvent numWaves))
         {res : Except (Fin numWaves × AsyncHazard) (MultiWaveState numWaves)},
        runMultiWaveSchedule (MultiWaveState.init numWaves vram code waveInit) sched = some res →
        ∀ w haz, res ≠ .error (w, haz)) := by
  unfold compileSbpfToRdna2 at hcomp
  cases hcode : compileSbpfToRdna2Code p with
  | error e => simp [hcode, bind, Except.bind] at hcomp
  | ok code =>
    simp only [hcode, bind, Except.bind] at hcomp
    cases henc : encodeCode code with
    | none => simp [henc] at hcomp
    | some wlist =>
      simp only [henc, Except.ok.injEq] at hcomp
      subst hcomp
      have hdec : decode wlist.toArray.toList = some code := by
        simpa using decode_encodeCode henc
      have hcw : CleanWait code := by
        unfold compileSbpfToRdna2Code at hcode
        split at hcode; · cases hcode
        split at hcode; · cases hcode
        cases hdag : compileDag p p.numSlots p.entryPc 0 initPtrOrigins with
        | none => simp [hdag] at hcode
        | some body =>
          simp only [hdag, Except.ok.injEq] at hcode
          subst hcode
          exact cleanWait_append cleanWait_emitPrologue
            (cleanWait_append (compileDag_cleanWait p _ _ _ _ body hdag) cleanWait_emitEpilogue)
      have hwait : checkWaitcnt code = true := checkWaitcnt_of_cleanWait hcw
      refine ⟨code, rfl, hdec, hwait, ?_, ?_⟩
      · intro vram initRegs trace res hrun
        exact asyncWave_eq_syncWave_of_waitcnt vram code initRegs trace hwait hrun
      · intro numWaves vram waveInit sched res hrun
        exact multiWave_no_async_hazard vram code waveInit sched hwait hrun

#trjitt_verify_axioms lanes_disjoint_of_valid
#trjitt_verify_axioms ro_disjoint_of_valid
#trjitt_verify_axioms bytesMatchDwords_packDwordsLE
#trjitt_verify_axioms compileSbpfToRdna2_async_safe

/-! ## 5. End-to-End Multi-Wave `Sbpf.runFuel` Value Simulation (`compileSbpfToRdna2_sound`) -/

/-- Command Processor wave launch configuration for workgroup `w : Fin numWaves`. -/
def waveLaunchCfg (cfg : Rdna2AbiLayout) {numWaves : Nat} (w : Fin numWaves) : CpLaunchConfig :=
  { userData := [0, 0, cfg.descriptorSetLo], tgidX := w.val.toUInt32, activeLanes := 64 }

/-- Architectural launch registers for every wave `w : Fin numWaves` with universally quantified
    hardware `Scratch` registers `raw w`. -/
def waveLaunchRegs (cfg : Rdna2AbiLayout) {numWaves : Nat}
    (raw : Fin numWaves → Scratch) (w : Fin numWaves) : ArchRegs :=
  initArchRegs (waveLaunchCfg cfg w) (raw w)

/-- Precondition stating that descriptor set 0 in `vram` holds the 128-bit `V#` raw buffer
    descriptor covering `numWaves * 64` 256-byte lane rows at `cfg.arenaBaseVa`. -/
def DescriptorTableHolds (cfg : Rdna2AbiLayout) (numWaves : Nat) (vram : Vram) : Prop :=
  ∀ j : Fin 4,
    vram ((join64 cfg.descriptorSetLo 0xffff8000 + (4 * j.val).toUInt64) >>> 2) =
      encodeVSharpRaw cfg.arenaBaseVa (UInt32.ofNat (numWaves * 64 * 256)) j

/-- Decoded `V#` raw buffer descriptor loaded into `s[0:3]` by `emitPrologue`. -/
def arenaVSharp (cfg : Rdna2AbiLayout) (numWaves : Nat) : VSharpRawDesc :=
  { baseAddr := cfg.arenaBaseVa
    stride := 0
    numRecords := UInt32.ofNat (numWaves * 64 * 256)
    oobSelect := OOB_SELECT_RAW }

/-- Structural invariant maintained across the entire wave execution after `emitPrologue`. -/
structure WaveStructInv (cfg : Rdna2AbiLayout) {numWaves : Nat}
    (w : Fin numWaves) (s : SyncWaveState) : Prop where
  err_none  : s.regs.err = none
  sgpr_desc : ∀ j : Fin 4,
                s.regs.sgpr j.val =
                  encodeVSharpRaw cfg.arenaBaseVa (UInt32.ofNat (numWaves * 64 * 256)) j
  v0_eq     : s.regs.vgpr 0 = fun i => (laneRowByteOff w i).toUInt32
  mask4_eq  : s.regs.mask 4 = fun _ => true
  writes_ok : ∀ a ∈ s.log.writes, ∃ i : Lane, laneWriteFootprint cfg w i a
  reads_ok  : ∀ a ∈ s.log.reads,
                (∃ i : Lane, laneWriteFootprint cfg w i a) ∨ sharedReadOnly cfg a

/-- Relational coupling between active Wave64 lane `i` in `s : SyncWaveState` and a live sBPF
    interpreter state `vm : VmState` at `(pc, env)`. -/
structure LaneLiveRel (cfg : Rdna2AbiLayout) {numWaves : Nat}
    (w : Fin numWaves) (vram : Vram) (s : SyncWaveState) (i : Lane)
    (pc : Nat) (env : PtrEnv) (vm : VmState) : Prop where
  pc_eq      : vm.pc = pc
  regs_size  : vm.regs.size = 11
  frames_nil : vm.frames = #[]
  reg_eq     : ∀ r : Reg, r.toNat ≤ 10 →
                 join64 (s.regs.vgpr (regLoVgpr r) i) (s.regs.vgpr (regHiVgpr r) i) = vm.getReg r
  origin_ok  : ∀ r : Reg, r.toNat ≤ 10 → (env r).denotes (vm.getReg r)
  cu_eq      : join64 (s.regs.vgpr 24 i) (s.regs.vgpr 25 i) = vm.cu.toUInt64
  rodata_eq  : vm.mem.rodata = ⟨0, .empty, false⟩
  heap_eq    : vm.mem.heap = ⟨0x300000000, .empty, true⟩
  ext_empty  : vm.mem.extRegions = #[]
  stack_meta : vm.mem.stack.vaddr = 0x200000f80 ∧ vm.mem.stack.writable = true
  input_meta : vm.mem.input.vaddr = 0x400000000 ∧ vm.mem.input.writable = true
  stack_mem  : BytesMatchDwords 32 vm.mem.stack.data
                 (fun k => gl0Read vram s.gl0Dirty (laneRowDwordBase cfg w i + (16 + k).toUInt64))
  input_mem  : BytesMatchDwords 16 vm.mem.input.data
                 (fun k => gl0Read vram s.gl0Dirty (laneRowDwordBase cfg w i + k.toUInt64))

/-- Relational coupling between halted Wave64 lane `i` in `s : SyncWaveState` and a halted sBPF
    interpreter outcome `(exitCode, finalVm)`. -/
structure LaneHaltedRel (cfg : Rdna2AbiLayout) {numWaves : Nat}
    (w : Fin numWaves) (vram : Vram) (s : SyncWaveState) (i : Lane)
    (exitCode : ExitCode) (finalVm : VmState) : Prop where
  input_mem : BytesMatchDwords 16 finalVm.mem.input.data
                (fun k => gl0Read vram s.gl0Dirty (laneRowDwordBase cfg w i + k.toUInt64))
  r0_eq     : join64 (s.regs.vgpr 2 i) (s.regs.vgpr 3 i) = finalVm.getReg 0
  cu_eq     : join64 (s.regs.vgpr 24 i) (s.regs.vgpr 25 i) = finalVm.cu.toUInt64
  code_eq   : s.regs.vgpr 26 i = exitCode.toUInt32

/-- Frame agreement on lane `i`'s guest VGPRs (`v0..v27`) and 64-dword memory row. -/
def LaneFrameEq (cfg : Rdna2AbiLayout) {numWaves : Nat}
    (w : Fin numWaves) (vram : Vram) (s1 s2 : SyncWaveState) (i : Lane) : Prop :=
  (∀ r < 28, s2.regs.vgpr r i = s1.regs.vgpr r i) ∧
  (∀ k < 64,
    gl0Read vram s2.gl0Dirty (laneRowDwordBase cfg w i + k.toUInt64) =
    gl0Read vram s1.gl0Dirty (laneRowDwordBase cfg w i + k.toUInt64))

theorem LaneFrameEq.refl (cfg : Rdna2AbiLayout) {numWaves : Nat}
    (w : Fin numWaves) (vram : Vram) (s : SyncWaveState) (i : Lane) :
    LaneFrameEq cfg w vram s s i :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem LaneFrameEq.trans {cfg : Rdna2AbiLayout} {numWaves : Nat}
    {w : Fin numWaves} {vram : Vram} {s1 s2 s3 : SyncWaveState} {i : Lane}
    (h12 : LaneFrameEq cfg w vram s1 s2 i) (h23 : LaneFrameEq cfg w vram s2 s3 i) :
    LaneFrameEq cfg w vram s1 s3 i :=
  ⟨fun r hr => (h23.1 r hr).trans (h12.1 r hr),
   fun k hk => (h23.2 k hk).trans (h12.2 k hk)⟩

theorem BytesMatchDwords.congr_fun {n : Nat} {b : ByteArray} {f1 f2 : Nat → UInt32}
    (hm : BytesMatchDwords n b f1) (heq : ∀ k < n, f1 k = f2 k) :
    BytesMatchDwords n b f2 :=
  ⟨hm.size_eq, fun k hk => (hm.dword_eq k hk).trans (heq k hk)⟩

theorem LaneLiveRel.congr_frame {cfg : Rdna2AbiLayout} {numWaves : Nat}
    {w : Fin numWaves} {vram : Vram} {s1 s2 : SyncWaveState} {i : Lane}
    {pc : Nat} {env : PtrEnv} {vm : VmState}
    (hrel : LaneLiveRel cfg w vram s1 i pc env vm)
    (hfr : LaneFrameEq cfg w vram s1 s2 i) :
    LaneLiveRel cfg w vram s2 i pc env vm where
  pc_eq      := hrel.pc_eq
  regs_size  := hrel.regs_size
  frames_nil := hrel.frames_nil
  reg_eq     := fun r hr => by
    have hlo : regLoVgpr r < 28 := by unfold regLoVgpr; omega
    have hhi : regHiVgpr r < 28 := by unfold regHiVgpr; omega
    rw [hfr.1 _ hlo, hfr.1 _ hhi]; exact hrel.reg_eq r hr
  origin_ok  := hrel.origin_ok
  cu_eq      := by rw [hfr.1 24 (by omega), hfr.1 25 (by omega)]; exact hrel.cu_eq
  rodata_eq  := hrel.rodata_eq
  heap_eq    := hrel.heap_eq
  ext_empty  := hrel.ext_empty
  stack_meta := hrel.stack_meta
  input_meta := hrel.input_meta
  stack_mem  := hrel.stack_mem.congr_fun (fun k hk => (hfr.2 (16 + k) (by omega)).symm)
  input_mem  := hrel.input_mem.congr_fun (fun k hk => (hfr.2 k (by omega)).symm)

theorem LaneHaltedRel.congr_frame {cfg : Rdna2AbiLayout} {numWaves : Nat}
    {w : Fin numWaves} {vram : Vram} {s1 s2 : SyncWaveState} {i : Lane}
    {exitCode : ExitCode} {finalVm : VmState}
    (hrel : LaneHaltedRel cfg w vram s1 i exitCode finalVm)
    (hfr : LaneFrameEq cfg w vram s1 s2 i) :
    LaneHaltedRel cfg w vram s2 i exitCode finalVm where
  input_mem := hrel.input_mem.congr_fun (fun k hk => (hfr.2 k (by omega)).symm)
  r0_eq     := by rw [hfr.1 2 (by omega), hfr.1 3 (by omega)]; exact hrel.r0_eq
  cu_eq     := by rw [hfr.1 24 (by omega), hfr.1 25 (by omega)]; exact hrel.cu_eq
  code_eq   := by rw [hfr.1 26 (by omega)]; exact hrel.code_eq

/-! ### 5.1 Memory, `V#` Resolution, and Buffer Load/Store Helpers -/

theorem lane_dword_inj (cfg : Rdna2AbiLayout) {numWaves : Nat}
    (hv : cfg.validForWaves numWaves = true) (w : Fin numWaves)
    {i₁ i₂ : Lane} {k₁ k₂ : Nat} (hk₁ : k₁ < 64) (hk₂ : k₂ < 64)
    (heq : laneRowDwordBase cfg w i₁ + k₁.toUInt64 = laneRowDwordBase cfg w i₂ + k₂.toUInt64) :
    i₁ = i₂ ∧ k₁ = k₂ := by
  by_cases hi : i₁ = i₂
  · subst hi
    refine ⟨rfl, ?_⟩
    have hb := laneRowDwordBase_toNat cfg w i₁ hv
    simp only [Rdna2AbiLayout.validForWaves, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
    have hwLt := w.isLt; have hiLt := i₁.isLt
    have usize : UInt64.size = 18446744073709551616 := rfl
    have hNat := congrArg UInt64.toNat heq
    simp only [UInt64.toNat_add, hb, Nat.toUInt64] at hNat
    rw [toNat_u64_of_lt (by omega), toNat_u64_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hNat
    omega
  · exfalso
    exact lanes_disjoint_of_valid cfg hv w i₁ w i₂ _
      (fun h => hi (Prod.mk.inj h).2) ⟨k₁, hk₁, rfl⟩ ⟨k₂, hk₂, heq⟩

theorem decodeVSharp_of_structInv {cfg : Rdna2AbiLayout} {numWaves : Nat}
    {w : Fin numWaves} {s : SyncWaveState}
    (hv : cfg.validForWaves numWaves = true)
    (hinv : WaveStructInv cfg w s) :
    decodeVSharp (s.regs.sgpr 0) (s.regs.sgpr 1) (s.regs.sgpr 2) (s.regs.sgpr 3) =
      arenaVSharp cfg numWaves := by
  simp only [Rdna2AbiLayout.validForWaves, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  rw [hinv.sgpr_desc ⟨0, by omega⟩, hinv.sgpr_desc ⟨1, by omega⟩,
      hinv.sgpr_desc ⟨2, by omega⟩, hinv.sgpr_desc ⟨3, by omega⟩]
  exact decodeVSharp_encodeVSharpRaw cfg.arenaBaseVa (UInt32.ofNat (numWaves * 64 * 256)) (by omega)

theorem arenaVSharp_resolve_lane (cfg : Rdna2AbiLayout) {numWaves : Nat}
    (hv : cfg.validForWaves numWaves = true) (w : Fin numWaves) (i : Lane)
    {k : Nat} (hk : k < 64) :
    (arenaVSharp cfg numWaves).resolveRawDword ((laneRowByteOff w i + 4 * k).toUInt64) =
      .ok (some (laneRowDwordBase cfg w i + k.toUInt64)) := by
  have hb := laneRowDwordBase_toNat cfg w i hv
  simp only [Rdna2AbiLayout.validForWaves, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  have hwLt := w.isLt; have hiLt := i.isLt
  have usize : UInt64.size = 18446744073709551616 := rfl
  have u32size : UInt32.size = 4294967296 := rfl
  unfold VSharpRawDesc.resolveRawDword arenaVSharp VSharpRawDesc.isValidRaw laneRowByteOff
  have hboffNat : (((w.val * 64 + i.val) * 256 + 4 * k).toUInt64).toNat =
      (w.val * 64 + i.val) * 256 + 4 * k := by
    simp only [Nat.toUInt64]; exact toNat_u64_of_lt (by omega)
  have hrecNat : (UInt32.ofNat (numWaves * 64 * 256)).toNat = numWaves * 64 * 256 := by
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hpow48 : (2 : Nat) ^ 48 = 281474976710656 := rfl
  have hval : (!(decide (0 = 0) && decide (OOB_SELECT_RAW = OOB_SELECT_RAW) &&
      (cfg.arenaBaseVa.toNat % 4 == 0) && decide (cfg.arenaBaseVa.toNat < 2 ^ 48)) ||
      ((((w.val * 64 + i.val) * 256 + 4 * k).toUInt64).toNat % 4 != 0)) = false := by
    rw [hboffNat]; simp [hv, show cfg.arenaBaseVa.toNat < 281474976710656 by omega,
      show ((w.val * 64 + i.val) * 256 + 4 * k) % 4 = 0 by omega]
  have hin : (((w.val * 64 + i.val) * 256 + 4 * k).toUInt64).toNat + 4 ≤
      (UInt32.ofNat (numWaves * 64 * 256)).toNat := by
    rw [hboffNat, hrecNat]; omega
  change (if (!((arenaVSharp cfg numWaves).isValidRaw) ||
      ((((w.val * 64 + i.val) * 256 + 4 * k).toUInt64).toNat % 4 != 0)) then _
    else if (((w.val * 64 + i.val) * 256 + 4 * k).toUInt64).toNat + 4 ≤
        (UInt32.ofNat (numWaves * 64 * 256)).toNat then _ else _) = _
  have hisv : (arenaVSharp cfg numWaves).isValidRaw = true := by
    simp [arenaVSharp, VSharpRawDesc.isValidRaw, hv, show cfg.arenaBaseVa.toNat < 281474976710656 by omega]
  have halign : ((((w.val * 64 + i.val) * 256 + 4 * k).toUInt64).toNat % 4 != 0) = false := by
    rw [hboffNat]; simp [show ((w.val * 64 + i.val) * 256 + 4 * k) % 4 = 0 by omega]
  simp only [hisv, Bool.not_true, halign, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    hin, Except.ok.injEq, Option.some.injEq]
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    show (2 : UInt64).toNat % 64 = 2 from rfl, UInt64.toNat_add, hb, hboffNat, Nat.toUInt64]
  rw [toNat_u64_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem gl0Read_gl0WriteBatch_miss (vram : Vram) (wrs : List (UInt64 × UInt32))
    (dirty : Gl0Dirty) (addr : UInt64)
    (hmiss : ∀ kv ∈ wrs, kv.1 ≠ addr) :
    gl0Read vram (gl0WriteBatch wrs dirty) addr = gl0Read vram dirty addr := by
  induction wrs generalizing dirty with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    have hkne : (k == addr) = false := beq_false_of_ne (hmiss (k, v) (List.mem_cons_self ..))
    unfold gl0WriteBatch at ih ⊢
    dsimp only [List.foldl]
    rw [ih ((k, v) :: dirty) (fun x hx => hmiss x (List.mem_cons_of_mem _ hx))]
    simp [gl0Read, hkne]

theorem gl0Read_gl0WriteBatch_hit (vram : Vram) (wrs : List (UInt64 × UInt32))
    (dirty : Gl0Dirty) (addr : UInt64) (val : UInt32)
    (hmem : (addr, val) ∈ wrs)
    (huni : ∀ kv ∈ wrs, kv.1 = addr → kv.2 = val) :
    gl0Read vram (gl0WriteBatch wrs dirty) addr = val := by
  induction wrs generalizing dirty with
  | nil => cases hmem
  | cons kv rest ih =>
    unfold gl0WriteBatch at ih ⊢
    dsimp only [List.foldl]
    by_cases hrest : (addr, val) ∈ rest
    · exact ih (kv :: dirty) hrest (fun x hx => huni x (List.mem_cons_of_mem _ hx))
    · rcases List.mem_cons.mp hmem with rfl | htail
      · have hmiss : ∀ x ∈ rest, x.1 ≠ addr := by
          intro x hx hxa
          rcases x with ⟨xk, xv⟩
          dsimp only at hxa
          have hxv : xv = val := huni (xk, xv) (List.mem_cons_of_mem _ hx) hxa
          subst hxa hxv
          exact hrest hx
        have hm := gl0Read_gl0WriteBatch_miss vram rest ((addr, val) :: dirty) addr hmiss
        unfold gl0WriteBatch at hm
        rw [hm]
        simp [gl0Read]
      · exact False.elim (hrest htail)

private theorem evalBufferLoadLanes_lane_ok (vram : Vram) (dirty : Gl0Dirty)
    (cfg : Rdna2AbiLayout) {numWaves : Nat} (hv : cfg.validForWaves numWaves = true)
    (w : Fin numWaves) (exec : Lane → Bool) (vaddr : Lane → UInt32) (compOff : Nat)
    (k : Lane → Nat)
    (hk : ∀ i : Lane, exec i = true →
      k i < 64 ∧ (vaddr i).toUInt64 + (0 : UInt32).toUInt64 + compOff.toUInt64 =
        (laneRowByteOff w i + 4 * k i).toUInt64) :
    ∀ ls : List Lane,
      ∃ fn rds,
        evalBufferLoadLanes vram dirty (arenaVSharp cfg numWaves) exec vaddr 0 compOff ls =
          .ok (fn, rds) ∧
        (∀ l ∈ ls, exec l = true →
          fn l = gl0Read vram dirty (laneRowDwordBase cfg w l + (k l).toUInt64)) ∧
        (∀ a ∈ rds, ∃ i : Lane, laneWriteFootprint cfg w i a) := by
  intro ls
  induction ls with
  | nil =>
    exact ⟨fun _ => 0, [], rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | cons i is ih =>
    obtain ⟨restFn, restRds, hrest, hfn, hrds⟩ := ih
    unfold evalBufferLoadLanes
    rw [hrest]
    dsimp only [bind, Except.bind]
    by_cases hex : exec i = true
    · obtain ⟨hki, hoff⟩ := hk i hex
      simp only [hex, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hoff,
        arenaVSharp_resolve_lane cfg hv w i hki]
      refine ⟨_, _, rfl, ?_, ?_⟩
      · intro l hl hlex
        by_cases hli : l == i
        · have heq := beq_iff_eq.mp hli; subst heq; simp
        · simp only [hli, Bool.false_eq_true, ↓reduceIte]
          rcases List.mem_cons.mp hl with rfl | hmem
          · simp at hli
          · exact hfn l hmem hlex
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact ⟨i, k i, hki, rfl⟩
        · exact hrds a hmem
    · have hexf : exec i = false := Bool.eq_false_iff.mpr hex
      simp only [hexf, Bool.not_false, ↓reduceIte]
      refine ⟨restFn, restRds, rfl, ?_, hrds⟩
      intro l hl hlex
      rcases List.mem_cons.mp hl with rfl | hmem
      · rw [hexf] at hlex; cases hlex
      · exact hfn l hmem hlex

private theorem evalBufferStoreLanes_lane_ok
    (cfg : Rdna2AbiLayout) {numWaves : Nat} (hv : cfg.validForWaves numWaves = true)
    (w : Fin numWaves) (exec : Lane → Bool) (vaddr vsrc : Lane → UInt32) (compOff : Nat)
    (k : Lane → Nat)
    (hk : ∀ i : Lane, exec i = true →
      k i < 64 ∧ (vaddr i).toUInt64 + (0 : UInt32).toUInt64 + compOff.toUInt64 =
        (laneRowByteOff w i + 4 * k i).toUInt64) :
    ∀ ls : List Lane,
      ∃ wrs,
        evalBufferStoreLanes (arenaVSharp cfg numWaves) exec vaddr vsrc 0 compOff ls = .ok wrs ∧
        (∀ i ∈ ls, exec i = true →
          (laneRowDwordBase cfg w i + (k i).toUInt64, vsrc i) ∈ wrs) ∧
        (∀ kv ∈ wrs, ∃ i : Lane,
          exec i = true ∧ kv.1 = laneRowDwordBase cfg w i + (k i).toUInt64 ∧ kv.2 = vsrc i) := by
  intro ls
  induction ls with
  | nil =>
    exact ⟨[], rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | cons i is ih =>
    obtain ⟨restWrs, hrest, hmem, hall⟩ := ih
    unfold evalBufferStoreLanes
    rw [hrest]
    dsimp only [bind, Except.bind]
    by_cases hex : exec i = true
    · obtain ⟨hki, hoff⟩ := hk i hex
      simp only [hex, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hoff,
        arenaVSharp_resolve_lane cfg hv w i hki]
      refine ⟨_, rfl, ?_, ?_⟩
      · intro l hl hlex
        rcases List.mem_cons.mp hl with rfl | htail
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hmem l htail hlex)
      · intro kv hkv
        rcases List.mem_cons.mp hkv with rfl | htail
        · exact ⟨i, hex, rfl, rfl⟩
        · exact hall kv htail
    · have hexf : exec i = false := Bool.eq_false_iff.mpr hex
      simp only [hexf, Bool.not_false, ↓reduceIte]
      refine ⟨restWrs, rfl, ?_, hall⟩
      intro l hl hlex
      rcases List.mem_cons.mp hl with rfl | htail
      · rw [hexf] at hlex; cases hlex
      · exact hmem l htail hlex

theorem syncStepInst_buffer_load1 (vram : Vram) (cfg : Rdna2AbiLayout) {numWaves : Nat}
    (hv : cfg.validForWaves numWaves = true) (w : Fin numWaves) (s : SyncWaveState)
    (d a off : Nat) (k : Lane → Nat)
    (hinv : WaveStructInv cfg w s)
    (hbounds : d > 0 ∧ d + 1 ≤ 256 ∧ a < 256 ∧ off % 4 = 0)
    (hk : ∀ i : Lane, s.regs.mask 126 i = true →
      k i < 64 ∧ (s.regs.vgpr a i).toUInt64 + (0 : UInt32).toUInt64 + off.toUInt64 =
        (laneRowByteOff w i + 4 * k i).toUInt64) :
    let s' := syncStepInst vram (.buffer false 1 d a 0 128 off) s
    WaveStructInv cfg w s' ∧
    s'.gl0Dirty = s.gl0Dirty ∧
    s'.regs.mask = s.regs.mask ∧
    (∀ r, r ≠ d → s'.regs.vgpr r = s.regs.vgpr r) ∧
    (∀ i : Lane, s.regs.mask 126 i = false → s'.regs.vgpr d i = s.regs.vgpr d i) ∧
    (∀ i : Lane, s.regs.mask 126 i = true →
      s'.regs.vgpr d i = gl0Read vram s.gl0Dirty (laneRowDwordBase cfg w i + (k i).toUInt64)) := by
  obtain ⟨fn0, rds0, hln0, hfn0, hrds0⟩ :=
    evalBufferLoadLanes_lane_ok vram s.gl0Dirty cfg hv w (s.regs.mask 126) (s.regs.vgpr a)
      (off + 4 * 0) k (by simpa using hk) (List.finRange 64)
  have hev : evalBufferLoad vram s.gl0Dirty s.regs (arenaVSharp cfg numWaves) 1 d a 0 off =
      .ok ([fn0], rds0) := by
    unfold evalBufferLoad evalBufferLoad.loop
    rw [hln0]; simp [bind, Except.bind, evalBufferLoad.loop]
  have hcond : (0 < 1 && 0 ≤ 100 && 0 % 4 == 0 && validScalarOp 128 &&
      decide (d + 1 ≤ 256) && decide (a < 256)) = true := by
    simp [validScalarOp, hbounds.2.1, hbounds.2.2.1]
  have hsoff : readSrc32 s.regs 128 ⟨0, by decide⟩ = 0 := rfl
  have hcore : evalInstCore vram s.gl0Dirty s.regs (.buffer false 1 d a 0 128 off) =
      .vmemLoad d (s.regs.mask 126) [fn0] rds0 := by
    unfold evalInstCore
    change (if (0 < 1 && 0 ≤ 100 && 0 % 4 == 0 && validScalarOp 128 &&
        decide (d + 1 ≤ 256) && decide (a < 256)) then _ else _) = _
    rw [hcond]; simp only [↓reduceIte, Bool.false_eq_true]
    rw [decodeVSharp_of_structInv hv hinv, hsoff, hev]
  intro s'
  have hs' : s' = { s with
      regs := setVgprMasked s.regs d (s.regs.mask 126) fn0
      log := { s.log with reads := s.log.reads ++ rds0 } } := by
    dsimp only [s', syncStepInst]
    rw [hinv.err_none]; dsimp only [Option.isSome]
    rw [hcore]; rfl
  rw [hs']
  have hd0 : 0 ≠ d := by omega
  refine ⟨?_, rfl, rfl, ?_, ?_, ?_⟩
  · refine ⟨hinv.err_none, hinv.sgpr_desc, ?_, hinv.mask4_eq, hinv.writes_ok, ?_⟩
    · funext i; simp [setVgprMasked, hd0, hinv.v0_eq]
    · intro addr haddr
      rcases List.mem_append.mp haddr with hold | hnew
      · exact hinv.reads_ok addr hold
      · exact Or.inl (hrds0 addr hnew)
  · intro r hr; funext i; simp [setVgprMasked, hr]
  · intro i hi; simp [setVgprMasked, hi]
  · intro i hi; simp [setVgprMasked, hi, hfn0 i (List.mem_finRange i) hi]

theorem syncStepInst_buffer_load2 (vram : Vram) (cfg : Rdna2AbiLayout) {numWaves : Nat}
    (hv : cfg.validForWaves numWaves = true) (w : Fin numWaves) (s : SyncWaveState)
    (d a off : Nat) (k : Lane → Nat)
    (hinv : WaveStructInv cfg w s)
    (hbounds : d > 0 ∧ d + 2 ≤ 256 ∧ a < 256 ∧ off ≤ 4096 ∧ off % 4 = 0)
    (hk : ∀ i : Lane, s.regs.mask 126 i = true →
      k i + 1 < 64 ∧ (s.regs.vgpr a i).toUInt64 + (0 : UInt32).toUInt64 + off.toUInt64 =
        (laneRowByteOff w i + 4 * k i).toUInt64) :
    let s' := syncStepInst vram (.buffer false 2 d a 0 128 off) s
    WaveStructInv cfg w s' ∧
    s'.gl0Dirty = s.gl0Dirty ∧
    s'.regs.mask = s.regs.mask ∧
    (∀ r, r ≠ d → r ≠ d + 1 → s'.regs.vgpr r = s.regs.vgpr r) ∧
    (∀ i : Lane, s.regs.mask 126 i = false →
      s'.regs.vgpr d i = s.regs.vgpr d i ∧ s'.regs.vgpr (d + 1) i = s.regs.vgpr (d + 1) i) ∧
    (∀ i : Lane, s.regs.mask 126 i = true →
      s'.regs.vgpr d i = gl0Read vram s.gl0Dirty (laneRowDwordBase cfg w i + (k i).toUInt64) ∧
      s'.regs.vgpr (d + 1) i =
        gl0Read vram s.gl0Dirty (laneRowDwordBase cfg w i + (k i + 1).toUInt64)) := by
  have hk0 : ∀ i : Lane, s.regs.mask 126 i = true →
      k i < 64 ∧ (s.regs.vgpr a i).toUInt64 + (0 : UInt32).toUInt64 + (off + 4 * 0).toUInt64 =
        (laneRowByteOff w i + 4 * k i).toUInt64 := by
    intro i hi; obtain ⟨h1, h2⟩ := hk i hi; exact ⟨by omega, by simpa using h2⟩
  have hk1 : ∀ i : Lane, s.regs.mask 126 i = true →
      k i + 1 < 64 ∧ (s.regs.vgpr a i).toUInt64 + (0 : UInt32).toUInt64 + (off + 4 * 1).toUInt64 =
        (laneRowByteOff w i + 4 * (k i + 1)).toUInt64 := by
    intro i hi
    obtain ⟨h1, h2⟩ := hk i hi
    refine ⟨h1, ?_⟩
    simp only [Rdna2AbiLayout.validForWaves, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
    have hwLt := w.isLt; have hiLt := i.isLt
    have usize : UInt64.size = 18446744073709551616 := rfl
    have hadd1 : (off + 4 * 1).toUInt64 = off.toUInt64 + 4 := by
      apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, Nat.toUInt64]
      rw [toNat_u64_of_lt (by omega), toNat_u64_of_lt (by omega)]
      have h4 : (4 : UInt64).toNat = 4 := rfl
      rw [h4, Nat.mod_eq_of_lt (by omega)]
    have hadd2 : (laneRowByteOff w i + 4 * (k i + 1)).toUInt64 =
        (laneRowByteOff w i + 4 * k i).toUInt64 + 4 := by
      unfold laneRowByteOff
      apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, Nat.toUInt64]
      rw [toNat_u64_of_lt (by omega), toNat_u64_of_lt (by omega)]
      have h4 : (4 : UInt64).toNat = 4 := rfl
      rw [h4, Nat.mod_eq_of_lt (by omega)]; omega
    rw [hadd1, ← UInt64.add_assoc, h2, hadd2]
  obtain ⟨fn0, rds0, hln0, hfn0, hrds0⟩ :=
    evalBufferLoadLanes_lane_ok vram s.gl0Dirty cfg hv w (s.regs.mask 126) (s.regs.vgpr a)
      (off + 4 * 0) k hk0 (List.finRange 64)
  obtain ⟨fn1, rds1, hln1, hfn1, hrds1⟩ :=
    evalBufferLoadLanes_lane_ok vram s.gl0Dirty cfg hv w (s.regs.mask 126) (s.regs.vgpr a)
      (off + 4 * 1) (fun l => k l + 1) hk1 (List.finRange 64)
  have hev : evalBufferLoad vram s.gl0Dirty s.regs (arenaVSharp cfg numWaves) 2 d a 0 off =
      .ok ([fn0, fn1], rds0 ++ rds1) := by
    unfold evalBufferLoad evalBufferLoad.loop
    rw [hln0]; dsimp only [bind, Except.bind]
    unfold evalBufferLoad.loop
    rw [hln1]; simp [bind, Except.bind, evalBufferLoad.loop]
  have hcond : (0 < 2 && 0 ≤ 100 && 0 % 4 == 0 && validScalarOp 128 &&
      decide (d + 2 ≤ 256) && decide (a < 256)) = true := by
    simp [validScalarOp, hbounds.2.1, hbounds.2.2.1]
  have hsoff : readSrc32 s.regs 128 ⟨0, by decide⟩ = 0 := rfl
  have hcore : evalInstCore vram s.gl0Dirty s.regs (.buffer false 2 d a 0 128 off) =
      .vmemLoad d (s.regs.mask 126) [fn0, fn1] (rds0 ++ rds1) := by
    unfold evalInstCore
    change (if (0 < 2 && 0 ≤ 100 && 0 % 4 == 0 && validScalarOp 128 &&
        decide (d + 2 ≤ 256) && decide (a < 256)) then _ else _) = _
    rw [hcond]; simp only [↓reduceIte, Bool.false_eq_true]
    rw [decodeVSharp_of_structInv hv hinv, hsoff, hev]
  intro s'
  have hs' : s' = { s with
      regs := setVgprMasked (setVgprMasked s.regs d (s.regs.mask 126) fn0) (d + 1) (s.regs.mask 126) fn1
      log := { s.log with reads := s.log.reads ++ (rds0 ++ rds1) } } := by
    dsimp only [s', syncStepInst]
    rw [hinv.err_none]; dsimp only [Option.isSome]
    rw [hcore]; rfl
  rw [hs']
  have hd0 : 0 ≠ d := by omega
  refine ⟨?_, rfl, rfl, ?_, ?_, ?_⟩
  · refine ⟨hinv.err_none, hinv.sgpr_desc, ?_, hinv.mask4_eq, hinv.writes_ok, ?_⟩
    · funext i; simp [setVgprMasked, hd0, hinv.v0_eq]
    · intro addr haddr
      rcases List.mem_append.mp haddr with hold | hnew
      · exact hinv.reads_ok addr hold
      · rcases List.mem_append.mp hnew with hr0 | hr1
        · exact Or.inl (hrds0 addr hr0)
        · exact Or.inl (hrds1 addr hr1)
  · intro r hr0 hr1; funext i
    simp [setVgprMasked, hr0, hr1]
  · intro i hi; simp [setVgprMasked, hi]
  · intro i hi
    simp [setVgprMasked, hi,
      hfn0 i (List.mem_finRange i) hi, hfn1 i (List.mem_finRange i) hi]

theorem syncStepInst_buffer_store1 (vram : Vram) (cfg : Rdna2AbiLayout) {numWaves : Nat}
    (hv : cfg.validForWaves numWaves = true) (w : Fin numWaves) (s : SyncWaveState)
    (d a off : Nat) (k : Lane → Nat)
    (hinv : WaveStructInv cfg w s)
    (hbounds : d + 1 ≤ 256 ∧ a < 256 ∧ off ≤ 4096 ∧ off % 4 = 0)
    (hk : ∀ i : Lane, s.regs.mask 126 i = true →
      k i < 64 ∧ (s.regs.vgpr a i).toUInt64 + (0 : UInt32).toUInt64 + off.toUInt64 =
        (laneRowByteOff w i + 4 * k i).toUInt64) :
    let s' := syncStepInst vram (.buffer true 1 d a 0 128 off) s
    WaveStructInv cfg w s' ∧
    s'.regs = s.regs ∧
    (∀ (i : Lane) (j : Nat), j < 64 → s.regs.mask 126 i = false →
      gl0Read vram s'.gl0Dirty (laneRowDwordBase cfg w i + j.toUInt64) =
      gl0Read vram s.gl0Dirty (laneRowDwordBase cfg w i + j.toUInt64)) ∧
    (∀ (i : Lane) (j : Nat), j < 64 → s.regs.mask 126 i = true →
      gl0Read vram s'.gl0Dirty (laneRowDwordBase cfg w i + j.toUInt64) =
        if j == k i then s.regs.vgpr d i
        else gl0Read vram s.gl0Dirty (laneRowDwordBase cfg w i + j.toUInt64)) := by
  obtain ⟨wrs0, hln0, hmem0, hall0⟩ :=
    evalBufferStoreLanes_lane_ok cfg hv w (s.regs.mask 126) (s.regs.vgpr a)
      (s.regs.vgpr (d + 0)) (off + 4 * 0) k (by simpa using hk) (List.finRange 64)
  have hev : evalBufferStore s.regs (arenaVSharp cfg numWaves) 1 d a 0 off = .ok wrs0 := by
    unfold evalBufferStore evalBufferStore.loop
    rw [hln0]; simp [bind, Except.bind, evalBufferStore.loop]
  have hcond : (0 < 1 && 0 ≤ 100 && 0 % 4 == 0 && validScalarOp 128 &&
      decide (d + 1 ≤ 256) && decide (a < 256)) = true := by
    simp [validScalarOp, hbounds.1, hbounds.2.1]
  have hsoff : readSrc32 s.regs 128 ⟨0, by decide⟩ = 0 := rfl
  have hcore : evalInstCore vram s.gl0Dirty s.regs (.buffer true 1 d a 0 128 off) =
      .vmemStore wrs0 := by
    unfold evalInstCore
    change (if (0 < 1 && 0 ≤ 100 && 0 % 4 == 0 && validScalarOp 128 &&
        decide (d + 1 ≤ 256) && decide (a < 256)) then _ else _) = _
    rw [hcond]; simp only [↓reduceIte]
    rw [decodeVSharp_of_structInv hv hinv, hsoff, hev]
  intro s'
  have hs' : s' = { s with
      gl0Dirty := gl0WriteBatch wrs0 s.gl0Dirty
      log := { s.log with writes := s.log.writes ++ wrs0.map Prod.fst } } := by
    dsimp only [s', syncStepInst]
    rw [hinv.err_none]; dsimp only [Option.isSome]
    rw [hcore]; rfl
  rw [hs']
  refine ⟨?_, rfl, ?_, ?_⟩
  · refine ⟨hinv.err_none, hinv.sgpr_desc, hinv.v0_eq, hinv.mask4_eq, ?_, hinv.reads_ok⟩
    intro addr haddr
    rcases List.mem_append.mp haddr with hold | hnew
    · exact hinv.writes_ok addr hold
    · obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp hnew
      obtain ⟨l, hlex, hk1, _⟩ := hall0 kv hkv
      exact ⟨l, k l, (hk l hlex).1, hk1⟩
  · intro i j hj hexf
    apply gl0Read_gl0WriteBatch_miss
    intro kv hkv hkeq
    obtain ⟨l, hlex, hk1, _⟩ := hall0 kv hkv
    rw [hk1] at hkeq
    obtain ⟨rfl, _⟩ := lane_dword_inj cfg hv w (hk l hlex).1 hj hkeq
    rw [hexf] at hlex; cases hlex
  · intro i j hj hext
    by_cases hjk : j == k i
    · have hjeq := beq_iff_eq.mp hjk; subst hjeq
      simp only [beq_self_eq_true, ↓reduceIte]
      apply gl0Read_gl0WriteBatch_hit
      · simpa using hmem0 i (List.mem_finRange i) hext
      · intro kv hkv hkeq
        obtain ⟨l, hlex, hk1, hk2⟩ := hall0 kv hkv
        rw [hk1] at hkeq
        obtain ⟨rfl, _⟩ := lane_dword_inj cfg hv w (hk l hlex).1 hj hkeq
        simpa using hk2
    · simp only [hjk, Bool.false_eq_true, ↓reduceIte]
      have hjne : j ≠ k i := fun h => hjk (beq_iff_eq.mpr h)
      apply gl0Read_gl0WriteBatch_miss
      intro kv hkv hkeq
      obtain ⟨l, hlex, hk1, _⟩ := hall0 kv hkv
      rw [hk1] at hkeq
      obtain ⟨rfl, hkeq2⟩ := lane_dword_inj cfg hv w (hk l hlex).1 hj hkeq
      exact hjne hkeq2.symm

theorem syncStepInst_buffer_store2 (vram : Vram) (cfg : Rdna2AbiLayout) {numWaves : Nat}
    (hv : cfg.validForWaves numWaves = true) (w : Fin numWaves) (s : SyncWaveState)
    (d a off : Nat) (k : Lane → Nat)
    (hinv : WaveStructInv cfg w s)
    (hbounds : d + 2 ≤ 256 ∧ a < 256 ∧ off ≤ 4096 ∧ off % 4 = 0)
    (hk : ∀ i : Lane, s.regs.mask 126 i = true →
      k i + 1 < 64 ∧ (s.regs.vgpr a i).toUInt64 + (0 : UInt32).toUInt64 + off.toUInt64 =
        (laneRowByteOff w i + 4 * k i).toUInt64) :
    let s' := syncStepInst vram (.buffer true 2 d a 0 128 off) s
    WaveStructInv cfg w s' ∧
    s'.regs = s.regs ∧
    (∀ (i : Lane) (j : Nat), j < 64 → s.regs.mask 126 i = false →
      gl0Read vram s'.gl0Dirty (laneRowDwordBase cfg w i + j.toUInt64) =
      gl0Read vram s.gl0Dirty (laneRowDwordBase cfg w i + j.toUInt64)) ∧
    (∀ (i : Lane) (j : Nat), j < 64 → s.regs.mask 126 i = true →
      gl0Read vram s'.gl0Dirty (laneRowDwordBase cfg w i + j.toUInt64) =
        if j == k i + 1 then s.regs.vgpr (d + 1) i
        else if j == k i then s.regs.vgpr d i
        else gl0Read vram s.gl0Dirty (laneRowDwordBase cfg w i + j.toUInt64)) := by
  have hk0 : ∀ i : Lane, s.regs.mask 126 i = true →
      k i < 64 ∧ (s.regs.vgpr a i).toUInt64 + (0 : UInt32).toUInt64 + (off + 4 * 0).toUInt64 =
        (laneRowByteOff w i + 4 * k i).toUInt64 := by
    intro i hi; obtain ⟨h1, h2⟩ := hk i hi; exact ⟨by omega, by simpa using h2⟩
  have hk1 : ∀ i : Lane, s.regs.mask 126 i = true →
      k i + 1 < 64 ∧ (s.regs.vgpr a i).toUInt64 + (0 : UInt32).toUInt64 + (off + 4 * 1).toUInt64 =
        (laneRowByteOff w i + 4 * (k i + 1)).toUInt64 := by
    intro i hi
    obtain ⟨h1, h2⟩ := hk i hi
    refine ⟨h1, ?_⟩
    simp only [Rdna2AbiLayout.validForWaves, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
    have hwLt := w.isLt; have hiLt := i.isLt
    have usize : UInt64.size = 18446744073709551616 := rfl
    have hadd1 : (off + 4 * 1).toUInt64 = off.toUInt64 + 4 := by
      apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, Nat.toUInt64]
      rw [toNat_u64_of_lt (by omega), toNat_u64_of_lt (by omega)]
      have h4 : (4 : UInt64).toNat = 4 := rfl
      rw [h4, Nat.mod_eq_of_lt (by omega)]
    have hadd2 : (laneRowByteOff w i + 4 * (k i + 1)).toUInt64 =
        (laneRowByteOff w i + 4 * k i).toUInt64 + 4 := by
      unfold laneRowByteOff
      apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, Nat.toUInt64]
      rw [toNat_u64_of_lt (by omega), toNat_u64_of_lt (by omega)]
      have h4 : (4 : UInt64).toNat = 4 := rfl
      rw [h4, Nat.mod_eq_of_lt (by omega)]; omega
    rw [hadd1, ← UInt64.add_assoc, h2, hadd2]
  obtain ⟨wrs0, hln0, hmem0, hall0⟩ :=
    evalBufferStoreLanes_lane_ok cfg hv w (s.regs.mask 126) (s.regs.vgpr a)
      (s.regs.vgpr (d + 0)) (off + 4 * 0) k hk0 (List.finRange 64)
  obtain ⟨wrs1, hln1, hmem1, hall1⟩ :=
    evalBufferStoreLanes_lane_ok cfg hv w (s.regs.mask 126) (s.regs.vgpr a)
      (s.regs.vgpr (d + 1)) (off + 4 * 1) (fun l => k l + 1) hk1 (List.finRange 64)
  have hev : evalBufferStore s.regs (arenaVSharp cfg numWaves) 2 d a 0 off = .ok (wrs0 ++ wrs1) := by
    unfold evalBufferStore evalBufferStore.loop
    rw [hln0]; dsimp only [bind, Except.bind]
    unfold evalBufferStore.loop
    rw [hln1]; simp [bind, Except.bind, evalBufferStore.loop]
  have hcond : (0 < 2 && 0 ≤ 100 && 0 % 4 == 0 && validScalarOp 128 &&
      decide (d + 2 ≤ 256) && decide (a < 256)) = true := by
    simp [validScalarOp, hbounds.1, hbounds.2.1]
  have hsoff : readSrc32 s.regs 128 ⟨0, by decide⟩ = 0 := rfl
  have hcore : evalInstCore vram s.gl0Dirty s.regs (.buffer true 2 d a 0 128 off) =
      .vmemStore (wrs0 ++ wrs1) := by
    unfold evalInstCore
    change (if (0 < 2 && 0 ≤ 100 && 0 % 4 == 0 && validScalarOp 128 &&
        decide (d + 2 ≤ 256) && decide (a < 256)) then _ else _) = _
    rw [hcond]; simp only [↓reduceIte]
    rw [decodeVSharp_of_structInv hv hinv, hsoff, hev]
  intro s'
  have hs' : s' = { s with
      gl0Dirty := gl0WriteBatch wrs1 (gl0WriteBatch wrs0 s.gl0Dirty)
      log := { s.log with writes := s.log.writes ++ (wrs0 ++ wrs1).map Prod.fst } } := by
    dsimp only [s', syncStepInst]
    rw [hinv.err_none]
    simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte, hcore, gl0WriteBatch_append]
  rw [hs']
  have hread0 : ∀ (dirty : Gl0Dirty) (i : Lane) (j : Nat), j < 64 →
      gl0Read vram (gl0WriteBatch wrs0 dirty) (laneRowDwordBase cfg w i + j.toUInt64) =
        if s.regs.mask 126 i then
          if j == k i then s.regs.vgpr d i
          else gl0Read vram dirty (laneRowDwordBase cfg w i + j.toUInt64)
        else gl0Read vram dirty (laneRowDwordBase cfg w i + j.toUInt64) := by
    intro dirty i j hj
    by_cases hext : s.regs.mask 126 i = true
    · simp only [hext, ↓reduceIte]
      by_cases hjk : j == k i
      · have hjeq := beq_iff_eq.mp hjk; subst hjeq
        simp only [beq_self_eq_true, ↓reduceIte]
        apply gl0Read_gl0WriteBatch_hit
        · simpa using hmem0 i (List.mem_finRange i) hext
        · intro kv hkv hkeq
          obtain ⟨l, hlex, hk_1, hk_2⟩ := hall0 kv hkv
          rw [hk_1] at hkeq
          obtain ⟨rfl, _⟩ := lane_dword_inj cfg hv w (hk0 l hlex).1 hj hkeq
          simpa using hk_2
      · simp only [hjk, Bool.false_eq_true, ↓reduceIte]
        have hjne : j ≠ k i := fun h => hjk (beq_iff_eq.mpr h)
        apply gl0Read_gl0WriteBatch_miss
        intro kv hkv hkeq
        obtain ⟨l, hlex, hk_1, _⟩ := hall0 kv hkv
        rw [hk_1] at hkeq
        obtain ⟨rfl, hkeq2⟩ := lane_dword_inj cfg hv w (hk0 l hlex).1 hj hkeq
        exact hjne hkeq2.symm
    · have hexf : s.regs.mask 126 i = false := Bool.eq_false_iff.mpr hext
      simp only [hexf, Bool.false_eq_true, ↓reduceIte]
      apply gl0Read_gl0WriteBatch_miss
      intro kv hkv hkeq
      obtain ⟨l, hlex, hk_1, _⟩ := hall0 kv hkv
      rw [hk_1] at hkeq
      obtain ⟨rfl, _⟩ := lane_dword_inj cfg hv w (hk0 l hlex).1 hj hkeq
      rw [hexf] at hlex; cases hlex
  have hread1 : ∀ (dirty : Gl0Dirty) (i : Lane) (j : Nat), j < 64 →
      gl0Read vram (gl0WriteBatch wrs1 dirty) (laneRowDwordBase cfg w i + j.toUInt64) =
        if s.regs.mask 126 i then
          if j == k i + 1 then s.regs.vgpr (d + 1) i
          else gl0Read vram dirty (laneRowDwordBase cfg w i + j.toUInt64)
        else gl0Read vram dirty (laneRowDwordBase cfg w i + j.toUInt64) := by
    intro dirty i j hj
    by_cases hext : s.regs.mask 126 i = true
    · simp only [hext, ↓reduceIte]
      by_cases hjk : j == k i + 1
      · have hjeq := beq_iff_eq.mp hjk; subst hjeq
        simp only [beq_self_eq_true, ↓reduceIte]
        apply gl0Read_gl0WriteBatch_hit
        · simpa using hmem1 i (List.mem_finRange i) hext
        · intro kv hkv hkeq
          obtain ⟨l, hlex, hk_1, hk_2⟩ := hall1 kv hkv
          rw [hk_1] at hkeq
          obtain ⟨rfl, _⟩ := lane_dword_inj cfg hv w (hk1 l hlex).1 hj hkeq
          simpa using hk_2
      · simp only [hjk, Bool.false_eq_true, ↓reduceIte]
        have hjne : j ≠ k i + 1 := fun h => hjk (beq_iff_eq.mpr h)
        apply gl0Read_gl0WriteBatch_miss
        intro kv hkv hkeq
        obtain ⟨l, hlex, hk_1, _⟩ := hall1 kv hkv
        rw [hk_1] at hkeq
        obtain ⟨rfl, hkeq2⟩ := lane_dword_inj cfg hv w (hk1 l hlex).1 hj hkeq
        exact hjne hkeq2.symm
    · have hexf : s.regs.mask 126 i = false := Bool.eq_false_iff.mpr hext
      simp only [hexf, Bool.false_eq_true, ↓reduceIte]
      apply gl0Read_gl0WriteBatch_miss
      intro kv hkv hkeq
      obtain ⟨l, hlex, hk_1, _⟩ := hall1 kv hkv
      rw [hk_1] at hkeq
      obtain ⟨rfl, _⟩ := lane_dword_inj cfg hv w (hk1 l hlex).1 hj hkeq
      rw [hexf] at hlex; cases hlex
  refine ⟨?_, rfl, ?_, ?_⟩
  · refine ⟨hinv.err_none, hinv.sgpr_desc, hinv.v0_eq, hinv.mask4_eq, ?_, hinv.reads_ok⟩
    intro addr haddr
    rcases List.mem_append.mp haddr with hold | hnew
    · exact hinv.writes_ok addr hold
    · obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp hnew
      rcases List.mem_append.mp hkv with hw0 | hw1
      · obtain ⟨l, hlex, hk_1, _⟩ := hall0 kv hw0
        exact ⟨l, k l, (hk0 l hlex).1, hk_1⟩
      · obtain ⟨l, hlex, hk_1, _⟩ := hall1 kv hw1
        exact ⟨l, k l + 1, (hk1 l hlex).1, hk_1⟩
  · intro i j hj hexf
    rw [hread1 _ i j hj, hread0 _ i j hj]
    simp [hexf]
  · intro i j hj hext
    rw [hread1 _ i j hj, hread0 _ i j hj]
    simp [hext]

/-! ### 5.2 Exact Single-Step Instruction Equations, Prologue, and ALU/Compare Gadget Specs -/

private theorem step_wait (vram : Vram) (imm : Nat) (s : SyncWaveState)
    (herr : s.regs.err = none) :
    syncStepInst vram (.wait imm) s = s := by
  unfold syncStepInst; rw [herr]; rfl

private theorem step_waitStore (vram : Vram) (s : SyncWaveState)
    (herr : s.regs.err = none) :
    syncStepInst vram .waitStore s = s := by
  unfold syncStepInst; rw [herr]; rfl

private theorem step_smov32 (vram : Vram) (d a : Nat) (s : SyncWaveState)
    (herr : s.regs.err = none) (hd : d ≤ 105) (ha : validScalarOp a = true) :
    syncStepInst vram (.smov d a false) s =
      { s with regs := setSgpr s.regs d (readSrc32 s.regs a ⟨0, by decide⟩) } := by
  unfold syncStepInst; rw [herr]; dsimp only [Option.isSome, evalInstCore]
  have hok : (decide (d ≤ 105) && validScalarOp a) = true := by simp [hd, ha]
  rw [hok]; rfl

private theorem step_smov64 (vram : Vram) (d a : Nat) (s : SyncWaveState)
    (herr : s.regs.err = none) (hd : pair d = true) (ha : validMaskOp a = true) :
    syncStepInst vram (.smov d a true) s =
      { s with regs := setMask s.regs d (readMaskOp s.regs a) } := by
  unfold syncStepInst; rw [herr]; dsimp only [Option.isSome, evalInstCore]
  have hok : (pair d && validMaskOp a) = true := by simp [hd, ha]
  rw [hok]; rfl

private theorem step_movk (vram : Vram) (d imm : Nat) (s : SyncWaveState)
    (herr : s.regs.err = none) (hd : d ≤ 105) :
    syncStepInst vram (.movk d imm) s =
      { s with regs := setSgpr s.regs d (Int32.ofInt (signed imm 16)).toUInt32 } := by
  unfold syncStepInst; rw [herr]; dsimp only [Option.isSome, evalInstCore]
  simp [hd]

private theorem step_vmovimm (vram : Vram) (d : Nat) (imm : UInt32) (s : SyncWaveState)
    (herr : s.regs.err = none) (hd : d < 256) :
    syncStepInst vram (.vmovimm d imm) s =
      { s with regs := setVgprMasked s.regs d (s.regs.mask 126) (fun _ => imm) } := by
  unfold syncStepInst; rw [herr]; dsimp only [Option.isSome, evalInstCore]
  simp [hd]

private theorem step_slogic64 (vram : Vram) (op : Logic) (d a b : Nat) (s : SyncWaveState)
    (herr : s.regs.err = none) (hd : pair d = true)
    (ha : validMaskOp a = true) (hb : validMaskOp b = true) :
    let ma := readMaskOp s.regs a
    let mb := readMaskOp s.regs b
    let m : Lane → Bool := fun i =>
      match op with
      | .band  => ma i && mb i
      | .bor   => ma i || mb i
      | .xor   => (ma i != mb i)
      | .andn2 => ma i && !mb i
    syncStepInst vram (.slogic op d a b true) s =
      { s with regs := { setMask s.regs d m with scc := anyLaneTrue m } } := by
  unfold syncStepInst; rw [herr]; dsimp only [Option.isSome, evalInstCore]
  have hok : (pair d && validMaskOp a && validMaskOp b) = true := by simp [hd, ha, hb]
  rw [hok]; rfl

private theorem step_vec_mov (vram : Vram) (d a : Nat) (s : SyncWaveState)
    (herr : s.regs.err = none) (hd : d < 256) (ha : validVecOp a false = true) :
    syncStepInst vram (.vec .mov d a 0 0 0) s =
      { s with regs := setVgprMasked s.regs d (s.regs.mask 126) (readSrc32 s.regs a) } := by
  unfold syncStepInst; rw [herr]; dsimp only [Option.isSome, evalInstCore, evalVecAlu]
  have hok : (!validVecOp a Vec.mov.wideA ||
      (Vec.mov != Vec.mov && !validVecOp 0 Vec.mov.wideB) ||
      (!Vec.mov.isCmp && decide (d + 1 + Vec.mov.wideD.toNat > 256)) ||
      (Vec.mov.writeMask && !pair 0) || (Vec.mov.readMask && !validMaskOp 0)) = false := by
    simp [Vec.wideA, Vec.wideD, Vec.isCmp, Vec.writeMask, Vec.readMask, Bool.toNat_false, ha]; omega
  rw [hok]; rfl

private theorem step_vec_shl (vram : Vram) (d a b : Nat) (s : SyncWaveState)
    (herr : s.regs.err = none) (hd : d < 256)
    (ha : validVecOp a false = true) (hb : validVecOp b false = true) :
    syncStepInst vram (.vec .shl d a b 0 0) s =
      { s with
        regs := setVgprMasked s.regs d (s.regs.mask 126)
          (fun i => readSrc32 s.regs b i <<< (readSrc32 s.regs a i &&& 31)) } := by
  unfold syncStepInst; rw [herr]; dsimp only [Option.isSome, evalInstCore, evalVecAlu]
  have hok : (!validVecOp a Vec.shl.wideA ||
      (Vec.shl != Vec.mov && !validVecOp b Vec.shl.wideB) ||
      (!Vec.shl.isCmp && decide (d + 1 + Vec.shl.wideD.toNat > 256)) ||
      (Vec.shl.writeMask && !pair 0) || (Vec.shl.readMask && !validMaskOp 0)) = false := by
    simp [Vec.wideA, Vec.wideB, Vec.wideD, Vec.isCmp, Vec.writeMask, Vec.readMask,
      Bool.toNat_false, ha, hb]; omega
  rw [hok]; rfl

private theorem step_vec_add (vram : Vram) (d a b : Nat) (s : SyncWaveState)
    (herr : s.regs.err = none) (hd : d < 256)
    (ha : validVecOp a false = true) (hb : validVecOp b false = true) :
    syncStepInst vram (.vec .add d a b 0 0) s =
      { s with
        regs := setVgprMasked s.regs d (s.regs.mask 126)
          (fun i => (addCi (readSrc32 s.regs a i) (readSrc32 s.regs b i) false).1) } := by
  unfold syncStepInst; rw [herr]; dsimp only [Option.isSome, evalInstCore, evalVecAlu]
  have hok : (!validVecOp a Vec.add.wideA ||
      (Vec.add != Vec.mov && !validVecOp b Vec.add.wideB) ||
      (!Vec.add.isCmp && decide (d + 1 + Vec.add.wideD.toNat > 256)) ||
      (Vec.add.writeMask && !pair 0) || (Vec.add.readMask && !validMaskOp 0)) = false := by
    simp [Vec.wideA, Vec.wideB, Vec.wideD, Vec.isCmp, Vec.writeMask, Vec.readMask,
      Bool.toNat_false, ha, hb]; omega
  rw [hok]; rfl

private theorem step_vec_select (vram : Vram) (d a b mi : Nat) (s : SyncWaveState)
    (herr : s.regs.err = none) (hd : d < 256)
    (ha : validVecOp a false = true) (hb : validVecOp b false = true)
    (hmi : validMaskOp mi = true) :
    syncStepInst vram (.vec .select d a b 0 mi) s =
      { s with
        regs := setVgprMasked s.regs d (s.regs.mask 126)
          (fun i => if readMaskOp s.regs mi i then readSrc32 s.regs b i else readSrc32 s.regs a i) } := by
  unfold syncStepInst; rw [herr]; dsimp only [Option.isSome, evalInstCore, evalVecAlu]
  have hok : (!validVecOp a Vec.select.wideA ||
      (Vec.select != Vec.mov && !validVecOp b Vec.select.wideB) ||
      (!Vec.select.isCmp && decide (d + 1 + Vec.select.wideD.toNat > 256)) ||
      (Vec.select.writeMask && !pair 0) || (Vec.select.readMask && !validMaskOp mi)) = false := by
    simp [Vec.wideA, Vec.wideB, Vec.wideD, Vec.isCmp, Vec.writeMask, Vec.readMask,
      Bool.toNat_false, ha, hb, hmi]; omega
  rw [hok]; rfl

private theorem step_vec_logic (vram : Vram) (l : Logic) (d a b : Nat) (s : SyncWaveState)
    (herr : s.regs.err = none) (hd : d < 256)
    (ha : validVecOp a false = true) (hb : validVecOp b false = true) :
    syncStepInst vram (.vec (.logic l) d a b 0 0) s =
      { s with
        regs := setVgprMasked s.regs d (s.regs.mask 126)
          (fun i => l.eval (readSrc32 s.regs a i) (readSrc32 s.regs b i)) } := by
  unfold syncStepInst; rw [herr]; dsimp only [Option.isSome, evalInstCore, evalVecAlu]
  have hok : (!validVecOp a (Vec.logic l).wideA ||
      (Vec.logic l != Vec.mov && !validVecOp b (Vec.logic l).wideB) ||
      (!(Vec.logic l).isCmp && decide (d + 1 + (Vec.logic l).wideD.toNat > 256)) ||
      ((Vec.logic l).writeMask && !pair 0) || ((Vec.logic l).readMask && !validMaskOp 0)) = false := by
    simp [Vec.wideA, Vec.wideB, Vec.wideD, Vec.isCmp, Vec.writeMask, Vec.readMask,
      Bool.toNat_false, ha, hb]; omega
  rw [hok]; rfl

private theorem step_vec_carry (vram : Vram) (sub ci : Bool) (d a b md mi : Nat) (s : SyncWaveState)
    (herr : s.regs.err = none) (hd : d < 256)
    (ha : validVecOp a false = true) (hb : validVecOp b false = true)
    (hmd : pair md = true) (hmi : ci = false ∨ validMaskOp mi = true) :
    let stepLane (i : Lane) :=
      let lhs := readSrc32 s.regs a i
      let rhs := readSrc32 s.regs b i
      let cbit := if ci then readMaskOp s.regs mi i else false
      if sub then subCi lhs rhs cbit else addCi lhs rhs cbit
    syncStepInst vram (.vec (.carry sub false ci) d a b md mi) s =
      { s with
        regs := setMask
          (setVgprMasked s.regs d (s.regs.mask 126) (fun i => (stepLane i).1))
          md (fun i => s.regs.mask 126 i && (stepLane i).2) } := by
  unfold syncStepInst; rw [herr]; dsimp only [Option.isSome, evalInstCore, evalVecAlu]
  have hok : (!validVecOp a (Vec.carry sub false ci).wideA ||
      (Vec.carry sub false ci != Vec.mov && !validVecOp b (Vec.carry sub false ci).wideB) ||
      (!(Vec.carry sub false ci).isCmp && decide (d + 1 + (Vec.carry sub false ci).wideD.toNat > 256)) ||
      ((Vec.carry sub false ci).writeMask && !pair md) ||
      ((Vec.carry sub false ci).readMask && !validMaskOp mi)) = false := by
    rcases hmi with rfl | hmi'
    · simp [Vec.wideA, Vec.wideB, Vec.wideD, Vec.isCmp, Vec.writeMask, Vec.readMask,
        Bool.toNat_false, ha, hb, hmd]; omega
    · simp [Vec.wideA, Vec.wideB, Vec.wideD, Vec.isCmp, Vec.writeMask, Vec.readMask,
        Bool.toNat_false, ha, hb, hmd, hmi']; omega
  rw [hok]; rfl

private theorem step_vec_cmp (vram : Vram) (c : Cmp) (isWide isSigned : Bool)
    (a b md : Nat) (s : SyncWaveState)
    (herr : s.regs.err = none)
    (ha : validVecOp a isWide = true) (hb : validVecOp b isWide = true)
    (hmd : pair md = true) :
    let pred (i : Lane) : Bool :=
      let x := readSrc32 s.regs a i
      let y := readSrc32 s.regs b i
      let xHi := readUpper32 s.regs a i
      let yHi := readUpper32 s.regs b i
      if isSigned then
        if isWide then c.testSigned64 (join64 x xHi) (join64 y yHi)
        else c.testSigned32 x y
      else
        if isWide then c.test (join64 x xHi) (join64 y yHi)
        else c.testUnsigned32 x y
    syncStepInst vram (.vec (.cmp c isWide false isSigned) md a b md 0) s =
      { s with regs := setMask s.regs md (fun i => s.regs.mask 126 i && pred i) } := by
  unfold syncStepInst; rw [herr]; dsimp only [Option.isSome, evalInstCore, evalVecAlu]
  have hok : (!validVecOp a (Vec.cmp c isWide false isSigned).wideA ||
      (Vec.cmp c isWide false isSigned != Vec.mov &&
        !validVecOp b (Vec.cmp c isWide false isSigned).wideB) ||
      (!(Vec.cmp c isWide false isSigned).isCmp &&
        decide (md + 1 + (Vec.cmp c isWide false isSigned).wideD.toNat > 256)) ||
      ((Vec.cmp c isWide false isSigned).writeMask && !pair md) ||
      ((Vec.cmp c isWide false isSigned).readMask && !validMaskOp 0)) = false := by
    simp [Vec.wideA, Vec.wideB, Vec.wideD, Vec.isCmp, Vec.writeMask, Vec.readMask, ha, hb, hmd]
  rw [hok]; rfl

private theorem u32_xor_one_self (val : UInt32) : (1 : UInt32) ^^^ (val ^^^ 1) = val := by
  apply UInt32.eq_of_toBitVec_eq
  ext i hi
  simp only [UInt32.toBitVec_xor, BitVec.getElem_xor]
  cases (UInt32.toBitVec 1)[i] <;> cases val.toBitVec[i] <;> rfl

private theorem u32_neg_inline_bounds (val : UInt32) (hge : 0xFFFFFFF0 ≤ val) :
    1 ≤ (0 - val).toNat ∧ (0 - val).toNat ≤ 16 ∧
    (0 : UInt32) - ((192 + (0 - val).toNat) - 192).toUInt32 = val := by
  have hvlt := val.toNat_lt
  have hgeNat : 4294967280 ≤ val.toNat := UInt32.le_iff_toNat_le.mp hge
  have hsub : (0 - val).toNat = 4294967296 - val.toNat := by
    change ((0 : BitVec 32) - val.toBitVec).toNat = _
    rw [BitVec.toNat_sub]
    change (4294967296 - val.toNat + 0) % 4294967296 = _
    omega
  refine ⟨by omega, by omega, ?_⟩
  rw [Nat.add_sub_cancel_left]
  have hre : (0 - val).toNat.toUInt32 = 0 - val := UInt32.ofNat_toNat
  rw [hre]
  apply UInt32.toNat_inj.mp
  change ((0 : BitVec 32) - (0 - val).toBitVec).toNat = val.toNat
  rw [BitVec.toNat_sub]
  change (4294967296 - (0 - val).toNat + 0) % 4294967296 = val.toNat
  omega

theorem emitMovConst32Code_spec (vram : Vram) (s : SyncWaveState) (dst : Nat) (val : UInt32)
    (herr : s.regs.err = none) (hdst : dst < 256) :
    syncRunCode vram (emitMovConst32Code dst val) s =
      { s with regs := setVgprMasked s.regs dst (s.regs.mask 126) (fun _ => val) } := by
  unfold emitMovConst32Code
  by_cases hle64 : val.toNat ≤ 64
  · simp only [hle64, ↓reduceIte, Code.ofList, syncRunCode]
    have hvop : validVecOp (128 + val.toNat) false = true := by
      simp [validVecOp, show ¬ (128 + val.toNat ≥ 256) by omega,
        show 128 + val.toNat ≥ 128 by omega]; omega
    rw [step_vec_mov vram dst (128 + val.toNat) s herr hdst hvop]
    have hrd : readSrc32 s.regs (128 + val.toNat) = fun _ => val := by
      funext i; unfold readSrc32
      have h1 : ¬ (128 + val.toNat ≥ 256) := by omega
      have h2 : ¬ (128 + val.toNat ≥ 193) := by omega
      have h3 : 128 + val.toNat ≥ 128 := by omega
      simp only [h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel_left]
      exact UInt32.ofNat_toNat
    rw [hrd]
  · simp only [hle64, ↓reduceIte]
    by_cases hneg : 0xFFFFFFF0 ≤ val
    · obtain ⟨hn1, hn2, hneq⟩ := u32_neg_inline_bounds val hneg
      simp only [hneg, ↓reduceIte, Code.ofList, syncRunCode]
      have hvop : validVecOp (192 + (0 - val).toNat) false = true := by
        unfold validVecOp
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        exact decide_eq_true (by omega)
      rw [step_vec_mov vram dst (192 + (0 - val).toNat) s herr hdst hvop]
      have hrd : readSrc32 s.regs (192 + (0 - val).toNat) = fun _ => val := by
        funext i; unfold readSrc32
        have h1 : ¬ (192 + (0 - val).toNat ≥ 256) := by omega
        have h2 : 192 + (0 - val).toNat ≥ 193 := by omega
        simp only [h1, h2, ↓reduceIte, hneq]
      rw [hrd]
    · simp only [hneg, ↓reduceIte]
      by_cases hfl : isFloatInlineConst32 val = true
      · simp only [hfl, ↓reduceIte, Code.ofList, syncRunCode]
        rw [step_vmovimm vram dst (val ^^^ 1) s herr hdst]
        have hvop2 : validVecOp (256 + dst) false = true := by
          simp [validVecOp, Bool.toNat_false, show 256 + dst ≥ 256 by omega]; omega
        rw [step_vec_logic vram .xor dst 129 (256 + dst)
          { s with regs := setVgprMasked s.regs dst (s.regs.mask 126) (fun _ => val ^^^ 1) }
          herr hdst (by decide) hvop2]
        dsimp only [setVgprMasked]
        have hfn : (fun k i =>
            if k == dst then
              if s.regs.mask 126 i then
                Logic.xor.eval (readSrc32
                  { s.regs with vgpr := fun k_1 i_1 =>
                      if k_1 == dst then if s.regs.mask 126 i_1 then val ^^^ 1 else s.regs.vgpr k_1 i_1
                      else s.regs.vgpr k_1 i_1 } 129 i)
                  (readSrc32
                    { s.regs with vgpr := fun k_1 i_1 =>
                        if k_1 == dst then if s.regs.mask 126 i_1 then val ^^^ 1 else s.regs.vgpr k_1 i_1
                        else s.regs.vgpr k_1 i_1 } (256 + dst) i)
              else
                if k == dst then if s.regs.mask 126 i then val ^^^ 1 else s.regs.vgpr k i
                else s.regs.vgpr k i
            else
              if k == dst then if s.regs.mask 126 i then val ^^^ 1 else s.regs.vgpr k i
              else s.regs.vgpr k i) =
          (fun k i => if k == dst then if s.regs.mask 126 i then val else s.regs.vgpr k i else s.regs.vgpr k i) := by
          funext k i
          by_cases hkd : k == dst
          · have heq := beq_iff_eq.mp hkd; subst heq
            simp only [beq_self_eq_true, ↓reduceIte]
            by_cases hex : s.regs.mask 126 i = true
            · simp [hex, readSrc32, Logic.eval, Nat.add_sub_cancel_left, u32_xor_one_self]
            · have hexf : s.regs.mask 126 i = false := Bool.eq_false_iff.mpr hex
              simp [hexf]
          · simp [hkd]
        rw [hfn]
      · simp only [hfl, Bool.false_eq_true, ↓reduceIte, Code.ofList, syncRunCode]
        exact step_vmovimm vram dst val s herr hdst

private def prologueHeader : Code :=
  Code.ofList [
    .smov 4 3 false,
    .movk 3 0x8000,
    .smem 0 2 4 0,
    .vec .mov 1 4 0 0 0,
    .vec .shl 1 134 257 0 0,
    .vec .add 0 257 256 0 0,
    .vec .shl 0 136 256 0 0,
    .wait 0xc07f
  ]

private def prologueLoads : Code :=
  Code.ofList [
    .buffer false 2 4 0 0 128 192,
    .buffer false 2 6 0 0 128 200,
    .buffer false 2 24 0 0 128 208,
    .wait 0x3f70
  ]

private def zeroVgprsCode (rs : List Nat) : Code :=
  Code.ofList (rs.map (fun r => Inst.vec .mov r 128 0 0 0))

private def prologueTail4 : Code :=
  Code.ofList [
    .vmovimm 22 0x00001000,
    .vec .mov 23 130 0 0 0,
    .vec .mov 26 193 0 0 0,
    .smov 4 126 true
  ]

private def zeroedPrologueVgprs : List Nat :=
  [2, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]

private theorem emitPrologue_decomp :
    emitPrologue =
      prologueHeader.append (prologueLoads.append
        ((zeroVgprsCode zeroedPrologueVgprs).append prologueTail4)) := rfl

private theorem zeroVgprsCode_spec (vram : Vram) (rs : List Nat) (s : SyncWaveState)
    (herr : s.regs.err = none)
    (hexec : s.regs.mask 126 = fun _ => true)
    (hrs : ∀ r ∈ rs, r < 256) :
    let s' := syncRunCode vram (zeroVgprsCode rs) s
    s'.regs.err = none ∧
    s'.gl0Dirty = s.gl0Dirty ∧
    s'.log = s.log ∧
    s'.regs.sgpr = s.regs.sgpr ∧
    s'.regs.mask = s.regs.mask ∧
    (∀ r ∈ rs, s'.regs.vgpr r = fun _ => 0) ∧
    (∀ r, r ∉ rs → s'.regs.vgpr r = s.regs.vgpr r) := by
  induction rs generalizing s with
  | nil =>
    exact ⟨herr, rfl, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ _ => rfl)⟩
  | cons d rest ih =>
    have hd256 : d < 256 := hrs d (List.mem_cons_self ..)
    have hrest256 : ∀ r ∈ rest, r < 256 := fun r hr => hrs r (List.mem_cons_of_mem _ hr)
    unfold zeroVgprsCode at ih ⊢
    dsimp only [List.map, Code.ofList, syncRunCode]
    rw [step_vec_mov vram d 128 s herr hd256 (by decide)]
    obtain ⟨s1, hs1_def⟩ : ∃ s1 : SyncWaveState,
        s1 = { s with regs := setVgprMasked s.regs d (s.regs.mask 126) (readSrc32 s.regs 128) } :=
      ⟨_, rfl⟩
    rw [← hs1_def]
    have hs1_err : s1.regs.err = none := by rw [hs1_def]; exact herr
    have hs1_exec : s1.regs.mask 126 = fun _ => true := by rw [hs1_def]; exact hexec
    have h1 := ih s1 hs1_err hs1_exec hrest256
    refine ⟨h1.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h1.2.1, hs1_def]
    · rw [h1.2.2.1, hs1_def]
    · rw [h1.2.2.2.1, hs1_def]; rfl
    · rw [h1.2.2.2.2.1, hs1_def]; rfl
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | htail
      · by_cases hin : r ∈ rest
        · exact h1.2.2.2.2.2.1 r hin
        · rw [h1.2.2.2.2.2.2 r hin, hs1_def]
          funext i; simp [setVgprMasked, hexec, readSrc32]
      · exact h1.2.2.2.2.2.1 r htail
    · intro r hnin
      have hne : r ≠ d := fun h => hnin (h ▸ List.mem_cons_self ..)
      have hninRest : r ∉ rest := fun h => hnin (List.mem_cons_of_mem _ h)
      rw [h1.2.2.2.2.2.2 r hninRest, hs1_def]
      funext i; simp [setVgprMasked, hne]

private theorem prologueHeader_spec (cfg : Rdna2AbiLayout) {numWaves : Nat}
    (vram : Vram) (raw : Fin numWaves → Scratch) (w : Fin numWaves)
    (hv : cfg.validForWaves numWaves = true)
    (hdesc : DescriptorTableHolds cfg numWaves vram) :
    let sH := syncRunCode vram prologueHeader (SyncWaveState.init (waveLaunchRegs cfg raw w))
    sH.regs.err = none ∧
    sH.gl0Dirty = [] ∧
    sH.regs.mask 126 = (fun _ => true) ∧
    sH.regs.vgpr 0 = (fun i => (laneRowByteOff w i).toUInt32) ∧
    (∀ j : Fin 4,
      sH.regs.sgpr j.val =
        encodeVSharpRaw cfg.arenaBaseVa (UInt32.ofNat (numWaves * 64 * 256)) j) ∧
    sH.log.writes = [] ∧
    (∀ a ∈ sH.log.reads,
      (∃ i : Lane, laneWriteFootprint cfg w i a) ∨ sharedReadOnly cfg a) := by
  have hvUnp := hv
  simp only [Rdna2AbiLayout.validForWaves, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hvUnp
  have hwLt := w.isLt
  have u32size : UInt32.size = 4294967296 := rfl
  have usize : UInt64.size = 18446744073709551616 := rfl
  obtain ⟨sInit, hsInit⟩ : ∃ sInit, sInit = SyncWaveState.init (waveLaunchRegs cfg raw w) := ⟨_, rfl⟩
  rw [← hsInit]
  have hmovk : (Int32.ofInt (signed 0x8000 16)).toUInt32 = 0xffff8000 := by decide
  have hsInit_err : sInit.regs.err = none := by rw [hsInit]; rfl
  have hsInit_dirty : sInit.gl0Dirty = [] := by rw [hsInit]; rfl
  have hsInit_log : sInit.log = {} := by rw [hsInit]; rfl
  have hsInit2 : sInit.regs.sgpr 2 = cfg.descriptorSetLo := by rw [hsInit]; rfl
  have hsInit3 : sInit.regs.sgpr 3 = w.val.toUInt32 := by rw [hsInit]; rfl
  have hexInit : sInit.regs.mask 126 = fun _ => true := by
    rw [hsInit]; funext i; have := i.isLt
    simp [SyncWaveState.init, waveLaunchRegs, initArchRegs, waveLaunchCfg]
  have hv0Init : sInit.regs.vgpr 0 = fun i => i.val.toUInt32 := by rw [hsInit]; rfl
  have hdescAlign : ((join64 cfg.descriptorSetLo 0xffff8000).toNat % 4 != 0) = false := by
    have hdl := cfg.descriptorSetLo.toNat_lt
    have hhi : (0xffff8000 : UInt32).toNat = 4294934528 := rfl
    have hjNat : (join64 cfg.descriptorSetLo 0xffff8000).toNat =
        cfg.descriptorSetLo.toNat + 4294967296 * 4294934528 := by
      unfold join64; rw [UInt64.toNat_ofNat', hhi]; exact Nat.mod_eq_of_lt (by omega)
    rw [hjNat]
    have hmod4 : (cfg.descriptorSetLo.toNat + 4294967296 * 4294934528) % 4 = 0 := by omega
    simp [hmod4]
  dsimp only [prologueHeader, Code.ofList, syncRunCode]
  -- step 1
  rw [step_smov32 vram 4 3 sInit hsInit_err (by omega) (by decide)]
  obtain ⟨p1, hp1⟩ : ∃ p1 : SyncWaveState,
      p1 = { sInit with regs := setSgpr sInit.regs 4 (readSrc32 sInit.regs 3 ⟨0, by decide⟩) } := ⟨_, rfl⟩
  rw [← hp1]
  have hp1_err : p1.regs.err = none := by rw [hp1]; exact hsInit_err
  -- step 2
  rw [step_movk vram 3 0x8000 p1 hp1_err (by omega), hmovk]
  obtain ⟨p2, hp2⟩ : ∃ p2 : SyncWaveState,
      p2 = { p1 with regs := setSgpr p1.regs 3 0xffff8000 } := ⟨_, rfl⟩
  rw [← hp2]
  have hp2_err : p2.regs.err = none := by rw [hp2]; exact hp1_err
  -- step 3 (`smem`)
  let descAddrs : List UInt64 := [0, 1, 2, 3].map (fun j =>
    (join64 cfg.descriptorSetLo 0xffff8000 + (0 + 4 * j).toUInt64) >>> 2)
  have hsmem : syncStepInst vram (.smem 0 2 4 0) p2 =
      { p2 with
        regs := setSgprBatch p2.regs 0 (descAddrs.map vram)
        log := { p2.log with reads := p2.log.reads ++ descAddrs } } := by
    unfold syncStepInst; rw [hp2_err]; dsimp only [Option.isSome, evalInstCore]
    have hok : (decide (0 < 4) && decide (2 ≤ 104) && 2 % 2 == 0 &&
        decide (0 + 4 ≤ 106) && 0 % 4 == 0) = true := by decide
    rw [hok]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hsg2 : p2.regs.sgpr 2 = cfg.descriptorSetLo := by rw [hp2, hp1]; simp [setSgpr, hsInit2]
    have hsg3 : p2.regs.sgpr 3 = 0xffff8000 := by rw [hp2]; simp [setSgpr]
    have hr4 : List.range 4 = [0, 1, 2, 3] := rfl
    rw [hsg2, hsg3, hdescAlign, hr4]
    rfl
  rw [hsmem]
  obtain ⟨p3, hp3⟩ : ∃ p3 : SyncWaveState,
      p3 = { p2 with
        regs := setSgprBatch p2.regs 0 (descAddrs.map vram)
        log := { p2.log with reads := p2.log.reads ++ descAddrs } } := ⟨_, rfl⟩
  rw [← hp3]
  have hr4 : List.range 4 = [0, 1, 2, 3] := rfl
  have hp3_err : p3.regs.err = none := by rw [hp3]; exact hp2_err
  have hp3_s4 : p3.regs.sgpr 4 = w.val.toUInt32 := by
    rw [hp3, hp2, hp1]; simp [descAddrs, setSgprBatch, hr4, setSgpr, readSrc32, hsInit3]
  have hp3_exec : p3.regs.mask 126 = fun _ => true := by
    rw [hp3, hp2, hp1]; simpa [descAddrs, setSgprBatch, hr4, setSgpr] using hexInit
  have hp3_v0 : p3.regs.vgpr 0 = fun i => i.val.toUInt32 := by
    rw [hp3, hp2, hp1]; simpa [descAddrs, setSgprBatch, hr4, setSgpr] using hv0Init
  -- step 4
  rw [step_vec_mov vram 1 4 p3 hp3_err (by omega) (by decide)]
  obtain ⟨p4, hp4⟩ : ∃ p4 : SyncWaveState,
      p4 = { p3 with regs := setVgprMasked p3.regs 1 (p3.regs.mask 126) (readSrc32 p3.regs 4) } := ⟨_, rfl⟩
  rw [← hp4]
  have hp4_err : p4.regs.err = none := by rw [hp4]; exact hp3_err
  have hp4_exec : p4.regs.mask 126 = fun _ => true := by rw [hp4]; exact hp3_exec
  -- step 5
  rw [step_vec_shl vram 1 134 257 p4 hp4_err (by omega) (by decide) (by decide)]
  obtain ⟨p5, hp5⟩ : ∃ p5 : SyncWaveState,
      p5 = { p4 with
        regs := setVgprMasked p4.regs 1 (p4.regs.mask 126)
          (fun i => readSrc32 p4.regs 257 i <<< (readSrc32 p4.regs 134 i &&& 31)) } := ⟨_, rfl⟩
  rw [← hp5]
  have hp5_err : p5.regs.err = none := by rw [hp5]; exact hp4_err
  have hp5_exec : p5.regs.mask 126 = fun _ => true := by rw [hp5]; exact hp4_exec
  -- step 6
  rw [step_vec_add vram 0 257 256 p5 hp5_err (by omega) (by decide) (by decide)]
  obtain ⟨p6, hp6⟩ : ∃ p6 : SyncWaveState,
      p6 = { p5 with
        regs := setVgprMasked p5.regs 0 (p5.regs.mask 126)
          (fun i => (addCi (readSrc32 p5.regs 257 i) (readSrc32 p5.regs 256 i) false).1) } := ⟨_, rfl⟩
  rw [← hp6]
  have hp6_err : p6.regs.err = none := by rw [hp6]; exact hp5_err
  have hp6_exec : p6.regs.mask 126 = fun _ => true := by rw [hp6]; exact hp5_exec
  -- step 7
  rw [step_vec_shl vram 0 136 256 p6 hp6_err (by omega) (by decide) (by decide)]
  obtain ⟨p7, hp7⟩ : ∃ p7 : SyncWaveState,
      p7 = { p6 with
        regs := setVgprMasked p6.regs 0 (p6.regs.mask 126)
          (fun i => readSrc32 p6.regs 256 i <<< (readSrc32 p6.regs 136 i &&& 31)) } := ⟨_, rfl⟩
  rw [← hp7]
  have hp7_err : p7.regs.err = none := by rw [hp7]; exact hp6_err
  -- step 8
  rw [step_wait vram 0xc07f p7 hp7_err]
  refine ⟨hp7_err, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp7, hp6, hp5, hp4, hp3, hp2, hp1]; exact hsInit_dirty
  · rw [hp7]; exact hp6_exec
  · funext i
    have hiLt := i.isLt
    have hv1_4 : p4.regs.vgpr 1 i = w.val.toUInt32 := by
      rw [hp4]; simp [setVgprMasked, hp3_exec, readSrc32, hp3_s4]
    have hv0_4 : p4.regs.vgpr 0 i = i.val.toUInt32 := by
      rw [hp4]; simp [setVgprMasked, hp3_v0]
    have hv1_5 : p5.regs.vgpr 1 i = w.val.toUInt32 <<< 6 := by
      rw [hp5]; simp [setVgprMasked, hp4_exec, readSrc32, hv1_4]
    have hv0_5 : p5.regs.vgpr 0 i = i.val.toUInt32 := by
      rw [hp5]; simp [setVgprMasked, hv0_4]
    have hv0_6 : p6.regs.vgpr 0 i = (addCi (w.val.toUInt32 <<< 6) i.val.toUInt32 false).1 := by
      rw [hp6]; simp [setVgprMasked, hp5_exec, readSrc32, hv1_5, hv0_5]
    have h8a : readSrc32 p6.regs 256 i = p6.regs.vgpr 0 i := by
      unfold readSrc32; rw [ite_eq_left (by omega)]
    have h8 : (readSrc32 p6.regs 136 i &&& 31) = 8 := by
      unfold readSrc32
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      decide
    rw [hp7]; simp only [setVgprMasked, beq_self_eq_true, ↓reduceIte, hp6_exec, h8a, hv0_6, h8]
    apply UInt32.toNat_inj.mp
    unfold addCi laneRowByteOff
    simp only [UInt32.toNat_shiftLeft, Nat.shiftLeft_eq, UInt32.toNat_ofNat', Nat.toUInt32,
      Bool.toNat_false, Nat.add_zero, show (6 : UInt32).toNat % 32 = 6 from rfl,
      show (8 : UInt32).toNat % 32 = 8 from rfl]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · intro j
    rw [hp7, hp6, hp5, hp4, hp3]
    simp only [setVgprMasked, setSgprBatch, descAddrs, hr4, List.map, List.length,
      List.foldl, setSgpr]
    rcases j with ⟨jv, hjlt⟩
    have : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · simpa using hdesc ⟨0, by omega⟩
    · simpa using hdesc ⟨1, by omega⟩
    · simpa using hdesc ⟨2, by omega⟩
    · simpa using hdesc ⟨3, by omega⟩
  · rw [hp7, hp6, hp5, hp4, hp3, hp2, hp1, hsInit_log]
  · intro a ha
    rw [hp7, hp6, hp5, hp4, hp3, hp2, hp1, hsInit_log] at ha
    dsimp only [descAddrs, List.map, List.nil_append] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    right
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨0, by omega, by simp⟩
    · exact ⟨1, by omega, by simp⟩
    · exact ⟨2, by omega, by simp⟩
    · exact ⟨3, by omega, by simp⟩

private theorem prologueTail4_spec (vram : Vram) (sZ : SyncWaveState)
    (herr : sZ.regs.err = none) (hexec : sZ.regs.mask 126 = fun _ => true) :
    let s0 := syncRunCode vram prologueTail4 sZ
    s0.regs.err = none ∧
    s0.gl0Dirty = sZ.gl0Dirty ∧
    s0.log = sZ.log ∧
    s0.regs.sgpr = sZ.regs.sgpr ∧
    s0.regs.mask 126 = (fun _ => true) ∧
    s0.regs.mask 4 = (fun _ => true) ∧
    s0.regs.vgpr 22 = (fun _ => 0x00001000) ∧
    s0.regs.vgpr 23 = (fun _ => 2) ∧
    (∀ r, r ≠ 22 → r ≠ 23 → r ≠ 26 → s0.regs.vgpr r = sZ.regs.vgpr r) := by
  dsimp only [prologueTail4, Code.ofList, syncRunCode]
  rw [step_vmovimm vram 22 0x00001000 sZ herr (by omega)]
  obtain ⟨t1, ht1⟩ : ∃ t1 : SyncWaveState,
      t1 = { sZ with regs := setVgprMasked sZ.regs 22 (sZ.regs.mask 126) (fun _ => 0x00001000) } := ⟨_, rfl⟩
  rw [← ht1]
  have ht1_err : t1.regs.err = none := by rw [ht1]; exact herr
  have ht1_exec : t1.regs.mask 126 = fun _ => true := by rw [ht1]; exact hexec
  rw [step_vec_mov vram 23 130 t1 ht1_err (by omega) (by decide)]
  obtain ⟨t2, ht2⟩ : ∃ t2 : SyncWaveState,
      t2 = { t1 with regs := setVgprMasked t1.regs 23 (t1.regs.mask 126) (readSrc32 t1.regs 130) } := ⟨_, rfl⟩
  rw [← ht2]
  have ht2_err : t2.regs.err = none := by rw [ht2]; exact ht1_err
  have ht2_exec : t2.regs.mask 126 = fun _ => true := by rw [ht2]; exact ht1_exec
  rw [step_vec_mov vram 26 193 t2 ht2_err (by omega) (by decide)]
  obtain ⟨t3, ht3⟩ : ∃ t3 : SyncWaveState,
      t3 = { t2 with regs := setVgprMasked t2.regs 26 (t2.regs.mask 126) (readSrc32 t2.regs 193) } := ⟨_, rfl⟩
  rw [← ht3]
  have ht3_err : t3.regs.err = none := by rw [ht3]; exact ht2_err
  have ht3_exec : t3.regs.mask 126 = fun _ => true := by rw [ht3]; exact ht2_exec
  rw [step_smov64 vram 4 126 t3 ht3_err (by decide) (by decide)]
  refine ⟨ht3_err, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht3, ht2, ht1]
  · rw [ht3, ht2, ht1]
  · rw [ht3, ht2, ht1]; rfl
  · simp [setMask, ht3_exec]
  · funext i; simp [setMask, readMaskOp, ht3_exec]
  · funext i; rw [ht3, ht2, ht1]; simp [setMask, setVgprMasked, hexec]
  · funext i; rw [ht3, ht2]; simp [setMask, setVgprMasked, ht1_exec, readSrc32]
  · intro r h22 h23 h26
    funext i; rw [ht3, ht2, ht1]; simp [setMask, setVgprMasked, h22, h23, h26]

theorem emitPrologue_spec (p : VerifiedProgram) (cfg : Rdna2AbiLayout) {numWaves : Nat}
    (vram : Vram) (raw : Fin numWaves → Scratch) (w : Fin numWaves)
    (hv : cfg.validForWaves numWaves = true)
    (hdesc : DescriptorTableHolds cfg numWaves vram) :
    let s0 := syncRunCode vram emitPrologue (SyncWaveState.init (waveLaunchRegs cfg raw w))
    WaveStructInv cfg w s0 ∧
    s0.gl0Dirty = [] ∧
    s0.regs.mask 126 = (fun _ => true) ∧
    ∀ i : Lane,
      LaneLiveRel cfg w vram s0 i p.entryPc initPtrOrigins (laneInitVmState p cfg vram w i) := by
  rw [emitPrologue_decomp, syncRunCode_append, syncRunCode_append, syncRunCode_append]
  have hvUnp := hv
  simp only [Rdna2AbiLayout.validForWaves, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hvUnp
  have hwLt := w.isLt
  have u32size : UInt32.size = 4294967296 := rfl
  have usize : UInt64.size = 18446744073709551616 := rfl
  obtain ⟨sH, hsH_eq⟩ : ∃ sH,
      sH = syncRunCode vram prologueHeader (SyncWaveState.init (waveLaunchRegs cfg raw w)) := ⟨_, rfl⟩
  rw [← hsH_eq]
  have hH := prologueHeader_spec cfg vram raw w hv hdesc
  rw [← hsH_eq] at hH
  rcases hH with ⟨hsH_err, hsH_dirty, hsH_exec, hsH_v0, hsH_desc, hsH_writes, hsH_reads⟩
  -- Step 2: evaluate `prologueLoads` via `syncStepInst_buffer_load2`
  obtain ⟨sH4, hsH4⟩ : ∃ sH4 : SyncWaveState,
      sH4 = { sH with regs := setMask sH.regs 4 (fun _ => true) } := ⟨_, rfl⟩
  have hinvH4 : WaveStructInv cfg w sH4 := by
    rw [hsH4]
    exact ⟨hsH_err, hsH_desc, hsH_v0, rfl,
      fun a ha => by simp [hsH_writes] at ha, fun a ha => hsH_reads a ha⟩
  have hkOff : ∀ (k0 : Nat), k0 + 1 < 64 →
      ∀ i : Lane,
        ((laneRowByteOff w i).toUInt32).toUInt64 + (0 : UInt32).toUInt64 + (4 * k0).toUInt64 =
          (laneRowByteOff w i + 4 * k0).toUInt64 := by
    intro k0 hk0 i
    have hiLt := i.isLt
    unfold laneRowByteOff
    apply UInt64.toNat_inj.mp
    have hk4 : ((4 * k0).toUInt64).toNat = 4 * k0 := by
      simp only [Nat.toUInt64]; exact toNat_u64_of_lt (by omega)
    have hrow : (((w.val * 64 + i.val) * 256 + 4 * k0).toUInt64).toNat =
        (w.val * 64 + i.val) * 256 + 4 * k0 := by
      simp only [Nat.toUInt64]; exact toNat_u64_of_lt (by omega)
    have hlhs : (((w.val * 64 + i.val) * 256).toUInt32).toNat = (w.val * 64 + i.val) * 256 := by
      simp only [Nat.toUInt32, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have h0 : (0 : UInt32).toNat = 0 := rfl
    simp only [UInt64.toNat_add, UInt32.toNat_toUInt64, hk4, hrow, hlhs, h0]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨sL1_4, hsL1_4⟩ : ∃ sL1_4, sL1_4 = syncStepInst vram (.buffer false 2 4 0 0 128 192) sH4 := ⟨_, rfl⟩
  have hL1 := syncStepInst_buffer_load2 vram cfg hv w sH4 4 0 192 (fun _ => 48) hinvH4
    (by omega) (fun i _ => ⟨by omega, by rw [hinvH4.v0_eq]; exact hkOff 48 (by omega) i⟩)
  rw [← hsL1_4] at hL1
  obtain ⟨sL2_4, hsL2_4⟩ : ∃ sL2_4, sL2_4 = syncStepInst vram (.buffer false 2 6 0 0 128 200) sL1_4 := ⟨_, rfl⟩
  have hL2 := syncStepInst_buffer_load2 vram cfg hv w sL1_4 6 0 200 (fun _ => 50) hL1.1
    (by omega) (fun i _ => ⟨by omega, by rw [hL1.1.v0_eq]; exact hkOff 50 (by omega) i⟩)
  rw [← hsL2_4] at hL2
  obtain ⟨sL3_4, hsL3_4⟩ : ∃ sL3_4, sL3_4 = syncStepInst vram (.buffer false 2 24 0 0 128 208) sL2_4 := ⟨_, rfl⟩
  have hL3 := syncStepInst_buffer_load2 vram cfg hv w sL2_4 24 0 208 (fun _ => 52) hL2.1
    (by omega) (fun i _ => ⟨by omega, by rw [hL2.1.v0_eq]; exact hkOff 52 (by omega) i⟩)
  rw [← hsL3_4] at hL3
  obtain ⟨sL, hsL⟩ : ∃ sL, sL = syncRunCode vram prologueLoads sH := ⟨_, rfl⟩
  rw [← hsL]
  have hsL_rel :
      sL.gl0Dirty = sL3_4.gl0Dirty ∧
      sL.log = sL3_4.log ∧
      sL.regs.err = sL3_4.regs.err ∧
      sL.regs.sgpr = sL3_4.regs.sgpr ∧
      sL.regs.vgpr = sL3_4.regs.vgpr ∧
      sL.regs.mask 126 = sL3_4.regs.mask 126 := by
    have hstepEq : ∀ (stA stB : SyncWaveState) (d off : Nat),
        d + 2 ≤ 256 →
        stA.gl0Dirty = stB.gl0Dirty →
        stA.log = stB.log →
        stA.regs.err = none →
        stB.regs.err = none →
        stA.regs.sgpr = stB.regs.sgpr →
        stA.regs.vgpr = stB.regs.vgpr →
        stA.regs.mask 126 = stB.regs.mask 126 →
        let a' := syncStepInst vram (.buffer false 2 d 0 0 128 off) stA
        let b' := syncStepInst vram (.buffer false 2 d 0 0 128 off) stB
        a'.gl0Dirty = b'.gl0Dirty ∧ a'.log = b'.log ∧ a'.regs.err = b'.regs.err ∧
        a'.regs.sgpr = b'.regs.sgpr ∧ a'.regs.vgpr = b'.regs.vgpr ∧
        a'.regs.mask 126 = b'.regs.mask 126 := by
      intro stA stB d off hd256 hd hl hea heb hsg hvg hm126
      have hevEq : evalBufferLoad vram stA.gl0Dirty stA.regs
          (decodeVSharp (stA.regs.sgpr 0) (stA.regs.sgpr 1) (stA.regs.sgpr 2) (stA.regs.sgpr 3))
          2 d 0 0 off =
        evalBufferLoad vram stB.gl0Dirty stB.regs
          (decodeVSharp (stB.regs.sgpr 0) (stB.regs.sgpr 1) (stB.regs.sgpr 2) (stB.regs.sgpr 3))
          2 d 0 0 off := by
        unfold evalBufferLoad evalBufferLoad.loop
        dsimp only
        unfold evalBufferLoad.loop
        dsimp only
        unfold evalBufferLoad.loop
        rw [hd, hsg, hvg, hm126]
      dsimp only [syncStepInst]
      rw [hea, heb]; dsimp only [Option.isSome, evalInstCore]
      have hc : (decide (0 < 2) && decide (0 ≤ 100) && 0 % 4 == 0 && validScalarOp 128 &&
          decide (d + 2 ≤ 256) && decide (0 < 256)) = true := by
        simp [validScalarOp, hd256]
      rw [hc]; simp only [↓reduceIte, Bool.false_eq_true]
      have hsoffA : readSrc32 stA.regs 128 ⟨0, by decide⟩ = 0 := rfl
      have hsoffB : readSrc32 stB.regs 128 ⟨0, by decide⟩ = 0 := rfl
      rw [hsoffA, hsoffB, hevEq]
      cases evalBufferLoad vram stB.gl0Dirty stB.regs
          (decodeVSharp (stB.regs.sgpr 0) (stB.regs.sgpr 1) (stB.regs.sgpr 2) (stB.regs.sgpr 3))
          2 d 0 0 off with
      | error msg => simp [hd, hl, hsg, hvg, hm126]
      | ok pair =>
        rcases pair with ⟨vals, rds⟩
        dsimp only
        have hvg' : (setVgprBatch stA.regs d (stA.regs.mask 126) vals).vgpr =
            (setVgprBatch stB.regs d (stB.regs.mask 126) vals).vgpr := by
          unfold setVgprBatch
          suffices ∀ (ls : List Nat) (rA rB : ArchRegs),
              rA.vgpr = rB.vgpr →
              (ls.foldl (fun acc j => setVgprMasked acc (d + j) (stA.regs.mask 126)
                (vals[j]?.getD (fun _ => 0))) rA).vgpr =
              (ls.foldl (fun acc j => setVgprMasked acc (d + j) (stB.regs.mask 126)
                (vals[j]?.getD (fun _ => 0))) rB).vgpr by
            exact this _ _ _ hvg
          intro ls; induction ls with
          | nil => intro _ _ h; exact h
          | cons j js ih =>
            intro rA rB h
            exact ih _ _ (by funext k i; simp [setVgprMasked, h, hm126])
        have hsg' : ∀ (r0 : ArchRegs) (m0 : Lane → Bool),
            (setVgprBatch r0 d m0 vals).sgpr = r0.sgpr ∧
            (setVgprBatch r0 d m0 vals).mask = r0.mask ∧
            (setVgprBatch r0 d m0 vals).err = r0.err := by
          intro r0 m0; unfold setVgprBatch
          suffices ∀ (ls : List Nat) (acc : ArchRegs),
              (ls.foldl (fun a j => setVgprMasked a (d + j) m0
                (vals[j]?.getD (fun _ => 0))) acc).sgpr = acc.sgpr ∧
              (ls.foldl (fun a j => setVgprMasked a (d + j) m0
                (vals[j]?.getD (fun _ => 0))) acc).mask = acc.mask ∧
              (ls.foldl (fun a j => setVgprMasked a (d + j) m0
                (vals[j]?.getD (fun _ => 0))) acc).err = acc.err from this _ r0
          intro ls; induction ls with
          | nil => intro _; exact ⟨rfl, rfl, rfl⟩
          | cons _ _ ih => intro acc; exact ih _
        have fA := hsg' stA.regs (stA.regs.mask 126)
        have fB := hsg' stB.regs (stB.regs.mask 126)
        refine ⟨hd, by rw [hl], by rw [fA.2.2, fB.2.2, hea, heb],
          by rw [fA.1, fB.1, hsg], hvg', by rw [fA.2.1, fB.2.1, hm126]⟩
    have e1 := hstepEq sH sH4 4 192 (by omega) (by rw [hsH4]) (by rw [hsH4]) hsH_err hinvH4.err_none
      (by rw [hsH4]; rfl) (by rw [hsH4]; rfl) (by rw [hsH4]; simp [setMask])
    rw [← hsL1_4] at e1
    have e2 := hstepEq _ sL1_4 6 200 (by omega) e1.1 e1.2.1 (e1.2.2.1.trans hL1.1.err_none) hL1.1.err_none
      e1.2.2.2.1 e1.2.2.2.2.1 e1.2.2.2.2.2
    rw [← hsL2_4] at e2
    have e3 := hstepEq _ sL2_4 24 208 (by omega) e2.1 e2.2.1 (e2.2.2.1.trans hL2.1.err_none) hL2.1.err_none
      e2.2.2.2.1 e2.2.2.2.2.1 e2.2.2.2.2.2
    rw [← hsL3_4] at e3
    rw [hsL]; dsimp only [prologueLoads, Code.ofList, syncRunCode]
    rw [step_wait vram 0x3f70 _ (e3.2.2.1.trans hL3.1.err_none)]
    exact e3
  have hsL_err : sL.regs.err = none := hsL_rel.2.2.1.trans hL3.1.err_none
  have hex1 : sH4.regs.mask 126 = fun _ => true := by rw [hsH4]; simpa [setMask] using hsH_exec
  have hex2 : sL1_4.regs.mask 126 = fun _ => true := by rw [hL1.2.2.1]; exact hex1
  have hex3 : sL2_4.regs.mask 126 = fun _ => true := by rw [hL2.2.2.1]; exact hex2
  have hsL_exec : sL.regs.mask 126 = fun _ => true := by
    rw [hsL_rel.2.2.2.2.2, hL3.2.2.1]; exact hex3
  have hd0 : sH4.gl0Dirty = [] := by rw [hsH4]; exact hsH_dirty
  have hd1 : sL1_4.gl0Dirty = [] := hL1.2.1.trans hd0
  have hd2 : sL2_4.gl0Dirty = [] := hL2.2.1.trans hd1
  have hsL_dirty : sL.gl0Dirty = [] := hsL_rel.1.trans (hL3.2.1.trans hd2)
  have hsL_v0 : sL.regs.vgpr 0 = fun i => (laneRowByteOff w i).toUInt32 := by
    rw [hsL_rel.2.2.2.2.1]; exact hL3.1.v0_eq
  have hsL_v45 : ∀ i : Lane,
      sL.regs.vgpr 4 i = vram (laneRowDwordBase cfg w i + 48) ∧
      sL.regs.vgpr 5 i = vram (laneRowDwordBase cfg w i + 49) := by
    intro i
    rw [hsL_rel.2.2.2.2.1, hL3.2.2.2.1 4 (by omega) (by omega), hL3.2.2.2.1 5 (by omega) (by omega),
        hL2.2.2.2.1 4 (by omega) (by omega), hL2.2.2.2.1 5 (by omega) (by omega)]
    have h45 := hL1.2.2.2.2.2 i (by rw [hex1])
    simpa [hd0, gl0Read] using h45
  have hsL_v67 : ∀ i : Lane,
      sL.regs.vgpr 6 i = vram (laneRowDwordBase cfg w i + 50) ∧
      sL.regs.vgpr 7 i = vram (laneRowDwordBase cfg w i + 51) := by
    intro i
    rw [hsL_rel.2.2.2.2.1, hL3.2.2.2.1 6 (by omega) (by omega), hL3.2.2.2.1 7 (by omega) (by omega)]
    have h67 := hL2.2.2.2.2.2 i (by rw [hex2])
    simpa [hd1, gl0Read] using h67
  have hsL_v2425 : ∀ i : Lane,
      sL.regs.vgpr 24 i = vram (laneRowDwordBase cfg w i + 52) ∧
      sL.regs.vgpr 25 i = vram (laneRowDwordBase cfg w i + 53) := by
    intro i
    rw [hsL_rel.2.2.2.2.1]
    have h24 := hL3.2.2.2.2.2 i (by rw [hex3])
    simpa [hd2, gl0Read] using h24
  -- Step 3: evaluate `zeroVgprsCode` then `prologueTail4`
  obtain ⟨sZ, hsZ⟩ : ∃ sZ, sZ = syncRunCode vram (zeroVgprsCode zeroedPrologueVgprs) sL := ⟨_, rfl⟩
  rw [← hsZ]
  have hZ := zeroVgprsCode_spec vram zeroedPrologueVgprs sL hsL_err hsL_exec
    (by intro r hr; simp [zeroedPrologueVgprs] at hr; omega)
  rw [← hsZ] at hZ
  have hsZ_exec : sZ.regs.mask 126 = fun _ => true := by
    rw [hZ.2.2.2.2.1]; exact hsL_exec
  obtain ⟨s0, hs0⟩ : ∃ s0, s0 = syncRunCode vram prologueTail4 sZ := ⟨_, rfl⟩
  rw [← hs0]
  have hT := prologueTail4_spec vram sZ hZ.1 hsZ_exec
  rw [← hs0] at hT
  rcases hT with ⟨hs0_err, hs0_dirtyZ, hs0_logZ, hs0_sgprZ, hs0_exec, hs0_mask4, hs0_v22, hs0_v23, hs0_vgpr_keep⟩
  have hs0_dirty : s0.gl0Dirty = [] := hs0_dirtyZ.trans (hZ.2.1.trans hsL_dirty)
  refine ⟨?_, hs0_dirty, hs0_exec, ?_⟩
  · refine ⟨hs0_err, ?_, ?_, hs0_mask4, ?_, ?_⟩
    · intro j; rw [hs0_sgprZ, hZ.2.2.2.1, hsL_rel.2.2.2.1]; exact hL3.1.sgpr_desc j
    · rw [hs0_vgpr_keep 0 (by omega) (by omega) (by omega),
          hZ.2.2.2.2.2.2 0 (by decide)]; exact hsL_v0
    · rw [hs0_logZ, hZ.2.2.1, hsL_rel.2.1]; exact hL3.1.writes_ok
    · rw [hs0_logZ, hZ.2.2.1, hsL_rel.2.1]; exact hL3.1.reads_ok
  · intro i
    have hzero : ∀ r ∈ zeroedPrologueVgprs, s0.regs.vgpr r i = 0 := by
      intro r hr
      have hne : r ≠ 22 ∧ r ≠ 23 ∧ r ≠ 26 := by simp [zeroedPrologueVgprs] at hr; omega
      rw [hs0_vgpr_keep r hne.1 hne.2.1 hne.2.2, hZ.2.2.2.2.2.1 r hr]
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_⟩
    · intro r hr
      have hrv : r.toNat = 0 ∨ r.toNat = 1 ∨ r.toNat = 2 ∨ r.toNat = 3 ∨ r.toNat = 4 ∨
          r.toNat = 5 ∨ r.toNat = 6 ∨ r.toNat = 7 ∨ r.toNat = 8 ∨ r.toNat = 9 ∨ r.toNat = 10 := by
        omega
      rcases hrv with h | h | h | h | h | h | h | h | h | h | h
      · have hrEq : r = 0 := UInt8.toNat_inj.mp h; subst hrEq
        change join64 (s0.regs.vgpr 2 i) (s0.regs.vgpr 3 i) = 0
        rw [hzero 2 (by decide), hzero 3 (by decide)]; rfl
      · have hrEq : r = 1 := UInt8.toNat_inj.mp h; subst hrEq
        change join64 (s0.regs.vgpr 4 i) (s0.regs.vgpr 5 i) =
          join64 (vram (laneRowDwordBase cfg w i + 48)) (vram (laneRowDwordBase cfg w i + 49))
        rw [hs0_vgpr_keep 4 (by omega) (by omega) (by omega),
            hs0_vgpr_keep 5 (by omega) (by omega) (by omega),
            hZ.2.2.2.2.2.2 4 (by decide), hZ.2.2.2.2.2.2 5 (by decide),
            (hsL_v45 i).1, (hsL_v45 i).2]
      · have hrEq : r = 2 := UInt8.toNat_inj.mp h; subst hrEq
        change join64 (s0.regs.vgpr 6 i) (s0.regs.vgpr 7 i) =
          join64 (vram (laneRowDwordBase cfg w i + 50)) (vram (laneRowDwordBase cfg w i + 51))
        rw [hs0_vgpr_keep 6 (by omega) (by omega) (by omega),
            hs0_vgpr_keep 7 (by omega) (by omega) (by omega),
            hZ.2.2.2.2.2.2 6 (by decide), hZ.2.2.2.2.2.2 7 (by decide),
            (hsL_v67 i).1, (hsL_v67 i).2]
      · have hrEq : r = 3 := UInt8.toNat_inj.mp h; subst hrEq
        change join64 (s0.regs.vgpr 8 i) (s0.regs.vgpr 9 i) = 0
        rw [hzero 8 (by decide), hzero 9 (by decide)]; rfl
      · have hrEq : r = 4 := UInt8.toNat_inj.mp h; subst hrEq
        change join64 (s0.regs.vgpr 10 i) (s0.regs.vgpr 11 i) = 0
        rw [hzero 10 (by decide), hzero 11 (by decide)]; rfl
      · have hrEq : r = 5 := UInt8.toNat_inj.mp h; subst hrEq
        change join64 (s0.regs.vgpr 12 i) (s0.regs.vgpr 13 i) = 0
        rw [hzero 12 (by decide), hzero 13 (by decide)]; rfl
      · have hrEq : r = 6 := UInt8.toNat_inj.mp h; subst hrEq
        change join64 (s0.regs.vgpr 14 i) (s0.regs.vgpr 15 i) = 0
        rw [hzero 14 (by decide), hzero 15 (by decide)]; rfl
      · have hrEq : r = 7 := UInt8.toNat_inj.mp h; subst hrEq
        change join64 (s0.regs.vgpr 16 i) (s0.regs.vgpr 17 i) = 0
        rw [hzero 16 (by decide), hzero 17 (by decide)]; rfl
      · have hrEq : r = 8 := UInt8.toNat_inj.mp h; subst hrEq
        change join64 (s0.regs.vgpr 18 i) (s0.regs.vgpr 19 i) = 0
        rw [hzero 18 (by decide), hzero 19 (by decide)]; rfl
      · have hrEq : r = 9 := UInt8.toNat_inj.mp h; subst hrEq
        change join64 (s0.regs.vgpr 20 i) (s0.regs.vgpr 21 i) = 0
        rw [hzero 20 (by decide), hzero 21 (by decide)]; rfl
      · have hrEq : r = 10 := UInt8.toNat_inj.mp h; subst hrEq
        change join64 (s0.regs.vgpr 22 i) (s0.regs.vgpr 23 i) = 0x200001000
        rw [congrFun hs0_v22 i, congrFun hs0_v23 i]; decide
    · intro r hr
      rw [initPtrOrigins_apply r hr]
      by_cases h10 : r == 10
      · have hrEq : r = 10 := beq_iff_eq.mp h10; subst hrEq
        simp [PtrOrigin.denotes, laneInitVmState, VmState.getReg]
      · simp [h10, PtrOrigin.denotes]
    · rw [hs0_vgpr_keep 24 (by omega) (by omega) (by omega),
          hs0_vgpr_keep 25 (by omega) (by omega) (by omega),
          hZ.2.2.2.2.2.2 24 (by decide), hZ.2.2.2.2.2.2 25 (by decide),
          (hsL_v2425 i).1, (hsL_v2425 i).2]
      rfl
    · rw [hs0_dirty]; dsimp only [laneInitVmState, gl0Read]; exact bytesMatchDwords_packDwordsLE 32 _
    · rw [hs0_dirty]; dsimp only [laneInitVmState, gl0Read]; exact bytesMatchDwords_packDwordsLE 16 _

/-! ### 5.3 CU Meter, Halt, Constant Load, 64-bit ALU, and 64-bit Compare Gadget Specs -/

private theorem validVecOp_vgpr (r : Nat) (wide : Bool) (h : r + 2 ≤ 256) :
    validVecOp (256 + r) wide = true := by
  unfold validVecOp
  rw [ite_eq_left (by omega)]
  cases wide <;> dsimp only [Bool.toNat, cond] <;> exact decide_eq_true (by omega)

private theorem validVecOp_inline (n : Nat) (wide : Bool) (h : n ≤ 80) :
    validVecOp (128 + n) wide = true := by
  unfold validVecOp
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  exact decide_eq_true (by omega)

private theorem readSrc32_vgpr (regs : ArchRegs) (r : Nat) (i : Lane) :
    readSrc32 regs (256 + r) i = regs.vgpr r i := by
  unfold readSrc32; rw [ite_eq_left (by omega)]; simp

private theorem readUpper32_vgpr (regs : ArchRegs) (r : Nat) (i : Lane) :
    readUpper32 regs (256 + r) i = regs.vgpr (r + 1) i := by
  unfold readUpper32
  have h : (decide (256 + r ≥ 256) || decide (256 + r < 128)) = true := by simp
  rw [h]; simp only [↓reduceIte, show 256 + r + 1 = 256 + (r + 1) by omega]
  exact readSrc32_vgpr regs (r + 1) i

private theorem readSrc32_inlinePos (regs : ArchRegs) (n : Nat) (hn : n ≤ 64) (i : Lane) :
    readSrc32 regs (128 + n) i = n.toUInt32 := by
  unfold readSrc32
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  simp

private theorem readUpper32_inlinePos (regs : ArchRegs) (n : Nat) (hn : n ≤ 64) (i : Lane) :
    readUpper32 regs (128 + n) i = 0 := by
  unfold readUpper32
  have h1 : (decide (128 + n ≥ 256) || decide (128 + n < 128)) = false := by
    simp; omega
  rw [h1]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_right (by omega)]

private theorem readSrc32_280 (regs : ArchRegs) (i : Lane) : readSrc32 regs 280 i = regs.vgpr 24 i :=
  readSrc32_vgpr regs 24 i
private theorem readSrc32_281 (regs : ArchRegs) (i : Lane) : readSrc32 regs 281 i = regs.vgpr 25 i :=
  readSrc32_vgpr regs 25 i
private theorem readSrc32_282 (regs : ArchRegs) (i : Lane) : readSrc32 regs 282 i = regs.vgpr 26 i :=
  readSrc32_vgpr regs 26 i
private theorem readSrc32_286 (regs : ArchRegs) (i : Lane) : readSrc32 regs 286 i = regs.vgpr 30 i :=
  readSrc32_vgpr regs 30 i
private theorem readSrc32_287 (regs : ArchRegs) (i : Lane) : readSrc32 regs 287 i = regs.vgpr 31 i :=
  readSrc32_vgpr regs 31 i
private theorem readSrc32_128 (regs : ArchRegs) (i : Lane) : readSrc32 regs 128 i = 0 :=
  readSrc32_inlinePos regs 0 (by omega) i
private theorem readSrc32_129 (regs : ArchRegs) (i : Lane) : readSrc32 regs 129 i = 1 :=
  readSrc32_inlinePos regs 1 (by omega) i
private theorem readMaskOp_106 (regs : ArchRegs) (i : Lane) : readMaskOp regs 106 i = regs.mask 106 i := rfl
private theorem readMaskOp_126 (regs : ArchRegs) (i : Lane) : readMaskOp regs 126 i = regs.mask 126 i := rfl

private theorem step_vec_shl64 (vram : Vram) (d a b : Nat) (s : SyncWaveState)
    (herr : s.regs.err = none) (hd : d + 2 ≤ 256)
    (ha : validVecOp a false = true) (hb : validVecOp b true = true) :
    let res64 (i : Lane) :=
      shift true (join64 (readSrc32 s.regs b i) (readUpper32 s.regs b i))
        (readSrc32 s.regs a i).toUInt64
    syncStepInst vram (.vec .shl64 d a b 0 0) s =
      { s with
        regs := setVgprMasked
          (setVgprMasked s.regs d (s.regs.mask 126) (fun i => lo (res64 i)))
          (d + 1) (s.regs.mask 126) (fun i => hi (res64 i)) } := by
  unfold syncStepInst; rw [herr]; dsimp only [Option.isSome, evalInstCore, evalVecAlu]
  have hok : (!validVecOp a Vec.shl64.wideA ||
      (Vec.shl64 != Vec.mov && !validVecOp b Vec.shl64.wideB) ||
      (!Vec.shl64.isCmp && decide (d + 1 + Vec.shl64.wideD.toNat > 256)) ||
      (Vec.shl64.writeMask && !pair 0) || (Vec.shl64.readMask && !validMaskOp 0)) = false := by
    simp [Vec.wideA, Vec.wideB, Vec.wideD, Vec.isCmp, Vec.writeMask, Vec.readMask,
      Bool.toNat_true, ha, hb]; omega
  rw [hok]; rfl

private theorem step_vec_shr64 (vram : Vram) (d a b : Nat) (s : SyncWaveState)
    (herr : s.regs.err = none) (hd : d + 2 ≤ 256)
    (ha : validVecOp a false = true) (hb : validVecOp b true = true) :
    let res64 (i : Lane) :=
      shift false (join64 (readSrc32 s.regs b i) (readUpper32 s.regs b i))
        (readSrc32 s.regs a i).toUInt64
    syncStepInst vram (.vec .shr64 d a b 0 0) s =
      { s with
        regs := setVgprMasked
          (setVgprMasked s.regs d (s.regs.mask 126) (fun i => lo (res64 i)))
          (d + 1) (s.regs.mask 126) (fun i => hi (res64 i)) } := by
  unfold syncStepInst; rw [herr]; dsimp only [Option.isSome, evalInstCore, evalVecAlu]
  have hok : (!validVecOp a Vec.shr64.wideA ||
      (Vec.shr64 != Vec.mov && !validVecOp b Vec.shr64.wideB) ||
      (!Vec.shr64.isCmp && decide (d + 1 + Vec.shr64.wideD.toNat > 256)) ||
      (Vec.shr64.writeMask && !pair 0) || (Vec.shr64.readMask && !validMaskOp 0)) = false := by
    simp [Vec.wideA, Vec.wideB, Vec.wideD, Vec.isCmp, Vec.writeMask, Vec.readMask,
      Bool.toNat_true, ha, hb]; omega
  rw [hok]; rfl

private theorem step_vec_ashr64 (vram : Vram) (d a b : Nat) (s : SyncWaveState)
    (herr : s.regs.err = none) (hd : d + 2 ≤ 256)
    (ha : validVecOp a false = true) (hb : validVecOp b true = true) :
    let res64 (i : Lane) :=
      ashr64 (join64 (readSrc32 s.regs b i) (readUpper32 s.regs b i))
        (readSrc32 s.regs a i).toUInt64
    syncStepInst vram (.vec .ashr64 d a b 0 0) s =
      { s with
        regs := setVgprMasked
          (setVgprMasked s.regs d (s.regs.mask 126) (fun i => lo (res64 i)))
          (d + 1) (s.regs.mask 126) (fun i => hi (res64 i)) } := by
  unfold syncStepInst; rw [herr]; dsimp only [Option.isSome, evalInstCore, evalVecAlu]
  have hok : (!validVecOp a Vec.ashr64.wideA ||
      (Vec.ashr64 != Vec.mov && !validVecOp b Vec.ashr64.wideB) ||
      (!Vec.ashr64.isCmp && decide (d + 1 + Vec.ashr64.wideD.toNat > 256)) ||
      (Vec.ashr64.writeMask && !pair 0) || (Vec.ashr64.readMask && !validMaskOp 0)) = false := by
    simp [Vec.wideA, Vec.wideB, Vec.wideD, Vec.isCmp, Vec.writeMask, Vec.readMask,
      Bool.toNat_true, ha, hb]; omega
  rw [hok]; rfl

theorem emitChargeCu_spec (cfg : Rdna2AbiLayout) {numWaves : Nat}
    (w : Fin numWaves) (vram : Vram) (s : SyncWaveState)
    (hinv : WaveStructInv cfg w s) :
    let s' := syncRunCode vram emitChargeCu s
    WaveStructInv cfg w s' ∧
    s'.gl0Dirty = s.gl0Dirty ∧
    (∀ m, m ≠ 106 → m ≠ 126 → s'.regs.mask m = s.regs.mask m) ∧
    (∀ i : Lane, s.regs.mask 126 i = false →
      s'.regs.mask 126 i = false ∧ LaneFrameEq cfg w vram s s' i) ∧
    (∀ (i : Lane) {pc : Nat} {env : PtrEnv} {vm : VmState},
      s.regs.mask 126 i = true →
      LaneLiveRel cfg w vram s i pc env vm →
      if vm.cu ≤ 0 then
        s'.regs.mask 126 i = false ∧ LaneHaltedRel cfg w vram s' i .outOfCompute vm
      else
        s'.regs.mask 126 i = true ∧
        LaneLiveRel cfg w vram s' i pc env { vm with cu := vm.cu - 1 }) := by
  dsimp only [emitChargeCu, Code.ofList, syncRunCode]
  -- step 1: v_cmp_le_i64 vcc, v[24:25], 0
  generalize h1 : syncStepInst vram (.vec (.cmp .le true false true) 106 280 128 106 0) s = s1
  have hs1 := h1.symm.trans (step_vec_cmp vram .le true true 280 128 106 s hinv.err_none
    (validVecOp_vgpr 24 true (by omega)) (validVecOp_inline 0 true (by omega)) (by decide))
  have hs1_err : s1.regs.err = none := by rw [hs1]; exact hinv.err_none
  -- step 2: v_cndmask_b32 v26, v26, 1, vcc
  generalize h2 : syncStepInst vram (.vec .select 26 282 129 0 106) s1 = s2
  have hs2 := h2.symm.trans (step_vec_select vram 26 282 129 106 s1 hs1_err (by omega)
    (validVecOp_vgpr 26 false (by omega)) (validVecOp_inline 1 false (by omega)) (by decide))
  have hs2_err : s2.regs.err = none := by rw [hs2]; exact hs1_err
  -- step 3: s_andn2_b64 exec, exec, vcc
  generalize h3 : syncStepInst vram (.slogic .andn2 126 126 106 true) s2 = s3
  have hs3 := h3.symm.trans (step_slogic64 vram .andn2 126 126 106 s2 hs2_err (by decide) (by decide) (by decide))
  have hs3_err : s3.regs.err = none := by rw [hs3]; exact hs2_err
  -- step 4: v_sub_co_u32 v24, vcc, v24, 1
  generalize h4 : syncStepInst vram (.vec (.carry true false false) 24 280 129 106 0) s3 = s4
  have hs4 := h4.symm.trans (step_vec_carry vram true false 24 280 129 106 0 s3 hs3_err (by omega)
    (validVecOp_vgpr 24 false (by omega)) (validVecOp_inline 1 false (by omega)) (by decide) (Or.inl rfl))
  have hs4_err : s4.regs.err = none := by rw [hs4]; exact hs3_err
  -- step 5: v_subb_co_u32 v25, vcc, v25, 0, vcc
  generalize h5 : syncStepInst vram (.vec (.carry true false true) 25 281 128 106 106) s4 = s5
  have hs5 := h5.symm.trans (step_vec_carry vram true true 25 281 128 106 106 s4 hs4_err (by omega)
    (validVecOp_vgpr 25 false (by omega)) (validVecOp_inline 0 false (by omega)) (by decide) (Or.inr (by decide)))
  -- Helper facts about `s1..s5`
  have hvcc1 : ∀ i : Lane, s1.regs.mask 106 i =
      (s.regs.mask 126 i && Cmp.le.testSigned64 (join64 (s.regs.vgpr 24 i) (s.regs.vgpr 25 i)) 0) := by
    intro i; rw [hs1]
    simp only [setMask, beq_self_eq_true, ↓reduceIte]
    rw [show (280 : Nat) = 256 + 24 by omega, readSrc32_vgpr, readUpper32_vgpr,
        show (128 : Nat) = 128 + 0 by omega, readSrc32_inlinePos _ 0 (by omega),
        readUpper32_inlinePos _ 0 (by omega)]
    rfl
  have hexec3 : ∀ i : Lane, s3.regs.mask 126 i = (s.regs.mask 126 i && !s1.regs.mask 106 i) := by
    intro i; rw [hs3, hs2]; simp [setMask, setVgprMasked, readMaskOp, hs1]
  have hexec5 : ∀ i : Lane, s5.regs.mask 126 i = s3.regs.mask 126 i := by
    intro i; rw [hs5, hs4]; simp [setMask, setVgprMasked]
  have hdirty5 : s5.gl0Dirty = s.gl0Dirty := by rw [hs5, hs4, hs3, hs2, hs1]
  have hlog5 : s5.log = s.log := by rw [hs5, hs4, hs3, hs2, hs1]
  have hvgpr_other : ∀ r, r ≠ 24 → r ≠ 25 → r ≠ 26 → s5.regs.vgpr r = s.regs.vgpr r := by
    intro r h24 h25 h26
    funext i; rw [hs5, hs4, hs3, hs2, hs1]
    simp [setMask, setVgprMasked, h24, h25, h26]
  refine ⟨?_, hdirty5, ?_, ?_, ?_⟩
  · refine ⟨by rw [hs5]; exact hs4_err, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; rw [hs5, hs4, hs3, hs2, hs1]; exact hinv.sgpr_desc j
    · rw [hvgpr_other 0 (by omega) (by omega) (by omega)]; exact hinv.v0_eq
    · funext i; rw [hs5, hs4, hs3, hs2, hs1]; simp [setMask, setVgprMasked, hinv.mask4_eq]
    · rw [hlog5]; exact hinv.writes_ok
    · rw [hlog5]; exact hinv.reads_ok
  · intro m hm106 hm126
    funext i; rw [hs5, hs4, hs3, hs2, hs1]
    simp [setMask, setVgprMasked, hm106, hm126]
  · intro i hexf
    have hex3f : s3.regs.mask 126 i = false := by rw [hexec3, hexf]; rfl
    have hex5f : s5.regs.mask 126 i = false := (hexec5 i).trans hex3f
    have hex4f : s4.regs.mask 126 i = false := by rw [hs4]; simpa [setMask, setVgprMasked] using hex3f
    have hex1f : s1.regs.mask 126 i = false := by rw [hs1]; simpa [setMask] using hexf
    refine ⟨hex5f, ?_, fun k _ => by rw [hdirty5]⟩
    intro r _
    by_cases h25 : r = 25
    · subst h25
      have a1 : s5.regs.vgpr 25 i = s4.regs.vgpr 25 i := by rw [hs5]; simp [setMask, setVgprMasked, hex4f]
      have a2 : s4.regs.vgpr 25 i = s.regs.vgpr 25 i := by rw [hs4, hs3, hs2, hs1]; simp [setMask, setVgprMasked]
      exact a1.trans a2
    by_cases h24 : r = 24
    · subst h24
      have a1 : s5.regs.vgpr 24 i = s4.regs.vgpr 24 i := by rw [hs5]; simp [setMask, setVgprMasked]
      have a2 : s4.regs.vgpr 24 i = s3.regs.vgpr 24 i := by rw [hs4]; simp [setMask, setVgprMasked, hex3f]
      have a3 : s3.regs.vgpr 24 i = s.regs.vgpr 24 i := by rw [hs3, hs2, hs1]; simp [setMask, setVgprMasked]
      exact a1.trans (a2.trans a3)
    by_cases h26 : r = 26
    · subst h26
      have a1 : s5.regs.vgpr 26 i = s2.regs.vgpr 26 i := by rw [hs5, hs4, hs3]; simp [setMask, setVgprMasked]
      have a2 : s2.regs.vgpr 26 i = s1.regs.vgpr 26 i := by rw [hs2]; simp [setVgprMasked, hex1f]
      have a3 : s1.regs.vgpr 26 i = s.regs.vgpr 26 i := by rw [hs1]; simp [setMask]
      exact a1.trans (a2.trans a3)
    · rw [hvgpr_other r h24 h25 h26]
  · intro i pc env vm hext hrel
    have htest : Cmp.le.testSigned64 (join64 (s.regs.vgpr 24 i) (s.regs.vgpr 25 i)) 0 =
        decide (vm.cu ≤ 0) := by
      rw [hrel.cu_eq]; rfl
    have hvcc_i : s1.regs.mask 106 i = decide (vm.cu ≤ 0) := by
      rw [hvcc1, hext, Bool.true_and, htest]
    by_cases hcu : vm.cu ≤ 0
    · simp only [hcu, ↓reduceIte, decide_true] at hvcc_i ⊢
      have hex3f : s3.regs.mask 126 i = false := by rw [hexec3, hext, hvcc_i]; rfl
      have hex4f : s4.regs.mask 126 i = false := by rw [hs4]; simpa [setMask, setVgprMasked] using hex3f
      have hex5f : s5.regs.mask 126 i = false := (hexec5 i).trans hex3f
      refine ⟨hex5f, ?_, ?_, ?_, ?_⟩
      · rw [hdirty5]; exact hrel.input_mem
      · rw [hvgpr_other 2 (by omega) (by omega) (by omega),
            hvgpr_other 3 (by omega) (by omega) (by omega)]
        exact hrel.reg_eq 0 (by decide)
      · have hv24 : s5.regs.vgpr 24 i = s.regs.vgpr 24 i := by
          have a1 : s5.regs.vgpr 24 i = s4.regs.vgpr 24 i := by rw [hs5]; simp [setMask, setVgprMasked]
          have a2 : s4.regs.vgpr 24 i = s3.regs.vgpr 24 i := by rw [hs4]; simp [setMask, setVgprMasked, hex3f]
          have a3 : s3.regs.vgpr 24 i = s.regs.vgpr 24 i := by rw [hs3, hs2, hs1]; simp [setMask, setVgprMasked]
          exact a1.trans (a2.trans a3)
        have hv25 : s5.regs.vgpr 25 i = s.regs.vgpr 25 i := by
          have a1 : s5.regs.vgpr 25 i = s4.regs.vgpr 25 i := by rw [hs5]; simp [setMask, setVgprMasked, hex4f]
          have a2 : s4.regs.vgpr 25 i = s.regs.vgpr 25 i := by rw [hs4, hs3, hs2, hs1]; simp [setMask, setVgprMasked]
          exact a1.trans a2
        rw [hv24, hv25]; exact hrel.cu_eq
      · have a1 : s5.regs.vgpr 26 i = s2.regs.vgpr 26 i := by rw [hs5, hs4, hs3]; simp [setMask, setVgprMasked]
        rw [a1, hs2]
        have hex1t : s1.regs.mask 126 i = true := by rw [hs1]; simpa [setMask] using hext
        simp [setVgprMasked, hex1t, readMaskOp_106, hvcc_i, readSrc32_129]; rfl
    · simp only [hcu, ↓reduceIte, decide_false] at hvcc_i ⊢
      have hex3t : s3.regs.mask 126 i = true := by rw [hexec3, hext, hvcc_i]; rfl
      have hex5t : s5.regs.mask 126 i = true := (hexec5 i).trans hex3t
      refine ⟨hex5t, hrel.pc_eq, hrel.regs_size, hrel.frames_nil, ?_, hrel.origin_ok, ?_,
        hrel.rodata_eq, hrel.heap_eq, hrel.ext_empty, hrel.stack_meta, hrel.input_meta, ?_, ?_⟩
      · intro r hr
        have hlo : regLoVgpr r ≤ 22 := by unfold regLoVgpr; omega
        have hhi : regHiVgpr r ≤ 23 := by unfold regHiVgpr; omega
        rw [hvgpr_other _ (by omega) (by omega) (by omega),
            hvgpr_other _ (by omega) (by omega) (by omega)]
        exact hrel.reg_eq r hr
      · have hex4t : s4.regs.mask 126 i = true := by rw [hs4]; simpa [setMask, setVgprMasked] using hex3t
        have hs3_24 : readSrc32 s3.regs 280 i = s.regs.vgpr 24 i := by
          rw [show (280 : Nat) = 256 + 24 by omega, readSrc32_vgpr, hs3, hs2, hs1]
          simp [setMask, setVgprMasked]
        have hs3_1 : readSrc32 s3.regs 129 i = 1 := readSrc32_inlinePos s3.regs 1 (by omega) i
        have hv24 : s5.regs.vgpr 24 i = (subCi (s.regs.vgpr 24 i) 1 false).1 := by
          rw [hs5, hs4]; simp [setMask, setVgprMasked, hex3t, hs3_24, hs3_1]
        have hs4_25 : readSrc32 s4.regs 281 i = s.regs.vgpr 25 i := by
          rw [show (281 : Nat) = 256 + 25 by omega, readSrc32_vgpr, hs4, hs3, hs2, hs1]
          simp [setMask, setVgprMasked]
        have hs4_0 : readSrc32 s4.regs 128 i = 0 := readSrc32_inlinePos s4.regs 0 (by omega) i
        have hs4_c : readMaskOp s4.regs 106 i = (subCi (s.regs.vgpr 24 i) 1 false).2 := by
          unfold readMaskOp
          simp only [show (106 == 193) = false by decide, show (106 == 128) = false by decide,
            Bool.false_eq_true, ↓reduceIte]
          rw [hs4]; simp [setMask, hex3t, hs3_24, hs3_1]
        have hv25 : s5.regs.vgpr 25 i =
            (subCi (s.regs.vgpr 25 i) 0 (subCi (s.regs.vgpr 24 i) 1 false).2).1 := by
          rw [hs5]; simp [setMask, setVgprMasked, hex4t, hs4_25, hs4_0, hs4_c]
        rw [hv24, hv25]
        have hsub := sub_limbs (join64 (s.regs.vgpr 24 i) (s.regs.vgpr 25 i)) 1
        simp only [lo_join, hi_join, show lo 1 = 1 from rfl, show hi 1 = 0 from rfl, subCo] at hsub
        rw [hsub, hrel.cu_eq]; rfl
      · rw [hdirty5]; exact hrel.stack_mem
      · rw [hdirty5]; exact hrel.input_mem

theorem emitHaltActive_spec (cfg : Rdna2AbiLayout) {numWaves : Nat}
    (w : Fin numWaves) (vram : Vram) (s : SyncWaveState) (exitCode : ExitCode) (codeVal : Nat)
    (hinv : WaveStructInv cfg w s)
    (hcode : codeVal ≤ 64 ∧ codeVal.toUInt32 = exitCode.toUInt32) :
    let s' := syncRunCode vram (emitHaltActive codeVal) s
    WaveStructInv cfg w s' ∧
    s'.regs.mask 126 = (fun _ => false) ∧
    (∀ m, m ≠ 126 → s'.regs.mask m = s.regs.mask m) ∧
    (∀ i : Lane, s.regs.mask 126 i = false → LaneFrameEq cfg w vram s s' i) ∧
    (∀ (i : Lane) {pc : Nat} {env : PtrEnv} {vm : VmState},
      s.regs.mask 126 i = true →
      LaneLiveRel cfg w vram s i pc env vm →
      LaneHaltedRel cfg w vram s' i exitCode vm) := by
  dsimp only [emitHaltActive, Code.ofList, syncRunCode]
  rw [step_vec_mov vram 26 (128 + codeVal) s hinv.err_none (by omega)
    (validVecOp_inline codeVal false (by omega))]
  obtain ⟨s1, hs1⟩ : ∃ s1 : SyncWaveState,
      s1 = { s with regs := setVgprMasked s.regs 26 (s.regs.mask 126) (readSrc32 s.regs (128 + codeVal)) } := ⟨_, rfl⟩
  rw [← hs1]
  have hs1_err : s1.regs.err = none := by rw [hs1]; exact hinv.err_none
  rw [step_smov64 vram 126 128 s1 hs1_err (by decide) (by decide)]
  obtain ⟨s2, hs2⟩ : ∃ s2 : SyncWaveState,
      s2 = { s1 with regs := setMask s1.regs 126 (readMaskOp s1.regs 128) } := ⟨_, rfl⟩
  rw [← hs2]
  have hdirty : s2.gl0Dirty = s.gl0Dirty := by rw [hs2, hs1]
  have hlog : s2.log = s.log := by rw [hs2, hs1]
  have hvgpr_ne26 : ∀ r, r ≠ 26 → s2.regs.vgpr r = s.regs.vgpr r := by
    intro r hr; funext i; rw [hs2, hs1]; simp [setMask, setVgprMasked, hr]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by rw [hs2]; exact hs1_err, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; rw [hs2, hs1]; exact hinv.sgpr_desc j
    · rw [hvgpr_ne26 0 (by omega)]; exact hinv.v0_eq
    · funext i; rw [hs2, hs1]; simp [setMask, setVgprMasked, hinv.mask4_eq]
    · rw [hlog]; exact hinv.writes_ok
    · rw [hlog]; exact hinv.reads_ok
  · funext i; rw [hs2]; simp [setMask, readMaskOp]
  · intro m hm; funext i; rw [hs2, hs1]; simp [setMask, setVgprMasked, hm]
  · intro i hexf
    refine ⟨?_, fun _ _ => by rw [hdirty]⟩
    intro r _
    by_cases h26 : r = 26
    · subst h26; rw [hs2, hs1]; simp [setMask, setVgprMasked, hexf]
    · rw [hvgpr_ne26 r h26]
  · intro i pc env vm hext hrel
    refine ⟨by rw [hdirty]; exact hrel.input_mem, ?_, ?_, ?_⟩
    · rw [hvgpr_ne26 2 (by omega), hvgpr_ne26 3 (by omega)]; exact hrel.reg_eq 0 (by decide)
    · rw [hvgpr_ne26 24 (by omega), hvgpr_ne26 25 (by omega)]; exact hrel.cu_eq
    · rw [hs2, hs1]; simp only [setMask, setVgprMasked, beq_self_eq_true, ↓reduceIte, hext]
      rw [readSrc32_inlinePos s.regs codeVal hcode.1 i, hcode.2]

theorem emitLddw_spec (cfg : Rdna2AbiLayout) {numWaves : Nat}
    (w : Fin numWaves) (vram : Vram) (s : SyncWaveState) (dst : Reg) (imm : UInt64)
    (hinv : WaveStructInv cfg w s) (hdst : dst.toNat < 10) :
    let s' := syncRunCode vram (emitLddw dst imm) s
    WaveStructInv cfg w s' ∧
    s'.regs.mask = s.regs.mask ∧
    (∀ i : Lane, s.regs.mask 126 i = false → LaneFrameEq cfg w vram s s' i) ∧
    (∀ (i : Lane) {pc nextPc : Nat} {env : PtrEnv} {orig' : PtrOrigin} {vm : VmState},
      s.regs.mask 126 i = true →
      orig'.denotes imm →
      LaneLiveRel cfg w vram s i pc env vm →
      LaneLiveRel cfg w vram s' i nextPc (setPtrOrigin env dst orig')
        { vm.setReg dst imm with pc := nextPc }) := by
  unfold emitLddw
  rw [syncRunCode_append]
  have hdLo : regLoVgpr dst < 256 := by unfold regLoVgpr; omega
  have hdHi : regHiVgpr dst < 256 := by unfold regHiVgpr; omega
  rw [emitMovConst32Code_spec vram s (regLoVgpr dst) (lo imm) hinv.err_none hdLo]
  obtain ⟨s1, hs1⟩ : ∃ s1 : SyncWaveState,
      s1 = { s with regs := setVgprMasked s.regs (regLoVgpr dst) (s.regs.mask 126) (fun _ => lo imm) } := ⟨_, rfl⟩
  rw [← hs1]
  have hs1_err : s1.regs.err = none := by rw [hs1]; exact hinv.err_none
  rw [emitMovConst32Code_spec vram s1 (regHiVgpr dst) (hi imm) hs1_err hdHi]
  obtain ⟨s2, hs2⟩ : ∃ s2 : SyncWaveState,
      s2 = { s1 with regs := setVgprMasked s1.regs (regHiVgpr dst) (s1.regs.mask 126) (fun _ => hi imm) } := ⟨_, rfl⟩
  rw [← hs2]
  have hdirty : s2.gl0Dirty = s.gl0Dirty := by rw [hs2, hs1]
  have hlog : s2.log = s.log := by rw [hs2, hs1]
  have hmask : s2.regs.mask = s.regs.mask := by rw [hs2, hs1]; rfl
  have hneLoHi : regLoVgpr dst ≠ regHiVgpr dst := by unfold regLoVgpr regHiVgpr; omega
  have hvgpr_keep : ∀ r, r ≠ regLoVgpr dst → r ≠ regHiVgpr dst → s2.regs.vgpr r = s.regs.vgpr r := by
    intro r h1 h2; funext i; rw [hs2, hs1]; simp [setVgprMasked, h1, h2]
  refine ⟨?_, hmask, ?_, ?_⟩
  · refine ⟨by rw [hs2]; exact hs1_err, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; rw [hs2, hs1]; exact hinv.sgpr_desc j
    · rw [hvgpr_keep 0 (by unfold regLoVgpr; omega) (by unfold regHiVgpr; omega)]; exact hinv.v0_eq
    · rw [hmask]; exact hinv.mask4_eq
    · rw [hlog]; exact hinv.writes_ok
    · rw [hlog]; exact hinv.reads_ok
  · intro i hexf
    refine ⟨?_, fun _ _ => by rw [hdirty]⟩
    intro r _
    rw [hs2, hs1]; simp [setVgprMasked, hexf]
  · intro i pc nextPc env orig' vm hext horig hrel
    refine ⟨rfl, by simpa [VmState.setReg, array_set_bang_size] using hrel.regs_size, hrel.frames_nil,
      ?_, ?_, ?_, hrel.rodata_eq, hrel.heap_eq, hrel.ext_empty, hrel.stack_meta, hrel.input_meta,
      by rw [hdirty]; exact hrel.stack_mem, by rw [hdirty]; exact hrel.input_mem⟩
    · intro r hr
      change join64 _ _ = (vm.setReg dst imm).getReg r
      by_cases hrd : r = dst
      · subst hrd
        rw [vmState_getReg_setReg_self _ _ _ (by rw [hrel.regs_size]; omega)]
        have hvLo : s2.regs.vgpr (regLoVgpr r) i = lo imm := by
          rw [hs2, hs1]; simp [setVgprMasked, hneLoHi, hext]
        have hvHi : s2.regs.vgpr (regHiVgpr r) i = hi imm := by
          rw [hs2, hs1]; simp [setVgprMasked, hext]
        rw [hvLo, hvHi, join_split]
      · rw [vmState_getReg_setReg_ne _ _ _ _ hrd]
        have h1 : regLoVgpr r ≠ regLoVgpr dst := by
          intro h; apply hrd; apply UInt8.toNat_inj.mp; unfold regLoVgpr at h; omega
        have h2 : regLoVgpr r ≠ regHiVgpr dst := by unfold regLoVgpr regHiVgpr; omega
        have h3 : regHiVgpr r ≠ regLoVgpr dst := by unfold regLoVgpr regHiVgpr; omega
        have h4 : regHiVgpr r ≠ regHiVgpr dst := by
          intro h; apply hrd; apply UInt8.toNat_inj.mp; unfold regHiVgpr at h; omega
        rw [hvgpr_keep _ h1 h2, hvgpr_keep _ h3 h4]
        exact hrel.reg_eq r hr
    · intro r hr
      change (setPtrOrigin env dst orig' r).denotes ((vm.setReg dst imm).getReg r)
      rw [setPtrOrigin_apply _ _ _ r hr]
      by_cases hrd : r == dst
      · have heq := beq_iff_eq.mp hrd; subst heq
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [vmState_getReg_setReg_self _ _ _ (by rw [hrel.regs_size]; omega)]
        exact horig
      · simp only [hrd, Bool.false_eq_true, ↓reduceIte]
        have hne : r ≠ dst := fun h => hrd (beq_iff_eq.mpr h)
        rw [vmState_getReg_setReg_ne _ _ _ _ hne]
        exact hrel.origin_ok r hr
    · rw [hvgpr_keep 24 (by unfold regLoVgpr; omega) (by unfold regHiVgpr; omega),
          hvgpr_keep 25 (by unfold regLoVgpr; omega) (by unfold regHiVgpr; omega)]
      exact hrel.cu_eq

theorem emitLoadImm28_spec (cfg : Rdna2AbiLayout) {numWaves : Nat}
    (w : Fin numWaves) (vram : Vram) (s : SyncWaveState) (b : UInt64)
    (hinv : WaveStructInv cfg w s) :
    let s' := syncRunCode vram (emitLoadImm28 b) s
    WaveStructInv cfg w s' ∧
    s'.regs.mask = s.regs.mask ∧
    (∀ i : Lane, LaneFrameEq cfg w vram s s' i) ∧
    (∀ i : Lane, s.regs.mask 126 i = true →
      s'.regs.vgpr 28 i = lo b ∧ s'.regs.vgpr 29 i = hi b) := by
  unfold emitLoadImm28
  rw [syncRunCode_append, emitMovConst32Code_spec vram s 28 (lo b) hinv.err_none (by omega)]
  obtain ⟨s1, hs1⟩ : ∃ s1 : SyncWaveState,
      s1 = { s with regs := setVgprMasked s.regs 28 (s.regs.mask 126) (fun _ => lo b) } := ⟨_, rfl⟩
  rw [← hs1]
  have hs1_err : s1.regs.err = none := by rw [hs1]; exact hinv.err_none
  rw [emitMovConst32Code_spec vram s1 29 (hi b) hs1_err (by omega)]
  obtain ⟨s2, hs2⟩ : ∃ s2 : SyncWaveState,
      s2 = { s1 with regs := setVgprMasked s1.regs 29 (s1.regs.mask 126) (fun _ => hi b) } := ⟨_, rfl⟩
  rw [← hs2]
  have hdirty : s2.gl0Dirty = s.gl0Dirty := by rw [hs2, hs1]
  have hlog : s2.log = s.log := by rw [hs2, hs1]
  have hmask : s2.regs.mask = s.regs.mask := by rw [hs2, hs1]; rfl
  have hvgpr_lt28 : ∀ r < 28, s2.regs.vgpr r = s.regs.vgpr r := by
    intro r hr; funext i; rw [hs2, hs1]; simp [setVgprMasked, show r ≠ 28 by omega, show r ≠ 29 by omega]
  refine ⟨?_, hmask, ?_, ?_⟩
  · refine ⟨by rw [hs2]; exact hs1_err, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; rw [hs2, hs1]; exact hinv.sgpr_desc j
    · rw [hvgpr_lt28 0 (by omega)]; exact hinv.v0_eq
    · rw [hmask]; exact hinv.mask4_eq
    · rw [hlog]; exact hinv.writes_ok
    · rw [hlog]; exact hinv.reads_ok
  · intro i
    refine ⟨fun r hr => congrFun (hvgpr_lt28 r hr) i, fun _ _ => by rw [hdirty]⟩
  · intro i hext
    rw [hs2, hs1]; simp [setVgprMasked, hext]

theorem emitAlu64Pair_spec (cfg : Rdna2AbiLayout) {numWaves : Nat}
    (w : Fin numWaves) (vram : Vram) (s : SyncWaveState)
    (ver : Version) (isImm : Bool) (op : AluOp) (dst : Reg) (sLo : Nat) (body : Code)
    (hinv : WaveStructInv cfg w s)
    (hdst : dst.toNat < 10) (hsLo : sLo ≤ 28 ∧ sLo % 2 = 0 ∧ sLo ≠ 0 ∧ sLo ≠ 24 ∧ sLo ≠ 26)
    (hemit : emitAlu64Pair ver isImm op dst sLo = some body) :
    let s' := syncRunCode vram body s
    WaveStructInv cfg w s' ∧
    (∀ m, m ≠ 106 → s'.regs.mask m = s.regs.mask m) ∧
    (∀ i : Lane, s.regs.mask 126 i = false → LaneFrameEq cfg w vram s s' i) ∧
    (∀ i : Lane, s.regs.mask 126 i = true →
      let a64 := join64 (s.regs.vgpr (regLoVgpr dst) i) (s.regs.vgpr (regHiVgpr dst) i)
      let b64 := join64 (s.regs.vgpr sLo i) (s.regs.vgpr (sLo + 1) i)
      ∃ res64,
        evalAlu64 ver op isImm a64 b64 = some res64 ∧
        join64 (s'.regs.vgpr (regLoVgpr dst) i) (s'.regs.vgpr (regHiVgpr dst) i) = res64 ∧
        (∀ r < 28, r ≠ regLoVgpr dst → r ≠ regHiVgpr dst → s'.regs.vgpr r i = s.regs.vgpr r i) ∧
        (∀ k < 64,
          gl0Read vram s'.gl0Dirty (laneRowDwordBase cfg w i + k.toUInt64) =
          gl0Read vram s.gl0Dirty (laneRowDwordBase cfg w i + k.toUInt64))) := by
  have hdLo_le : regLoVgpr dst ≤ 20 := by unfold regLoVgpr; omega
  have hdHi_eq : regHiVgpr dst = regLoVgpr dst + 1 := by unfold regLoVgpr regHiVgpr; omega
  have hdLo_pos : regLoVgpr dst ≥ 2 := by unfold regLoVgpr; omega
  have hdLo_even : regLoVgpr dst % 2 = 0 := by unfold regLoVgpr; omega
  cases op <;> simp only [emitAlu64Pair] at hemit
  all_goals try cases hemit
  -- 1. `.add`
  · dsimp only [Code.ofList, syncRunCode]
    generalize h1 : syncStepInst vram (.vec (.carry false false false) 30 (256 + regLoVgpr dst) (256 + sLo) 106 0) s = s1
    have hs1 := h1.symm.trans (step_vec_carry vram false false 30 (256 + regLoVgpr dst) (256 + sLo) 106 0 s hinv.err_none
      (by omega) (validVecOp_vgpr _ false (by omega)) (validVecOp_vgpr _ false (by omega))
      (by decide) (Or.inl rfl))
    have hs1_err : s1.regs.err = none := by rw [hs1]; exact hinv.err_none
    generalize h2 : syncStepInst vram (.vec (.carry false false true) 31 (256 + regHiVgpr dst) (256 + (sLo + 1)) 106 106) s1 = s2
    have hs2 := h2.symm.trans (step_vec_carry vram false true 31 (256 + regHiVgpr dst) (256 + (sLo + 1)) 106 106 s1 hs1_err
      (by omega) (validVecOp_vgpr _ false (by omega)) (validVecOp_vgpr _ false (by omega))
      (by decide) (Or.inr (by decide)))
    have hs2_err : s2.regs.err = none := by rw [hs2]; exact hs1_err
    generalize h3 : syncStepInst vram (.vec .mov (regLoVgpr dst) 286 0 0 0) s2 = s3
    have hs3 := h3.symm.trans (step_vec_mov vram (regLoVgpr dst) 286 s2 hs2_err (by omega) (validVecOp_vgpr 30 false (by omega)))
    have hs3_err : s3.regs.err = none := by rw [hs3]; exact hs2_err
    generalize h4 : syncStepInst vram (.vec .mov (regHiVgpr dst) 287 0 0 0) s3 = s4
    have hs4 := h4.symm.trans (step_vec_mov vram (regHiVgpr dst) 287 s3 hs3_err (by omega) (validVecOp_vgpr 31 false (by omega)))
    have hdirty : s4.gl0Dirty = s.gl0Dirty := by rw [hs4, hs3, hs2, hs1]
    have hlog : s4.log = s.log := by rw [hs4, hs3, hs2, hs1]
    have hmask : ∀ m, m ≠ 106 → s4.regs.mask m = s.regs.mask m := by
      intro m hm; funext i; rw [hs4, hs3, hs2, hs1]; simp [setMask, setVgprMasked, hm]
    have hvgpr_keep : ∀ r < 28, r ≠ regLoVgpr dst → r ≠ regHiVgpr dst → s4.regs.vgpr r = s.regs.vgpr r := by
      intro r hr h1 h2; funext i; rw [hs4, hs3, hs2, hs1]
      simp [setMask, setVgprMasked, h1, h2, show r ≠ 30 by omega, show r ≠ 31 by omega]
    refine ⟨⟨by rw [hs4]; exact hs3_err, fun j => by rw [hs4, hs3, hs2, hs1]; exact hinv.sgpr_desc j,
      by rw [hvgpr_keep 0 (by omega) (by omega) (by omega)]; exact hinv.v0_eq,
      by rw [hmask 4 (by omega)]; exact hinv.mask4_eq,
      by rw [hlog]; exact hinv.writes_ok, by rw [hlog]; exact hinv.reads_ok⟩, hmask, ?_, ?_⟩
    · intro i hexf; refine ⟨fun r hr => ?_, fun _ _ => by rw [hdirty]⟩
      rw [hs4, hs3, hs2, hs1]; simp [setMask, setVgprMasked, hexf]
    · intro i hext
      refine ⟨_, rfl, ?_, fun r hr h1 h2 => congrFun (hvgpr_keep r hr h1 h2) i, fun _ _ => by rw [hdirty]⟩
      have hex1 : s1.regs.mask 126 i = true := by rw [hs1]; simpa [setMask, setVgprMasked] using hext
      have hex2 : s2.regs.mask 126 i = true := by rw [hs2]; simpa [setMask, setVgprMasked] using hex1
      have hex3 : s3.regs.mask 126 i = true := by rw [hs3]; simpa [setVgprMasked] using hex2
      have hv30_2 : s2.regs.vgpr 30 i = (addCi (s.regs.vgpr (regLoVgpr dst) i) (s.regs.vgpr sLo i) false).1 := by
        rw [hs2, hs1]; simp [setMask, setVgprMasked, hext, readSrc32_vgpr]
      have hc_1 : readMaskOp s1.regs 106 i = (addCi (s.regs.vgpr (regLoVgpr dst) i) (s.regs.vgpr sLo i) false).2 := by
        rw [readMaskOp_106, hs1]; simp [setMask, hext, readSrc32_vgpr]
      have hs1_hi : s1.regs.vgpr (regHiVgpr dst) i = s.regs.vgpr (regHiVgpr dst) i := by
        rw [hs1]; simp [setMask, setVgprMasked, show regHiVgpr dst ≠ 30 by omega]
      have hs1_shi : s1.regs.vgpr (sLo + 1) i = s.regs.vgpr (sLo + 1) i := by
        rw [hs1]; simp [setMask, setVgprMasked, show sLo + 1 ≠ 30 by omega]
      have hv31_3 : s3.regs.vgpr 31 i =
          (addCi (s.regs.vgpr (regHiVgpr dst) i) (s.regs.vgpr (sLo + 1) i)
            (addCi (s.regs.vgpr (regLoVgpr dst) i) (s.regs.vgpr sLo i) false).2).1 := by
        have a1 : s3.regs.vgpr 31 i = s2.regs.vgpr 31 i := by
          rw [hs3]; simp [setVgprMasked, show 31 ≠ regLoVgpr dst by omega]
        rw [a1, hs2]; simp [setMask, setVgprMasked, hex1, hc_1, readSrc32_vgpr, hs1_hi, hs1_shi]
      have hlo4 : s4.regs.vgpr (regLoVgpr dst) i = s2.regs.vgpr 30 i := by
        have a1 : s4.regs.vgpr (regLoVgpr dst) i = s3.regs.vgpr (regLoVgpr dst) i := by
          rw [hs4]; simp [setVgprMasked, show regLoVgpr dst ≠ regHiVgpr dst by omega]
        rw [a1, hs3]; simp [setVgprMasked, hex2, readSrc32_286]
      have hhi4 : s4.regs.vgpr (regHiVgpr dst) i = s3.regs.vgpr 31 i := by
        rw [hs4]; simp [setVgprMasked, hex3, readSrc32_287]
      rw [hlo4, hhi4, hv30_2, hv31_3]
      have hadd := add_limbs (join64 (s.regs.vgpr (regLoVgpr dst) i) (s.regs.vgpr (regHiVgpr dst) i))
        (join64 (s.regs.vgpr sLo i) (s.regs.vgpr (sLo + 1) i))
      simpa [lo_join, hi_join, addCo] using hadd
  -- 2. `.sub`
  · by_cases hswap : (isImm && ver.swapSubImm) = true
    · simp only [hswap, ↓reduceIte, Option.some.injEq] at hemit; subst hemit
      dsimp only [Code.ofList, syncRunCode]
      generalize h1 : syncStepInst vram (.vec (.carry true false false) 30 (256 + sLo) (256 + regLoVgpr dst) 106 0) s = s1
      have hs1 := h1.symm.trans (step_vec_carry vram true false 30 (256 + sLo) (256 + regLoVgpr dst) 106 0 s hinv.err_none
        (by omega) (validVecOp_vgpr _ false (by omega)) (validVecOp_vgpr _ false (by omega))
        (by decide) (Or.inl rfl))
      have hs1_err : s1.regs.err = none := by rw [hs1]; exact hinv.err_none
      generalize h2 : syncStepInst vram (.vec (.carry true false true) 31 (256 + (sLo + 1)) (256 + regHiVgpr dst) 106 106) s1 = s2
      have hs2 := h2.symm.trans (step_vec_carry vram true true 31 (256 + (sLo + 1)) (256 + regHiVgpr dst) 106 106 s1 hs1_err
        (by omega) (validVecOp_vgpr _ false (by omega)) (validVecOp_vgpr _ false (by omega))
        (by decide) (Or.inr (by decide)))
      have hs2_err : s2.regs.err = none := by rw [hs2]; exact hs1_err
      generalize h3 : syncStepInst vram (.vec .mov (regLoVgpr dst) 286 0 0 0) s2 = s3
      have hs3 := h3.symm.trans (step_vec_mov vram (regLoVgpr dst) 286 s2 hs2_err (by omega) (validVecOp_vgpr 30 false (by omega)))
      have hs3_err : s3.regs.err = none := by rw [hs3]; exact hs2_err
      generalize h4 : syncStepInst vram (.vec .mov (regHiVgpr dst) 287 0 0 0) s3 = s4
      have hs4 := h4.symm.trans (step_vec_mov vram (regHiVgpr dst) 287 s3 hs3_err (by omega) (validVecOp_vgpr 31 false (by omega)))
      have hdirty : s4.gl0Dirty = s.gl0Dirty := by rw [hs4, hs3, hs2, hs1]
      have hlog : s4.log = s.log := by rw [hs4, hs3, hs2, hs1]
      have hmask : ∀ m, m ≠ 106 → s4.regs.mask m = s.regs.mask m := by
        intro m hm; funext i; rw [hs4, hs3, hs2, hs1]; simp [setMask, setVgprMasked, hm]
      have hvgpr_keep : ∀ r < 28, r ≠ regLoVgpr dst → r ≠ regHiVgpr dst → s4.regs.vgpr r = s.regs.vgpr r := by
        intro r hr h1 h2; funext i; rw [hs4, hs3, hs2, hs1]
        simp [setMask, setVgprMasked, h1, h2, show r ≠ 30 by omega, show r ≠ 31 by omega]
      refine ⟨⟨by rw [hs4]; exact hs3_err, fun j => by rw [hs4, hs3, hs2, hs1]; exact hinv.sgpr_desc j,
        by rw [hvgpr_keep 0 (by omega) (by omega) (by omega)]; exact hinv.v0_eq,
        by rw [hmask 4 (by omega)]; exact hinv.mask4_eq,
        by rw [hlog]; exact hinv.writes_ok, by rw [hlog]; exact hinv.reads_ok⟩, hmask, ?_, ?_⟩
      · intro i hexf; refine ⟨fun r hr => ?_, fun _ _ => by rw [hdirty]⟩
        rw [hs4, hs3, hs2, hs1]; simp [setMask, setVgprMasked, hexf]
      · intro i hext
        simp only [evalAlu64, hswap, ↓reduceIte]
        refine ⟨_, rfl, ?_, fun r hr h1 h2 => congrFun (hvgpr_keep r hr h1 h2) i, fun _ _ => by rw [hdirty]⟩
        have hex1 : s1.regs.mask 126 i = true := by rw [hs1]; simpa [setMask, setVgprMasked] using hext
        have hex2 : s2.regs.mask 126 i = true := by rw [hs2]; simpa [setMask, setVgprMasked] using hex1
        have hex3 : s3.regs.mask 126 i = true := by rw [hs3]; simpa [setVgprMasked] using hex2
        have hv30_2 : s2.regs.vgpr 30 i = (subCi (s.regs.vgpr sLo i) (s.regs.vgpr (regLoVgpr dst) i) false).1 := by
          rw [hs2, hs1]; simp [setMask, setVgprMasked, hext, readSrc32_vgpr]
        have hc_1 : readMaskOp s1.regs 106 i = (subCi (s.regs.vgpr sLo i) (s.regs.vgpr (regLoVgpr dst) i) false).2 := by
          rw [readMaskOp_106, hs1]; simp [setMask, hext, readSrc32_vgpr]
        have hs1_hi : s1.regs.vgpr (regHiVgpr dst) i = s.regs.vgpr (regHiVgpr dst) i := by
          rw [hs1]; simp [setMask, setVgprMasked, show regHiVgpr dst ≠ 30 by omega]
        have hs1_shi : s1.regs.vgpr (sLo + 1) i = s.regs.vgpr (sLo + 1) i := by
          rw [hs1]; simp [setMask, setVgprMasked, show sLo + 1 ≠ 30 by omega]
        have hv31_3 : s3.regs.vgpr 31 i =
            (subCi (s.regs.vgpr (sLo + 1) i) (s.regs.vgpr (regHiVgpr dst) i)
              (subCi (s.regs.vgpr sLo i) (s.regs.vgpr (regLoVgpr dst) i) false).2).1 := by
          have a1 : s3.regs.vgpr 31 i = s2.regs.vgpr 31 i := by
            rw [hs3]; simp [setVgprMasked, show 31 ≠ regLoVgpr dst by omega]
          rw [a1, hs2]; simp [setMask, setVgprMasked, hex1, hc_1, readSrc32_vgpr, hs1_hi, hs1_shi]
        have hlo4 : s4.regs.vgpr (regLoVgpr dst) i = s2.regs.vgpr 30 i := by
          have a1 : s4.regs.vgpr (regLoVgpr dst) i = s3.regs.vgpr (regLoVgpr dst) i := by
            rw [hs4]; simp [setVgprMasked, show regLoVgpr dst ≠ regHiVgpr dst by omega]
          rw [a1, hs3]; simp [setVgprMasked, hex2, readSrc32_286]
        have hhi4 : s4.regs.vgpr (regHiVgpr dst) i = s3.regs.vgpr 31 i := by
          rw [hs4]; simp [setVgprMasked, hex3, readSrc32_287]
        rw [hlo4, hhi4, hv30_2, hv31_3]
        have hsub := sub_limbs (join64 (s.regs.vgpr sLo i) (s.regs.vgpr (sLo + 1) i))
          (join64 (s.regs.vgpr (regLoVgpr dst) i) (s.regs.vgpr (regHiVgpr dst) i))
        simpa [lo_join, hi_join, subCo] using hsub
    · simp only [hswap, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hemit; subst hemit
      dsimp only [Code.ofList, syncRunCode]
      generalize h1 : syncStepInst vram (.vec (.carry true false false) 30 (256 + regLoVgpr dst) (256 + sLo) 106 0) s = s1
      have hs1 := h1.symm.trans (step_vec_carry vram true false 30 (256 + regLoVgpr dst) (256 + sLo) 106 0 s hinv.err_none
        (by omega) (validVecOp_vgpr _ false (by omega)) (validVecOp_vgpr _ false (by omega))
        (by decide) (Or.inl rfl))
      have hs1_err : s1.regs.err = none := by rw [hs1]; exact hinv.err_none
      generalize h2 : syncStepInst vram (.vec (.carry true false true) 31 (256 + regHiVgpr dst) (256 + (sLo + 1)) 106 106) s1 = s2
      have hs2 := h2.symm.trans (step_vec_carry vram true true 31 (256 + regHiVgpr dst) (256 + (sLo + 1)) 106 106 s1 hs1_err
        (by omega) (validVecOp_vgpr _ false (by omega)) (validVecOp_vgpr _ false (by omega))
        (by decide) (Or.inr (by decide)))
      have hs2_err : s2.regs.err = none := by rw [hs2]; exact hs1_err
      generalize h3 : syncStepInst vram (.vec .mov (regLoVgpr dst) 286 0 0 0) s2 = s3
      have hs3 := h3.symm.trans (step_vec_mov vram (regLoVgpr dst) 286 s2 hs2_err (by omega) (validVecOp_vgpr 30 false (by omega)))
      have hs3_err : s3.regs.err = none := by rw [hs3]; exact hs2_err
      generalize h4 : syncStepInst vram (.vec .mov (regHiVgpr dst) 287 0 0 0) s3 = s4
      have hs4 := h4.symm.trans (step_vec_mov vram (regHiVgpr dst) 287 s3 hs3_err (by omega) (validVecOp_vgpr 31 false (by omega)))
      have hdirty : s4.gl0Dirty = s.gl0Dirty := by rw [hs4, hs3, hs2, hs1]
      have hlog : s4.log = s.log := by rw [hs4, hs3, hs2, hs1]
      have hmask : ∀ m, m ≠ 106 → s4.regs.mask m = s.regs.mask m := by
        intro m hm; funext i; rw [hs4, hs3, hs2, hs1]; simp [setMask, setVgprMasked, hm]
      have hvgpr_keep : ∀ r < 28, r ≠ regLoVgpr dst → r ≠ regHiVgpr dst → s4.regs.vgpr r = s.regs.vgpr r := by
        intro r hr h1 h2; funext i; rw [hs4, hs3, hs2, hs1]
        simp [setMask, setVgprMasked, h1, h2, show r ≠ 30 by omega, show r ≠ 31 by omega]
      refine ⟨⟨by rw [hs4]; exact hs3_err, fun j => by rw [hs4, hs3, hs2, hs1]; exact hinv.sgpr_desc j,
        by rw [hvgpr_keep 0 (by omega) (by omega) (by omega)]; exact hinv.v0_eq,
        by rw [hmask 4 (by omega)]; exact hinv.mask4_eq,
        by rw [hlog]; exact hinv.writes_ok, by rw [hlog]; exact hinv.reads_ok⟩, hmask, ?_, ?_⟩
      · intro i hexf; refine ⟨fun r hr => ?_, fun _ _ => by rw [hdirty]⟩
        rw [hs4, hs3, hs2, hs1]; simp [setMask, setVgprMasked, hexf]
      · intro i hext
        simp only [evalAlu64, hswap, Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, rfl, ?_, fun r hr h1 h2 => congrFun (hvgpr_keep r hr h1 h2) i, fun _ _ => by rw [hdirty]⟩
        have hex1 : s1.regs.mask 126 i = true := by rw [hs1]; simpa [setMask, setVgprMasked] using hext
        have hex2 : s2.regs.mask 126 i = true := by rw [hs2]; simpa [setMask, setVgprMasked] using hex1
        have hex3 : s3.regs.mask 126 i = true := by rw [hs3]; simpa [setVgprMasked] using hex2
        have hv30_2 : s2.regs.vgpr 30 i = (subCi (s.regs.vgpr (regLoVgpr dst) i) (s.regs.vgpr sLo i) false).1 := by
          rw [hs2, hs1]; simp [setMask, setVgprMasked, hext, readSrc32_vgpr]
        have hc_1 : readMaskOp s1.regs 106 i = (subCi (s.regs.vgpr (regLoVgpr dst) i) (s.regs.vgpr sLo i) false).2 := by
          rw [readMaskOp_106, hs1]; simp [setMask, hext, readSrc32_vgpr]
        have hs1_hi : s1.regs.vgpr (regHiVgpr dst) i = s.regs.vgpr (regHiVgpr dst) i := by
          rw [hs1]; simp [setMask, setVgprMasked, show regHiVgpr dst ≠ 30 by omega]
        have hs1_shi : s1.regs.vgpr (sLo + 1) i = s.regs.vgpr (sLo + 1) i := by
          rw [hs1]; simp [setMask, setVgprMasked, show sLo + 1 ≠ 30 by omega]
        have hv31_3 : s3.regs.vgpr 31 i =
            (subCi (s.regs.vgpr (regHiVgpr dst) i) (s.regs.vgpr (sLo + 1) i)
              (subCi (s.regs.vgpr (regLoVgpr dst) i) (s.regs.vgpr sLo i) false).2).1 := by
          have a1 : s3.regs.vgpr 31 i = s2.regs.vgpr 31 i := by
            rw [hs3]; simp [setVgprMasked, show 31 ≠ regLoVgpr dst by omega]
          rw [a1, hs2]; simp [setMask, setVgprMasked, hex1, hc_1, readSrc32_vgpr, hs1_hi, hs1_shi]
        have hlo4 : s4.regs.vgpr (regLoVgpr dst) i = s2.regs.vgpr 30 i := by
          have a1 : s4.regs.vgpr (regLoVgpr dst) i = s3.regs.vgpr (regLoVgpr dst) i := by
            rw [hs4]; simp [setVgprMasked, show regLoVgpr dst ≠ regHiVgpr dst by omega]
          rw [a1, hs3]; simp [setVgprMasked, hex2, readSrc32_286]
        have hhi4 : s4.regs.vgpr (regHiVgpr dst) i = s3.regs.vgpr 31 i := by
          rw [hs4]; simp [setVgprMasked, hex3, readSrc32_287]
        rw [hlo4, hhi4, hv30_2, hv31_3]
        have hsub := sub_limbs (join64 (s.regs.vgpr (regLoVgpr dst) i) (s.regs.vgpr (regHiVgpr dst) i))
          (join64 (s.regs.vgpr sLo i) (s.regs.vgpr (sLo + 1) i))
        simpa [lo_join, hi_join, subCo] using hsub
  -- 3. `.or`
  · dsimp only [Code.ofList, syncRunCode]
    generalize h1 : syncStepInst vram (.vec (.logic .bor) (regLoVgpr dst) (256 + regLoVgpr dst) (256 + sLo) 0 0) s = s1
    have hs1 := h1.symm.trans (step_vec_logic vram .bor (regLoVgpr dst) (256 + regLoVgpr dst) (256 + sLo) s hinv.err_none
      (by omega) (validVecOp_vgpr _ false (by omega)) (validVecOp_vgpr _ false (by omega)))
    have hs1_err : s1.regs.err = none := by rw [hs1]; exact hinv.err_none
    generalize h2 : syncStepInst vram (.vec (.logic .bor) (regHiVgpr dst) (256 + regHiVgpr dst) (256 + (sLo + 1)) 0 0) s1 = s2
    have hs2 := h2.symm.trans (step_vec_logic vram .bor (regHiVgpr dst) (256 + regHiVgpr dst) (256 + (sLo + 1)) s1 hs1_err
      (by omega) (validVecOp_vgpr _ false (by omega)) (validVecOp_vgpr _ false (by omega)))
    have hdirty : s2.gl0Dirty = s.gl0Dirty := by rw [hs2, hs1]
    have hlog : s2.log = s.log := by rw [hs2, hs1]
    have hmask : ∀ m, m ≠ 106 → s2.regs.mask m = s.regs.mask m := by intro m _; rw [hs2, hs1]; rfl
    have hvgpr_keep : ∀ r < 28, r ≠ regLoVgpr dst → r ≠ regHiVgpr dst → s2.regs.vgpr r = s.regs.vgpr r := by
      intro r _ h1 h2; funext i; rw [hs2, hs1]; simp [setVgprMasked, h1, h2]
    refine ⟨⟨by rw [hs2]; exact hs1_err, fun j => by rw [hs2, hs1]; exact hinv.sgpr_desc j,
      by rw [hvgpr_keep 0 (by omega) (by omega) (by omega)]; exact hinv.v0_eq,
      by rw [hmask 4 (by omega)]; exact hinv.mask4_eq,
      by rw [hlog]; exact hinv.writes_ok, by rw [hlog]; exact hinv.reads_ok⟩, hmask, ?_, ?_⟩
    · intro i hexf; refine ⟨fun r _ => ?_, fun _ _ => by rw [hdirty]⟩
      rw [hs2, hs1]; simp [setVgprMasked, hexf]
    · intro i hext
      refine ⟨_, rfl, ?_, fun r hr h1 h2 => congrFun (hvgpr_keep r hr h1 h2) i, fun _ _ => by rw [hdirty]⟩
      have hex1 : s1.regs.mask 126 i = true := by rw [hs1]; exact hext
      have hs1_hi : s1.regs.vgpr (regHiVgpr dst) i = s.regs.vgpr (regHiVgpr dst) i := by
        rw [hs1]; simp [setVgprMasked, show regHiVgpr dst ≠ regLoVgpr dst by omega]
      have hs1_shi : s1.regs.vgpr (sLo + 1) i = s.regs.vgpr (sLo + 1) i := by
        rw [hs1]; simp [setVgprMasked, show sLo + 1 ≠ regLoVgpr dst by omega]
      have hlo2 : s2.regs.vgpr (regLoVgpr dst) i = (s.regs.vgpr (regLoVgpr dst) i ||| s.regs.vgpr sLo i) := by
        rw [hs2, hs1]; simp [setVgprMasked, show regLoVgpr dst ≠ regHiVgpr dst by omega, hext, readSrc32_vgpr, Logic.eval]
      have hhi2 : s2.regs.vgpr (regHiVgpr dst) i = (s.regs.vgpr (regHiVgpr dst) i ||| s.regs.vgpr (sLo + 1) i) := by
        rw [hs2]; simp [setVgprMasked, hex1, readSrc32_vgpr, Logic.eval, hs1_hi, hs1_shi]
      rw [hlo2, hhi2]
      have hl := logic_limbs .bor (join64 (s.regs.vgpr (regLoVgpr dst) i) (s.regs.vgpr (regHiVgpr dst) i))
        (join64 (s.regs.vgpr sLo i) (s.regs.vgpr (sLo + 1) i))
      simpa [lo_join, hi_join, Logic.eval, Logic.wide] using hl
  -- 4. `.and`
  · dsimp only [Code.ofList, syncRunCode]
    generalize h1 : syncStepInst vram (.vec (.logic .band) (regLoVgpr dst) (256 + regLoVgpr dst) (256 + sLo) 0 0) s = s1
    have hs1 := h1.symm.trans (step_vec_logic vram .band (regLoVgpr dst) (256 + regLoVgpr dst) (256 + sLo) s hinv.err_none
      (by omega) (validVecOp_vgpr _ false (by omega)) (validVecOp_vgpr _ false (by omega)))
    have hs1_err : s1.regs.err = none := by rw [hs1]; exact hinv.err_none
    generalize h2 : syncStepInst vram (.vec (.logic .band) (regHiVgpr dst) (256 + regHiVgpr dst) (256 + (sLo + 1)) 0 0) s1 = s2
    have hs2 := h2.symm.trans (step_vec_logic vram .band (regHiVgpr dst) (256 + regHiVgpr dst) (256 + (sLo + 1)) s1 hs1_err
      (by omega) (validVecOp_vgpr _ false (by omega)) (validVecOp_vgpr _ false (by omega)))
    have hdirty : s2.gl0Dirty = s.gl0Dirty := by rw [hs2, hs1]
    have hlog : s2.log = s.log := by rw [hs2, hs1]
    have hmask : ∀ m, m ≠ 106 → s2.regs.mask m = s.regs.mask m := by intro m _; rw [hs2, hs1]; rfl
    have hvgpr_keep : ∀ r < 28, r ≠ regLoVgpr dst → r ≠ regHiVgpr dst → s2.regs.vgpr r = s.regs.vgpr r := by
      intro r _ h1 h2; funext i; rw [hs2, hs1]; simp [setVgprMasked, h1, h2]
    refine ⟨⟨by rw [hs2]; exact hs1_err, fun j => by rw [hs2, hs1]; exact hinv.sgpr_desc j,
      by rw [hvgpr_keep 0 (by omega) (by omega) (by omega)]; exact hinv.v0_eq,
      by rw [hmask 4 (by omega)]; exact hinv.mask4_eq,
      by rw [hlog]; exact hinv.writes_ok, by rw [hlog]; exact hinv.reads_ok⟩, hmask, ?_, ?_⟩
    · intro i hexf; refine ⟨fun r _ => ?_, fun _ _ => by rw [hdirty]⟩
      rw [hs2, hs1]; simp [setVgprMasked, hexf]
    · intro i hext
      refine ⟨_, rfl, ?_, fun r hr h1 h2 => congrFun (hvgpr_keep r hr h1 h2) i, fun _ _ => by rw [hdirty]⟩
      have hex1 : s1.regs.mask 126 i = true := by rw [hs1]; exact hext
      have hs1_hi : s1.regs.vgpr (regHiVgpr dst) i = s.regs.vgpr (regHiVgpr dst) i := by
        rw [hs1]; simp [setVgprMasked, show regHiVgpr dst ≠ regLoVgpr dst by omega]
      have hs1_shi : s1.regs.vgpr (sLo + 1) i = s.regs.vgpr (sLo + 1) i := by
        rw [hs1]; simp [setVgprMasked, show sLo + 1 ≠ regLoVgpr dst by omega]
      have hlo2 : s2.regs.vgpr (regLoVgpr dst) i = (s.regs.vgpr (regLoVgpr dst) i &&& s.regs.vgpr sLo i) := by
        rw [hs2, hs1]; simp [setVgprMasked, show regLoVgpr dst ≠ regHiVgpr dst by omega, hext, readSrc32_vgpr, Logic.eval]
      have hhi2 : s2.regs.vgpr (regHiVgpr dst) i = (s.regs.vgpr (regHiVgpr dst) i &&& s.regs.vgpr (sLo + 1) i) := by
        rw [hs2]; simp [setVgprMasked, hex1, readSrc32_vgpr, Logic.eval, hs1_hi, hs1_shi]
      rw [hlo2, hhi2]
      have hl := logic_limbs .band (join64 (s.regs.vgpr (regLoVgpr dst) i) (s.regs.vgpr (regHiVgpr dst) i))
        (join64 (s.regs.vgpr sLo i) (s.regs.vgpr (sLo + 1) i))
      simpa [lo_join, hi_join, Logic.eval, Logic.wide] using hl
  -- 5. `.lsh`
  · dsimp only [Code.ofList, syncRunCode]
    generalize h1 : syncStepInst vram (.vec .shl64 (regLoVgpr dst) (256 + sLo) (256 + regLoVgpr dst) 0 0) s = s1
    have hs1 := h1.symm.trans (step_vec_shl64 vram (regLoVgpr dst) (256 + sLo) (256 + regLoVgpr dst) s hinv.err_none
      (by omega) (validVecOp_vgpr _ false (by omega)) (validVecOp_vgpr _ true (by omega)))
    have hdirty : s1.gl0Dirty = s.gl0Dirty := by rw [hs1]
    have hlog : s1.log = s.log := by rw [hs1]
    have hmask : ∀ m, m ≠ 106 → s1.regs.mask m = s.regs.mask m := by intro m _; rw [hs1]; rfl
    have hvgpr_keep : ∀ r < 28, r ≠ regLoVgpr dst → r ≠ regHiVgpr dst → s1.regs.vgpr r = s.regs.vgpr r := by
      intro r _ h1 h2; funext i; rw [hs1, ← hdHi_eq]; simp [setVgprMasked, h1, h2]
    refine ⟨⟨by rw [hs1]; exact hinv.err_none, fun j => by rw [hs1]; exact hinv.sgpr_desc j,
      by rw [hvgpr_keep 0 (by omega) (by omega) (by omega)]; exact hinv.v0_eq,
      by rw [hmask 4 (by omega)]; exact hinv.mask4_eq,
      by rw [hlog]; exact hinv.writes_ok, by rw [hlog]; exact hinv.reads_ok⟩, hmask, ?_, ?_⟩
    · intro i hexf; refine ⟨fun r _ => ?_, fun _ _ => by rw [hdirty]⟩
      rw [hs1]; simp [setVgprMasked, hexf]
    · intro i hext
      refine ⟨_, rfl, ?_, fun r hr h1 h2 => congrFun (hvgpr_keep r hr h1 h2) i, fun _ _ => by rw [hdirty]⟩
      rw [hs1, hdHi_eq]
      have hne_d : (regLoVgpr dst == regLoVgpr dst + 1) = false := beq_false_of_ne (by omega)
      simp only [setVgprMasked, hne_d, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hext,
        readSrc32_vgpr, readUpper32_vgpr, join_split]
      have hsh := shift_lo true (join64 (s.regs.vgpr (regLoVgpr dst) i) (s.regs.vgpr (regLoVgpr dst + 1) i))
        (join64 (s.regs.vgpr sLo i) (s.regs.vgpr (sLo + 1) i))
      simpa [lo_join, hi_join, shift] using hsh
  -- 6. `.rsh`
  · dsimp only [Code.ofList, syncRunCode]
    generalize h1 : syncStepInst vram (.vec .shr64 (regLoVgpr dst) (256 + sLo) (256 + regLoVgpr dst) 0 0) s = s1
    have hs1 := h1.symm.trans (step_vec_shr64 vram (regLoVgpr dst) (256 + sLo) (256 + regLoVgpr dst) s hinv.err_none
      (by omega) (validVecOp_vgpr _ false (by omega)) (validVecOp_vgpr _ true (by omega)))
    have hdirty : s1.gl0Dirty = s.gl0Dirty := by rw [hs1]
    have hlog : s1.log = s.log := by rw [hs1]
    have hmask : ∀ m, m ≠ 106 → s1.regs.mask m = s.regs.mask m := by intro m _; rw [hs1]; rfl
    have hvgpr_keep : ∀ r < 28, r ≠ regLoVgpr dst → r ≠ regHiVgpr dst → s1.regs.vgpr r = s.regs.vgpr r := by
      intro r _ h1 h2; funext i; rw [hs1, ← hdHi_eq]; simp [setVgprMasked, h1, h2]
    refine ⟨⟨by rw [hs1]; exact hinv.err_none, fun j => by rw [hs1]; exact hinv.sgpr_desc j,
      by rw [hvgpr_keep 0 (by omega) (by omega) (by omega)]; exact hinv.v0_eq,
      by rw [hmask 4 (by omega)]; exact hinv.mask4_eq,
      by rw [hlog]; exact hinv.writes_ok, by rw [hlog]; exact hinv.reads_ok⟩, hmask, ?_, ?_⟩
    · intro i hexf; refine ⟨fun r _ => ?_, fun _ _ => by rw [hdirty]⟩
      rw [hs1]; simp [setVgprMasked, hexf]
    · intro i hext
      refine ⟨_, rfl, ?_, fun r hr h1 h2 => congrFun (hvgpr_keep r hr h1 h2) i, fun _ _ => by rw [hdirty]⟩
      rw [hs1, hdHi_eq]
      have hne_d : (regLoVgpr dst == regLoVgpr dst + 1) = false := beq_false_of_ne (by omega)
      simp only [setVgprMasked, hne_d, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hext,
        readSrc32_vgpr, readUpper32_vgpr, join_split]
      have hsh := shift_lo false (join64 (s.regs.vgpr (regLoVgpr dst) i) (s.regs.vgpr (regLoVgpr dst + 1) i))
        (join64 (s.regs.vgpr sLo i) (s.regs.vgpr (sLo + 1) i))
      simpa [lo_join, hi_join, shift] using hsh
  -- 7. `.xor`
  · dsimp only [Code.ofList, syncRunCode]
    generalize h1 : syncStepInst vram (.vec (.logic .xor) (regLoVgpr dst) (256 + regLoVgpr dst) (256 + sLo) 0 0) s = s1
    have hs1 := h1.symm.trans (step_vec_logic vram .xor (regLoVgpr dst) (256 + regLoVgpr dst) (256 + sLo) s hinv.err_none
      (by omega) (validVecOp_vgpr _ false (by omega)) (validVecOp_vgpr _ false (by omega)))
    have hs1_err : s1.regs.err = none := by rw [hs1]; exact hinv.err_none
    generalize h2 : syncStepInst vram (.vec (.logic .xor) (regHiVgpr dst) (256 + regHiVgpr dst) (256 + (sLo + 1)) 0 0) s1 = s2
    have hs2 := h2.symm.trans (step_vec_logic vram .xor (regHiVgpr dst) (256 + regHiVgpr dst) (256 + (sLo + 1)) s1 hs1_err
      (by omega) (validVecOp_vgpr _ false (by omega)) (validVecOp_vgpr _ false (by omega)))
    have hdirty : s2.gl0Dirty = s.gl0Dirty := by rw [hs2, hs1]
    have hlog : s2.log = s.log := by rw [hs2, hs1]
    have hmask : ∀ m, m ≠ 106 → s2.regs.mask m = s.regs.mask m := by intro m _; rw [hs2, hs1]; rfl
    have hvgpr_keep : ∀ r < 28, r ≠ regLoVgpr dst → r ≠ regHiVgpr dst → s2.regs.vgpr r = s.regs.vgpr r := by
      intro r _ h1 h2; funext i; rw [hs2, hs1]; simp [setVgprMasked, h1, h2]
    refine ⟨⟨by rw [hs2]; exact hs1_err, fun j => by rw [hs2, hs1]; exact hinv.sgpr_desc j,
      by rw [hvgpr_keep 0 (by omega) (by omega) (by omega)]; exact hinv.v0_eq,
      by rw [hmask 4 (by omega)]; exact hinv.mask4_eq,
      by rw [hlog]; exact hinv.writes_ok, by rw [hlog]; exact hinv.reads_ok⟩, hmask, ?_, ?_⟩
    · intro i hexf; refine ⟨fun r _ => ?_, fun _ _ => by rw [hdirty]⟩
      rw [hs2, hs1]; simp [setVgprMasked, hexf]
    · intro i hext
      refine ⟨_, rfl, ?_, fun r hr h1 h2 => congrFun (hvgpr_keep r hr h1 h2) i, fun _ _ => by rw [hdirty]⟩
      have hex1 : s1.regs.mask 126 i = true := by rw [hs1]; exact hext
      have hs1_hi : s1.regs.vgpr (regHiVgpr dst) i = s.regs.vgpr (regHiVgpr dst) i := by
        rw [hs1]; simp [setVgprMasked, show regHiVgpr dst ≠ regLoVgpr dst by omega]
      have hs1_shi : s1.regs.vgpr (sLo + 1) i = s.regs.vgpr (sLo + 1) i := by
        rw [hs1]; simp [setVgprMasked, show sLo + 1 ≠ regLoVgpr dst by omega]
      have hlo2 : s2.regs.vgpr (regLoVgpr dst) i = (s.regs.vgpr (regLoVgpr dst) i ^^^ s.regs.vgpr sLo i) := by
        rw [hs2, hs1]; simp [setVgprMasked, show regLoVgpr dst ≠ regHiVgpr dst by omega, hext, readSrc32_vgpr, Logic.eval]
      have hhi2 : s2.regs.vgpr (regHiVgpr dst) i = (s.regs.vgpr (regHiVgpr dst) i ^^^ s.regs.vgpr (sLo + 1) i) := by
        rw [hs2]; simp [setVgprMasked, hex1, readSrc32_vgpr, Logic.eval, hs1_hi, hs1_shi]
      rw [hlo2, hhi2]
      have hl := logic_limbs .xor (join64 (s.regs.vgpr (regLoVgpr dst) i) (s.regs.vgpr (regHiVgpr dst) i))
        (join64 (s.regs.vgpr sLo i) (s.regs.vgpr (sLo + 1) i))
      simpa [lo_join, hi_join, Logic.eval, Logic.wide] using hl
  -- 8. `.mov`
  · dsimp only [Code.ofList, syncRunCode]
    generalize h1 : syncStepInst vram (.vec .mov (regLoVgpr dst) (256 + sLo) 0 0 0) s = s1
    have hs1 := h1.symm.trans (step_vec_mov vram (regLoVgpr dst) (256 + sLo) s hinv.err_none (by omega) (validVecOp_vgpr _ false (by omega)))
    have hs1_err : s1.regs.err = none := by rw [hs1]; exact hinv.err_none
    generalize h2 : syncStepInst vram (.vec .mov (regHiVgpr dst) (256 + (sLo + 1)) 0 0 0) s1 = s2
    have hs2 := h2.symm.trans (step_vec_mov vram (regHiVgpr dst) (256 + (sLo + 1)) s1 hs1_err (by omega) (validVecOp_vgpr _ false (by omega)))
    have hdirty : s2.gl0Dirty = s.gl0Dirty := by rw [hs2, hs1]
    have hlog : s2.log = s.log := by rw [hs2, hs1]
    have hmask : ∀ m, m ≠ 106 → s2.regs.mask m = s.regs.mask m := by intro m _; rw [hs2, hs1]; rfl
    have hvgpr_keep : ∀ r < 28, r ≠ regLoVgpr dst → r ≠ regHiVgpr dst → s2.regs.vgpr r = s.regs.vgpr r := by
      intro r hr h1 h2; funext i; rw [hs2, hs1]
      simp [setVgprMasked, h1, h2]
    refine ⟨⟨by rw [hs2]; exact hs1_err, fun j => by rw [hs2, hs1]; exact hinv.sgpr_desc j,
      by rw [hvgpr_keep 0 (by omega) (by omega) (by omega)]; exact hinv.v0_eq,
      by rw [hmask 4 (by omega)]; exact hinv.mask4_eq,
      by rw [hlog]; exact hinv.writes_ok, by rw [hlog]; exact hinv.reads_ok⟩, hmask, ?_, ?_⟩
    · intro i hexf; refine ⟨fun r _ => ?_, fun _ _ => by rw [hdirty]⟩
      rw [hs2, hs1]; simp [setVgprMasked, hexf]
    · intro i hext
      refine ⟨_, rfl, ?_, fun r hr h1 h2 => congrFun (hvgpr_keep r hr h1 h2) i, fun _ _ => by rw [hdirty]⟩
      have hex1 : s1.regs.mask 126 i = true := by rw [hs1]; exact hext
      -- The source high limb is odd and the first destination is even,
      -- including when the source and destination are the same register.
      have hs1_shi : s1.regs.vgpr (sLo + 1) i = s.regs.vgpr (sLo + 1) i := by
        rw [hs1]; simp [setVgprMasked, show sLo + 1 ≠ regLoVgpr dst by omega]
      have hlo : s2.regs.vgpr (regLoVgpr dst) i = s.regs.vgpr sLo i := by
        rw [hs2, hs1]; simp [setVgprMasked, show regLoVgpr dst ≠ regHiVgpr dst by omega, hext, readSrc32_vgpr]
      have hhi : s2.regs.vgpr (regHiVgpr dst) i = s.regs.vgpr (sLo + 1) i := by
        rw [hs2]; simp [setVgprMasked, hex1, readSrc32_vgpr, hs1_shi]
      rw [hlo, hhi]
  -- 9. `.arsh`
  · dsimp only [Code.ofList, syncRunCode]
    generalize h1 : syncStepInst vram (.vec .ashr64 (regLoVgpr dst) (256 + sLo) (256 + regLoVgpr dst) 0 0) s = s1
    have hs1 := h1.symm.trans (step_vec_ashr64 vram (regLoVgpr dst) (256 + sLo) (256 + regLoVgpr dst) s hinv.err_none
      (by omega) (validVecOp_vgpr _ false (by omega)) (validVecOp_vgpr _ true (by omega)))
    have hdirty : s1.gl0Dirty = s.gl0Dirty := by rw [hs1]
    have hlog : s1.log = s.log := by rw [hs1]
    have hmask : ∀ m, m ≠ 106 → s1.regs.mask m = s.regs.mask m := by intro m _; rw [hs1]; rfl
    have hvgpr_keep : ∀ r < 28, r ≠ regLoVgpr dst → r ≠ regHiVgpr dst → s1.regs.vgpr r = s.regs.vgpr r := by
      intro r _ h1 h2; funext i; rw [hs1, ← hdHi_eq]; simp [setVgprMasked, h1, h2]
    refine ⟨⟨by rw [hs1]; exact hinv.err_none, fun j => by rw [hs1]; exact hinv.sgpr_desc j,
      by rw [hvgpr_keep 0 (by omega) (by omega) (by omega)]; exact hinv.v0_eq,
      by rw [hmask 4 (by omega)]; exact hinv.mask4_eq,
      by rw [hlog]; exact hinv.writes_ok, by rw [hlog]; exact hinv.reads_ok⟩, hmask, ?_, ?_⟩
    · intro i hexf; refine ⟨fun r _ => ?_, fun _ _ => by rw [hdirty]⟩
      rw [hs1]; simp [setVgprMasked, hexf]
    · intro i hext
      refine ⟨_, rfl, ?_, fun r hr h1 h2 => congrFun (hvgpr_keep r hr h1 h2) i, fun _ _ => by rw [hdirty]⟩
      rw [hs1, hdHi_eq]
      have hne_d : (regLoVgpr dst == regLoVgpr dst + 1) = false := beq_false_of_ne (by omega)
      simp only [setVgprMasked, hne_d, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hext,
        readSrc32_vgpr, readUpper32_vgpr, join_split]
      have hsh := ashr64_lo (join64 (s.regs.vgpr (regLoVgpr dst) i) (s.regs.vgpr (regLoVgpr dst + 1) i))
        (join64 (s.regs.vgpr sLo i) (s.regs.vgpr (sLo + 1) i))
      simpa [lo_join, hi_join, ashr64, arsh64] using hsh

theorem emitCmp64ToVcc_spec (cfg : Rdna2AbiLayout) {numWaves : Nat}
    (w : Fin numWaves) (vram : Vram) (s : SyncWaveState)
    (cond : JmpCond) (dLo sLo : Nat)
    (hinv : WaveStructInv cfg w s)
    (hdLo : dLo ≤ 22) (hsLo : sLo ≤ 28) :
    let s' := syncRunCode vram (emitCmp64ToVcc cond dLo sLo) s
    WaveStructInv cfg w s' ∧
    (∀ m, m ≠ 106 → s'.regs.mask m = s.regs.mask m) ∧
    (∀ i : Lane, LaneFrameEq cfg w vram s s' i) ∧
    (∀ i : Lane,
      s'.regs.mask 106 i =
        (s.regs.mask 126 i &&
          evalJcc64 cond
            (join64 (s.regs.vgpr dLo i) (s.regs.vgpr (dLo + 1) i))
            (join64 (s.regs.vgpr sLo i) (s.regs.vgpr (sLo + 1) i)))) := by
  have hvD : validVecOp (256 + dLo) true = true := validVecOp_vgpr dLo true (by omega)
  have hvS : validVecOp (256 + sLo) true = true := validVecOp_vgpr sLo true (by omega)
  cases cond with
  | set =>
    dsimp only [emitCmp64ToVcc, Code.ofList, syncRunCode]
    generalize h1 : syncStepInst vram (.vec (.logic .band) 30 (256 + dLo) (256 + sLo) 0 0) s = s1
    have hs1 := h1.symm.trans (step_vec_logic vram .band 30 (256 + dLo) (256 + sLo) s hinv.err_none (by omega)
      (validVecOp_vgpr _ false (by omega)) (validVecOp_vgpr _ false (by omega)))
    have hs1_err : s1.regs.err = none := by rw [hs1]; exact hinv.err_none
    generalize h2 : syncStepInst vram (.vec (.logic .band) 31 (256 + dLo + 1) (256 + sLo + 1) 0 0) s1 = s2
    have hs2 := h2.symm.trans (step_vec_logic vram .band 31 (256 + dLo + 1) (256 + sLo + 1) s1 hs1_err (by omega)
      (by rw [show 256 + dLo + 1 = 256 + (dLo + 1) by omega]; exact validVecOp_vgpr _ false (by omega))
      (by rw [show 256 + sLo + 1 = 256 + (sLo + 1) by omega]; exact validVecOp_vgpr _ false (by omega)))
    have hs2_err : s2.regs.err = none := by rw [hs2]; exact hs1_err
    generalize h3 : syncStepInst vram (.vec (.cmp .ne true false false) 106 286 128 106 0) s2 = s3
    have hs3 := h3.symm.trans (step_vec_cmp vram .ne true false 286 128 106 s2 hs2_err
      (validVecOp_vgpr 30 true (by omega)) (validVecOp_inline 0 true (by omega)) (by decide))
    have hdirty : s3.gl0Dirty = s.gl0Dirty := by rw [hs3, hs2, hs1]
    have hlog : s3.log = s.log := by rw [hs3, hs2, hs1]
    have hmask : ∀ m, m ≠ 106 → s3.regs.mask m = s.regs.mask m := by
      intro m hm; funext i; rw [hs3, hs2, hs1]; simp [setMask, setVgprMasked, hm]
    have hvgpr_lt28 : ∀ r < 28, s3.regs.vgpr r = s.regs.vgpr r := by
      intro r hr; funext i; rw [hs3, hs2, hs1]
      simp [setMask, setVgprMasked, show r ≠ 30 by omega, show r ≠ 31 by omega]
    refine ⟨⟨by rw [hs3]; exact hs2_err, fun j => by rw [hs3, hs2, hs1]; exact hinv.sgpr_desc j,
      by rw [hvgpr_lt28 0 (by omega)]; exact hinv.v0_eq,
      by rw [hmask 4 (by omega)]; exact hinv.mask4_eq,
      by rw [hlog]; exact hinv.writes_ok, by rw [hlog]; exact hinv.reads_ok⟩,
      hmask, fun i => ⟨fun r hr => congrFun (hvgpr_lt28 r hr) i, fun _ _ => by rw [hdirty]⟩, ?_⟩
    intro i
    by_cases hext : s.regs.mask 126 i = true
    · have hex2 : s2.regs.mask 126 i = true := by rw [hs2, hs1]; exact hext
      have hv30 : s2.regs.vgpr 30 i = (s.regs.vgpr dLo i &&& s.regs.vgpr sLo i) := by
        rw [hs2, hs1]; simp [setVgprMasked, hext, readSrc32_vgpr, Logic.eval]
      have hv31 : s2.regs.vgpr 31 i = (s.regs.vgpr (dLo + 1) i &&& s.regs.vgpr (sLo + 1) i) := by
        rw [hs2, hs1]
        rw [show 256 + dLo + 1 = 256 + (dLo + 1) by omega, show 256 + sLo + 1 = 256 + (sLo + 1) by omega]
        simp [setVgprMasked, hext, readSrc32_vgpr, Logic.eval,
          show dLo + 1 ≠ 30 by omega, show sLo + 1 ≠ 30 by omega]
      rw [hs3]; simp only [setMask, beq_self_eq_true, ↓reduceIte, hex2, hext, Bool.true_and]
      rw [show (286 : Nat) = 256 + 30 by omega, readSrc32_vgpr, readUpper32_vgpr,
          show (128 : Nat) = 128 + 0 by omega, readSrc32_inlinePos _ 0 (by omega),
          readUpper32_inlinePos _ 0 (by omega), hv30, hv31]
      have hl := logic_limbs .band (join64 (s.regs.vgpr dLo i) (s.regs.vgpr (dLo + 1) i))
        (join64 (s.regs.vgpr sLo i) (s.regs.vgpr (sLo + 1) i))
      simp only [lo_join, hi_join, Logic.eval, Logic.wide] at hl
      rw [hl]; rfl
    · have hexf : s.regs.mask 126 i = false := Bool.eq_false_iff.mpr hext
      have hex2 : s2.regs.mask 126 i = false := by rw [hs2, hs1]; exact hexf
      rw [hs3]; simp [setMask, hex2, hexf]
  | _ =>
    all_goals (
      dsimp only [emitCmp64ToVcc, Code.ofList, syncRunCode]
      rw [step_vec_cmp vram _ true _ (256 + dLo) (256 + sLo) 106 s hinv.err_none hvD hvS (by decide)]
      refine ⟨⟨hinv.err_none, hinv.sgpr_desc, hinv.v0_eq,
        by funext i; simp [setMask, hinv.mask4_eq], hinv.writes_ok, hinv.reads_ok⟩,
        fun m hm => by funext i; simp [setMask, hm],
        fun i => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, ?_⟩
      intro i
      simp only [setMask, beq_self_eq_true, ↓reduceIte, readSrc32_vgpr, readUpper32_vgpr]
      rfl
    )

/-! ### 5.4 Pointer Provenance, `GuestMem` Load/Store Bridges, and `emitLdx` / `emitStx` Specs -/

private theorem join64_zero_hi (x : UInt32) : join64 x 0 = x.toUInt64 := by
  apply UInt64.toNat_inj.mp
  have := x.toNat_lt
  simp only [join64, UInt64.toNat_ofNat', UInt32.toNat_toUInt64, show (0 : UInt32).toNat = 0 from rfl]
  omega

private theorem and_mask16_aligned (a : UInt64) (imm : Int32)
    (h0 : 0 ≤ imm.toInt) (hhi : imm.toInt ≤ 0xFFFC) (hmod : imm.toInt % 4 = 0) :
    let m := sext32To64 imm
    hi (a &&& m) = 0 ∧
    (lo (a &&& m)).toNat ≤ 0xFFFC ∧
    (lo (a &&& m)).toNat % 4 = 0 := by
  intro m
  have hmNat : m.toNat = imm.toInt.toNat := by
    dsimp only [m, sext32To64]
    change (BitVec.ofInt 64 imm.toInt).toNat = _
    rw [BitVec.toNat_ofInt]; omega
  have handNat : (a &&& m).toNat = a.toNat &&& m.toNat := UInt64.toNat_and a m
  have hle : (a &&& m).toNat ≤ m.toNat := by rw [handNat]; exact Nat.and_le_right
  have hmBound : m.toNat ≤ 65532 := by omega
  have hloEq : (lo (a &&& m)).toNat = (a &&& m).toNat := by
    rw [lo_nat]; omega
  refine ⟨?_, by omega, ?_⟩
  · apply UInt32.toNat_inj.mp
    rw [hi_nat, show (0 : UInt32).toNat = 0 from rfl]; omega
  · rw [hloEq]
    have hm4 : m.toNat % 4 = 0 := by omega
    have h1 : (a &&& m).toNat % 4 = (a &&& m).toNat &&& 3 :=
      (Nat.and_two_pow_sub_one_eq_mod _ 2).symm
    have h2 : m.toNat &&& 3 = 0 := by
      rw [show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact hm4
    rw [h1, handNat, Nat.and_assoc, h2, Nat.and_zero]

private theorem aluOp_beq_iff {a b : AluOp} : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

theorem nextOriginAlu64Imm_sound (env : PtrEnv) (ver : Version)
    (op : AluOp) (dst : Reg) (imm : Int32) (a v : UInt64)
    (heval : evalAlu64 ver op true a (sext32To64 imm) = some v) :
    (nextOriginAlu64Imm env op dst imm).denotes v := by
  unfold nextOriginAlu64Imm
  by_cases hc1 : (op == .and && decide (0 ≤ imm.toInt) && decide (imm.toInt ≤ 0xFFFC) &&
      (imm.toInt % 4 == 0)) = true
  · simp only [hc1, ↓reduceIte, PtrOrigin.denotes]
    simp only [Bool.and_eq_true, aluOp_beq_iff, beq_iff_eq, decide_eq_true_eq] at hc1
    rcases hc1 with ⟨⟨⟨rfl, h0⟩, hhi⟩, hmod⟩
    simp only [evalAlu64, Option.some.injEq] at heval
    subst heval
    exact and_mask16_aligned a imm h0 hhi hmod
  · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
    by_cases hc2 : (op == .mov && (sext32To64 imm == 0)) = true
    · simp only [hc2, ↓reduceIte, PtrOrigin.denotes]
      simp only [Bool.and_eq_true, aluOp_beq_iff, beq_iff_eq] at hc2
      rcases hc2 with ⟨rfl, hz⟩
      simp only [evalAlu64, Option.some.injEq] at heval
      subst heval; rw [hz]
      exact ⟨rfl, by decide, by decide⟩
    · simp [hc2, PtrOrigin.denotes]

theorem nextOriginAlu64Reg_sound (env : PtrEnv) (ver : Version)
    (op : AluOp) (dst src : Reg) (a b v : UInt64)
    (ha : (env dst).denotes a) (hb : (env src).denotes b)
    (heval : evalAlu64 ver op false a b = some v) :
    (nextOriginAlu64Reg env op dst src).denotes v := by
  unfold nextOriginAlu64Reg
  by_cases hm : (op == .mov) = true
  · have hop := aluOp_beq_iff.mp hm; subst hop
    simp only [show (AluOp.mov == AluOp.mov) = true from rfl, ↓reduceIte]
    simp only [evalAlu64, Option.some.injEq] at heval
    subst heval; exact hb
  · simp only [hm, Bool.false_eq_true, ↓reduceIte]
    by_cases hadd : (op == .add && env dst == .inputBase && env src == .lowAligned16) = true
    · simp only [hadd, ↓reduceIte, PtrOrigin.denotes]
      simp only [Bool.and_eq_true, aluOp_beq_iff, beq_iff_eq] at hadd
      rcases hadd with ⟨⟨rfl, hdst⟩, hsrc⟩
      rw [hdst] at ha; rw [hsrc] at hb
      dsimp only [PtrOrigin.denotes] at ha hb
      rcases hb with ⟨hbHi, hbLe, hbMod⟩
      simp only [evalAlu64, Option.some.injEq] at heval
      subst heval ha
      have hvEq : (0x400000000 : UInt64) + b = join64 (lo b) 4 := by
        have hbJoin := (join_split b).symm
        rw [hbHi] at hbJoin
        apply UInt64.toNat_inj.mp
        have h4 : (0x400000000 : UInt64).toNat = 17179869184 := rfl
        have hbNat : b.toNat = (lo b).toNat := by
          have hloLt := (lo b).toNat_lt
          conv => lhs; rw [hbJoin]
          simp only [join64, UInt64.toNat_ofNat', show (0 : UInt32).toNat = 0 from rfl]
          omega
        simp only [UInt64.toNat_add, h4, hbNat, join64, UInt64.toNat_ofNat',
          show (4 : UInt32).toNat = 4 from rfl]
        have : UInt64.size = 18446744073709551616 := rfl
        omega
      rw [hvEq, hi_join, lo_join]
      exact ⟨rfl, hbLe, hbMod⟩
    · simp [hadd, PtrOrigin.denotes]

private theorem stack_off_u64 (off : Int16) (hlen1 : -128 ≤ off.toInt) (hlen2 : off.toInt ≤ 0) :
    (0x200001000 : UInt64) + Int64.toUInt64 (Int64.ofInt off.toInt) =
    (0x200000f80 : UInt64) + UInt64.ofNat (128 + off.toInt).toNat := by
  by_cases hz : off.toInt = 0
  · apply UInt64.toNat_inj.mp
    have hoff : (Int64.toUInt64 (Int64.ofInt off.toInt)).toNat = 0 := by
      change (BitVec.ofInt 64 off.toInt).toNat = 0; rw [hz]; rfl
    rw [UInt64.toNat_add, UInt64.toNat_add, hoff, hz]; rfl
  · apply UInt64.toNat_inj.mp
    have ha : (0x200001000 : UInt64).toNat = 8589938688 := rfl
    have hb : (0x200000f80 : UInt64).toNat = 8589938560 := rfl
    have : UInt64.size = 18446744073709551616 := rfl
    have hoff : (Int64.toUInt64 (Int64.ofInt off.toInt)).toNat =
        (18446744073709551616 + off.toInt).toNat := by
      change (BitVec.ofInt 64 off.toInt).toNat = _
      rw [BitVec.toNat_ofInt]; omega
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat', ha, hb, hoff]; omega

private theorem nonneg_off_u64 (off : Int16) (h0 : 0 ≤ off.toInt) (hhi : off.toInt ≤ 64) :
    (Int64.toUInt64 (Int64.ofInt off.toInt)).toNat = off.toInt.toNat := by
  change (BitVec.ofInt 64 off.toInt).toNat = _
  rw [BitVec.toNat_ofInt]; omega

private theorem stack_offsetOf_hit {r : MemRegion} {k : Nat} {len : UInt64}
    (hv : r.vaddr = 0x200000f80) (hsz : r.data.size = 4 * 32)
    (hlen : 4 * k + len.toNat ≤ 128) :
    r.offsetOf ((0x200000f80 : UInt64) + (4 * k).toUInt64) len = some (4 * k) := by
  unfold MemRegion.offsetOf
  rw [hv]
  have hbase : (0x200000f80 : UInt64).toNat = 8589938560 := rfl
  have hkNat : ((4 * k).toUInt64).toNat = 4 * k := by
    simp only [Nat.toUInt64]; exact toNat_u64_of_lt (by omega)
  have haddNat : ((0x200000f80 : UInt64) + (4 * k).toUInt64).toNat = 8589938560 + 4 * k := by
    rw [UInt64.toNat_add, hbase, hkNat]
    have : UInt64.size = 18446744073709551616 := rfl
    exact Nat.mod_eq_of_lt (by omega)
  have hge : (0x200000f80 : UInt64) + (4 * k).toUInt64 ≥ 0x200000f80 := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le, haddNat, hbase]; omega
  have hsub : (((0x200000f80 : UInt64) + (4 * k).toUInt64) - 0x200000f80).toNat = 4 * k := by
    rw [UInt64.toNat_sub_of_le _ _ hge, haddNat, hbase]; omega
  simp only [hge, ↓reduceIte, hsub, hsz]
  rw [ite_eq_left (by omega)]

private theorem stack_offsetOf_miss_input {r : MemRegion} {d : Nat} {len : UInt64}
    (hv : r.vaddr = 0x200000f80) (hsz : r.data.size = 4 * 32) (hd : d ≤ 65596) :
    r.offsetOf ((0x400000000 : UInt64) + d.toUInt64) len = none := by
  unfold MemRegion.offsetOf
  rw [hv]
  have hbase : (0x200000f80 : UInt64).toNat = 8589938560 := rfl
  have hinBase : (0x400000000 : UInt64).toNat = 17179869184 := rfl
  have hdNat : (d.toUInt64).toNat = d := by
    simp only [Nat.toUInt64]; exact toNat_u64_of_lt (by omega)
  have haddNat : ((0x400000000 : UInt64) + d.toUInt64).toNat = 17179869184 + d := by
    rw [UInt64.toNat_add, hinBase, hdNat]
    have : UInt64.size = 18446744073709551616 := rfl
    exact Nat.mod_eq_of_lt (by omega)
  have hge : (0x400000000 : UInt64) + d.toUInt64 ≥ 0x200000f80 := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le, haddNat, hbase]; omega
  have hsubNat : (((0x400000000 : UInt64) + d.toUInt64) - 0x200000f80).toNat =
      17179869184 + d - 8589938560 := by
    rw [UInt64.toNat_sub_of_le _ _ hge, haddNat, hbase]
  simp only [hge, ↓reduceIte, hsubNat, hsz]
  rw [ite_eq_right (by omega)]

private theorem input_offsetOf_check {r : MemRegion} {d : Nat} {len : UInt64}
    (hv : r.vaddr = 0x400000000) (hsz : r.data.size = 4 * 16) (hd : d ≤ 65596) :
    r.offsetOf ((0x400000000 : UInt64) + d.toUInt64) len =
      if d + len.toNat ≤ 64 then some d else none := by
  unfold MemRegion.offsetOf
  rw [hv]
  have hinBase : (0x400000000 : UInt64).toNat = 17179869184 := rfl
  have hdNat : (d.toUInt64).toNat = d := by
    simp only [Nat.toUInt64]; exact toNat_u64_of_lt (by omega)
  have haddNat : ((0x400000000 : UInt64) + d.toUInt64).toNat = 17179869184 + d := by
    rw [UInt64.toNat_add, hinBase, hdNat]
    have : UInt64.size = 18446744073709551616 := rfl
    exact Nat.mod_eq_of_lt (by omega)
  have hge : (0x400000000 : UInt64) + d.toUInt64 ≥ 0x400000000 := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le, haddNat, hinBase]; omega
  have hsub : (((0x400000000 : UInt64) + d.toUInt64) - 0x400000000).toNat = d := by
    rw [UInt64.toNat_sub_of_le _ _ hge, haddNat, hinBase]; omega
  simp only [hge, ↓reduceIte, hsub, hsz]

private theorem empty_offsetOf_miss {v0 addr len : UInt64} (hlen : 0 < len.toNat) :
    (MemRegion.mk v0 ByteArray.empty true).offsetOf addr len = none ∧
    (MemRegion.mk v0 ByteArray.empty false).offsetOf addr len = none := by
  have hsz : ByteArray.empty.size = 0 := rfl
  constructor <;> {
    unfold MemRegion.offsetOf
    dsimp only
    split
    · rw [hsz, ite_eq_right (by omega)]
    · rfl
  }

private def inputAlignedPrefix (oNat ptrLo lim : Nat) : Code :=
  Code.ofList [
    .vec .add 28 (128 + oNat) (256 + ptrLo) 0 0,
    .vec (.cmp .gt false false false) 106 284 (128 + lim) 106 0,
    .vec .select 26 282 131 0 106,
    .slogic .andn2 126 126 106 true,
    .vec .add 28 256 284 0 0
  ]

private theorem inputAlignedPrefix_spec (cfg : Rdna2AbiLayout) {numWaves : Nat}
    (hv : cfg.validForWaves numWaves = true)
    (w : Fin numWaves) (vram : Vram) (s : SyncWaveState)
    (pc oNat lim : Nat) (env : PtrEnv) (vms : Lane → VmState) (ptr : Reg)
    (hinv : WaveStructInv cfg w s)
    (hoNat : oNat ≤ 64 ∧ oNat % 4 = 0) (hlim : lim ≤ 60) (hptr : ptr.toNat ≤ 10)
    (horig : env ptr = .inputAligned)
    (hlive : ∀ i : Lane, s.regs.mask 126 i = true → LaneLiveRel cfg w vram s i pc env (vms i)) :
    let s5 := syncRunCode vram (inputAlignedPrefix oNat (regLoVgpr ptr) lim) s
    let dLane (i : Lane) := (s.regs.vgpr (regLoVgpr ptr) i).toNat + oNat
    let kLane (i : Lane) := dLane i / 4
    WaveStructInv cfg w s5 ∧
    s5.gl0Dirty = s.gl0Dirty ∧
    (∀ m, m ≠ 106 → m ≠ 126 → s5.regs.mask m = s.regs.mask m) ∧
    (∀ r < 28, r ≠ 26 → s5.regs.vgpr r = s.regs.vgpr r) ∧
    (∀ i : Lane, s.regs.mask 126 i = false →
      s5.regs.mask 126 i = false ∧ LaneFrameEq cfg w vram s s5 i) ∧
    (∀ i : Lane, s5.regs.mask 126 i = true →
      s.regs.mask 126 i = true ∧ dLane i ≤ lim ∧ 4 * kLane i = dLane i ∧
      (s5.regs.vgpr 28 i).toUInt64 + (0 : UInt32).toUInt64 + (0 : Nat).toUInt64 =
        (laneRowByteOff w i + 4 * kLane i).toUInt64) ∧
    (∀ i : Lane, s.regs.mask 126 i = true →
      dLane i ≤ 65596 ∧ 4 * kLane i = dLane i ∧
      (vms i).getReg ptr = (0x400000000 : UInt64) + (s.regs.vgpr (regLoVgpr ptr) i).toNat.toUInt64 ∧
      (if dLane i ≤ lim then s5.regs.mask 126 i = true
       else s5.regs.mask 126 i = false ∧ s5.regs.vgpr 26 i = 3)) := by
  have hvUnp := hv
  simp only [Rdna2AbiLayout.validForWaves, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hvUnp
  have hwLt := w.isLt
  have u32size : UInt32.size = 4294967296 := rfl
  have usize : UInt64.size = 18446744073709551616 := rfl
  have hpLo : regLoVgpr ptr ≤ 22 := by unfold regLoVgpr; omega
  dsimp only [inputAlignedPrefix, Code.ofList, syncRunCode]
  -- step 1: v28 := oNat + v_ptrLo
  generalize h1 : syncStepInst vram (.vec .add 28 (128 + oNat) (256 + regLoVgpr ptr) 0 0) s = s1
  have hs1 := h1.symm.trans (step_vec_add vram 28 (128 + oNat) (256 + regLoVgpr ptr) s hinv.err_none
    (by omega) (validVecOp_inline oNat false (by omega)) (validVecOp_vgpr _ false (by omega)))
  have hs1_err : s1.regs.err = none := by rw [hs1]; exact hinv.err_none
  -- step 2: vcc := v28 > lim
  generalize h2 : syncStepInst vram (.vec (.cmp .gt false false false) 106 284 (128 + lim) 106 0) s1 = s2
  have hs2 := h2.symm.trans (step_vec_cmp vram .gt false false 284 (128 + lim) 106 s1 hs1_err
    (validVecOp_vgpr 28 false (by omega)) (validVecOp_inline lim false (by omega)) (by decide))
  have hs2_err : s2.regs.err = none := by rw [hs2]; exact hs1_err
  -- step 3: v26 := vcc ? 3 : v26
  generalize h3 : syncStepInst vram (.vec .select 26 282 131 0 106) s2 = s3
  have hs3 := h3.symm.trans (step_vec_select vram 26 282 131 106 s2 hs2_err (by omega)
    (validVecOp_vgpr 26 false (by omega)) (validVecOp_inline 3 false (by omega)) (by decide))
  have hs3_err : s3.regs.err = none := by rw [hs3]; exact hs2_err
  -- step 4: exec := exec && !vcc
  generalize h4 : syncStepInst vram (.slogic .andn2 126 126 106 true) s3 = s4
  have hs4 := h4.symm.trans (step_slogic64 vram .andn2 126 126 106 s3 hs3_err (by decide) (by decide) (by decide))
  have hs4_err : s4.regs.err = none := by rw [hs4]; exact hs3_err
  -- step 5: v28 := v0 + v28
  generalize h5 : syncStepInst vram (.vec .add 28 256 284 0 0) s4 = s5
  have hs5 := h5.symm.trans (step_vec_add vram 28 256 284 s4 hs4_err (by omega)
    (validVecOp_vgpr 0 false (by omega)) (validVecOp_vgpr 28 false (by omega)))
  have hdirty : s5.gl0Dirty = s.gl0Dirty := by rw [hs5, hs4, hs3, hs2, hs1]
  have hlog : s5.log = s.log := by rw [hs5, hs4, hs3, hs2, hs1]
  have hmask : ∀ m, m ≠ 106 → m ≠ 126 → s5.regs.mask m = s.regs.mask m := by
    intro m hm106 hm126; funext i; rw [hs5, hs4, hs3, hs2, hs1]; simp [setMask, setVgprMasked, hm106, hm126]
  have hvgpr_keep : ∀ r < 28, r ≠ 26 → s5.regs.vgpr r = s.regs.vgpr r := by
    intro r hr h26; funext i; rw [hs5, hs4, hs3, hs2, hs1]
    simp [setMask, setVgprMasked, h26, show r ≠ 28 by omega]
  have hexec5_4 : ∀ i : Lane, s5.regs.mask 126 i = s4.regs.mask 126 i := by
    intro i; rw [hs5]; simp [setVgprMasked]
  have hexec4 : ∀ i : Lane, s4.regs.mask 126 i = (s.regs.mask 126 i && !s2.regs.mask 106 i) := by
    intro i; rw [hs4, hs3]; simp [setMask, setVgprMasked, readMaskOp, hs2, hs1]
  have hactive_props : ∀ i : Lane, s.regs.mask 126 i = true →
      let d := (s.regs.vgpr (regLoVgpr ptr) i).toNat + oNat
      (s.regs.vgpr (regLoVgpr ptr) i).toNat ≤ 0xFFFC ∧
      (s.regs.vgpr (regLoVgpr ptr) i).toNat % 4 = 0 ∧
      (vms i).getReg ptr = (0x400000000 : UInt64) + (s.regs.vgpr (regLoVgpr ptr) i).toNat.toUInt64 ∧
      (s1.regs.vgpr 28 i).toNat = d ∧
      s2.regs.mask 106 i = decide (lim < d) := by
    intro i hext
    have hrel := hlive i hext
    have hor := hrel.origin_ok ptr hptr
    rw [horig] at hor
    dsimp only [PtrOrigin.denotes] at hor
    have hreg := (hrel.reg_eq ptr hptr).symm
    have hloEq : lo ((vms i).getReg ptr) = s.regs.vgpr (regLoVgpr ptr) i := by
      rw [hreg, lo_join]
    have hhiEq : s.regs.vgpr (regHiVgpr ptr) i = 4 := by
      have hh := congrArg hi hreg
      rw [hi_join, hor.1] at hh; exact hh.symm
    rw [hloEq] at hor
    have hptrVal : (vms i).getReg ptr =
        (0x400000000 : UInt64) + (s.regs.vgpr (regLoVgpr ptr) i).toNat.toUInt64 := by
      rw [hreg, hhiEq]
      apply UInt64.toNat_inj.mp
      have h4 : (0x400000000 : UInt64).toNat = 17179869184 := rfl
      have hloLt := (s.regs.vgpr (regLoVgpr ptr) i).toNat_lt
      simp only [join64, UInt64.toNat_ofNat', UInt64.toNat_add, h4, Nat.toUInt64,
        show (4 : UInt32).toNat = 4 from rfl]
      omega
    have hv28_1 : (s1.regs.vgpr 28 i).toNat = (s.regs.vgpr (regLoVgpr ptr) i).toNat + oNat := by
      rw [hs1]; simp only [setVgprMasked, beq_self_eq_true, ↓reduceIte, hext,
        readSrc32_inlinePos _ oNat hoNat.1, readSrc32_vgpr, addCi, Bool.toNat_false, Nat.add_zero,
        UInt32.toNat_ofNat', Nat.toUInt32]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hvcc_2 : s2.regs.mask 106 i = decide (lim < (s.regs.vgpr (regLoVgpr ptr) i).toNat + oNat) := by
      have hex1t : s1.regs.mask 126 i = true := by rw [hs1]; exact hext
      have hcmp_eq : s2.regs.mask 106 i = decide (lim.toUInt32 < s1.regs.vgpr 28 i) := by
        rw [hs2]; simp only [setMask, beq_self_eq_true, ↓reduceIte, hex1t, Bool.true_and,
          show (284 : Nat) = 256 + 28 by omega, readSrc32_vgpr,
          readSrc32_inlinePos _ lim (by omega), Cmp.testUnsigned32]
        rfl
      rw [hcmp_eq]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_iff, decide_eq_true_iff, UInt32.lt_iff_toNat_lt, hv28_1]
      simp only [Nat.toUInt32, UInt32.toNat_ofNat']
      rw [Nat.mod_eq_of_lt (by omega)]
    exact ⟨hor.2.1, hor.2.2, hptrVal, hv28_1, hvcc_2⟩
  refine ⟨?_, hdirty, hmask, hvgpr_keep, ?_, ?_, ?_⟩
  · refine ⟨by rw [hs5]; exact hs4_err, fun j => by rw [hs5, hs4, hs3, hs2, hs1]; exact hinv.sgpr_desc j,
      by rw [hvgpr_keep 0 (by omega) (by omega)]; exact hinv.v0_eq,
      by rw [hmask 4 (by omega) (by omega)]; exact hinv.mask4_eq,
      by rw [hlog]; exact hinv.writes_ok, by rw [hlog]; exact hinv.reads_ok⟩
  · intro i hexf
    have hex4f : s4.regs.mask 126 i = false := by rw [hexec4, hexf]; rfl
    have hex5f : s5.regs.mask 126 i = false := (hexec5_4 i).trans hex4f
    have hex2f : s2.regs.mask 126 i = false := by rw [hs2, hs1]; simpa [setMask, setVgprMasked] using hexf
    refine ⟨hex5f, fun r hr => ?_, fun _ _ => by rw [hdirty]⟩
    by_cases h26 : r = 26
    · subst h26
      have a1 : s5.regs.vgpr 26 i = s3.regs.vgpr 26 i := by rw [hs5, hs4]; simp [setMask, setVgprMasked]
      have a2 : s3.regs.vgpr 26 i = s2.regs.vgpr 26 i := by rw [hs3]; simp [setVgprMasked, hex2f]
      have a3 : s2.regs.vgpr 26 i = s.regs.vgpr 26 i := by rw [hs2, hs1]; simp [setMask, setVgprMasked]
      exact a1.trans (a2.trans a3)
    · exact congrFun (hvgpr_keep r hr h26) i
  · intro i hex5t
    have hex4t : s4.regs.mask 126 i = true := (hexec5_4 i).symm.trans hex5t
    have hext : s.regs.mask 126 i = true := by
      cases hx : s.regs.mask 126 i
      · rw [hexec4, hx] at hex4t; cases hex4t
      · rfl
    obtain ⟨hloLe, hloMod, _, hv28_1, hvcc_2⟩ := hactive_props i hext
    have hnotGt : ¬ (lim < (s.regs.vgpr (regLoVgpr ptr) i).toNat + oNat) := by
      intro hgt
      rw [hexec4, hext, hvcc_2, decide_eq_true hgt] at hex4t
      cases hex4t
    have hdLe : (s.regs.vgpr (regLoVgpr ptr) i).toNat + oNat ≤ lim := by omega
    have hkEq : 4 * (((s.regs.vgpr (regLoVgpr ptr) i).toNat + oNat) / 4) =
        (s.regs.vgpr (regLoVgpr ptr) i).toNat + oNat := by omega
    refine ⟨hext, hdLe, hkEq, ?_⟩
    have hiLt := i.isLt
    have hs4_v0 : readSrc32 s4.regs 256 i = (laneRowByteOff w i).toUInt32 := by
      rw [show (256 : Nat) = 256 + 0 by omega, readSrc32_vgpr, hs4, hs3, hs2, hs1]
      simp [setMask, setVgprMasked, hinv.v0_eq]
    have hs4_v28 : readSrc32 s4.regs 284 i = s1.regs.vgpr 28 i := by
      rw [show (284 : Nat) = 256 + 28 by omega, readSrc32_vgpr, hs4, hs3, hs2]
      simp [setMask, setVgprMasked]
    have hv28_5 : (s5.regs.vgpr 28 i).toNat =
        laneRowByteOff w i + ((s.regs.vgpr (regLoVgpr ptr) i).toNat + oNat) := by
      rw [hs5]; simp only [setVgprMasked, beq_self_eq_true, ↓reduceIte, hex4t,
        hs4_v0, hs4_v28, addCi, Bool.toNat_false, Nat.add_zero, UInt32.toNat_ofNat',
        hv28_1, Nat.toUInt32]
      unfold laneRowByteOff
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    apply UInt64.toNat_inj.mp
    rw [hkEq]
    unfold laneRowByteOff at hv28_5 ⊢
    simp only [UInt64.toNat_add, UInt32.toNat_toUInt64, hv28_5, Nat.toUInt64,
      show (0 : UInt32).toNat = 0 from rfl]
    rw [toNat_u64_of_lt (by omega), toNat_u64_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · intro i hext
    obtain ⟨hloLe, hloMod, hptrVal, _, hvcc_2⟩ := hactive_props i hext
    refine ⟨by omega, by omega, hptrVal, ?_⟩
    by_cases hdLe : (s.regs.vgpr (regLoVgpr ptr) i).toNat + oNat ≤ lim
    · simp only [hdLe, ↓reduceIte]
      rw [hexec5_4, hexec4, hext, hvcc_2, decide_eq_false (by omega)]; rfl
    · simp only [hdLe, ↓reduceIte]
      have hvccT : s2.regs.mask 106 i = true := by rw [hvcc_2]; exact decide_eq_true (by omega)
      have hex5f : s5.regs.mask 126 i = false := by rw [hexec5_4, hexec4, hext, hvccT]; rfl
      refine ⟨hex5f, ?_⟩
      have hex2t : s2.regs.mask 126 i = true := by rw [hs2, hs1]; simpa [setMask, setVgprMasked] using hext
      have a1 : s5.regs.vgpr 26 i = s3.regs.vgpr 26 i := by rw [hs5, hs4]; simp [setMask, setVgprMasked]
      rw [a1, hs3]
      simp [setVgprMasked, hex2t, readMaskOp_106, hvccT, readSrc32_inlinePos _ 3 (by omega)]

theorem emitLdx_spec (cfg : Rdna2AbiLayout) {numWaves : Nat}
    (hv : cfg.validForWaves numWaves = true)
    (w : Fin numWaves) (vram : Vram) (s : SyncWaveState)
    (pc : Nat) (env : PtrEnv) (vms : Lane → VmState)
    (mw : MemWidth) (dst src : Reg) (off : Int16) (orig : PtrOrigin) (body : Code)
    (hinv : WaveStructInv cfg w s)
    (hdst : dst.toNat < 10) (hsrc : src.toNat ≤ 10)
    (horig : env src = orig)
    (hlive : ∀ i : Lane, s.regs.mask 126 i = true → LaneLiveRel cfg w vram s i pc env (vms i))
    (hemit : emitLdx mw dst src off orig = some body) :
    let s' := syncRunCode vram body s
    WaveStructInv cfg w s' ∧
    (∀ m, m ≠ 106 → m ≠ 126 → s'.regs.mask m = s.regs.mask m) ∧
    (∀ i : Lane, s.regs.mask 126 i = false →
      s'.regs.mask 126 i = false ∧ LaneFrameEq cfg w vram s s' i) ∧
    (∀ i : Lane, s.regs.mask 126 i = true →
      let vm := vms i
      let addr := vm.getReg src + Int64.toUInt64 (Int64.ofInt off.toInt)
      match vm.mem.load mw addr with
      | some val =>
        s'.regs.mask 126 i = true ∧
        LaneLiveRel cfg w vram s' i (pc + 1) (setPtrOrigin env dst .other)
          { vm.setReg dst val with pc := pc + 1 }
      | none =>
        s'.regs.mask 126 i = false ∧
        ∀ fk, LaneHaltedRel cfg w vram s' i .accessViolation
          { vm with faultVaddr := addr, faultLen := mw.bytes.toUInt32, faultKind := fk }) := by
  have hdLo_pos : regLoVgpr dst > 0 := by unfold regLoVgpr; omega
  have hdLo_le : regLoVgpr dst ≤ 20 := by unfold regLoVgpr; omega
  have hdHi_eq : regHiVgpr dst = regLoVgpr dst + 1 := by unfold regLoVgpr regHiVgpr; omega
  have hsLo_le : regLoVgpr src ≤ 22 := by unfold regLoVgpr; omega
  have hvUnp := hv
  simp only [Rdna2AbiLayout.validForWaves, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hvUnp
  have hwLt := w.isLt
  have usize : UInt64.size = 18446744073709551616 := rfl
  have u32size : UInt32.size = 4294967296 := rfl
  have hkOff0 : ∀ (k0 : Nat), k0 < 64 →
      ∀ i : Lane,
        (s.regs.vgpr 0 i).toUInt64 + (0 : UInt32).toUInt64 + (4 * k0).toUInt64 =
          (laneRowByteOff w i + 4 * k0).toUInt64 := by
    intro k0 hk0 i
    have hiLt := i.isLt
    rw [hinv.v0_eq]; unfold laneRowByteOff
    apply UInt64.toNat_inj.mp
    have hk4 : ((4 * k0).toUInt64).toNat = 4 * k0 := by
      simp only [Nat.toUInt64]; exact toNat_u64_of_lt (by omega)
    have hrow : (((w.val * 64 + i.val) * 256 + 4 * k0).toUInt64).toNat =
        (w.val * 64 + i.val) * 256 + 4 * k0 := by
      simp only [Nat.toUInt64]; exact toNat_u64_of_lt (by omega)
    have hlhs : (((w.val * 64 + i.val) * 256).toUInt32).toNat = (w.val * 64 + i.val) * 256 := by
      simp only [Nat.toUInt32, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have h0 : (0 : UInt32).toNat = 0 := rfl
    simp only [UInt64.toNat_add, UInt32.toNat_toUInt64, hk4, hrow, hlhs, h0]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  unfold emitLdx at hemit
  by_cases hmod : (off.toInt % 4 != 0) = true
  · simp [hmod] at hemit
  have hmod0 : off.toInt % 4 = 0 := by simp at hmod; exact hmod
  simp only [hmod, Bool.false_eq_true, ↓reduceIte] at hemit
  cases mw <;> simp only at hemit
  · cases hemit
  · cases hemit
  · -- `.b4`
    cases orig <;> simp only at hemit
    · cases hemit
    · -- `.b4` + `.inputBase`
      split at hemit; rotate_left; · cases hemit
      rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      injection hemit with hemit; subst hemit
      let k := off.toInt.toNat / 4
      have hk_eq : off.toInt.toNat = 4 * k := by omega
      have hk_lt : k < 16 := by omega
      dsimp only [Code.ofList, syncRunCode]
      generalize h1 : syncStepInst vram (.buffer false 1 (regLoVgpr dst) 0 0 128 off.toInt.toNat) s = s1
      have hbuf := syncStepInst_buffer_load1 vram cfg hv w s (regLoVgpr dst) 0 off.toInt.toNat
        (fun _ => k) hinv (by omega)
        (fun i _ => ⟨by omega, by rw [hk_eq]; exact hkOff0 k (by omega) i⟩)
      rw [h1] at hbuf
      rw [step_wait vram 0x3f70 s1 hbuf.1.err_none]
      generalize h2 : syncStepInst vram (.vec .mov (regHiVgpr dst) 128 0 0 0) s1 = s2
      have hs2 := h2.symm.trans (step_vec_mov vram (regHiVgpr dst) 128 s1 hbuf.1.err_none
        (by omega) (validVecOp_inline 0 false (by omega)))
      have hdirty : s2.gl0Dirty = s.gl0Dirty := (by rw [hs2] : s2.gl0Dirty = s1.gl0Dirty).trans hbuf.2.1
      have hmask : s2.regs.mask = s.regs.mask := (by rw [hs2]; rfl : s2.regs.mask = s1.regs.mask).trans hbuf.2.2.1
      have hvgpr_keep : ∀ r, r ≠ regLoVgpr dst → r ≠ regHiVgpr dst → s2.regs.vgpr r = s.regs.vgpr r := by
        intro r h1' h2'; funext i; rw [hs2]; simp [setVgprMasked, h2', hbuf.2.2.2.1 r h1']
      refine ⟨⟨by rw [hs2]; exact hbuf.1.err_none, fun j => by rw [hs2]; exact hbuf.1.sgpr_desc j,
        by rw [hvgpr_keep 0 (by omega) (by omega)]; exact hinv.v0_eq,
        by rw [hmask]; exact hinv.mask4_eq,
        by rw [hs2]; exact hbuf.1.writes_ok, by rw [hs2]; exact hbuf.1.reads_ok⟩,
        fun m _ _ => congrFun hmask m, ?_, ?_⟩
      · intro i hexf
        have hex1f : s1.regs.mask 126 i = false := by rw [hbuf.2.2.1]; exact hexf
        refine ⟨by rw [hmask]; exact hexf, fun r _ => ?_, fun _ _ => by rw [hdirty]⟩
        by_cases hhi : r = regHiVgpr dst
        · subst hhi; rw [hs2]; simp [setVgprMasked, hex1f, hbuf.2.2.2.1 (regHiVgpr dst) (by omega)]
        by_cases hlo : r = regLoVgpr dst
        · subst hlo; rw [hs2]; simp [setVgprMasked, hhi, hbuf.2.2.2.2.1 i hexf]
        · exact congrFun (hvgpr_keep r hlo hhi) i
      · intro i hext
        have hrel := hlive i hext
        have hptr : (vms i).getReg src = 0x400000000 := by
          have ho := hrel.origin_ok src hsrc; rw [horig] at ho; exact ho
        have haddr : (vms i).getReg src + Int64.toUInt64 (Int64.ofInt off.toInt) =
            (0x400000000 : UInt64) + (4 * k).toUInt64 := by
          rw [hptr]; apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_add, UInt64.toNat_add, nonneg_off_u64 off hcond.1 (by omega), hk_eq]
          simp only [Nat.toUInt64]; rw [toNat_u64_of_lt (by omega)]
        have hload : (vms i).mem.load .b4 ((vms i).getReg src + Int64.toUInt64 (Int64.ofInt off.toInt)) =
            some ((gl0Read vram s.gl0Dirty (laneRowDwordBase cfg w i + k.toUInt64)).toUInt64) := by
          rw [haddr]; unfold GuestMem.load; dsimp only [MemWidth.bytes]
          rw [stack_offsetOf_miss_input hrel.stack_meta.1 hrel.stack_mem.size_eq (by omega),
              input_offsetOf_check hrel.input_meta.1 hrel.input_mem.size_eq (by omega)]
          have hin : 4 * k + (4 : UInt64).toNat ≤ 64 := by change 4 * k + 4 ≤ 64; omega
          simp only [hin, ↓reduceIte, hrel.input_mem.read_b4 hk_lt]
        rw [hload]
        have hex1t : s1.regs.mask 126 i = true := by rw [hbuf.2.2.1]; exact hext
        refine ⟨by rw [hmask]; exact hext, rfl,
          by simpa [VmState.setReg, array_set_bang_size] using hrel.regs_size, hrel.frames_nil,
          ?_, ?_, ?_, hrel.rodata_eq, hrel.heap_eq, hrel.ext_empty, hrel.stack_meta, hrel.input_meta,
          by rw [hdirty]; exact hrel.stack_mem, by rw [hdirty]; exact hrel.input_mem⟩
        · intro r hr
          change join64 _ _ = ((vms i).setReg dst _).getReg r
          by_cases hrd : r = dst
          · subst hrd
            rw [vmState_getReg_setReg_self _ _ _ (by rw [hrel.regs_size]; omega)]
            have hvLo : s2.regs.vgpr (regLoVgpr r) i =
                gl0Read vram s.gl0Dirty (laneRowDwordBase cfg w i + k.toUInt64) := by
              rw [hs2]; simp [setVgprMasked, show regLoVgpr r ≠ regHiVgpr r by omega, hbuf.2.2.2.2.2 i hext]
            have hvHi : s2.regs.vgpr (regHiVgpr r) i = 0 := by
              rw [hs2]; simp [setVgprMasked, hex1t, readSrc32_128]
            rw [hvLo, hvHi, join64_zero_hi]
          · rw [vmState_getReg_setReg_ne _ _ _ _ hrd]
            have h1' : regLoVgpr r ≠ regLoVgpr dst := fun h =>
              hrd (UInt8.toNat_inj.mp (by unfold regLoVgpr at h; omega))
            have h2' : regLoVgpr r ≠ regHiVgpr dst := by unfold regLoVgpr regHiVgpr; omega
            have h3' : regHiVgpr r ≠ regLoVgpr dst := by unfold regHiVgpr regLoVgpr; omega
            have h4' : regHiVgpr r ≠ regHiVgpr dst := fun h =>
              hrd (UInt8.toNat_inj.mp (by unfold regHiVgpr at h; omega))
            rw [congrFun (hvgpr_keep _ h1' h2') i, congrFun (hvgpr_keep _ h3' h4') i]
            exact hrel.reg_eq r hr
        · intro r hr
          change (setPtrOrigin env dst .other r).denotes (((vms i).setReg dst _).getReg r)
          rw [setPtrOrigin_apply _ _ _ r hr]
          by_cases hrd : r == dst
          · simp [hrd, PtrOrigin.denotes]
          · simp only [hrd, Bool.false_eq_true, ↓reduceIte]
            rw [vmState_getReg_setReg_ne _ _ _ _ (fun h => hrd (beq_iff_eq.mpr h))]
            exact hrel.origin_ok r hr
        · rw [congrFun (hvgpr_keep 24 (by omega) (by omega)) i,
              congrFun (hvgpr_keep 25 (by omega) (by omega)) i]; exact hrel.cu_eq
    · -- `.b4` + `.stackTop`
      split at hemit; rotate_left; · cases hemit
      rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      injection hemit with hemit; subst hemit
      let k := (128 + off.toInt).toNat / 4
      have hk_eq : (128 + off.toInt).toNat = 4 * k := by omega
      have hk_lt : k < 32 := by omega
      have hoff_eq : (192 + off.toInt).toNat = 4 * (16 + k) := by omega
      dsimp only [Code.ofList, syncRunCode]
      generalize h1 : syncStepInst vram (.buffer false 1 (regLoVgpr dst) 0 0 128 (192 + off.toInt).toNat) s = s1
      have hbuf := syncStepInst_buffer_load1 vram cfg hv w s (regLoVgpr dst) 0 (192 + off.toInt).toNat
        (fun _ => 16 + k) hinv (by omega)
        (fun i _ => ⟨by omega, by rw [hoff_eq]; exact hkOff0 (16 + k) (by omega) i⟩)
      rw [h1] at hbuf
      rw [step_wait vram 0x3f70 s1 hbuf.1.err_none]
      generalize h2 : syncStepInst vram (.vec .mov (regHiVgpr dst) 128 0 0 0) s1 = s2
      have hs2 := h2.symm.trans (step_vec_mov vram (regHiVgpr dst) 128 s1 hbuf.1.err_none
        (by omega) (validVecOp_inline 0 false (by omega)))
      have hdirty : s2.gl0Dirty = s.gl0Dirty := (by rw [hs2] : s2.gl0Dirty = s1.gl0Dirty).trans hbuf.2.1
      have hmask : s2.regs.mask = s.regs.mask := (by rw [hs2]; rfl : s2.regs.mask = s1.regs.mask).trans hbuf.2.2.1
      have hvgpr_keep : ∀ r, r ≠ regLoVgpr dst → r ≠ regHiVgpr dst → s2.regs.vgpr r = s.regs.vgpr r := by
        intro r h1' h2'; funext i; rw [hs2]; simp [setVgprMasked, h2', hbuf.2.2.2.1 r h1']
      refine ⟨⟨by rw [hs2]; exact hbuf.1.err_none, fun j => by rw [hs2]; exact hbuf.1.sgpr_desc j,
        by rw [hvgpr_keep 0 (by omega) (by omega)]; exact hinv.v0_eq,
        by rw [hmask]; exact hinv.mask4_eq,
        by rw [hs2]; exact hbuf.1.writes_ok, by rw [hs2]; exact hbuf.1.reads_ok⟩,
        fun m _ _ => congrFun hmask m, ?_, ?_⟩
      · intro i hexf
        have hex1f : s1.regs.mask 126 i = false := by rw [hbuf.2.2.1]; exact hexf
        refine ⟨by rw [hmask]; exact hexf, fun r _ => ?_, fun _ _ => by rw [hdirty]⟩
        by_cases hhi : r = regHiVgpr dst
        · subst hhi; rw [hs2]; simp [setVgprMasked, hex1f, hbuf.2.2.2.1 (regHiVgpr dst) (by omega)]
        by_cases hlo : r = regLoVgpr dst
        · subst hlo; rw [hs2]; simp [setVgprMasked, hhi, hbuf.2.2.2.2.1 i hexf]
        · exact congrFun (hvgpr_keep r hlo hhi) i
      · intro i hext
        have hrel := hlive i hext
        have hptr : (vms i).getReg src = 0x200001000 := by
          have ho := hrel.origin_ok src hsrc; rw [horig] at ho; exact ho
        have haddr : (vms i).getReg src + Int64.toUInt64 (Int64.ofInt off.toInt) =
            (0x200000f80 : UInt64) + (4 * k).toUInt64 := by
          rw [hptr, stack_off_u64 off hcond.1 (by omega), hk_eq]
        have hload : (vms i).mem.load .b4 ((vms i).getReg src + Int64.toUInt64 (Int64.ofInt off.toInt)) =
            some ((gl0Read vram s.gl0Dirty (laneRowDwordBase cfg w i + (16 + k).toUInt64)).toUInt64) := by
          rw [haddr]; unfold GuestMem.load; dsimp only [MemWidth.bytes]
          rw [stack_offsetOf_hit hrel.stack_meta.1 hrel.stack_mem.size_eq
            (by change 4 * k + 4 ≤ 128; omega)]
          simp only [hrel.stack_mem.read_b4 hk_lt]
        rw [hload]
        have hex1t : s1.regs.mask 126 i = true := by rw [hbuf.2.2.1]; exact hext
        refine ⟨by rw [hmask]; exact hext, rfl,
          by simpa [VmState.setReg, array_set_bang_size] using hrel.regs_size, hrel.frames_nil,
          ?_, ?_, ?_, hrel.rodata_eq, hrel.heap_eq, hrel.ext_empty, hrel.stack_meta, hrel.input_meta,
          by rw [hdirty]; exact hrel.stack_mem, by rw [hdirty]; exact hrel.input_mem⟩
        · intro r hr
          change join64 _ _ = ((vms i).setReg dst _).getReg r
          by_cases hrd : r = dst
          · subst hrd
            rw [vmState_getReg_setReg_self _ _ _ (by rw [hrel.regs_size]; omega)]
            have hvLo : s2.regs.vgpr (regLoVgpr r) i =
                gl0Read vram s.gl0Dirty (laneRowDwordBase cfg w i + (16 + k).toUInt64) := by
              rw [hs2]; simp [setVgprMasked, show regLoVgpr r ≠ regHiVgpr r by omega, hbuf.2.2.2.2.2 i hext]
            have hvHi : s2.regs.vgpr (regHiVgpr r) i = 0 := by
              rw [hs2]; simp [setVgprMasked, hex1t, readSrc32_128]
            rw [hvLo, hvHi, join64_zero_hi]
          · rw [vmState_getReg_setReg_ne _ _ _ _ hrd]
            have h1' : regLoVgpr r ≠ regLoVgpr dst := fun h =>
              hrd (UInt8.toNat_inj.mp (by unfold regLoVgpr at h; omega))
            have h2' : regLoVgpr r ≠ regHiVgpr dst := by unfold regLoVgpr regHiVgpr; omega
            have h3' : regHiVgpr r ≠ regLoVgpr dst := by unfold regHiVgpr regLoVgpr; omega
            have h4' : regHiVgpr r ≠ regHiVgpr dst := fun h =>
              hrd (UInt8.toNat_inj.mp (by unfold regHiVgpr at h; omega))
            rw [congrFun (hvgpr_keep _ h1' h2') i, congrFun (hvgpr_keep _ h3' h4') i]
            exact hrel.reg_eq r hr
        · intro r hr
          change (setPtrOrigin env dst .other r).denotes (((vms i).setReg dst _).getReg r)
          rw [setPtrOrigin_apply _ _ _ r hr]
          by_cases hrd : r == dst
          · simp [hrd, PtrOrigin.denotes]
          · simp only [hrd, Bool.false_eq_true, ↓reduceIte]
            rw [vmState_getReg_setReg_ne _ _ _ _ (fun h => hrd (beq_iff_eq.mpr h))]
            exact hrel.origin_ok r hr
        · rw [congrFun (hvgpr_keep 24 (by omega) (by omega)) i,
              congrFun (hvgpr_keep 25 (by omega) (by omega)) i]; exact hrel.cu_eq
    · cases hemit
    · -- `.b4` + `.inputAligned`
      split at hemit; rotate_left; · cases hemit
      rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      injection hemit with hemit; subst hemit
      have hdecomp :
          Code.ofList [
            .vec .add 28 (128 + off.toInt.toNat) (256 + regLoVgpr src) 0 0,
            .vec (.cmp .gt false false false) 106 284 188 106 0,
            .vec .select 26 282 131 0 106,
            .slogic .andn2 126 126 106 true,
            .vec .add 28 256 284 0 0,
            .buffer false 1 (regLoVgpr dst) 28 0 128 0,
            .wait 0x3f70,
            .vec .mov (regHiVgpr dst) 128 0 0 0
          ] = (inputAlignedPrefix off.toInt.toNat (regLoVgpr src) 60).append
            (Code.ofList [.buffer false 1 (regLoVgpr dst) 28 0 128 0, .wait 0x3f70,
              .vec .mov (regHiVgpr dst) 128 0 0 0]) := rfl
      rw [hdecomp, syncRunCode_append]
      generalize hpre : syncRunCode vram (inputAlignedPrefix off.toInt.toNat (regLoVgpr src) 60) s = s5
      have hp := inputAlignedPrefix_spec cfg hv w vram s pc off.toInt.toNat 60 env vms src hinv
        ⟨by omega, by omega⟩ (by omega) hsrc horig hlive
      rw [hpre] at hp
      rcases hp with ⟨hinv5, hdirty5, hmask5, hvgpr5, hinact5, hsurv5, hact5⟩
      let dLane (i : Lane) := (s.regs.vgpr (regLoVgpr src) i).toNat + off.toInt.toNat
      let kLane (i : Lane) := dLane i / 4
      dsimp only [Code.ofList, syncRunCode]
      generalize h6 : syncStepInst vram (.buffer false 1 (regLoVgpr dst) 28 0 128 0) s5 = s6
      have hbuf := syncStepInst_buffer_load1 vram cfg hv w s5 (regLoVgpr dst) 28 0 kLane hinv5
        (by omega) (fun i hi => by
          obtain ⟨_, hdLe, hkEq, hoff⟩ := hsurv5 i hi
          dsimp only at hdLe hkEq hoff
          dsimp only [kLane, dLane]; exact ⟨by omega, hoff⟩)
      rw [h6] at hbuf
      rw [step_wait vram 0x3f70 s6 hbuf.1.err_none]
      generalize h7 : syncStepInst vram (.vec .mov (regHiVgpr dst) 128 0 0 0) s6 = s7
      have hs7 := h7.symm.trans (step_vec_mov vram (regHiVgpr dst) 128 s6 hbuf.1.err_none
        (by omega) (validVecOp_inline 0 false (by omega)))
      have hdirty7 : s7.gl0Dirty = s.gl0Dirty :=
        ((by rw [hs7] : s7.gl0Dirty = s6.gl0Dirty).trans hbuf.2.1).trans hdirty5
      have hmask7_5 : s7.regs.mask = s5.regs.mask :=
        (by rw [hs7]; rfl : s7.regs.mask = s6.regs.mask).trans hbuf.2.2.1
      have hvgpr7_5 : ∀ r, r ≠ regLoVgpr dst → r ≠ regHiVgpr dst → s7.regs.vgpr r = s5.regs.vgpr r := by
        intro r h1' h2'; funext i; rw [hs7]; simp [setVgprMasked, h2', hbuf.2.2.2.1 r h1']
      have htail_inact : ∀ i : Lane, s5.regs.mask 126 i = false → LaneFrameEq cfg w vram s5 s7 i := by
        intro i hex5f
        have hex6f : s6.regs.mask 126 i = false := by rw [hbuf.2.2.1]; exact hex5f
        refine ⟨fun r _ => ?_, fun _ _ => by rw [(by rw [hs7] : s7.gl0Dirty = s6.gl0Dirty).trans hbuf.2.1]⟩
        by_cases hhi : r = regHiVgpr dst
        · subst hhi; rw [hs7]; simp [setVgprMasked, hex6f, hbuf.2.2.2.1 (regHiVgpr dst) (by omega)]
        by_cases hlo : r = regLoVgpr dst
        · subst hlo; rw [hs7]; simp [setVgprMasked, hhi, hbuf.2.2.2.2.1 i hex5f]
        · exact congrFun (hvgpr7_5 r hlo hhi) i
      refine ⟨⟨by rw [hs7]; exact hbuf.1.err_none, fun j => by rw [hs7]; exact hbuf.1.sgpr_desc j,
        by rw [hvgpr7_5 0 (by omega) (by omega)]; exact hinv5.v0_eq,
        by rw [hmask7_5]; exact hinv5.mask4_eq,
        by rw [hs7]; exact hbuf.1.writes_ok, by rw [hs7]; exact hbuf.1.reads_ok⟩,
        fun m hm106 hm126 => (congrFun hmask7_5 m).trans (hmask5 m hm106 hm126), ?_, ?_⟩
      · intro i hexf
        obtain ⟨hex5f, hfr5⟩ := hinact5 i hexf
        exact ⟨by rw [hmask7_5]; exact hex5f, hfr5.trans (htail_inact i hex5f)⟩
      · intro i hext
        have hrel := hlive i hext
        obtain ⟨hdMax, hkEq, hptrVal, hbranch⟩ := hact5 i hext
        dsimp only at hdMax hkEq hbranch
        have haddr : (vms i).getReg src + Int64.toUInt64 (Int64.ofInt off.toInt) =
            (0x400000000 : UInt64) + (dLane i).toUInt64 := by
          rw [hptrVal]; apply UInt64.toNat_inj.mp
          have h4 : (0x400000000 : UInt64).toNat = 17179869184 := rfl
          have hloLt : (s.regs.vgpr (regLoVgpr src) i).toNat ≤ 65596 := by omega
          simp only [UInt64.toNat_add, h4, nonneg_off_u64 off hcond.1 hcond.2, Nat.toUInt64, dLane]
          rw [toNat_u64_of_lt (by omega), toNat_u64_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        by_cases hin : (s.regs.vgpr (regLoVgpr src) i).toNat + off.toInt.toNat ≤ 60
        · rw [ite_eq_left hin] at hbranch
          have hk_lt : kLane i < 16 := by dsimp only [kLane, dLane]; omega
          have hload : (vms i).mem.load .b4 ((vms i).getReg src + Int64.toUInt64 (Int64.ofInt off.toInt)) =
              some ((gl0Read vram s.gl0Dirty (laneRowDwordBase cfg w i + (kLane i).toUInt64)).toUInt64) := by
            rw [haddr]; unfold GuestMem.load; dsimp only [MemWidth.bytes]
            rw [stack_offsetOf_miss_input hrel.stack_meta.1 hrel.stack_mem.size_eq hdMax,
                input_offsetOf_check hrel.input_meta.1 hrel.input_mem.size_eq hdMax]
            have hle64 : dLane i + (4 : UInt64).toNat ≤ 64 := by dsimp only [dLane]; change _ + 4 ≤ 64; omega
            rw [ite_eq_left hle64]
            dsimp only [dLane]
            rw [← hkEq, hrel.input_mem.read_b4 hk_lt]
          rw [hload]
          have hex6t : s6.regs.mask 126 i = true := by rw [hbuf.2.2.1]; exact hbranch
          refine ⟨by rw [hmask7_5]; exact hbranch, rfl,
            by simpa [VmState.setReg, array_set_bang_size] using hrel.regs_size, hrel.frames_nil,
            ?_, ?_, ?_, hrel.rodata_eq, hrel.heap_eq, hrel.ext_empty, hrel.stack_meta, hrel.input_meta,
            by rw [hdirty7]; exact hrel.stack_mem, by rw [hdirty7]; exact hrel.input_mem⟩
          · intro r hr
            change join64 _ _ = ((vms i).setReg dst _).getReg r
            by_cases hrd : r = dst
            · subst hrd
              rw [vmState_getReg_setReg_self _ _ _ (by rw [hrel.regs_size]; omega)]
              have hvLo : s7.regs.vgpr (regLoVgpr r) i =
                  gl0Read vram s.gl0Dirty (laneRowDwordBase cfg w i + (kLane i).toUInt64) := by
                rw [hs7]; simp [setVgprMasked, show regLoVgpr r ≠ regHiVgpr r by omega,
                  hbuf.2.2.2.2.2 i hbranch, hdirty5]
              have hvHi : s7.regs.vgpr (regHiVgpr r) i = 0 := by
                rw [hs7]; simp [setVgprMasked, hex6t, readSrc32_128]
              rw [hvLo, hvHi, join64_zero_hi]
            · rw [vmState_getReg_setReg_ne _ _ _ _ hrd]
              have h1' : regLoVgpr r ≠ regLoVgpr dst := fun h =>
                hrd (UInt8.toNat_inj.mp (by unfold regLoVgpr at h; omega))
              have h2' : regLoVgpr r ≠ regHiVgpr dst := by unfold regLoVgpr regHiVgpr; omega
              have h3' : regHiVgpr r ≠ regLoVgpr dst := by unfold regHiVgpr regLoVgpr; omega
              have h4' : regHiVgpr r ≠ regHiVgpr dst := fun h =>
                hrd (UInt8.toNat_inj.mp (by unfold regHiVgpr at h; omega))
              have hlo26 : regLoVgpr r < 28 ∧ regLoVgpr r ≠ 26 := by unfold regLoVgpr; omega
              have hhi26 : regHiVgpr r < 28 ∧ regHiVgpr r ≠ 26 := by unfold regHiVgpr; omega
              rw [congrFun (hvgpr7_5 _ h1' h2') i, congrFun (hvgpr7_5 _ h3' h4') i,
                  congrFun (hvgpr5 _ hlo26.1 hlo26.2) i, congrFun (hvgpr5 _ hhi26.1 hhi26.2) i]
              exact hrel.reg_eq r hr
          · intro r hr
            change (setPtrOrigin env dst .other r).denotes (((vms i).setReg dst _).getReg r)
            rw [setPtrOrigin_apply _ _ _ r hr]
            by_cases hrd : r == dst
            · simp [hrd, PtrOrigin.denotes]
            · simp only [hrd, Bool.false_eq_true, ↓reduceIte]
              rw [vmState_getReg_setReg_ne _ _ _ _ (fun h => hrd (beq_iff_eq.mpr h))]
              exact hrel.origin_ok r hr
          · rw [congrFun (hvgpr7_5 24 (by omega) (by omega)) i,
                congrFun (hvgpr7_5 25 (by omega) (by omega)) i,
                congrFun (hvgpr5 24 (by omega) (by omega)) i,
                congrFun (hvgpr5 25 (by omega) (by omega)) i]; exact hrel.cu_eq
        · rw [ite_eq_right hin] at hbranch
          rcases hbranch with ⟨hex5f, hv26_5⟩
          have hload : (vms i).mem.load .b4 ((vms i).getReg src + Int64.toUInt64 (Int64.ofInt off.toInt)) = none := by
            rw [haddr]; unfold GuestMem.load; dsimp only [MemWidth.bytes]
            rw [stack_offsetOf_miss_input hrel.stack_meta.1 hrel.stack_mem.size_eq hdMax,
                input_offsetOf_check hrel.input_meta.1 hrel.input_mem.size_eq hdMax,
                ite_eq_right (by change ¬ (_ + 4 ≤ 64); omega),
                hrel.heap_eq, (empty_offsetOf_miss (by decide)).1,
                hrel.rodata_eq, (empty_offsetOf_miss (by decide)).2, hrel.ext_empty]
            rfl
          rw [hload]
          have hfr7 := htail_inact i hex5f
          refine ⟨by rw [hmask7_5]; exact hex5f, fun fk => ?_⟩
          refine ⟨by rw [hdirty7]; exact hrel.input_mem, ?_, ?_, ?_⟩
          · rw [hfr7.1 2 (by omega), hfr7.1 3 (by omega),
                congrFun (hvgpr5 2 (by omega) (by omega)) i,
                congrFun (hvgpr5 3 (by omega) (by omega)) i]; exact hrel.reg_eq 0 (by decide)
          · rw [hfr7.1 24 (by omega), hfr7.1 25 (by omega),
                congrFun (hvgpr5 24 (by omega) (by omega)) i,
                congrFun (hvgpr5 25 (by omega) (by omega)) i]; exact hrel.cu_eq
          · rw [hfr7.1 26 (by omega), hv26_5]; rfl
  · -- `.b8`
    cases orig <;> simp only at hemit
    · cases hemit
    · -- `.b8` + `.inputBase`
      split at hemit; rotate_left; · cases hemit
      rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      injection hemit with hemit; subst hemit
      let k := off.toInt.toNat / 4
      have hk_eq : off.toInt.toNat = 4 * k := by omega
      have hk_lt : k + 1 < 16 := by omega
      dsimp only [Code.ofList, syncRunCode]
      generalize h1 : syncStepInst vram (.buffer false 2 (regLoVgpr dst) 0 0 128 off.toInt.toNat) s = s1
      have hbuf := syncStepInst_buffer_load2 vram cfg hv w s (regLoVgpr dst) 0 off.toInt.toNat
        (fun _ => k) hinv (by omega)
        (fun i _ => ⟨by omega, by rw [hk_eq]; exact hkOff0 k (by omega) i⟩)
      rw [h1] at hbuf
      rw [step_wait vram 0x3f70 s1 hbuf.1.err_none]
      refine ⟨hbuf.1, fun m _ _ => congrFun hbuf.2.2.1 m, ?_, ?_⟩
      · intro i hexf
        refine ⟨by rw [hbuf.2.2.1]; exact hexf, fun r _ => ?_, fun _ _ => by rw [hbuf.2.1]⟩
        by_cases hlo : r = regLoVgpr dst
        · subst hlo; exact (hbuf.2.2.2.2.1 i hexf).1
        by_cases hhi : r = regLoVgpr dst + 1
        · subst hhi; exact (hbuf.2.2.2.2.1 i hexf).2
        · exact congrFun (hbuf.2.2.2.1 r hlo hhi) i
      · intro i hext
        have hrel := hlive i hext
        have hptr : (vms i).getReg src = 0x400000000 := by
          have ho := hrel.origin_ok src hsrc; rw [horig] at ho; exact ho
        have haddr : (vms i).getReg src + Int64.toUInt64 (Int64.ofInt off.toInt) =
            (0x400000000 : UInt64) + (4 * k).toUInt64 := by
          rw [hptr]; apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_add, UInt64.toNat_add, nonneg_off_u64 off hcond.1 (by omega), hk_eq]
          simp only [Nat.toUInt64]; rw [toNat_u64_of_lt (by omega)]
        have hload : (vms i).mem.load .b8 ((vms i).getReg src + Int64.toUInt64 (Int64.ofInt off.toInt)) =
            some (join64 (gl0Read vram s.gl0Dirty (laneRowDwordBase cfg w i + k.toUInt64))
              (gl0Read vram s.gl0Dirty (laneRowDwordBase cfg w i + (k + 1).toUInt64))) := by
          rw [haddr]; unfold GuestMem.load; dsimp only [MemWidth.bytes]
          rw [stack_offsetOf_miss_input hrel.stack_meta.1 hrel.stack_mem.size_eq (by omega),
              input_offsetOf_check hrel.input_meta.1 hrel.input_mem.size_eq (by omega)]
          have hin : 4 * k + (8 : UInt64).toNat ≤ 64 := by change 4 * k + 8 ≤ 64; omega
          simp only [hin, ↓reduceIte, hrel.input_mem.read_b8 hk_lt]
        rw [hload]
        refine ⟨by rw [hbuf.2.2.1]; exact hext, rfl,
          by simpa [VmState.setReg, array_set_bang_size] using hrel.regs_size, hrel.frames_nil,
          ?_, ?_, ?_, hrel.rodata_eq, hrel.heap_eq, hrel.ext_empty, hrel.stack_meta, hrel.input_meta,
          by rw [hbuf.2.1]; exact hrel.stack_mem, by rw [hbuf.2.1]; exact hrel.input_mem⟩
        · intro r hr
          change join64 _ _ = ((vms i).setReg dst _).getReg r
          by_cases hrd : r = dst
          · subst hrd
            rw [vmState_getReg_setReg_self _ _ _ (by rw [hrel.regs_size]; omega), hdHi_eq]
            obtain ⟨hvLo, hvHi⟩ := hbuf.2.2.2.2.2 i hext
            rw [hvLo, hvHi]
          · rw [vmState_getReg_setReg_ne _ _ _ _ hrd]
            have h1' : regLoVgpr r ≠ regLoVgpr dst := fun h =>
              hrd (UInt8.toNat_inj.mp (by unfold regLoVgpr at h; omega))
            have h2' : regLoVgpr r ≠ regLoVgpr dst + 1 := by unfold regLoVgpr; omega
            have h3' : regHiVgpr r ≠ regLoVgpr dst := by unfold regHiVgpr regLoVgpr; omega
            have h4' : regHiVgpr r ≠ regLoVgpr dst + 1 := fun h =>
              hrd (UInt8.toNat_inj.mp (by unfold regHiVgpr regLoVgpr at h; omega))
            rw [congrFun (hbuf.2.2.2.1 _ h1' h2') i, congrFun (hbuf.2.2.2.1 _ h3' h4') i]
            exact hrel.reg_eq r hr
        · intro r hr
          change (setPtrOrigin env dst .other r).denotes (((vms i).setReg dst _).getReg r)
          rw [setPtrOrigin_apply _ _ _ r hr]
          by_cases hrd : r == dst
          · simp [hrd, PtrOrigin.denotes]
          · simp only [hrd, Bool.false_eq_true, ↓reduceIte]
              ; rw [vmState_getReg_setReg_ne _ _ _ _ (fun h => hrd (beq_iff_eq.mpr h))]
            exact hrel.origin_ok r hr
        · rw [congrFun (hbuf.2.2.2.1 24 (by omega) (by omega)) i,
              congrFun (hbuf.2.2.2.1 25 (by omega) (by omega)) i]; exact hrel.cu_eq
    · -- `.b8` + `.stackTop`
      split at hemit; rotate_left; · cases hemit
      rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      injection hemit with hemit; subst hemit
      let k := (128 + off.toInt).toNat / 4
      have hk_eq : (128 + off.toInt).toNat = 4 * k := by omega
      have hk_lt : k + 1 < 32 := by omega
      have hoff_eq : (192 + off.toInt).toNat = 4 * (16 + k) := by omega
      dsimp only [Code.ofList, syncRunCode]
      generalize h1 : syncStepInst vram (.buffer false 2 (regLoVgpr dst) 0 0 128 (192 + off.toInt).toNat) s = s1
      have hbuf := syncStepInst_buffer_load2 vram cfg hv w s (regLoVgpr dst) 0 (192 + off.toInt).toNat
        (fun _ => 16 + k) hinv (by omega)
        (fun i _ => ⟨by omega, by rw [hoff_eq]; exact hkOff0 (16 + k) (by omega) i⟩)
      rw [h1] at hbuf
      rw [step_wait vram 0x3f70 s1 hbuf.1.err_none]
      refine ⟨hbuf.1, fun m _ _ => congrFun hbuf.2.2.1 m, ?_, ?_⟩
      · intro i hexf
        refine ⟨by rw [hbuf.2.2.1]; exact hexf, fun r _ => ?_, fun _ _ => by rw [hbuf.2.1]⟩
        by_cases hlo : r = regLoVgpr dst
        · subst hlo; exact (hbuf.2.2.2.2.1 i hexf).1
        by_cases hhi : r = regLoVgpr dst + 1
        · subst hhi; exact (hbuf.2.2.2.2.1 i hexf).2
        · exact congrFun (hbuf.2.2.2.1 r hlo hhi) i
      · intro i hext
        have hrel := hlive i hext
        have hptr : (vms i).getReg src = 0x200001000 := by
          have ho := hrel.origin_ok src hsrc; rw [horig] at ho; exact ho
        have haddr : (vms i).getReg src + Int64.toUInt64 (Int64.ofInt off.toInt) =
            (0x200000f80 : UInt64) + (4 * k).toUInt64 := by
          rw [hptr, stack_off_u64 off hcond.1 (by omega), hk_eq]
        have hload : (vms i).mem.load .b8 ((vms i).getReg src + Int64.toUInt64 (Int64.ofInt off.toInt)) =
            some (join64 (gl0Read vram s.gl0Dirty (laneRowDwordBase cfg w i + (16 + k).toUInt64))
              (gl0Read vram s.gl0Dirty (laneRowDwordBase cfg w i + (16 + (k + 1)).toUInt64))) := by
          rw [haddr]; unfold GuestMem.load; dsimp only [MemWidth.bytes]
          rw [stack_offsetOf_hit hrel.stack_meta.1 hrel.stack_mem.size_eq
            (by change 4 * k + 8 ≤ 128; omega)]
          simp only [hrel.stack_mem.read_b8 hk_lt]
        rw [hload]
        refine ⟨by rw [hbuf.2.2.1]; exact hext, rfl,
          by simpa [VmState.setReg, array_set_bang_size] using hrel.regs_size, hrel.frames_nil,
          ?_, ?_, ?_, hrel.rodata_eq, hrel.heap_eq, hrel.ext_empty, hrel.stack_meta, hrel.input_meta,
          by rw [hbuf.2.1]; exact hrel.stack_mem, by rw [hbuf.2.1]; exact hrel.input_mem⟩
        · intro r hr
          change join64 _ _ = ((vms i).setReg dst _).getReg r
          by_cases hrd : r = dst
          · subst hrd
            rw [vmState_getReg_setReg_self _ _ _ (by rw [hrel.regs_size]; omega), hdHi_eq]
            obtain ⟨hvLo, hvHi⟩ := hbuf.2.2.2.2.2 i hext
            rw [hvLo, hvHi, show 16 + k + 1 = 16 + (k + 1) by omega]
          · rw [vmState_getReg_setReg_ne _ _ _ _ hrd]
            have h1' : regLoVgpr r ≠ regLoVgpr dst := fun h =>
              hrd (UInt8.toNat_inj.mp (by unfold regLoVgpr at h; omega))
            have h2' : regLoVgpr r ≠ regLoVgpr dst + 1 := by unfold regLoVgpr; omega
            have h3' : regHiVgpr r ≠ regLoVgpr dst := by unfold regHiVgpr regLoVgpr; omega
            have h4' : regHiVgpr r ≠ regLoVgpr dst + 1 := fun h =>
              hrd (UInt8.toNat_inj.mp (by unfold regHiVgpr regLoVgpr at h; omega))
            rw [congrFun (hbuf.2.2.2.1 _ h1' h2') i, congrFun (hbuf.2.2.2.1 _ h3' h4') i]
            exact hrel.reg_eq r hr
        · intro r hr
          change (setPtrOrigin env dst .other r).denotes (((vms i).setReg dst _).getReg r)
          rw [setPtrOrigin_apply _ _ _ r hr]
          by_cases hrd : r == dst
          · simp [hrd, PtrOrigin.denotes]
          · simp only [hrd, Bool.false_eq_true, ↓reduceIte]
            rw [vmState_getReg_setReg_ne _ _ _ _ (fun h => hrd (beq_iff_eq.mpr h))]
            exact hrel.origin_ok r hr
        · rw [congrFun (hbuf.2.2.2.1 24 (by omega) (by omega)) i,
              congrFun (hbuf.2.2.2.1 25 (by omega) (by omega)) i]; exact hrel.cu_eq
    · cases hemit
    · -- `.b8` + `.inputAligned`
      split at hemit; rotate_left; · cases hemit
      rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      injection hemit with hemit; subst hemit
      have hdecomp :
          Code.ofList [
            .vec .add 28 (128 + off.toInt.toNat) (256 + regLoVgpr src) 0 0,
            .vec (.cmp .gt false false false) 106 284 184 106 0,
            .vec .select 26 282 131 0 106,
            .slogic .andn2 126 126 106 true,
            .vec .add 28 256 284 0 0,
            .buffer false 2 (regLoVgpr dst) 28 0 128 0,
            .wait 0x3f70
          ] = (inputAlignedPrefix off.toInt.toNat (regLoVgpr src) 56).append
            (Code.ofList [.buffer false 2 (regLoVgpr dst) 28 0 128 0, .wait 0x3f70]) := rfl
      rw [hdecomp, syncRunCode_append]
      generalize hpre : syncRunCode vram (inputAlignedPrefix off.toInt.toNat (regLoVgpr src) 56) s = s5
      have hp := inputAlignedPrefix_spec cfg hv w vram s pc off.toInt.toNat 56 env vms src hinv
        ⟨by omega, by omega⟩ (by omega) hsrc horig hlive
      rw [hpre] at hp
      rcases hp with ⟨hinv5, hdirty5, hmask5, hvgpr5, hinact5, hsurv5, hact5⟩
      let dLane (i : Lane) := (s.regs.vgpr (regLoVgpr src) i).toNat + off.toInt.toNat
      let kLane (i : Lane) := dLane i / 4
      dsimp only [Code.ofList, syncRunCode]
      generalize h6 : syncStepInst vram (.buffer false 2 (regLoVgpr dst) 28 0 128 0) s5 = s6
      have hbuf := syncStepInst_buffer_load2 vram cfg hv w s5 (regLoVgpr dst) 28 0 kLane hinv5
        (by omega) (fun i hi => by
          obtain ⟨_, hdLe, hkEq, hoff⟩ := hsurv5 i hi
          dsimp only at hdLe hkEq hoff
          dsimp only [kLane, dLane]; exact ⟨by omega, hoff⟩)
      rw [h6] at hbuf
      rw [step_wait vram 0x3f70 s6 hbuf.1.err_none]
      have htail_inact : ∀ i : Lane, s5.regs.mask 126 i = false → LaneFrameEq cfg w vram s5 s6 i := by
        intro i hex5f
        refine ⟨fun r _ => ?_, fun _ _ => by rw [hbuf.2.1]⟩
        by_cases hlo : r = regLoVgpr dst
        · subst hlo; exact (hbuf.2.2.2.2.1 i hex5f).1
        by_cases hhi : r = regLoVgpr dst + 1
        · subst hhi; exact (hbuf.2.2.2.2.1 i hex5f).2
        · exact congrFun (hbuf.2.2.2.1 r hlo hhi) i
      refine ⟨hbuf.1, fun m hm106 hm126 => (congrFun hbuf.2.2.1 m).trans (hmask5 m hm106 hm126), ?_, ?_⟩
      · intro i hexf
        obtain ⟨hex5f, hfr5⟩ := hinact5 i hexf
        exact ⟨by rw [hbuf.2.2.1]; exact hex5f, hfr5.trans (htail_inact i hex5f)⟩
      · intro i hext
        have hrel := hlive i hext
        obtain ⟨hdMax, hkEq, hptrVal, hbranch⟩ := hact5 i hext
        dsimp only at hdMax hkEq hbranch
        have haddr : (vms i).getReg src + Int64.toUInt64 (Int64.ofInt off.toInt) =
            (0x400000000 : UInt64) + (dLane i).toUInt64 := by
          rw [hptrVal]; apply UInt64.toNat_inj.mp
          have h4 : (0x400000000 : UInt64).toNat = 17179869184 := rfl
          have hloLt : (s.regs.vgpr (regLoVgpr src) i).toNat ≤ 65596 := by omega
          simp only [UInt64.toNat_add, h4, nonneg_off_u64 off hcond.1 hcond.2, Nat.toUInt64, dLane]
          rw [toNat_u64_of_lt (by omega), toNat_u64_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        by_cases hin : (s.regs.vgpr (regLoVgpr src) i).toNat + off.toInt.toNat ≤ 56
        · rw [ite_eq_left hin] at hbranch
          have hk_lt : kLane i + 1 < 16 := by dsimp only [kLane, dLane]; omega
          have hload : (vms i).mem.load .b8 ((vms i).getReg src + Int64.toUInt64 (Int64.ofInt off.toInt)) =
              some (join64 (gl0Read vram s.gl0Dirty (laneRowDwordBase cfg w i + (kLane i).toUInt64))
                (gl0Read vram s.gl0Dirty (laneRowDwordBase cfg w i + (kLane i + 1).toUInt64))) := by
            rw [haddr]; unfold GuestMem.load; dsimp only [MemWidth.bytes]
            rw [stack_offsetOf_miss_input hrel.stack_meta.1 hrel.stack_mem.size_eq hdMax,
                input_offsetOf_check hrel.input_meta.1 hrel.input_mem.size_eq hdMax]
            have hle64 : dLane i + (8 : UInt64).toNat ≤ 64 := by dsimp only [dLane]; change _ + 8 ≤ 64; omega
            rw [ite_eq_left hle64]
            dsimp only [dLane]
            rw [← hkEq, hrel.input_mem.read_b8 hk_lt]
          rw [hload]
          refine ⟨by rw [hbuf.2.2.1]; exact hbranch, rfl,
            by simpa [VmState.setReg, array_set_bang_size] using hrel.regs_size, hrel.frames_nil,
            ?_, ?_, ?_, hrel.rodata_eq, hrel.heap_eq, hrel.ext_empty, hrel.stack_meta, hrel.input_meta,
            by rw [hbuf.2.1, hdirty5]; exact hrel.stack_mem, by rw [hbuf.2.1, hdirty5]; exact hrel.input_mem⟩
          · intro r hr
            change join64 _ _ = ((vms i).setReg dst _).getReg r
            by_cases hrd : r = dst
            · subst hrd
              rw [vmState_getReg_setReg_self _ _ _ (by rw [hrel.regs_size]; omega), hdHi_eq]
              obtain ⟨hvLo, hvHi⟩ := hbuf.2.2.2.2.2 i hbranch
              rw [hvLo, hvHi, hdirty5]
            · rw [vmState_getReg_setReg_ne _ _ _ _ hrd]
              have h1' : regLoVgpr r ≠ regLoVgpr dst := fun h =>
                hrd (UInt8.toNat_inj.mp (by unfold regLoVgpr at h; omega))
              have h2' : regLoVgpr r ≠ regLoVgpr dst + 1 := by unfold regLoVgpr; omega
              have h3' : regHiVgpr r ≠ regLoVgpr dst := by unfold regHiVgpr regLoVgpr; omega
              have h4' : regHiVgpr r ≠ regLoVgpr dst + 1 := fun h =>
                hrd (UInt8.toNat_inj.mp (by unfold regHiVgpr regLoVgpr at h; omega))
              have hlo26 : regLoVgpr r < 28 ∧ regLoVgpr r ≠ 26 := by unfold regLoVgpr; omega
              have hhi26 : regHiVgpr r < 28 ∧ regHiVgpr r ≠ 26 := by unfold regHiVgpr; omega
              rw [congrFun (hbuf.2.2.2.1 _ h1' h2') i, congrFun (hbuf.2.2.2.1 _ h3' h4') i,
                  congrFun (hvgpr5 _ hlo26.1 hlo26.2) i, congrFun (hvgpr5 _ hhi26.1 hhi26.2) i]
              exact hrel.reg_eq r hr
          · intro r hr
            change (setPtrOrigin env dst .other r).denotes (((vms i).setReg dst _).getReg r)
            rw [setPtrOrigin_apply _ _ _ r hr]
            by_cases hrd : r == dst
            · simp [hrd, PtrOrigin.denotes]
            · simp only [hrd, Bool.false_eq_true, ↓reduceIte]
              rw [vmState_getReg_setReg_ne _ _ _ _ (fun h => hrd (beq_iff_eq.mpr h))]
              exact hrel.origin_ok r hr
          · rw [congrFun (hbuf.2.2.2.1 24 (by omega) (by omega)) i,
                congrFun (hbuf.2.2.2.1 25 (by omega) (by omega)) i,
                congrFun (hvgpr5 24 (by omega) (by omega)) i,
                congrFun (hvgpr5 25 (by omega) (by omega)) i]; exact hrel.cu_eq
        · rw [ite_eq_right hin] at hbranch
          rcases hbranch with ⟨hex5f, hv26_5⟩
          have hload : (vms i).mem.load .b8 ((vms i).getReg src + Int64.toUInt64 (Int64.ofInt off.toInt)) = none := by
            rw [haddr]; unfold GuestMem.load; dsimp only [MemWidth.bytes]
            rw [stack_offsetOf_miss_input hrel.stack_meta.1 hrel.stack_mem.size_eq hdMax,
                input_offsetOf_check hrel.input_meta.1 hrel.input_mem.size_eq hdMax,
                ite_eq_right (by change ¬ (_ + 8 ≤ 64); omega),
                hrel.heap_eq, (empty_offsetOf_miss (by decide)).1,
                hrel.rodata_eq, (empty_offsetOf_miss (by decide)).2, hrel.ext_empty]
            rfl
          rw [hload]
          have hfr6 := htail_inact i hex5f
          refine ⟨by rw [hbuf.2.2.1]; exact hex5f, fun fk => ?_⟩
          refine ⟨by rw [hbuf.2.1, hdirty5]; exact hrel.input_mem, ?_, ?_, ?_⟩
          · rw [hfr6.1 2 (by omega), hfr6.1 3 (by omega),
                congrFun (hvgpr5 2 (by omega) (by omega)) i,
                congrFun (hvgpr5 3 (by omega) (by omega)) i]; exact hrel.reg_eq 0 (by decide)
          · rw [hfr6.1 24 (by omega), hfr6.1 25 (by omega),
                congrFun (hvgpr5 24 (by omega) (by omega)) i,
                congrFun (hvgpr5 25 (by omega) (by omega)) i]; exact hrel.cu_eq
          · rw [hfr6.1 26 (by omega), hv26_5]; rfl

theorem emitStx_spec (cfg : Rdna2AbiLayout) {numWaves : Nat}
    (hv : cfg.validForWaves numWaves = true)
    (w : Fin numWaves) (vram : Vram) (s : SyncWaveState)
    (pc : Nat) (env : PtrEnv) (vms : Lane → VmState)
    (mw : MemWidth) (dst src : Reg) (off : Int16) (orig : PtrOrigin) (body : Code)
    (hinv : WaveStructInv cfg w s)
    (hdst : dst.toNat ≤ 10) (hsrc : src.toNat ≤ 10)
    (horig : env dst = orig)
    (hlive : ∀ i : Lane, s.regs.mask 126 i = true → LaneLiveRel cfg w vram s i pc env (vms i))
    (hemit : emitStx mw dst src off orig = some body) :
    let s' := syncRunCode vram body s
    WaveStructInv cfg w s' ∧
    (∀ m, m ≠ 106 → m ≠ 126 → s'.regs.mask m = s.regs.mask m) ∧
    (∀ i : Lane, s.regs.mask 126 i = false →
      s'.regs.mask 126 i = false ∧ LaneFrameEq cfg w vram s s' i) ∧
    (∀ i : Lane, s.regs.mask 126 i = true →
      let vm := vms i
      let addr := vm.getReg dst + Int64.toUInt64 (Int64.ofInt off.toInt)
      match vm.mem.store mw addr (vm.getReg src) with
      | some mem' =>
        s'.regs.mask 126 i = true ∧
        LaneLiveRel cfg w vram s' i (pc + 1) env { vm with mem := mem', pc := pc + 1 }
      | none =>
        s'.regs.mask 126 i = false ∧
        ∀ fk, LaneHaltedRel cfg w vram s' i .accessViolation
          { vm with faultVaddr := addr, faultLen := mw.bytes.toUInt32, faultKind := fk }) := by
  have hdLo_le : regLoVgpr dst ≤ 22 := by unfold regLoVgpr; omega
  have hsLo_le : regLoVgpr src ≤ 22 := by unfold regLoVgpr; omega
  have hsHi_eq : regHiVgpr src = regLoVgpr src + 1 := by unfold regLoVgpr regHiVgpr; omega
  have hvUnp := hv
  simp only [Rdna2AbiLayout.validForWaves, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hvUnp
  have hwLt := w.isLt
  have usize : UInt64.size = 18446744073709551616 := rfl
  have u32size : UInt32.size = 4294967296 := rfl
  have hkOff0 : ∀ (k0 : Nat), k0 < 64 →
      ∀ i : Lane,
        (s.regs.vgpr 0 i).toUInt64 + (0 : UInt32).toUInt64 + (4 * k0).toUInt64 =
          (laneRowByteOff w i + 4 * k0).toUInt64 := by
    intro k0 hk0 i
    have hiLt := i.isLt
    rw [hinv.v0_eq]; unfold laneRowByteOff
    apply UInt64.toNat_inj.mp
    have hk4 : ((4 * k0).toUInt64).toNat = 4 * k0 := by
      simp only [Nat.toUInt64]; exact toNat_u64_of_lt (by omega)
    have hrow : (((w.val * 64 + i.val) * 256 + 4 * k0).toUInt64).toNat =
        (w.val * 64 + i.val) * 256 + 4 * k0 := by
      simp only [Nat.toUInt64]; exact toNat_u64_of_lt (by omega)
    have hlhs : (((w.val * 64 + i.val) * 256).toUInt32).toNat = (w.val * 64 + i.val) * 256 := by
      simp only [Nat.toUInt32, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have h0 : (0 : UInt32).toNat = 0 := rfl
    simp only [UInt64.toNat_add, UInt32.toNat_toUInt64, hk4, hrow, hlhs, h0]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  unfold emitStx at hemit
  by_cases hmod : (off.toInt % 4 != 0) = true
  · simp [hmod] at hemit
  have hmod0 : off.toInt % 4 = 0 := by simp at hmod; exact hmod
  simp only [hmod, Bool.false_eq_true, ↓reduceIte] at hemit
  cases mw <;> simp only at hemit
  · cases hemit
  · cases hemit
  · -- `.b4`
    cases orig <;> simp only at hemit
    · cases hemit
    · -- `.b4` + `.inputBase`
      split at hemit; rotate_left; · cases hemit
      rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      injection hemit with hemit; subst hemit
      let k := off.toInt.toNat / 4
      have hk_eq : off.toInt.toNat = 4 * k := by omega
      have hk_lt : k < 16 := by omega
      dsimp only [Code.ofList, syncRunCode]
      generalize h1 : syncStepInst vram (.buffer true 1 (regLoVgpr src) 0 0 128 off.toInt.toNat) s = s1
      have hbuf := syncStepInst_buffer_store1 vram cfg hv w s (regLoVgpr src) 0 off.toInt.toNat
        (fun _ => k) hinv (by omega)
        (fun i _ => ⟨by omega, by rw [hk_eq]; exact hkOff0 k (by omega) i⟩)
      rw [h1] at hbuf
      rw [step_waitStore vram s1 hbuf.1.err_none]
      refine ⟨hbuf.1, fun m _ _ => by rw [hbuf.2.1], ?_, ?_⟩
      · intro i hexf
        exact ⟨by rw [hbuf.2.1]; exact hexf, fun r _ => by rw [hbuf.2.1],
          fun j hj => hbuf.2.2.1 i j hj hexf⟩
      · intro i hext
        have hrel := hlive i hext
        have hptr : (vms i).getReg dst = 0x400000000 := by
          have ho := hrel.origin_ok dst hdst; rw [horig] at ho; exact ho
        have haddr : (vms i).getReg dst + Int64.toUInt64 (Int64.ofInt off.toInt) =
            (0x400000000 : UInt64) + (4 * k).toUInt64 := by
          rw [hptr]; apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_add, UInt64.toNat_add, nonneg_off_u64 off hcond.1 (by omega), hk_eq]
          simp only [Nat.toUInt64]; rw [toNat_u64_of_lt (by omega)]
        have hstore : (vms i).mem.store .b4 ((vms i).getReg dst + Int64.toUInt64 (Int64.ofInt off.toInt)) ((vms i).getReg src) =
            some { (vms i).mem with input := { (vms i).mem.input with
              data := writeBytesLE (vms i).mem.input.data (4 * k) .b4 ((vms i).getReg src) } } := by
          rw [haddr]; unfold GuestMem.store; dsimp only [MemWidth.bytes]
          rw [stack_offsetOf_miss_input hrel.stack_meta.1 hrel.stack_mem.size_eq (by omega),
              input_offsetOf_check hrel.input_meta.1 hrel.input_mem.size_eq (by omega)]
          have hin : 4 * k + (4 : UInt64).toNat ≤ 64 := by change 4 * k + 4 ≤ 64; omega
          simp only [hin, ↓reduceIte, hrel.input_meta.2]
        rw [hstore]
        have hloSrc : lo ((vms i).getReg src) = s.regs.vgpr (regLoVgpr src) i := by
          rw [← hrel.reg_eq src hsrc, lo_join]
        refine ⟨by rw [hbuf.2.1]; exact hext, rfl, hrel.regs_size, hrel.frames_nil,
          fun r hr => by rw [hbuf.2.1]; exact hrel.reg_eq r hr,
          hrel.origin_ok, by rw [hbuf.2.1]; exact hrel.cu_eq,
          hrel.rodata_eq, hrel.heap_eq, hrel.ext_empty, hrel.stack_meta, hrel.input_meta, ?_, ?_⟩
        · exact hrel.stack_mem.congr_fun (fun j hj => by
            rw [hbuf.2.2.2 i (16 + j) (by omega) hext, beq_false_of_ne (by omega)]; rfl)
        · exact (hrel.input_mem.write_b4 ((vms i).getReg src) hk_lt).congr_fun (fun j hj => by
            rw [hbuf.2.2.2 i j (by omega) hext, hloSrc])
    · -- `.b4` + `.stackTop`
      split at hemit; rotate_left; · cases hemit
      rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      injection hemit with hemit; subst hemit
      let k := (128 + off.toInt).toNat / 4
      have hk_eq : (128 + off.toInt).toNat = 4 * k := by omega
      have hk_lt : k < 32 := by omega
      have hoff_eq : (192 + off.toInt).toNat = 4 * (16 + k) := by omega
      dsimp only [Code.ofList, syncRunCode]
      generalize h1 : syncStepInst vram (.buffer true 1 (regLoVgpr src) 0 0 128 (192 + off.toInt).toNat) s = s1
      have hbuf := syncStepInst_buffer_store1 vram cfg hv w s (regLoVgpr src) 0 (192 + off.toInt).toNat
        (fun _ => 16 + k) hinv (by omega)
        (fun i _ => ⟨by omega, by rw [hoff_eq]; exact hkOff0 (16 + k) (by omega) i⟩)
      rw [h1] at hbuf
      rw [step_waitStore vram s1 hbuf.1.err_none]
      refine ⟨hbuf.1, fun m _ _ => by rw [hbuf.2.1], ?_, ?_⟩
      · intro i hexf
        exact ⟨by rw [hbuf.2.1]; exact hexf, fun r _ => by rw [hbuf.2.1],
          fun j hj => hbuf.2.2.1 i j hj hexf⟩
      · intro i hext
        have hrel := hlive i hext
        have hptr : (vms i).getReg dst = 0x200001000 := by
          have ho := hrel.origin_ok dst hdst; rw [horig] at ho; exact ho
        have haddr : (vms i).getReg dst + Int64.toUInt64 (Int64.ofInt off.toInt) =
            (0x200000f80 : UInt64) + (4 * k).toUInt64 := by
          rw [hptr, stack_off_u64 off hcond.1 (by omega), hk_eq]
        have hstore : (vms i).mem.store .b4 ((vms i).getReg dst + Int64.toUInt64 (Int64.ofInt off.toInt)) ((vms i).getReg src) =
            some { (vms i).mem with stack := { (vms i).mem.stack with
              data := writeBytesLE (vms i).mem.stack.data (4 * k) .b4 ((vms i).getReg src) } } := by
          rw [haddr]; unfold GuestMem.store; dsimp only [MemWidth.bytes]
          rw [stack_offsetOf_hit hrel.stack_meta.1 hrel.stack_mem.size_eq
            (by change 4 * k + 4 ≤ 128; omega)]
          simp only [↓reduceIte, hrel.stack_meta.2]
        rw [hstore]
        have hloSrc : lo ((vms i).getReg src) = s.regs.vgpr (regLoVgpr src) i := by
          rw [← hrel.reg_eq src hsrc, lo_join]
        refine ⟨by rw [hbuf.2.1]; exact hext, rfl, hrel.regs_size, hrel.frames_nil,
          fun r hr => by rw [hbuf.2.1]; exact hrel.reg_eq r hr,
          hrel.origin_ok, by rw [hbuf.2.1]; exact hrel.cu_eq,
          hrel.rodata_eq, hrel.heap_eq, hrel.ext_empty, hrel.stack_meta, hrel.input_meta, ?_, ?_⟩
        · exact (hrel.stack_mem.write_b4 ((vms i).getReg src) hk_lt).congr_fun (fun j hj => by
            rw [hbuf.2.2.2 i (16 + j) (by omega) hext, hloSrc]
            have hbeq : (16 + j == 16 + k) = (j == k) := by
              by_cases hjk : j = k
              · subst hjk; simp
              · rw [beq_false_of_ne (by omega), beq_false_of_ne hjk]
            rw [hbeq])
        · exact hrel.input_mem.congr_fun (fun j hj => by
            rw [hbuf.2.2.2 i j (by omega) hext, beq_false_of_ne (by omega)]; rfl)
    · cases hemit
    · -- `.b4` + `.inputAligned`
      split at hemit; rotate_left; · cases hemit
      rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      injection hemit with hemit; subst hemit
      have hdecomp :
          Code.ofList [
            .vec .add 28 (128 + off.toInt.toNat) (256 + regLoVgpr dst) 0 0,
            .vec (.cmp .gt false false false) 106 284 188 106 0,
            .vec .select 26 282 131 0 106,
            .slogic .andn2 126 126 106 true,
            .vec .add 28 256 284 0 0,
            .buffer true 1 (regLoVgpr src) 28 0 128 0,
            .waitStore
          ] = (inputAlignedPrefix off.toInt.toNat (regLoVgpr dst) 60).append
            (Code.ofList [.buffer true 1 (regLoVgpr src) 28 0 128 0, .waitStore]) := rfl
      rw [hdecomp, syncRunCode_append]
      generalize hpre : syncRunCode vram (inputAlignedPrefix off.toInt.toNat (regLoVgpr dst) 60) s = s5
      have hp := inputAlignedPrefix_spec cfg hv w vram s pc off.toInt.toNat 60 env vms dst hinv
        ⟨by omega, by omega⟩ (by omega) hdst horig hlive
      rw [hpre] at hp
      rcases hp with ⟨hinv5, hdirty5, hmask5, hvgpr5, hinact5, hsurv5, hact5⟩
      let dLane (i : Lane) := (s.regs.vgpr (regLoVgpr dst) i).toNat + off.toInt.toNat
      let kLane (i : Lane) := dLane i / 4
      dsimp only [Code.ofList, syncRunCode]
      generalize h6 : syncStepInst vram (.buffer true 1 (regLoVgpr src) 28 0 128 0) s5 = s6
      have hbuf := syncStepInst_buffer_store1 vram cfg hv w s5 (regLoVgpr src) 28 0 kLane hinv5
        (by omega) (fun i hi => by
          obtain ⟨_, hdLe, _, hoff⟩ := hsurv5 i hi
          dsimp only at hdLe hoff
          dsimp only [kLane, dLane]; exact ⟨by omega, hoff⟩)
      rw [h6] at hbuf
      rw [step_waitStore vram s6 hbuf.1.err_none]
      have htail_inact : ∀ i : Lane, s5.regs.mask 126 i = false → LaneFrameEq cfg w vram s5 s6 i := by
        intro i hex5f
        exact ⟨fun _ _ => by rw [hbuf.2.1], fun j hj => hbuf.2.2.1 i j hj hex5f⟩
      refine ⟨hbuf.1, fun m hm106 hm126 => (by rw [hbuf.2.1] : s6.regs.mask m = s5.regs.mask m).trans (hmask5 m hm106 hm126), ?_, ?_⟩
      · intro i hexf
        obtain ⟨hex5f, hfr5⟩ := hinact5 i hexf
        exact ⟨by rw [hbuf.2.1]; exact hex5f, hfr5.trans (htail_inact i hex5f)⟩
      · intro i hext
        have hrel := hlive i hext
        obtain ⟨hdMax, hkEq, hptrVal, hbranch⟩ := hact5 i hext
        dsimp only at hdMax hkEq hbranch
        have haddr : (vms i).getReg dst + Int64.toUInt64 (Int64.ofInt off.toInt) =
            (0x400000000 : UInt64) + (dLane i).toUInt64 := by
          rw [hptrVal]; apply UInt64.toNat_inj.mp
          have h4 : (0x400000000 : UInt64).toNat = 17179869184 := rfl
          have hloLt : (s.regs.vgpr (regLoVgpr dst) i).toNat ≤ 65596 := by omega
          simp only [UInt64.toNat_add, h4, nonneg_off_u64 off hcond.1 hcond.2, Nat.toUInt64, dLane]
          rw [toNat_u64_of_lt (by omega), toNat_u64_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        by_cases hin : (s.regs.vgpr (regLoVgpr dst) i).toNat + off.toInt.toNat ≤ 60
        · rw [ite_eq_left hin] at hbranch
          have hk_lt : kLane i < 16 := by dsimp only [kLane, dLane]; omega
          have hstore : (vms i).mem.store .b4 ((vms i).getReg dst + Int64.toUInt64 (Int64.ofInt off.toInt)) ((vms i).getReg src) =
              some { (vms i).mem with input := { (vms i).mem.input with
                data := writeBytesLE (vms i).mem.input.data (4 * kLane i) .b4 ((vms i).getReg src) } } := by
            rw [haddr]; unfold GuestMem.store; dsimp only [MemWidth.bytes]
            rw [stack_offsetOf_miss_input hrel.stack_meta.1 hrel.stack_mem.size_eq hdMax,
                input_offsetOf_check hrel.input_meta.1 hrel.input_mem.size_eq hdMax]
            have hle64 : dLane i + (4 : UInt64).toNat ≤ 64 := by dsimp only [dLane]; change _ + 4 ≤ 64; omega
            rw [ite_eq_left hle64]
            dsimp only [dLane]
            rw [← hkEq]
            simp only [hrel.input_meta.2, ↓reduceIte]; rfl
          rw [hstore]
          have hloSrc : lo ((vms i).getReg src) = s5.regs.vgpr (regLoVgpr src) i := by
            rw [congrFun (hvgpr5 (regLoVgpr src) (by omega) (by unfold regLoVgpr; omega)) i,
                ← hrel.reg_eq src hsrc, lo_join]
          refine ⟨by rw [hbuf.2.1]; exact hbranch, rfl, hrel.regs_size, hrel.frames_nil, ?_,
            hrel.origin_ok, ?_, hrel.rodata_eq, hrel.heap_eq, hrel.ext_empty,
            hrel.stack_meta, hrel.input_meta, ?_, ?_⟩
          · intro r hr
            have hlo26 : regLoVgpr r < 28 ∧ regLoVgpr r ≠ 26 := by unfold regLoVgpr; omega
            have hhi26 : regHiVgpr r < 28 ∧ regHiVgpr r ≠ 26 := by unfold regHiVgpr; omega
            rw [hbuf.2.1, congrFun (hvgpr5 _ hlo26.1 hlo26.2) i,
                congrFun (hvgpr5 _ hhi26.1 hhi26.2) i]; exact hrel.reg_eq r hr
          · rw [hbuf.2.1, congrFun (hvgpr5 24 (by omega) (by omega)) i,
                congrFun (hvgpr5 25 (by omega) (by omega)) i]; exact hrel.cu_eq
          · exact hrel.stack_mem.congr_fun (fun j hj => by
              rw [hbuf.2.2.2 i (16 + j) (by omega) hbranch,
                  beq_false_of_ne (by omega), hdirty5]; rfl)
          · exact (hrel.input_mem.write_b4 ((vms i).getReg src) hk_lt).congr_fun (fun j hj => by
              rw [hbuf.2.2.2 i j (by omega) hbranch, hloSrc, hdirty5])
        · rw [ite_eq_right hin] at hbranch
          rcases hbranch with ⟨hex5f, hv26_5⟩
          have hstore : (vms i).mem.store .b4 ((vms i).getReg dst + Int64.toUInt64 (Int64.ofInt off.toInt)) ((vms i).getReg src) = none := by
            rw [haddr]; unfold GuestMem.store; dsimp only [MemWidth.bytes]
            rw [stack_offsetOf_miss_input hrel.stack_meta.1 hrel.stack_mem.size_eq hdMax,
                input_offsetOf_check hrel.input_meta.1 hrel.input_mem.size_eq hdMax,
                ite_eq_right (by change ¬ (_ + 4 ≤ 64); omega),
                hrel.heap_eq, (empty_offsetOf_miss (by decide)).1, hrel.ext_empty]
            rfl
          rw [hstore]
          have hfr6 := htail_inact i hex5f
          refine ⟨by rw [hbuf.2.1]; exact hex5f, fun fk => ?_⟩
          refine ⟨hrel.input_mem.congr_fun (fun j hj => by rw [hfr6.2 j (by omega), hdirty5]), ?_, ?_, ?_⟩
          · rw [hbuf.2.1, congrFun (hvgpr5 2 (by omega) (by omega)) i,
                congrFun (hvgpr5 3 (by omega) (by omega)) i]; exact hrel.reg_eq 0 (by decide)
          · rw [hbuf.2.1, congrFun (hvgpr5 24 (by omega) (by omega)) i,
                congrFun (hvgpr5 25 (by omega) (by omega)) i]; exact hrel.cu_eq
          · rw [hbuf.2.1, hv26_5]; rfl
  · -- `.b8`
    cases orig <;> simp only at hemit
    · cases hemit
    · -- `.b8` + `.inputBase`
      split at hemit; rotate_left; · cases hemit
      rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      injection hemit with hemit; subst hemit
      let k := off.toInt.toNat / 4
      have hk_eq : off.toInt.toNat = 4 * k := by omega
      have hk_lt : k + 1 < 16 := by omega
      dsimp only [Code.ofList, syncRunCode]
      generalize h1 : syncStepInst vram (.buffer true 2 (regLoVgpr src) 0 0 128 off.toInt.toNat) s = s1
      have hbuf := syncStepInst_buffer_store2 vram cfg hv w s (regLoVgpr src) 0 off.toInt.toNat
        (fun _ => k) hinv (by omega)
        (fun i _ => ⟨by omega, by rw [hk_eq]; exact hkOff0 k (by omega) i⟩)
      rw [h1] at hbuf
      rw [step_waitStore vram s1 hbuf.1.err_none]
      refine ⟨hbuf.1, fun m _ _ => by rw [hbuf.2.1], ?_, ?_⟩
      · intro i hexf
        exact ⟨by rw [hbuf.2.1]; exact hexf, fun r _ => by rw [hbuf.2.1],
          fun j hj => hbuf.2.2.1 i j hj hexf⟩
      · intro i hext
        have hrel := hlive i hext
        have hptr : (vms i).getReg dst = 0x400000000 := by
          have ho := hrel.origin_ok dst hdst; rw [horig] at ho; exact ho
        have haddr : (vms i).getReg dst + Int64.toUInt64 (Int64.ofInt off.toInt) =
            (0x400000000 : UInt64) + (4 * k).toUInt64 := by
          rw [hptr]; apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_add, UInt64.toNat_add, nonneg_off_u64 off hcond.1 (by omega), hk_eq]
          simp only [Nat.toUInt64]; rw [toNat_u64_of_lt (by omega)]
        have hstore : (vms i).mem.store .b8 ((vms i).getReg dst + Int64.toUInt64 (Int64.ofInt off.toInt)) ((vms i).getReg src) =
            some { (vms i).mem with input := { (vms i).mem.input with
              data := writeBytesLE (vms i).mem.input.data (4 * k) .b8 ((vms i).getReg src) } } := by
          rw [haddr]; unfold GuestMem.store; dsimp only [MemWidth.bytes]
          rw [stack_offsetOf_miss_input hrel.stack_meta.1 hrel.stack_mem.size_eq (by omega),
              input_offsetOf_check hrel.input_meta.1 hrel.input_mem.size_eq (by omega)]
          have hin : 4 * k + (8 : UInt64).toNat ≤ 64 := by change 4 * k + 8 ≤ 64; omega
          simp only [hin, ↓reduceIte, hrel.input_meta.2]
        rw [hstore]
        have hloSrc : lo ((vms i).getReg src) = s.regs.vgpr (regLoVgpr src) i := by
          rw [← hrel.reg_eq src hsrc, lo_join]
        have hhiSrc : hi ((vms i).getReg src) = s.regs.vgpr (regLoVgpr src + 1) i := by
          rw [← hsHi_eq, ← hrel.reg_eq src hsrc, hi_join]
        refine ⟨by rw [hbuf.2.1]; exact hext, rfl, hrel.regs_size, hrel.frames_nil,
          fun r hr => by rw [hbuf.2.1]; exact hrel.reg_eq r hr,
          hrel.origin_ok, by rw [hbuf.2.1]; exact hrel.cu_eq,
          hrel.rodata_eq, hrel.heap_eq, hrel.ext_empty, hrel.stack_meta, hrel.input_meta, ?_, ?_⟩
        · exact hrel.stack_mem.congr_fun (fun j hj => by
            rw [hbuf.2.2.2 i (16 + j) (by omega) hext, beq_false_of_ne (by omega),
                beq_false_of_ne (by omega)]; rfl)
        · exact (hrel.input_mem.write_b8 ((vms i).getReg src) hk_lt).congr_fun (fun j hj => by
            rw [hbuf.2.2.2 i j (by omega) hext, hloSrc, hhiSrc])
    · -- `.b8` + `.stackTop`
      split at hemit; rotate_left; · cases hemit
      rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      injection hemit with hemit; subst hemit
      let k := (128 + off.toInt).toNat / 4
      have hk_eq : (128 + off.toInt).toNat = 4 * k := by omega
      have hk_lt : k + 1 < 32 := by omega
      have hoff_eq : (192 + off.toInt).toNat = 4 * (16 + k) := by omega
      dsimp only [Code.ofList, syncRunCode]
      generalize h1 : syncStepInst vram (.buffer true 2 (regLoVgpr src) 0 0 128 (192 + off.toInt).toNat) s = s1
      have hbuf := syncStepInst_buffer_store2 vram cfg hv w s (regLoVgpr src) 0 (192 + off.toInt).toNat
        (fun _ => 16 + k) hinv (by omega)
        (fun i _ => ⟨by omega, by rw [hoff_eq]; exact hkOff0 (16 + k) (by omega) i⟩)
      rw [h1] at hbuf
      rw [step_waitStore vram s1 hbuf.1.err_none]
      refine ⟨hbuf.1, fun m _ _ => by rw [hbuf.2.1], ?_, ?_⟩
      · intro i hexf
        exact ⟨by rw [hbuf.2.1]; exact hexf, fun r _ => by rw [hbuf.2.1],
          fun j hj => hbuf.2.2.1 i j hj hexf⟩
      · intro i hext
        have hrel := hlive i hext
        have hptr : (vms i).getReg dst = 0x200001000 := by
          have ho := hrel.origin_ok dst hdst; rw [horig] at ho; exact ho
        have haddr : (vms i).getReg dst + Int64.toUInt64 (Int64.ofInt off.toInt) =
            (0x200000f80 : UInt64) + (4 * k).toUInt64 := by
          rw [hptr, stack_off_u64 off hcond.1 (by omega), hk_eq]
        have hstore : (vms i).mem.store .b8 ((vms i).getReg dst + Int64.toUInt64 (Int64.ofInt off.toInt)) ((vms i).getReg src) =
            some { (vms i).mem with stack := { (vms i).mem.stack with
              data := writeBytesLE (vms i).mem.stack.data (4 * k) .b8 ((vms i).getReg src) } } := by
          rw [haddr]; unfold GuestMem.store; dsimp only [MemWidth.bytes]
          rw [stack_offsetOf_hit hrel.stack_meta.1 hrel.stack_mem.size_eq
            (by change 4 * k + 8 ≤ 128; omega)]
          simp only [↓reduceIte, hrel.stack_meta.2]
        rw [hstore]
        have hloSrc : lo ((vms i).getReg src) = s.regs.vgpr (regLoVgpr src) i := by
          rw [← hrel.reg_eq src hsrc, lo_join]
        have hhiSrc : hi ((vms i).getReg src) = s.regs.vgpr (regLoVgpr src + 1) i := by
          rw [← hsHi_eq, ← hrel.reg_eq src hsrc, hi_join]
        refine ⟨by rw [hbuf.2.1]; exact hext, rfl, hrel.regs_size, hrel.frames_nil,
          fun r hr => by rw [hbuf.2.1]; exact hrel.reg_eq r hr,
          hrel.origin_ok, by rw [hbuf.2.1]; exact hrel.cu_eq,
          hrel.rodata_eq, hrel.heap_eq, hrel.ext_empty, hrel.stack_meta, hrel.input_meta, ?_, ?_⟩
        · exact (hrel.stack_mem.write_b8 ((vms i).getReg src) hk_lt).congr_fun (fun j hj => by
            rw [hbuf.2.2.2 i (16 + j) (by omega) hext, hloSrc, hhiSrc]
            have hb1 : (16 + j == 16 + k + 1) = (j == k + 1) := by
              by_cases h1' : j = k + 1
              · subst h1'; rw [show 16 + (k + 1) = 16 + k + 1 by omega]; simp
              · rw [beq_false_of_ne (by omega), beq_false_of_ne h1']
            have hb0 : (16 + j == 16 + k) = (j == k) := by
              by_cases h0' : j = k
              · subst h0'; simp
              · rw [beq_false_of_ne (by omega), beq_false_of_ne h0']
            rw [hb1, hb0])
        · exact hrel.input_mem.congr_fun (fun j hj => by
            rw [hbuf.2.2.2 i j (by omega) hext, beq_false_of_ne (by omega),
                beq_false_of_ne (by omega)]; rfl)
    · cases hemit
    · -- `.b8` + `.inputAligned`
      split at hemit; rotate_left; · cases hemit
      rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      injection hemit with hemit; subst hemit
      have hdecomp :
          Code.ofList [
            .vec .add 28 (128 + off.toInt.toNat) (256 + regLoVgpr dst) 0 0,
            .vec (.cmp .gt false false false) 106 284 184 106 0,
            .vec .select 26 282 131 0 106,
            .slogic .andn2 126 126 106 true,
            .vec .add 28 256 284 0 0,
            .buffer true 2 (regLoVgpr src) 28 0 128 0,
            .waitStore
          ] = (inputAlignedPrefix off.toInt.toNat (regLoVgpr dst) 56).append
            (Code.ofList [.buffer true 2 (regLoVgpr src) 28 0 128 0, .waitStore]) := rfl
      rw [hdecomp, syncRunCode_append]
      generalize hpre : syncRunCode vram (inputAlignedPrefix off.toInt.toNat (regLoVgpr dst) 56) s = s5
      have hp := inputAlignedPrefix_spec cfg hv w vram s pc off.toInt.toNat 56 env vms dst hinv
        ⟨by omega, by omega⟩ (by omega) hdst horig hlive
      rw [hpre] at hp
      rcases hp with ⟨hinv5, hdirty5, hmask5, hvgpr5, hinact5, hsurv5, hact5⟩
      let dLane (i : Lane) := (s.regs.vgpr (regLoVgpr dst) i).toNat + off.toInt.toNat
      let kLane (i : Lane) := dLane i / 4
      dsimp only [Code.ofList, syncRunCode]
      generalize h6 : syncStepInst vram (.buffer true 2 (regLoVgpr src) 28 0 128 0) s5 = s6
      have hbuf := syncStepInst_buffer_store2 vram cfg hv w s5 (regLoVgpr src) 28 0 kLane hinv5
        (by omega) (fun i hi => by
          obtain ⟨_, hdLe, _, hoff⟩ := hsurv5 i hi
          dsimp only at hdLe hoff
          dsimp only [kLane, dLane]; exact ⟨by omega, hoff⟩)
      rw [h6] at hbuf
      rw [step_waitStore vram s6 hbuf.1.err_none]
      have htail_inact : ∀ i : Lane, s5.regs.mask 126 i = false → LaneFrameEq cfg w vram s5 s6 i := by
        intro i hex5f
        exact ⟨fun _ _ => by rw [hbuf.2.1], fun j hj => hbuf.2.2.1 i j hj hex5f⟩
      refine ⟨hbuf.1, fun m hm106 hm126 => (by rw [hbuf.2.1] : s6.regs.mask m = s5.regs.mask m).trans (hmask5 m hm106 hm126), ?_, ?_⟩
      · intro i hexf
        obtain ⟨hex5f, hfr5⟩ := hinact5 i hexf
        exact ⟨by rw [hbuf.2.1]; exact hex5f, hfr5.trans (htail_inact i hex5f)⟩
      · intro i hext
        have hrel := hlive i hext
        obtain ⟨hdMax, hkEq, hptrVal, hbranch⟩ := hact5 i hext
        dsimp only at hdMax hkEq hbranch
        have haddr : (vms i).getReg dst + Int64.toUInt64 (Int64.ofInt off.toInt) =
            (0x400000000 : UInt64) + (dLane i).toUInt64 := by
          rw [hptrVal]; apply UInt64.toNat_inj.mp
          have h4 : (0x400000000 : UInt64).toNat = 17179869184 := rfl
          have hloLt : (s.regs.vgpr (regLoVgpr dst) i).toNat ≤ 65596 := by omega
          simp only [UInt64.toNat_add, h4, nonneg_off_u64 off hcond.1 hcond.2, Nat.toUInt64, dLane]
          rw [toNat_u64_of_lt (by omega), toNat_u64_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        by_cases hin : (s.regs.vgpr (regLoVgpr dst) i).toNat + off.toInt.toNat ≤ 56
        · rw [ite_eq_left hin] at hbranch
          have hk_lt : kLane i + 1 < 16 := by dsimp only [kLane, dLane]; omega
          have hstore : (vms i).mem.store .b8 ((vms i).getReg dst + Int64.toUInt64 (Int64.ofInt off.toInt)) ((vms i).getReg src) =
              some { (vms i).mem with input := { (vms i).mem.input with
                data := writeBytesLE (vms i).mem.input.data (4 * kLane i) .b8 ((vms i).getReg src) } } := by
            rw [haddr]; unfold GuestMem.store; dsimp only [MemWidth.bytes]
            rw [stack_offsetOf_miss_input hrel.stack_meta.1 hrel.stack_mem.size_eq hdMax,
                input_offsetOf_check hrel.input_meta.1 hrel.input_mem.size_eq hdMax]
            have hle64 : dLane i + (8 : UInt64).toNat ≤ 64 := by dsimp only [dLane]; change _ + 8 ≤ 64; omega
            rw [ite_eq_left hle64]
            dsimp only [dLane]
            rw [← hkEq]
            simp only [hrel.input_meta.2, ↓reduceIte]; rfl
          rw [hstore]
          have hloSrc : lo ((vms i).getReg src) = s5.regs.vgpr (regLoVgpr src) i := by
            rw [congrFun (hvgpr5 (regLoVgpr src) (by omega) (by unfold regLoVgpr; omega)) i,
                ← hrel.reg_eq src hsrc, lo_join]
          have hhiSrc : hi ((vms i).getReg src) = s5.regs.vgpr (regLoVgpr src + 1) i := by
            rw [← hsHi_eq, congrFun (hvgpr5 (regHiVgpr src) (by unfold regHiVgpr; omega) (by unfold regHiVgpr; omega)) i,
                ← hrel.reg_eq src hsrc, hi_join]
          refine ⟨by rw [hbuf.2.1]; exact hbranch, rfl, hrel.regs_size, hrel.frames_nil, ?_,
            hrel.origin_ok, ?_, hrel.rodata_eq, hrel.heap_eq, hrel.ext_empty,
            hrel.stack_meta, hrel.input_meta, ?_, ?_⟩
          · intro r hr
            have hlo26 : regLoVgpr r < 28 ∧ regLoVgpr r ≠ 26 := by unfold regLoVgpr; omega
            have hhi26 : regHiVgpr r < 28 ∧ regHiVgpr r ≠ 26 := by unfold regHiVgpr; omega
            rw [hbuf.2.1, congrFun (hvgpr5 _ hlo26.1 hlo26.2) i,
                congrFun (hvgpr5 _ hhi26.1 hhi26.2) i]; exact hrel.reg_eq r hr
          · rw [hbuf.2.1, congrFun (hvgpr5 24 (by omega) (by omega)) i,
                congrFun (hvgpr5 25 (by omega) (by omega)) i]; exact hrel.cu_eq
          · exact hrel.stack_mem.congr_fun (fun j hj => by
              rw [hbuf.2.2.2 i (16 + j) (by omega) hbranch,
                  beq_false_of_ne (by omega),
                  beq_false_of_ne (by omega), hdirty5]; rfl)
          · exact (hrel.input_mem.write_b8 ((vms i).getReg src) hk_lt).congr_fun (fun j hj => by
              rw [hbuf.2.2.2 i j (by omega) hbranch, hloSrc, hhiSrc, hdirty5])
        · rw [ite_eq_right hin] at hbranch
          rcases hbranch with ⟨hex5f, hv26_5⟩
          have hstore : (vms i).mem.store .b8 ((vms i).getReg dst + Int64.toUInt64 (Int64.ofInt off.toInt)) ((vms i).getReg src) = none := by
            rw [haddr]; unfold GuestMem.store; dsimp only [MemWidth.bytes]
            rw [stack_offsetOf_miss_input hrel.stack_meta.1 hrel.stack_mem.size_eq hdMax,
                input_offsetOf_check hrel.input_meta.1 hrel.input_mem.size_eq hdMax,
                ite_eq_right (by change ¬ (_ + 8 ≤ 64); omega),
                hrel.heap_eq, (empty_offsetOf_miss (by decide)).1, hrel.ext_empty]
            rfl
          rw [hstore]
          have hfr6 := htail_inact i hex5f
          refine ⟨by rw [hbuf.2.1]; exact hex5f, fun fk => ?_⟩
          refine ⟨hrel.input_mem.congr_fun (fun j hj => by rw [hfr6.2 j (by omega), hdirty5]), ?_, ?_, ?_⟩
          · rw [hbuf.2.1, congrFun (hvgpr5 2 (by omega) (by omega)) i,
                congrFun (hvgpr5 3 (by omega) (by omega)) i]; exact hrel.reg_eq 0 (by decide)
          · rw [hbuf.2.1, congrFun (hvgpr5 24 (by omega) (by omega)) i,
                congrFun (hvgpr5 25 (by omega) (by omega)) i]; exact hrel.cu_eq
          · rw [hbuf.2.1, hv26_5]; rfl

/-! ### 5.5 DAG Simulation (`compileDag_spec`), Epilogue, and `compileSbpfToRdna2_sound` -/

/-- Full Wave64 simulation contract for a compiled DAG sub-tree `c : Code` at `(fuel, pc, maskDepth, env)`. -/
def DagCodeSpec (p : VerifiedProgram) (cfg : Rdna2AbiLayout) {numWaves : Nat}
    (w : Fin numWaves) (vram : Vram)
    (fuel pc maskDepth : Nat) (env : PtrEnv) (c : Code) : Prop :=
  ∀ (s : SyncWaveState) (vms : Lane → VmState),
    WaveStructInv cfg w s →
    (∀ i : Lane, s.regs.mask 126 i = true → LaneLiveRel cfg w vram s i pc env (vms i)) →
    let s' := syncRunCode vram c s
    WaveStructInv cfg w s' ∧
    s'.regs.mask 126 = (fun _ => false) ∧
    (∀ m, m ≠ 106 → m ≠ 126 → m < 6 + 2 * maskDepth → s'.regs.mask m = s.regs.mask m) ∧
    (∀ i : Lane, s.regs.mask 126 i = false → LaneFrameEq cfg w vram s s' i) ∧
    (∀ i : Lane, s.regs.mask 126 i = true →
      ∃ exitCode finalVm,
        runFuel p defaultSyscallHandler fuel (vms i) = .halt exitCode finalVm ∧
        LaneHaltedRel cfg w vram s' i exitCode finalVm)

private theorem evalCond_execz_true_imp (r : ArchRegs)
    (h : evalCond r .execz = true) :
    ∀ i : Lane, r.mask 126 i = false := by
  intro i
  unfold evalCond anyLaneTrue at h
  cases hm : r.mask 126 i
  · rfl
  · exfalso
    have hany : (List.finRange 64).any (r.mask 126) = true :=
      List.any_eq_true.mpr ⟨i, List.mem_finRange i, hm⟩
    rw [hany] at h; cases h

private theorem skip_execz_dag_spec (p : VerifiedProgram) (cfg : Rdna2AbiLayout) {numWaves : Nat}
    (w : Fin numWaves) (vram : Vram)
    (fuel pc maskDepth : Nat) (env : PtrEnv) (c : Code)
    (hc : DagCodeSpec p cfg w vram fuel pc maskDepth env c) :
    DagCodeSpec p cfg w vram fuel pc maskDepth env (.skip .execz c .stop) := by
  intro s vms hinv hlive
  dsimp only [syncRunCode]
  by_cases hz : evalCond s.regs .execz = true
  · rw [ite_eq_left hz]
    have hallFalse := evalCond_execz_true_imp s.regs hz
    refine ⟨hinv, by funext i; exact hallFalse i, fun _ _ _ _ => rfl,
      fun i _ => LaneFrameEq.refl cfg w vram s i, fun i hi => ?_⟩
    rw [hallFalse i] at hi; cases hi
  · rw [ite_eq_right hz]
    exact hc s vms hinv hlive

private theorem splitCode_spec (p : VerifiedProgram) (cfg : Rdna2AbiLayout) {numWaves : Nat}
    (w : Fin numWaves) (vram : Vram)
    (fuel tgtPc fallPc maskDepth : Nat) (env : PtrEnv)
    (takenCode fallCode : Code)
    (s : SyncWaveState) (takenPred : Lane → Bool) (vmsT vmsF : Lane → VmState)
    (hdepth : maskDepth < 48)
    (htaken : DagCodeSpec p cfg w vram fuel tgtPc (maskDepth + 1) env takenCode)
    (hfall  : DagCodeSpec p cfg w vram fuel fallPc (maskDepth + 1) env fallCode)
    (hinv   : WaveStructInv cfg w s)
    (hvcc   : ∀ i : Lane, s.regs.mask 106 i = (s.regs.mask 126 i && takenPred i))
    (hliveT : ∀ i : Lane, s.regs.mask 126 i = true → takenPred i = true →
                LaneLiveRel cfg w vram s i tgtPc env (vmsT i))
    (hliveF : ∀ i : Lane, s.regs.mask 126 i = true → takenPred i = false →
                LaneLiveRel cfg w vram s i fallPc env (vmsF i)) :
    let savedMask := 6 + 2 * maskDepth
    let splitCode : Code :=
      .next (.slogic .andn2 savedMask 126 106 true)
        (.next (.slogic .band 126 126 106 true)
          (.skip .execz takenCode
            (.next (.smov 126 savedMask true)
              (.skip .execz fallCode .stop))))
    let s' := syncRunCode vram splitCode s
    WaveStructInv cfg w s' ∧
    s'.regs.mask 126 = (fun _ => false) ∧
    (∀ m, m ≠ 106 → m ≠ 126 → m < 6 + 2 * maskDepth → s'.regs.mask m = s.regs.mask m) ∧
    (∀ i : Lane, s.regs.mask 126 i = false → LaneFrameEq cfg w vram s s' i) ∧
    (∀ i : Lane, s.regs.mask 126 i = true →
      if takenPred i then
        ∃ exitCode finalVm,
          runFuel p defaultSyscallHandler fuel (vmsT i) = .halt exitCode finalVm ∧
          LaneHaltedRel cfg w vram s' i exitCode finalVm
      else
        ∃ exitCode finalVm,
          runFuel p defaultSyscallHandler fuel (vmsF i) = .halt exitCode finalVm ∧
          LaneHaltedRel cfg w vram s' i exitCode finalVm) := by
  intro savedMask splitCode
  have hpair : pair savedMask = true := by
    unfold pair; dsimp only [savedMask]; simp; omega
  have hvmask : validMaskOp savedMask = true := by
    unfold validMaskOp; simp [hpair]
  have hdecomp : splitCode =
      (Code.ofList [.slogic .andn2 savedMask 126 106 true, .slogic .band 126 126 106 true]).append
        ((Code.skip .execz takenCode .stop).append
          ((Code.ofList [.smov 126 savedMask true]).append (Code.skip .execz fallCode .stop))) := rfl
  have hstepA : syncRunCode vram
      (Code.ofList [.slogic .andn2 savedMask 126 106 true, .slogic .band 126 126 106 true]) s =
      syncStepInst vram (.slogic .band 126 126 106 true)
        (syncStepInst vram (.slogic .andn2 savedMask 126 106 true) s) := rfl
  have hstepC : ∀ st, syncRunCode vram (Code.ofList [.smov 126 savedMask true]) st =
      syncStepInst vram (.smov 126 savedMask true) st := fun _ => rfl
  rw [hdecomp, syncRunCode_append, syncRunCode_append, syncRunCode_append, hstepA]
  -- Step A: save `exec && !vcc` to `savedMask` and set `exec := exec && vcc`
  generalize h1 : syncStepInst vram (.slogic .andn2 savedMask 126 106 true) s = s1
  have hs1 := h1.symm.trans (step_slogic64 vram .andn2 savedMask 126 106 s hinv.err_none
    hpair (by decide) (by decide))
  have hs1_err : s1.regs.err = none := by rw [hs1]; exact hinv.err_none
  have hs1_vgpr : s1.regs.vgpr = s.regs.vgpr := by rw [hs1]; rfl
  have hs1_sgpr : s1.regs.sgpr = s.regs.sgpr := by rw [hs1]; rfl
  have hs1_dirty : s1.gl0Dirty = s.gl0Dirty := by rw [hs1]
  have hs1_log : s1.log = s.log := by rw [hs1]
  have hs1_mask : ∀ m, s1.regs.mask m =
      if m == savedMask then (fun i => s.regs.mask 126 i && !s.regs.mask 106 i)
      else s.regs.mask m := by
    intro m; rw [hs1]; rfl
  generalize h2 : syncStepInst vram (.slogic .band 126 126 106 true) s1 = s2
  have hs2 := h2.symm.trans (step_slogic64 vram .band 126 126 106 s1 hs1_err
    (by decide) (by decide) (by decide))
  have hs2_err : s2.regs.err = none := by rw [hs2]; exact hs1_err
  have hs2_vgpr : s2.regs.vgpr = s.regs.vgpr := by rw [hs2]; exact hs1_vgpr
  have hs2_sgpr : s2.regs.sgpr = s.regs.sgpr := by rw [hs2]; exact hs1_sgpr
  have hs2_dirty : s2.gl0Dirty = s.gl0Dirty := by rw [hs2]; exact hs1_dirty
  have hs2_log : s2.log = s.log := by rw [hs2]; exact hs1_log
  have hs2_mask : ∀ m, s2.regs.mask m =
      if m == 126 then (fun i => s1.regs.mask 126 i && s1.regs.mask 106 i)
      else s1.regs.mask m := by
    intro m; rw [hs2]; rfl
  have hinv2 : WaveStructInv cfg w s2 := by
    refine ⟨hs2_err,
      fun j => by rw [hs2_sgpr]; exact hinv.sgpr_desc j,
      by rw [hs2_vgpr]; exact hinv.v0_eq,
      by rw [hs2_mask 4, ite_eq_right (by decide), hs1_mask 4,
             ite_eq_right (by simp [beq_iff_eq]; omega)]; exact hinv.mask4_eq,
      by rw [hs2_log]; exact hinv.writes_ok,
      by rw [hs2_log]; exact hinv.reads_ok⟩
  have hsaved2 : ∀ i : Lane, s2.regs.mask savedMask i = (s.regs.mask 126 i && !takenPred i) := by
    intro i
    rw [hs2_mask savedMask, ite_eq_right (by simp [beq_iff_eq]; omega),
        hs1_mask savedMask, ite_eq_left (beq_self_eq_true _), hvcc]
    cases s.regs.mask 126 i <;> cases takenPred i <;> rfl
  have hexec2 : ∀ i : Lane, s2.regs.mask 126 i = (s.regs.mask 126 i && takenPred i) := by
    intro i
    rw [hs2_mask 126, ite_eq_left (by decide),
        hs1_mask 126, ite_eq_right (by simp [beq_iff_eq]; omega),
        hs1_mask 106, ite_eq_right (by simp [beq_iff_eq]; omega), hvcc]
    cases s.regs.mask 126 i <;> cases takenPred i <;> rfl
  have hfr_s_s2 : ∀ i : Lane, LaneFrameEq cfg w vram s s2 i := by
    intro i; refine ⟨fun _ _ => by rw [hs2_vgpr], fun _ _ => by rw [hs2_dirty]⟩
  -- Step B: run `.skip .execz takenCode .stop` on `s2`
  generalize h3 : syncRunCode vram (.skip .execz takenCode .stop) s2 = s3
  have hT := skip_execz_dag_spec p cfg w vram fuel tgtPc (maskDepth + 1) env takenCode htaken
    s2 vmsT hinv2 (fun i hi => by
      rw [hexec2] at hi
      obtain ⟨hext, hpredT⟩ := Bool.and_eq_true_iff.mp hi
      exact (hliveT i hext hpredT).congr_frame (hfr_s_s2 i))
  rw [h3] at hT
  rcases hT with ⟨hinv3, hexec3, hmask3, hinact3, hact3⟩
  -- Step C: restore `exec := savedMask` (`s4`)
  rw [hstepC]
  generalize h4 : syncStepInst vram (.smov 126 savedMask true) s3 = s4
  have hs4 := h4.symm.trans (step_smov64 vram 126 savedMask s3 hinv3.err_none (by decide) hvmask)
  have hs4_err : s4.regs.err = none := by rw [hs4]; exact hinv3.err_none
  have hs4_vgpr : s4.regs.vgpr = s3.regs.vgpr := by rw [hs4]; rfl
  have hs4_sgpr : s4.regs.sgpr = s3.regs.sgpr := by rw [hs4]; rfl
  have hs4_dirty : s4.gl0Dirty = s3.gl0Dirty := by rw [hs4]
  have hs4_log : s4.log = s3.log := by rw [hs4]
  have hs4_mask : ∀ m, s4.regs.mask m =
      if m == 126 then s3.regs.mask savedMask else s3.regs.mask m := by
    intro m; rw [hs4]; dsimp only [setMask]
    have hrm : readMaskOp s3.regs savedMask = s3.regs.mask savedMask := by
      funext i; unfold readMaskOp
      have h193 : (savedMask == 193) = false := beq_false_of_ne (by dsimp only [savedMask]; omega)
      have h128 : (savedMask == 128) = false := beq_false_of_ne (by dsimp only [savedMask]; omega)
      simp only [h193, h128, Bool.false_eq_true, ↓reduceIte]
    rw [hrm]
  have hinv4 : WaveStructInv cfg w s4 := by
    refine ⟨hs4_err,
      fun j => by rw [hs4_sgpr]; exact hinv3.sgpr_desc j,
      by rw [hs4_vgpr]; exact hinv3.v0_eq,
      by rw [hs4_mask 4, ite_eq_right (by decide)]; exact hinv3.mask4_eq,
      by rw [hs4_log]; exact hinv3.writes_ok,
      by rw [hs4_log]; exact hinv3.reads_ok⟩
  have hsaved3 : s3.regs.mask savedMask = s2.regs.mask savedMask :=
    hmask3 savedMask (by omega) (by omega) (by omega)
  have hexec4 : ∀ i : Lane, s4.regs.mask 126 i = (s.regs.mask 126 i && !takenPred i) := by
    intro i; rw [hs4_mask 126, ite_eq_left (by decide), hsaved3]; exact hsaved2 i
  have hfr_s3_s4 : ∀ i : Lane, LaneFrameEq cfg w vram s3 s4 i := by
    intro i; refine ⟨fun _ _ => by rw [hs4_vgpr], fun _ _ => by rw [hs4_dirty]⟩
  -- Step D: run `.skip .execz fallCode .stop` on `s4`
  generalize h5 : syncRunCode vram (.skip .execz fallCode .stop) s4 = s5
  have hF := skip_execz_dag_spec p cfg w vram fuel fallPc (maskDepth + 1) env fallCode hfall
    s4 vmsF hinv4 (fun i hi => by
      rw [hexec4] at hi
      obtain ⟨hext, hnotT⟩ := Bool.and_eq_true_iff.mp hi
      have hpredF : takenPred i = false := by cases hx : takenPred i <;> simp_all
      have hex2f : s2.regs.mask 126 i = false := by rw [hexec2, hpredF, Bool.and_false]
      have hfr_s_s4 := (hfr_s_s2 i).trans ((hinact3 i hex2f).trans (hfr_s3_s4 i))
      exact (hliveF i hext hpredF).congr_frame hfr_s_s4)
  rw [h5] at hF
  rcases hF with ⟨hinv5, hexec5, hmask5, hinact5, hact5⟩
  refine ⟨hinv5, hexec5, ?_, ?_, ?_⟩
  · intro m hm106 hm126 hmlt
    have hm_ne_saved : m ≠ savedMask := by omega
    rw [hmask5 m hm106 hm126 (by omega)]
    rw [hs4_mask m, ite_eq_right (by simp [beq_iff_eq, hm126]), hmask3 m hm106 hm126 (by omega)]
    rw [hs2_mask m, ite_eq_right (by simp [beq_iff_eq, hm126]),
        hs1_mask m, ite_eq_right (by simp [beq_iff_eq, hm_ne_saved])]
  · intro i hexf
    have hex2f : s2.regs.mask 126 i = false := by rw [hexec2, hexf]; rfl
    have hex4f : s4.regs.mask 126 i = false := by rw [hexec4, hexf]; rfl
    exact (hfr_s_s2 i).trans ((hinact3 i hex2f).trans ((hfr_s3_s4 i).trans (hinact5 i hex4f)))
  · intro i hext
    by_cases htp : takenPred i = true
    · simp only [htp, ↓reduceIte]
      have hex2t : s2.regs.mask 126 i = true := by rw [hexec2, hext, htp]; rfl
      obtain ⟨ec, fvm, hrunT, hhalt3⟩ := hact3 i hex2t
      have hex4f : s4.regs.mask 126 i = false := by rw [hexec4, hext, htp]; rfl
      exact ⟨ec, fvm, hrunT, hhalt3.congr_frame ((hfr_s3_s4 i).trans (hinact5 i hex4f))⟩
    · have htpf : takenPred i = false := Bool.eq_false_iff.mpr htp
      simp only [htpf, Bool.false_eq_true, ↓reduceIte]
      have hex4t : s4.regs.mask 126 i = true := by rw [hexec4, hext, htpf]; rfl
      exact hact5 i hex4t

theorem compileDag_spec (p : VerifiedProgram) (cfg : Rdna2AbiLayout) {numWaves : Nat}
    (hv : cfg.validForWaves numWaves = true)
    (hgap : p.cfg.enableStackFrameGaps = false)
    (w : Fin numWaves) (vram : Vram) :
    ∀ (fuel pc maskDepth : Nat) (env : PtrEnv) (c : Code),
      compileDag p fuel pc maskDepth env = some c →
      DagCodeSpec p cfg w vram fuel pc maskDepth env c
  | 0, _, _, _, _, h => by simp [compileDag] at h
  | fuel + 1, pc, maskDepth, env, c, h => by
    unfold compileDag dagStep at h
    by_cases hpc : (pc < p.numSlots && pc < p.insns.size) = true; rotate_left
    · simp [hpc, guard, Alternative.failure, bind, Option.bind] at h
    simp only [hpc, guard, pure, ↓reduceIte, bind, Option.bind] at h
    have hpcBounds : pc < p.numSlots ∧ pc < p.insns.size := by
      simpa [Bool.and_eq_true, decide_eq_true_eq] using hpc
    cases hslot : p.insns[pc]! with
    | none => simp [hslot] at h
    | some insn =>
      simp only [hslot] at h
      cases insn with
      | exit =>
        injection h with h; subst h
        intro s vms hinv hlive
        rw [syncRunCode_append]
        generalize hcc : syncRunCode vram emitChargeCu s = s1
        have h1 := emitChargeCu_spec cfg w vram s hinv
        rw [hcc] at h1
        rcases h1 with ⟨hinv1, _, hmask1, hinact1, hact1⟩
        generalize hhalt : syncRunCode vram (emitHaltActive 0) s1 = s2
        have h2 := emitHaltActive_spec cfg w vram s1 .ok 0 hinv1 ⟨by omega, rfl⟩
        rw [hhalt] at h2
        rcases h2 with ⟨hinv2, hexec2, hmask2, hinact2, hact2⟩
        refine ⟨hinv2, hexec2,
          fun m hm106 hm126 _ => (hmask2 m hm126).trans (hmask1 m hm106 hm126),
          fun i hexf => (hinact1 i hexf).2.trans (hinact2 i (hinact1 i hexf).1), ?_⟩
        intro i hext
        have hrel := hlive i hext
        have hc_i := hact1 i hext hrel
        unfold runFuel stepInsn
        rw [hrel.pc_eq, ite_eq_right (show ¬ (pc ≥ p.numSlots) by omega), hslot]
        by_cases hcu : (vms i).cu ≤ 0
        · simp only [hcu, ↓reduceIte] at hc_i ⊢
          exact ⟨.outOfCompute, vms i, rfl, hc_i.2.congr_frame (hinact2 i hc_i.1)⟩
        · simp only [hcu, ↓reduceIte] at hc_i ⊢
          rw [hrel.frames_nil]
          simp only [Array.size_empty, gt_iff_lt, Nat.lt_irrefl, ↓reduceIte]
          exact ⟨.ok, { vms i with cu := (vms i).cu - 1, pc := pc, frames := #[] }, rfl,
            by rw [← hrel.pc_eq, ← hrel.frames_nil]; exact hact2 i hc_i.1 hc_i.2⟩
      | callSyscall sysHash =>
        injection h with h; subst h
        intro s vms hinv hlive
        rw [syncRunCode_append]
        generalize hcc : syncRunCode vram emitChargeCu s = s1
        have h1 := emitChargeCu_spec cfg w vram s hinv
        rw [hcc] at h1
        rcases h1 with ⟨hinv1, _, hmask1, hinact1, hact1⟩
        generalize hhalt : syncRunCode vram (emitHaltActive 7) s1 = s2
        have h2 := emitHaltActive_spec cfg w vram s1 .syscallAbort 7 hinv1 ⟨by omega, rfl⟩
        rw [hhalt] at h2
        rcases h2 with ⟨hinv2, hexec2, hmask2, hinact2, hact2⟩
        refine ⟨hinv2, hexec2,
          fun m hm106 hm126 _ => (hmask2 m hm126).trans (hmask1 m hm106 hm126),
          fun i hexf => (hinact1 i hexf).2.trans (hinact2 i (hinact1 i hexf).1), ?_⟩
        intro i hext
        have hrel := hlive i hext
        have hc_i := hact1 i hext hrel
        unfold runFuel stepInsn
        rw [hrel.pc_eq, ite_eq_right (show ¬ (pc ≥ p.numSlots) by omega), hslot]
        by_cases hcu : (vms i).cu ≤ 0
        · simp only [hcu, ↓reduceIte] at hc_i ⊢
          exact ⟨.outOfCompute, vms i, rfl, hc_i.2.congr_frame (hinact2 i hc_i.1)⟩
        · simp only [hcu, ↓reduceIte] at hc_i ⊢
          exact ⟨.syscallAbort, { vms i with cu := (vms i).cu - 1, pc := pc },
            rfl, by rw [← hrel.pc_eq]; exact hact2 i hc_i.1 hc_i.2⟩
      | lddw dst imm =>
        by_cases hd : dst.toNat < 10; rotate_left
        · simp only [hd, Alternative.failure, ↓reduceIte] at h; cases h
        simp only [hd, ↓reduceIte] at h
        let orig' : PtrOrigin :=
          if imm == 0x400000000 then .inputBase
          else if imm == 0x200001000 then .stackTop
          else .other
        cases hr : compileDag p fuel (pc + 2) maskDepth (setPtrOrigin env dst orig') with
        | none => simp only [orig'] at hr; rw [hr] at h; cases h
        | some rest =>
          simp only [orig'] at hr; rw [hr] at h
          injection h with h; subst h
          have horig_imm : orig'.denotes imm := by
            dsimp only [orig']
            by_cases h4 : (imm == 0x400000000) = true
            · simp [PtrOrigin.denotes, beq_iff_eq.mp h4]
            · simp only [h4, Bool.false_eq_true, ↓reduceIte]
              by_cases h2 : (imm == 0x200001000) = true
              · simp [PtrOrigin.denotes, beq_iff_eq.mp h2]
              · simp [h2, PtrOrigin.denotes]
          have ih := compileDag_spec p cfg hv hgap w vram fuel (pc + 2) maskDepth
            (setPtrOrigin env dst orig') rest hr
          intro s vms hinv hlive
          rw [syncRunCode_append, syncRunCode_append]
          generalize hcc : syncRunCode vram emitChargeCu s = s1
          have h1 := emitChargeCu_spec cfg w vram s hinv
          rw [hcc] at h1
          rcases h1 with ⟨hinv1, _, hmask1, hinact1, hact1⟩
          generalize hld : syncRunCode vram (emitLddw dst imm) s1 = s2
          have h2 := emitLddw_spec cfg w vram s1 dst imm hinv1 hd
          rw [hld] at h2
          rcases h2 with ⟨hinv2, hmask2, hinact2, hact2⟩
          let vms2 : Lane → VmState := fun i =>
            { ({ vms i with cu := (vms i).cu - 1 } : VmState).setReg dst imm with pc := pc + 2 }
          have hlive2 : ∀ i : Lane, s2.regs.mask 126 i = true →
              LaneLiveRel cfg w vram s2 i (pc + 2) (setPtrOrigin env dst orig') (vms2 i) := by
            intro i hex2t
            have hex1t : s1.regs.mask 126 i = true := by rw [← hmask2]; exact hex2t
            have hext : s.regs.mask 126 i = true := by
              cases hx : s.regs.mask 126 i
              · rw [(hinact1 i hx).1] at hex1t; cases hex1t
              · rfl
            have hc_i := hact1 i hext (hlive i hext)
            by_cases hcu : (vms i).cu ≤ 0
            · simp only [hcu, ↓reduceIte] at hc_i; rw [hc_i.1] at hex1t; cases hex1t
            · simp only [hcu, ↓reduceIte] at hc_i
              exact hact2 i hex1t horig_imm hc_i.2
          generalize hrest : syncRunCode vram rest s2 = s3
          have h3 := ih s2 vms2 hinv2 hlive2
          rw [hrest] at h3
          rcases h3 with ⟨hinv3, hexec3, hmask3, hinact3, hact3⟩
          refine ⟨hinv3, hexec3,
            fun m hm106 hm126 hmlt =>
              (hmask3 m hm106 hm126 hmlt).trans ((congrFun hmask2 m).trans (hmask1 m hm106 hm126)),
            fun i hexf => by
              have hex1f := (hinact1 i hexf).1
              have hex2f : s2.regs.mask 126 i = false := by rw [hmask2]; exact hex1f
              exact (hinact1 i hexf).2.trans ((hinact2 i hex1f).trans (hinact3 i hex2f)),
            ?_⟩
          intro i hext
          have hrel := hlive i hext
          have hc_i := hact1 i hext hrel
          unfold runFuel stepInsn
          rw [hrel.pc_eq, ite_eq_right (show ¬ (pc ≥ p.numSlots) by omega), hslot]
          by_cases hcu : (vms i).cu ≤ 0
          · simp only [hcu, ↓reduceIte] at hc_i ⊢
            have hex2f : s2.regs.mask 126 i = false := by rw [hmask2]; exact hc_i.1
            exact ⟨.outOfCompute, vms i, rfl,
              hc_i.2.congr_frame ((hinact2 i hc_i.1).trans (hinact3 i hex2f))⟩
          · simp only [hcu, ↓reduceIte] at hc_i ⊢
            have hex2t : s2.regs.mask 126 i = true := by rw [hmask2]; exact hc_i.1
            simpa [Insn.slots, hrel.pc_eq, vms2] using hact3 i hex2t
      | alu64Reg op dst src =>
        by_cases hd : (dst.toNat < 10 && src.toNat ≤ 10) = true; rotate_left
        · simp only [hd, Alternative.failure] at h; cases h
        simp only [hd, ↓reduceIte] at h
        have hdBounds : dst.toNat < 10 ∧ src.toNat ≤ 10 := by
          simpa [Bool.and_eq_true, decide_eq_true_eq] using hd
        cases hb : emitAlu64Pair p.version false op dst (regLoVgpr src) with
        | none => rw [hb] at h; cases h
        | some body =>
          rw [hb] at h; dsimp only at h
          let env' := setPtrOrigin env dst (nextOriginAlu64Reg env op dst src)
          cases hr : compileDag p fuel (pc + 1) maskDepth env' with
          | none => simp only [env'] at hr; rw [hr] at h; cases h
          | some rest =>
            simp only [env'] at hr; rw [hr] at h; injection h with h; subst h
            have ih := compileDag_spec p cfg hv hgap w vram fuel (pc + 1) maskDepth env' rest hr
            intro s vms hinv hlive
            rw [syncRunCode_append, syncRunCode_append]
            generalize hcc : syncRunCode vram emitChargeCu s = s1
            have h1 := emitChargeCu_spec cfg w vram s hinv
            rw [hcc] at h1
            rcases h1 with ⟨hinv1, _, hmask1, hinact1, hact1⟩
            generalize halu : syncRunCode vram body s1 = s2
            have hsLo_ok : regLoVgpr src ≤ 28 ∧ regLoVgpr src % 2 = 0 ∧
                regLoVgpr src ≠ 0 ∧ regLoVgpr src ≠ 24 ∧ regLoVgpr src ≠ 26 := by
              unfold regLoVgpr; omega
            have h2 := emitAlu64Pair_spec cfg w vram s1 p.version false op dst (regLoVgpr src) body
              hinv1 hdBounds.1 hsLo_ok hb
            rw [halu] at h2
            rcases h2 with ⟨hinv2, hmask2, hinact2, hact2⟩
            let vms2 : Lane → VmState := fun i =>
              let v := (evalAlu64 p.version op false ((vms i).getReg dst) ((vms i).getReg src)).getD 0
              { ({ vms i with cu := (vms i).cu - 1 } : VmState).setReg dst v with pc := pc + 1 }
            have hlive2 : ∀ i : Lane, s2.regs.mask 126 i = true →
                LaneLiveRel cfg w vram s2 i (pc + 1) env' (vms2 i) := by
              intro i hex2t
              have hex1t : s1.regs.mask 126 i = true := by rw [← hmask2 126 (by omega)]; exact hex2t
              have hext : s.regs.mask 126 i = true := by
                cases hx : s.regs.mask 126 i
                · rw [(hinact1 i hx).1] at hex1t; cases hex1t
                · rfl
              have hrel0 := hlive i hext
              have hc_i := hact1 i hext hrel0
              by_cases hcu : (vms i).cu ≤ 0
              · simp only [hcu, ↓reduceIte] at hc_i; rw [hc_i.1] at hex1t; cases hex1t
              · simp only [hcu, ↓reduceIte] at hc_i
                have hrel1 := hc_i.2
                obtain ⟨res64, hev, hjoin, hkeep, hmem⟩ := hact2 i hex1t
                have haEq : join64 (s1.regs.vgpr (regLoVgpr dst) i) (s1.regs.vgpr (regHiVgpr dst) i) =
                    (vms i).getReg dst := hrel1.reg_eq dst (by omega)
                have hbEq : join64 (s1.regs.vgpr (regLoVgpr src) i) (s1.regs.vgpr (regLoVgpr src + 1) i) =
                    (vms i).getReg src := by
                  rw [show regLoVgpr src + 1 = regHiVgpr src by unfold regLoVgpr regHiVgpr; omega]
                  exact hrel1.reg_eq src hdBounds.2
                rw [haEq, hbEq] at hev
                dsimp only [vms2]
                rw [hev]; dsimp only [Option.getD]
                refine ⟨rfl, by simpa [VmState.setReg, array_set_bang_size] using hrel1.regs_size,
                  hrel1.frames_nil, ?_, ?_, ?_, hrel1.rodata_eq, hrel1.heap_eq, hrel1.ext_empty,
                  hrel1.stack_meta, hrel1.input_meta,
                  hrel1.stack_mem.congr_fun (fun k hk => (hmem (16 + k) (by omega)).symm),
                  hrel1.input_mem.congr_fun (fun k hk => (hmem k (by omega)).symm)⟩
                · intro r hr
                  change join64 _ _ = (({ vms i with cu := (vms i).cu - 1 } : VmState).setReg dst res64).getReg r
                  by_cases hrd : r = dst
                  · subst hrd
                    rw [vmState_getReg_setReg_self _ _ _ (by rw [hrel0.regs_size]; omega)]
                    exact hjoin
                  · rw [vmState_getReg_setReg_ne _ _ _ _ hrd]
                    have h1' : regLoVgpr r ≠ regLoVgpr dst := fun h =>
                      hrd (UInt8.toNat_inj.mp (by unfold regLoVgpr at h; omega))
                    have h2' : regLoVgpr r ≠ regHiVgpr dst := by unfold regLoVgpr regHiVgpr; omega
                    have h3' : regHiVgpr r ≠ regLoVgpr dst := by unfold regHiVgpr regLoVgpr; omega
                    have h4' : regHiVgpr r ≠ regHiVgpr dst := fun h =>
                      hrd (UInt8.toNat_inj.mp (by unfold regHiVgpr at h; omega))
                    rw [hkeep _ (by unfold regLoVgpr; omega) h1' h2',
                        hkeep _ (by unfold regHiVgpr; omega) h3' h4']
                    exact hrel1.reg_eq r hr
                · intro r hr
                  change (env' r).denotes (({ vms i with cu := (vms i).cu - 1 } : VmState).setReg dst res64 |>.getReg r)
                  dsimp only [env']; rw [setPtrOrigin_apply _ _ _ r hr]
                  by_cases hrd : r == dst
                  · have heq := beq_iff_eq.mp hrd; subst heq
                    simp only [beq_self_eq_true, ↓reduceIte]
                    rw [vmState_getReg_setReg_self _ _ _ (by rw [hrel0.regs_size]; omega)]
                    exact nextOriginAlu64Reg_sound env p.version op r src _ _ res64
                      (hrel0.origin_ok r (by omega)) (hrel0.origin_ok src hdBounds.2) hev
                  · simp only [hrd, Bool.false_eq_true, ↓reduceIte]
                    rw [vmState_getReg_setReg_ne _ _ _ _ (fun h => hrd (beq_iff_eq.mpr h))]
                    exact hrel0.origin_ok r hr
                · rw [hkeep 24 (by omega) (by unfold regLoVgpr; omega) (by unfold regHiVgpr; omega),
                      hkeep 25 (by omega) (by unfold regLoVgpr; omega) (by unfold regHiVgpr; omega)]
                  exact hrel1.cu_eq
            generalize hrest : syncRunCode vram rest s2 = s3
            have h3 := ih s2 vms2 hinv2 hlive2
            rw [hrest] at h3
            rcases h3 with ⟨hinv3, hexec3, hmask3, hinact3, hact3⟩
            refine ⟨hinv3, hexec3,
              fun m hm106 hm126 hmlt =>
                (hmask3 m hm106 hm126 hmlt).trans ((hmask2 m hm106).trans (hmask1 m hm106 hm126)),
              fun i hexf => by
                have hex1f := (hinact1 i hexf).1
                have hex2f : s2.regs.mask 126 i = false := by rw [hmask2 126 (by omega)]; exact hex1f
                exact (hinact1 i hexf).2.trans ((hinact2 i hex1f).trans (hinact3 i hex2f)),
              ?_⟩
            intro i hext
            have hrel0 := hlive i hext
            have hc_i := hact1 i hext hrel0
            unfold runFuel stepInsn
            rw [hrel0.pc_eq, ite_eq_right (show ¬ (pc ≥ p.numSlots) by omega), hslot]
            by_cases hcu : (vms i).cu ≤ 0
            · simp only [hcu, ↓reduceIte] at hc_i ⊢
              have hex2f : s2.regs.mask 126 i = false := by rw [hmask2 126 (by omega)]; exact hc_i.1
              exact ⟨.outOfCompute, vms i, rfl,
                hc_i.2.congr_frame ((hinact2 i hc_i.1).trans (hinact3 i hex2f))⟩
            · simp only [hcu, ↓reduceIte] at hc_i ⊢
              obtain ⟨res64, hev, _, _, _⟩ := hact2 i hc_i.1
              have haEq : join64 (s1.regs.vgpr (regLoVgpr dst) i) (s1.regs.vgpr (regHiVgpr dst) i) =
                  (vms i).getReg dst := hc_i.2.reg_eq dst (by omega)
              have hbEq : join64 (s1.regs.vgpr (regLoVgpr src) i) (s1.regs.vgpr (regLoVgpr src + 1) i) =
                  (vms i).getReg src := by
                rw [show regLoVgpr src + 1 = regHiVgpr src by unfold regLoVgpr regHiVgpr; omega]
                exact hc_i.2.reg_eq src hdBounds.2
              rw [haEq, hbEq] at hev
              have hex2t : s2.regs.mask 126 i = true := by rw [hmask2 126 (by omega)]; exact hc_i.1
              have hres := hact3 i hex2t
              dsimp only [vms2] at hres
              rw [hev] at hres
              simp only [Insn.slots, VmState.getReg] at hev hres ⊢
              rw [hev]
              simpa [hrel0.pc_eq] using hres
      | alu64Imm op dst imm =>
        by_cases hd : dst.toNat < 10; rotate_left
        · simp only [hd, Alternative.failure, ↓reduceIte] at h; cases h
        simp only [hd, ↓reduceIte] at h
        cases hb : emitAlu64Pair p.version true op dst 28 with
        | none => rw [hb] at h; cases h
        | some body =>
          rw [hb] at h; dsimp only at h
          let env' := setPtrOrigin env dst (nextOriginAlu64Imm env op dst imm)
          cases hr : compileDag p fuel (pc + 1) maskDepth env' with
          | none => simp only [env'] at hr; rw [hr] at h; cases h
          | some rest =>
            simp only [env'] at hr; rw [hr] at h; injection h with h; subst h
            have ih := compileDag_spec p cfg hv hgap w vram fuel (pc + 1) maskDepth env' rest hr
            intro s vms hinv hlive
            rw [syncRunCode_append, syncRunCode_append, syncRunCode_append]
            generalize hcc : syncRunCode vram emitChargeCu s = s1
            have h1 := emitChargeCu_spec cfg w vram s hinv
            rw [hcc] at h1
            rcases h1 with ⟨hinv1, _, hmask1, hinact1, hact1⟩
            generalize himm : syncRunCode vram (emitLoadImm28 (sext32To64 imm)) s1 = s2
            have h2 := emitLoadImm28_spec cfg w vram s1 (sext32To64 imm) hinv1
            rw [himm] at h2
            rcases h2 with ⟨hinv2, hmask2, hfr2, himm2⟩
            generalize halu : syncRunCode vram body s2 = s3
            have h3 := emitAlu64Pair_spec cfg w vram s2 p.version true op dst 28 body
              hinv2 hd ⟨by omega, by omega, by omega, by omega, by omega⟩ hb
            rw [halu] at h3
            rcases h3 with ⟨hinv3, hmask3, hinact3, hact3⟩
            let vms3 : Lane → VmState := fun i =>
              let v := (evalAlu64 p.version op true ((vms i).getReg dst) (sext32To64 imm)).getD 0
              { ({ vms i with cu := (vms i).cu - 1 } : VmState).setReg dst v with pc := pc + 1 }
            have hlive3 : ∀ i : Lane, s3.regs.mask 126 i = true →
                LaneLiveRel cfg w vram s3 i (pc + 1) env' (vms3 i) := by
              intro i hex3t
              have hex2t : s2.regs.mask 126 i = true := by rw [← hmask3 126 (by omega)]; exact hex3t
              have hex1t : s1.regs.mask 126 i = true := by rw [← hmask2]; exact hex2t
              have hext : s.regs.mask 126 i = true := by
                cases hx : s.regs.mask 126 i
                · rw [(hinact1 i hx).1] at hex1t; cases hex1t
                · rfl
              have hrel0 := hlive i hext
              have hc_i := hact1 i hext hrel0
              by_cases hcu : (vms i).cu ≤ 0
              · simp only [hcu, ↓reduceIte] at hc_i; rw [hc_i.1] at hex1t; cases hex1t
              · simp only [hcu, ↓reduceIte] at hc_i
                have hrel2 := hc_i.2.congr_frame (hfr2 i)
                obtain ⟨res64, hev, hjoin, hkeep, hmem⟩ := hact3 i hex2t
                have haEq : join64 (s2.regs.vgpr (regLoVgpr dst) i) (s2.regs.vgpr (regHiVgpr dst) i) =
                    (vms i).getReg dst := hrel2.reg_eq dst (by omega)
                obtain ⟨h28, h29⟩ := himm2 i hex1t
                have hbEq : join64 (s2.regs.vgpr 28 i) (s2.regs.vgpr 29 i) = sext32To64 imm := by
                  rw [h28, h29, join_split]
                rw [haEq, hbEq] at hev
                dsimp only [vms3]; rw [hev]; dsimp only [Option.getD]
                refine ⟨rfl, by simpa [VmState.setReg, array_set_bang_size] using hrel2.regs_size,
                  hrel2.frames_nil, ?_, ?_, ?_, hrel2.rodata_eq, hrel2.heap_eq, hrel2.ext_empty,
                  hrel2.stack_meta, hrel2.input_meta,
                  hrel2.stack_mem.congr_fun (fun k hk => (hmem (16 + k) (by omega)).symm),
                  hrel2.input_mem.congr_fun (fun k hk => (hmem k (by omega)).symm)⟩
                · intro r hr
                  change join64 _ _ = (({ vms i with cu := (vms i).cu - 1 } : VmState).setReg dst res64).getReg r
                  by_cases hrd : r = dst
                  · subst hrd
                    rw [vmState_getReg_setReg_self _ _ _ (by rw [hrel0.regs_size]; omega)]
                    exact hjoin
                  · rw [vmState_getReg_setReg_ne _ _ _ _ hrd]
                    have h1' : regLoVgpr r ≠ regLoVgpr dst := fun h =>
                      hrd (UInt8.toNat_inj.mp (by unfold regLoVgpr at h; omega))
                    have h2' : regLoVgpr r ≠ regHiVgpr dst := by unfold regLoVgpr regHiVgpr; omega
                    have h3' : regHiVgpr r ≠ regLoVgpr dst := by unfold regHiVgpr regLoVgpr; omega
                    have h4' : regHiVgpr r ≠ regHiVgpr dst := fun h =>
                      hrd (UInt8.toNat_inj.mp (by unfold regHiVgpr at h; omega))
                    rw [hkeep _ (by unfold regLoVgpr; omega) h1' h2',
                        hkeep _ (by unfold regHiVgpr; omega) h3' h4']
                    exact hrel2.reg_eq r hr
                · intro r hr
                  change (env' r).denotes (({ vms i with cu := (vms i).cu - 1 } : VmState).setReg dst res64 |>.getReg r)
                  dsimp only [env']; rw [setPtrOrigin_apply _ _ _ r hr]
                  by_cases hrd : r == dst
                  · have heq := beq_iff_eq.mp hrd; subst heq
                    simp only [beq_self_eq_true, ↓reduceIte]
                    rw [vmState_getReg_setReg_self _ _ _ (by rw [hrel0.regs_size]; omega)]
                    exact nextOriginAlu64Imm_sound env p.version op r imm _ res64 hev
                  · simp only [hrd, Bool.false_eq_true, ↓reduceIte]
                    rw [vmState_getReg_setReg_ne _ _ _ _ (fun h => hrd (beq_iff_eq.mpr h))]
                    exact hrel0.origin_ok r hr
                · rw [hkeep 24 (by omega) (by unfold regLoVgpr; omega) (by unfold regHiVgpr; omega),
                      hkeep 25 (by omega) (by unfold regLoVgpr; omega) (by unfold regHiVgpr; omega)]
                  exact hrel2.cu_eq
            generalize hrest : syncRunCode vram rest s3 = s4
            have h4 := ih s3 vms3 hinv3 hlive3
            rw [hrest] at h4
            rcases h4 with ⟨hinv4, hexec4, hmask4, hinact4, hact4⟩
            refine ⟨hinv4, hexec4,
              fun m hm106 hm126 hmlt =>
                (hmask4 m hm106 hm126 hmlt).trans
                  ((hmask3 m hm106).trans ((congrFun hmask2 m).trans (hmask1 m hm106 hm126))),
              fun i hexf => by
                have hex1f := (hinact1 i hexf).1
                have hex2f : s2.regs.mask 126 i = false := by rw [hmask2]; exact hex1f
                have hex3f : s3.regs.mask 126 i = false := by rw [hmask3 126 (by omega)]; exact hex2f
                exact (hinact1 i hexf).2.trans ((hfr2 i).trans ((hinact3 i hex2f).trans (hinact4 i hex3f))),
              ?_⟩
            intro i hext
            have hrel0 := hlive i hext
            have hc_i := hact1 i hext hrel0
            unfold runFuel stepInsn
            rw [hrel0.pc_eq, ite_eq_right (show ¬ (pc ≥ p.numSlots) by omega), hslot]
            by_cases hcu : (vms i).cu ≤ 0
            · simp only [hcu, ↓reduceIte] at hc_i ⊢
              have hex2f : s2.regs.mask 126 i = false := by rw [hmask2]; exact hc_i.1
              have hex3f : s3.regs.mask 126 i = false := by rw [hmask3 126 (by omega)]; exact hex2f
              exact ⟨.outOfCompute, vms i, rfl,
                hc_i.2.congr_frame ((hfr2 i).trans ((hinact3 i hex2f).trans (hinact4 i hex3f)))⟩
            · simp only [hcu, ↓reduceIte] at hc_i ⊢
              have hex2t : s2.regs.mask 126 i = true := by rw [hmask2]; exact hc_i.1
              obtain ⟨res64, hev, _, _, _⟩ := hact3 i hex2t
              have hrel2 := hc_i.2.congr_frame (hfr2 i)
              have haEq2 : join64 (s2.regs.vgpr (regLoVgpr dst) i) (s2.regs.vgpr (regHiVgpr dst) i) =
                  (vms i).getReg dst := hrel2.reg_eq dst (by omega)
              obtain ⟨h28, h29⟩ := himm2 i hc_i.1
              have hbEq2 : join64 (s2.regs.vgpr 28 i) (s2.regs.vgpr 29 i) = sext32To64 imm := by
                rw [h28, h29, join_split]
              rw [haEq2, hbEq2] at hev
              have hex3t : s3.regs.mask 126 i = true := by rw [hmask3 126 (by omega)]; exact hex2t
              have hres := hact4 i hex3t
              dsimp only [vms3] at hres
              rw [hev] at hres
              dsimp only [Insn.slots, VmState.getReg] at hev hres ⊢
              rw [hev]
              simpa [hrel0.pc_eq] using hres
      | ldx mw dst src off =>
        by_cases hd : (dst.toNat < 10 && src.toNat ≤ 10) = true; rotate_left
        · simp only [hd, Alternative.failure] at h; cases h
        simp only [hd, ↓reduceIte] at h
        have hdBounds : dst.toNat < 10 ∧ src.toNat ≤ 10 := by
          simpa [Bool.and_eq_true, decide_eq_true_eq] using hd
        cases hb : emitLdx mw dst src off (env src) with
        | none => rw [hb] at h; cases h
        | some body =>
          rw [hb] at h; dsimp only at h
          let env' := setPtrOrigin env dst .other
          cases hr : compileDag p fuel (pc + 1) maskDepth env' with
          | none => simp only [env'] at hr; rw [hr] at h; cases h
          | some rest =>
            simp only [env'] at hr; rw [hr] at h; injection h with h; subst h
            have ih := compileDag_spec p cfg hv hgap w vram fuel (pc + 1) maskDepth env' rest hr
            intro s vms hinv hlive
            rw [syncRunCode_append, syncRunCode_append]
            generalize hcc : syncRunCode vram emitChargeCu s = s1
            have h1 := emitChargeCu_spec cfg w vram s hinv
            rw [hcc] at h1
            rcases h1 with ⟨hinv1, _, hmask1, hinact1, hact1⟩
            let vms1 : Lane → VmState := fun i => { vms i with cu := (vms i).cu - 1 }
            have hlive1 : ∀ i : Lane, s1.regs.mask 126 i = true →
                LaneLiveRel cfg w vram s1 i pc env (vms1 i) := by
              intro i hex1t
              have hext : s.regs.mask 126 i = true := by
                cases hx : s.regs.mask 126 i
                · rw [(hinact1 i hx).1] at hex1t; cases hex1t
                · rfl
              have hc_i := hact1 i hext (hlive i hext)
              by_cases hcu : (vms i).cu ≤ 0
              · simp only [hcu, ↓reduceIte] at hc_i; rw [hc_i.1] at hex1t; cases hex1t
              · simp only [hcu, ↓reduceIte] at hc_i; exact hc_i.2
            generalize hldx : syncRunCode vram body s1 = s2
            have h2 := emitLdx_spec cfg hv w vram s1 pc env vms1 mw dst src off (env src) body
              hinv1 hdBounds.1 hdBounds.2 rfl hlive1 hb
            rw [hldx] at h2
            rcases h2 with ⟨hinv2, hmask2, hinact2, hact2⟩
            let vms2 : Lane → VmState := fun i =>
              let addr := (vms1 i).getReg src + Int64.toUInt64 (Int64.ofInt off.toInt)
              let val := ((vms1 i).mem.load mw addr).getD 0
              { (vms1 i).setReg dst val with pc := pc + 1 }
            have hlive2 : ∀ i : Lane, s2.regs.mask 126 i = true →
                LaneLiveRel cfg w vram s2 i (pc + 1) env' (vms2 i) := by
              intro i hex2t
              have hex1t : s1.regs.mask 126 i = true := by
                cases hx : s1.regs.mask 126 i
                · rw [(hinact2 i hx).1] at hex2t; cases hex2t
                · rfl
              have ha2 := hact2 i hex1t
              dsimp only at ha2
              dsimp only [vms2]
              cases hld : (vms1 i).mem.load mw ((vms1 i).getReg src + Int64.toUInt64 (Int64.ofInt off.toInt)) with
              | none => rw [hld] at ha2; rw [ha2.1] at hex2t; cases hex2t
              | some val => rw [hld] at ha2; exact ha2.2
            generalize hrest : syncRunCode vram rest s2 = s3
            have h3 := ih s2 vms2 hinv2 hlive2
            rw [hrest] at h3
            rcases h3 with ⟨hinv3, hexec3, hmask3, hinact3, hact3⟩
            refine ⟨hinv3, hexec3,
              fun m hm106 hm126 hmlt =>
                (hmask3 m hm106 hm126 hmlt).trans ((hmask2 m hm106 hm126).trans (hmask1 m hm106 hm126)),
              fun i hexf => by
                have hex1f := (hinact1 i hexf).1
                have hex2f := (hinact2 i hex1f).1
                exact (hinact1 i hexf).2.trans ((hinact2 i hex1f).2.trans (hinact3 i hex2f)),
              ?_⟩
            intro i hext
            have hrel0 := hlive i hext
            have hc_i := hact1 i hext hrel0
            unfold runFuel stepInsn
            rw [hrel0.pc_eq, ite_eq_right (show ¬ (pc ≥ p.numSlots) by omega), hslot]
            by_cases hcu : (vms i).cu ≤ 0
            · simp only [hcu, ↓reduceIte] at hc_i ⊢
              have hex2f := (hinact2 i hc_i.1).1
              exact ⟨.outOfCompute, vms i, rfl,
                hc_i.2.congr_frame ((hinact2 i hc_i.1).2.trans (hinact3 i hex2f))⟩
            · simp only [hcu, ↓reduceIte] at hc_i ⊢
              have ha2 := hact2 i hc_i.1
              dsimp only at ha2
              have hcfgEq : (vms1 i).mem.loadWithCfg p.cfg mw
                  ((vms1 i).getReg src + Int64.toUInt64 (Int64.ofInt off.toInt)) =
                (vms1 i).mem.load mw
                  ((vms1 i).getReg src + Int64.toUInt64 (Int64.ofInt off.toInt)) := by
                unfold GuestMem.loadWithCfg; rw [hgap]; rfl
              dsimp only [Insn.slots, VmState.getReg, vms1] at ha2 hcfgEq ⊢
              rw [hcfgEq]
              cases hld : (vms i).mem.load mw ((vms i).regs[src.toNat]! + Int64.toUInt64 (Int64.ofInt off.toInt)) with
              | none =>
                rw [hld] at ha2
                refine ⟨.accessViolation, _, rfl, ?_⟩
                simpa only [hrel0.pc_eq] using (ha2.2 _).congr_frame (hinact3 i ha2.1)
              | some val =>
                rw [hld] at ha2
                have hres := hact3 i ha2.1
                dsimp only [vms2, vms1, VmState.getReg] at hres
                rw [hld] at hres
                simpa [hrel0.pc_eq] using hres
      | stx mw dst src off =>
        by_cases hd : (dst.toNat ≤ 10 && src.toNat ≤ 10) = true; rotate_left
        · simp only [hd, Alternative.failure] at h; cases h
        simp only [hd, ↓reduceIte] at h
        have hdBounds : dst.toNat ≤ 10 ∧ src.toNat ≤ 10 := by
          simpa [Bool.and_eq_true, decide_eq_true_eq] using hd
        cases hb : emitStx mw dst src off (env dst) with
        | none => rw [hb] at h; cases h
        | some body =>
          rw [hb] at h; dsimp only at h
          cases hr : compileDag p fuel (pc + 1) maskDepth env with
          | none => rw [hr] at h; cases h
          | some rest =>
            rw [hr] at h; injection h with h; subst h
            have ih := compileDag_spec p cfg hv hgap w vram fuel (pc + 1) maskDepth env rest hr
            intro s vms hinv hlive
            rw [syncRunCode_append, syncRunCode_append]
            generalize hcc : syncRunCode vram emitChargeCu s = s1
            have h1 := emitChargeCu_spec cfg w vram s hinv
            rw [hcc] at h1
            rcases h1 with ⟨hinv1, _, hmask1, hinact1, hact1⟩
            let vms1 : Lane → VmState := fun i => { vms i with cu := (vms i).cu - 1 }
            have hlive1 : ∀ i : Lane, s1.regs.mask 126 i = true →
                LaneLiveRel cfg w vram s1 i pc env (vms1 i) := by
              intro i hex1t
              have hext : s.regs.mask 126 i = true := by
                cases hx : s.regs.mask 126 i
                · rw [(hinact1 i hx).1] at hex1t; cases hex1t
                · rfl
              have hc_i := hact1 i hext (hlive i hext)
              by_cases hcu : (vms i).cu ≤ 0
              · simp only [hcu, ↓reduceIte] at hc_i; rw [hc_i.1] at hex1t; cases hex1t
              · simp only [hcu, ↓reduceIte] at hc_i; exact hc_i.2
            generalize hstx : syncRunCode vram body s1 = s2
            have h2 := emitStx_spec cfg hv w vram s1 pc env vms1 mw dst src off (env dst) body
              hinv1 hdBounds.1 hdBounds.2 rfl hlive1 hb
            rw [hstx] at h2
            rcases h2 with ⟨hinv2, hmask2, hinact2, hact2⟩
            let vms2 : Lane → VmState := fun i =>
              let addr := (vms1 i).getReg dst + Int64.toUInt64 (Int64.ofInt off.toInt)
              let mem' := ((vms1 i).mem.store mw addr ((vms1 i).getReg src)).getD (vms1 i).mem
              { vms1 i with mem := mem', pc := pc + 1 }
            have hlive2 : ∀ i : Lane, s2.regs.mask 126 i = true →
                LaneLiveRel cfg w vram s2 i (pc + 1) env (vms2 i) := by
              intro i hex2t
              have hex1t : s1.regs.mask 126 i = true := by
                cases hx : s1.regs.mask 126 i
                · rw [(hinact2 i hx).1] at hex2t; cases hex2t
                · rfl
              have ha2 := hact2 i hex1t
              dsimp only at ha2
              dsimp only [vms2]
              cases hst : (vms1 i).mem.store mw ((vms1 i).getReg dst + Int64.toUInt64 (Int64.ofInt off.toInt)) ((vms1 i).getReg src) with
              | none => rw [hst] at ha2; rw [ha2.1] at hex2t; cases hex2t
              | some mem' => rw [hst] at ha2; exact ha2.2
            generalize hrest : syncRunCode vram rest s2 = s3
            have h3 := ih s2 vms2 hinv2 hlive2
            rw [hrest] at h3
            rcases h3 with ⟨hinv3, hexec3, hmask3, hinact3, hact3⟩
            refine ⟨hinv3, hexec3,
              fun m hm106 hm126 hmlt =>
                (hmask3 m hm106 hm126 hmlt).trans ((hmask2 m hm106 hm126).trans (hmask1 m hm106 hm126)),
              fun i hexf => by
                have hex1f := (hinact1 i hexf).1
                have hex2f := (hinact2 i hex1f).1
                exact (hinact1 i hexf).2.trans ((hinact2 i hex1f).2.trans (hinact3 i hex2f)),
              ?_⟩
            intro i hext
            have hrel0 := hlive i hext
            have hc_i := hact1 i hext hrel0
            unfold runFuel stepInsn
            rw [hrel0.pc_eq, ite_eq_right (show ¬ (pc ≥ p.numSlots) by omega), hslot]
            by_cases hcu : (vms i).cu ≤ 0
            · simp only [hcu, ↓reduceIte] at hc_i ⊢
              have hex2f := (hinact2 i hc_i.1).1
              exact ⟨.outOfCompute, vms i, rfl,
                hc_i.2.congr_frame ((hinact2 i hc_i.1).2.trans (hinact3 i hex2f))⟩
            · simp only [hcu, ↓reduceIte] at hc_i ⊢
              have ha2 := hact2 i hc_i.1
              dsimp only at ha2
              have hcfgEq : (vms1 i).mem.storeWithCfg p.cfg mw
                  ((vms1 i).getReg dst + Int64.toUInt64 (Int64.ofInt off.toInt))
                  ((vms1 i).getReg src) =
                (vms1 i).mem.store mw
                  ((vms1 i).getReg dst + Int64.toUInt64 (Int64.ofInt off.toInt))
                  ((vms1 i).getReg src) := by
                unfold GuestMem.storeWithCfg; rw [hgap]; rfl
              dsimp only [Insn.slots, VmState.getReg, vms1] at ha2 hcfgEq ⊢
              rw [hcfgEq]
              cases hst : (vms i).mem.store mw ((vms i).regs[dst.toNat]! + Int64.toUInt64 (Int64.ofInt off.toInt)) ((vms i).regs[src.toNat]!) with
              | none =>
                rw [hst] at ha2
                refine ⟨.accessViolation, _, rfl, ?_⟩
                simpa only [hrel0.pc_eq] using (ha2.2 _).congr_frame (hinact3 i ha2.1)
              | some mem' =>
                rw [hst] at ha2
                have hres := hact3 i ha2.1
                dsimp only [vms2, vms1, VmState.getReg] at hres
                rw [hst] at hres
                simpa [hrel0.pc_eq] using hres
      | ja off =>
        by_cases hd : 0 ≤ off.toInt; rotate_left
        · simp only [hd, Alternative.failure, ↓reduceIte] at h; cases h
        simp only [hd, ↓reduceIte] at h
        cases hr : compileDag p fuel (jumpTargetPc pc off) maskDepth env with
        | none => rw [hr] at h; cases h
        | some rest =>
          rw [hr] at h; injection h with h; subst h
          have ih := compileDag_spec p cfg hv hgap w vram fuel (jumpTargetPc pc off) maskDepth env rest hr
          intro s vms hinv hlive
          rw [syncRunCode_append]
          generalize hcc : syncRunCode vram emitChargeCu s = s1
          have h1 := emitChargeCu_spec cfg w vram s hinv
          rw [hcc] at h1
          rcases h1 with ⟨hinv1, _, hmask1, hinact1, hact1⟩
          let vms1 : Lane → VmState := fun i =>
            { vms i with cu := (vms i).cu - 1, pc := jumpTargetPc pc off }
          have hlive1 : ∀ i : Lane, s1.regs.mask 126 i = true →
              LaneLiveRel cfg w vram s1 i (jumpTargetPc pc off) env (vms1 i) := by
            intro i hex1t
            have hext : s.regs.mask 126 i = true := by
              cases hx : s.regs.mask 126 i
              · rw [(hinact1 i hx).1] at hex1t; cases hex1t
              · rfl
            have hc_i := hact1 i hext (hlive i hext)
            by_cases hcu : (vms i).cu ≤ 0
            · simp only [hcu, ↓reduceIte] at hc_i; rw [hc_i.1] at hex1t; cases hex1t
            · simp only [hcu, ↓reduceIte] at hc_i
              exact { hc_i.2 with pc_eq := rfl }
          generalize hrest : syncRunCode vram rest s1 = s2
          have h2 := ih s1 vms1 hinv1 hlive1
          rw [hrest] at h2
          rcases h2 with ⟨hinv2, hexec2, hmask2, hinact2, hact2⟩
          refine ⟨hinv2, hexec2,
            fun m hm106 hm126 hmlt => (hmask2 m hm106 hm126 hmlt).trans (hmask1 m hm106 hm126),
            fun i hexf => (hinact1 i hexf).2.trans (hinact2 i (hinact1 i hexf).1), ?_⟩
          intro i hext
          have hrel0 := hlive i hext
          have hc_i := hact1 i hext hrel0
          unfold runFuel stepInsn
          rw [hrel0.pc_eq, ite_eq_right (show ¬ (pc ≥ p.numSlots) by omega), hslot]
          by_cases hcu : (vms i).cu ≤ 0
          · simp only [hcu, ↓reduceIte] at hc_i ⊢
            exact ⟨.outOfCompute, vms i, rfl, hc_i.2.congr_frame (hinact2 i hc_i.1)⟩
          · simp only [hcu, ↓reduceIte] at hc_i ⊢
            have hres := hact2 i hc_i.1
            simpa [vms1, hrel0.pc_eq] using hres
      | jcc64Reg cond dst src off =>
        by_cases hd : (dst.toNat ≤ 10 && src.toNat ≤ 10 && 0 ≤ off.toInt && maskDepth < 48) = true; rotate_left
        · simp only [hd, Alternative.failure] at h; cases h
        simp only [hd, ↓reduceIte] at h
        have hdBounds : dst.toNat ≤ 10 ∧ src.toNat ≤ 10 ∧ 0 ≤ off.toInt ∧ maskDepth < 48 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
          exact ⟨hd.1.1.1, hd.1.1.2, hd.1.2, hd.2⟩
        cases ht : compileDag p fuel (jumpTargetPc pc off) (maskDepth + 1) env with
        | none => rw [ht] at h; cases h
        | some takenCode =>
          rw [ht] at h; dsimp only at h
          cases hf : compileDag p fuel (pc + 1) (maskDepth + 1) env with
          | none => rw [hf] at h; cases h
          | some fallCode =>
            rw [hf] at h; injection h with h; subst h
            have ihT := compileDag_spec p cfg hv hgap w vram fuel (jumpTargetPc pc off)
              (maskDepth + 1) env takenCode ht
            have ihF := compileDag_spec p cfg hv hgap w vram fuel (pc + 1)
              (maskDepth + 1) env fallCode hf
            intro s vms hinv hlive
            rw [syncRunCode_append, syncRunCode_append]
            generalize hcc : syncRunCode vram emitChargeCu s = s1
            have h1 := emitChargeCu_spec cfg w vram s hinv
            rw [hcc] at h1
            rcases h1 with ⟨hinv1, _, hmask1, hinact1, hact1⟩
            generalize hcmp : syncRunCode vram (emitCmp64ToVcc cond (regLoVgpr dst) (regLoVgpr src)) s1 = s2
            have h2 := emitCmp64ToVcc_spec cfg w vram s1 cond (regLoVgpr dst) (regLoVgpr src)
              hinv1 (by unfold regLoVgpr; omega) (by unfold regLoVgpr; omega)
            rw [hcmp] at h2
            rcases h2 with ⟨hinv2, hmask2, hfr2, hvcc2⟩
            let takenPred : Lane → Bool := fun i =>
              evalJcc64 cond ((vms i).getReg dst) ((vms i).getReg src)
            let vmsT : Lane → VmState := fun i =>
              { vms i with cu := (vms i).cu - 1, pc := jumpTargetPc pc off }
            let vmsF : Lane → VmState := fun i =>
              { vms i with cu := (vms i).cu - 1, pc := pc + 1 }
            have hvcc_pred : ∀ i : Lane, s2.regs.mask 106 i = (s2.regs.mask 126 i && takenPred i) := by
              intro i
              rw [hvcc2 i, hmask2 126 (by omega)]
              by_cases hex1t : s1.regs.mask 126 i = true
              · have hext : s.regs.mask 126 i = true := by
                  cases hx : s.regs.mask 126 i
                  · rw [(hinact1 i hx).1] at hex1t; cases hex1t
                  · rfl
                have hc_i := hact1 i hext (hlive i hext)
                by_cases hcu : (vms i).cu ≤ 0
                · simp only [hcu, ↓reduceIte] at hc_i; rw [hc_i.1] at hex1t; cases hex1t
                · simp only [hcu, ↓reduceIte] at hc_i
                  have haEq : join64 (s1.regs.vgpr (regLoVgpr dst) i) (s1.regs.vgpr (regLoVgpr dst + 1) i) =
                      (vms i).getReg dst := by
                    rw [show regLoVgpr dst + 1 = regHiVgpr dst by unfold regLoVgpr regHiVgpr; omega]
                    exact hc_i.2.reg_eq dst hdBounds.1
                  have hbEq : join64 (s1.regs.vgpr (regLoVgpr src) i) (s1.regs.vgpr (regLoVgpr src + 1) i) =
                      (vms i).getReg src := by
                    rw [show regLoVgpr src + 1 = regHiVgpr src by unfold regLoVgpr regHiVgpr; omega]
                    exact hc_i.2.reg_eq src hdBounds.2.1
                  rw [haEq, hbEq]
              · have hex1f : s1.regs.mask 126 i = false := Bool.eq_false_iff.mpr hex1t
                simp [hex1f]
            have hliveT : ∀ i : Lane, s2.regs.mask 126 i = true → takenPred i = true →
                LaneLiveRel cfg w vram s2 i (jumpTargetPc pc off) env (vmsT i) := by
              intro i hex2t _
              have hex1t : s1.regs.mask 126 i = true := by rw [← hmask2 126 (by omega)]; exact hex2t
              have hext : s.regs.mask 126 i = true := by
                cases hx : s.regs.mask 126 i
                · rw [(hinact1 i hx).1] at hex1t; cases hex1t
                · rfl
              have hc_i := hact1 i hext (hlive i hext)
              by_cases hcu : (vms i).cu ≤ 0
              · simp only [hcu, ↓reduceIte] at hc_i; rw [hc_i.1] at hex1t; cases hex1t
              · simp only [hcu, ↓reduceIte] at hc_i
                exact { hc_i.2.congr_frame (hfr2 i) with pc_eq := rfl }
            have hliveF : ∀ i : Lane, s2.regs.mask 126 i = true → takenPred i = false →
                LaneLiveRel cfg w vram s2 i (pc + 1) env (vmsF i) := by
              intro i hex2t _
              have hex1t : s1.regs.mask 126 i = true := by rw [← hmask2 126 (by omega)]; exact hex2t
              have hext : s.regs.mask 126 i = true := by
                cases hx : s.regs.mask 126 i
                · rw [(hinact1 i hx).1] at hex1t; cases hex1t
                · rfl
              have hc_i := hact1 i hext (hlive i hext)
              by_cases hcu : (vms i).cu ≤ 0
              · simp only [hcu, ↓reduceIte] at hc_i; rw [hc_i.1] at hex1t; cases hex1t
              · simp only [hcu, ↓reduceIte] at hc_i
                exact { hc_i.2.congr_frame (hfr2 i) with pc_eq := rfl }
            have h3 := splitCode_spec p cfg w vram fuel (jumpTargetPc pc off) (pc + 1) maskDepth
              env takenCode fallCode s2 takenPred vmsT vmsF hdBounds.2.2.2 ihT ihF hinv2
              hvcc_pred hliveT hliveF
            rcases h3 with ⟨hinv3, hexec3, hmask3, hinact3, hact3⟩
            refine ⟨hinv3, hexec3,
              fun m hm106 hm126 hmlt =>
                (hmask3 m hm106 hm126 hmlt).trans ((hmask2 m hm106).trans (hmask1 m hm106 hm126)),
              fun i hexf => by
                have hex1f := (hinact1 i hexf).1
                have hex2f : s2.regs.mask 126 i = false := by rw [hmask2 126 (by omega)]; exact hex1f
                exact (hinact1 i hexf).2.trans ((hfr2 i).trans (hinact3 i hex2f)),
              ?_⟩
            intro i hext
            have hrel0 := hlive i hext
            have hc_i := hact1 i hext hrel0
            unfold runFuel stepInsn
            rw [hrel0.pc_eq, ite_eq_right (show ¬ (pc ≥ p.numSlots) by omega), hslot]
            by_cases hcu : (vms i).cu ≤ 0
            · simp only [hcu, ↓reduceIte] at hc_i ⊢
              have hex2f : s2.regs.mask 126 i = false := by rw [hmask2 126 (by omega)]; exact hc_i.1
              exact ⟨.outOfCompute, vms i, rfl,
                hc_i.2.congr_frame ((hfr2 i).trans (hinact3 i hex2f))⟩
            · simp only [hcu, ↓reduceIte] at hc_i ⊢
              have hex2t : s2.regs.mask 126 i = true := by rw [hmask2 126 (by omega)]; exact hc_i.1
              have hbr := hact3 i hex2t
              cases hcond : evalJcc64 cond ((vms i).getReg dst) ((vms i).getReg src)
              · simp only [Insn.slots, takenPred, vmsT, vmsF, VmState.getReg] at hbr hcond ⊢
                simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hbr ⊢
                simpa [hrel0.pc_eq] using hbr
              · simp only [Insn.slots, takenPred, vmsT, vmsF, VmState.getReg] at hbr hcond ⊢
                simp only [hcond, ↓reduceIte] at hbr ⊢
                simpa [hrel0.pc_eq] using hbr
      | jcc64Imm cond dst off imm =>
        by_cases hd : (dst.toNat ≤ 10 && 0 ≤ off.toInt && maskDepth < 48) = true; rotate_left
        · simp only [hd, Alternative.failure] at h; cases h
        simp only [hd, ↓reduceIte] at h
        have hdBounds : dst.toNat ≤ 10 ∧ 0 ≤ off.toInt ∧ maskDepth < 48 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
          exact ⟨hd.1.1, hd.1.2, hd.2⟩
        cases ht : compileDag p fuel (jumpTargetPc pc off) (maskDepth + 1) env with
        | none => rw [ht] at h; cases h
        | some takenCode =>
          rw [ht] at h; dsimp only at h
          cases hf : compileDag p fuel (pc + 1) (maskDepth + 1) env with
          | none => rw [hf] at h; cases h
          | some fallCode =>
            rw [hf] at h; injection h with h; subst h
            have ihT := compileDag_spec p cfg hv hgap w vram fuel (jumpTargetPc pc off)
              (maskDepth + 1) env takenCode ht
            have ihF := compileDag_spec p cfg hv hgap w vram fuel (pc + 1)
              (maskDepth + 1) env fallCode hf
            intro s vms hinv hlive
            rw [syncRunCode_append, syncRunCode_append, syncRunCode_append]
            generalize hcc : syncRunCode vram emitChargeCu s = s1
            have h1 := emitChargeCu_spec cfg w vram s hinv
            rw [hcc] at h1
            rcases h1 with ⟨hinv1, _, hmask1, hinact1, hact1⟩
            generalize himm : syncRunCode vram (emitLoadImm28 (sext32To64 imm)) s1 = s2
            have h2 := emitLoadImm28_spec cfg w vram s1 (sext32To64 imm) hinv1
            rw [himm] at h2
            rcases h2 with ⟨hinv2, hmask2, hfr2, himm2⟩
            generalize hcmp : syncRunCode vram (emitCmp64ToVcc cond (regLoVgpr dst) 28) s2 = s3
            have h3 := emitCmp64ToVcc_spec cfg w vram s2 cond (regLoVgpr dst) 28
              hinv2 (by unfold regLoVgpr; omega) (by omega)
            rw [hcmp] at h3
            rcases h3 with ⟨hinv3, hmask3, hfr3, hvcc3⟩
            let takenPred : Lane → Bool := fun i =>
              evalJcc64 cond ((vms i).getReg dst) (sext32To64 imm)
            let vmsT : Lane → VmState := fun i =>
              { vms i with cu := (vms i).cu - 1, pc := jumpTargetPc pc off }
            let vmsF : Lane → VmState := fun i =>
              { vms i with cu := (vms i).cu - 1, pc := pc + 1 }
            have hvcc_pred : ∀ i : Lane, s3.regs.mask 106 i = (s3.regs.mask 126 i && takenPred i) := by
              intro i
              rw [hvcc3 i, hmask3 126 (by omega)]
              by_cases hex2t : s2.regs.mask 126 i = true
              · have hex1t : s1.regs.mask 126 i = true := by rw [← hmask2]; exact hex2t
                have hext : s.regs.mask 126 i = true := by
                  cases hx : s.regs.mask 126 i
                  · rw [(hinact1 i hx).1] at hex1t; cases hex1t
                  · rfl
                have hc_i := hact1 i hext (hlive i hext)
                by_cases hcu : (vms i).cu ≤ 0
                · simp only [hcu, ↓reduceIte] at hc_i; rw [hc_i.1] at hex1t; cases hex1t
                · simp only [hcu, ↓reduceIte] at hc_i
                  have hrel2 := hc_i.2.congr_frame (hfr2 i)
                  obtain ⟨h28, h29⟩ := himm2 i hex1t
                  have haEq : join64 (s2.regs.vgpr (regLoVgpr dst) i) (s2.regs.vgpr (regLoVgpr dst + 1) i) =
                      (vms i).getReg dst := by
                    rw [show regLoVgpr dst + 1 = regHiVgpr dst by unfold regLoVgpr regHiVgpr; omega]
                    exact hrel2.reg_eq dst hdBounds.1
                  have hbEq : join64 (s2.regs.vgpr 28 i) (s2.regs.vgpr 29 i) = sext32To64 imm := by
                    rw [h28, h29, join_split]
                  rw [haEq, hbEq]
              · have hex2f : s2.regs.mask 126 i = false := Bool.eq_false_iff.mpr hex2t
                simp [hex2f]
            have hliveT : ∀ i : Lane, s3.regs.mask 126 i = true → takenPred i = true →
                LaneLiveRel cfg w vram s3 i (jumpTargetPc pc off) env (vmsT i) := by
              intro i hex3t _
              have hex2t : s2.regs.mask 126 i = true := by rw [← hmask3 126 (by omega)]; exact hex3t
              have hex1t : s1.regs.mask 126 i = true := by rw [← hmask2]; exact hex2t
              have hext : s.regs.mask 126 i = true := by
                cases hx : s.regs.mask 126 i
                · rw [(hinact1 i hx).1] at hex1t; cases hex1t
                · rfl
              have hc_i := hact1 i hext (hlive i hext)
              by_cases hcu : (vms i).cu ≤ 0
              · simp only [hcu, ↓reduceIte] at hc_i; rw [hc_i.1] at hex1t; cases hex1t
              · simp only [hcu, ↓reduceIte] at hc_i
                exact { hc_i.2.congr_frame ((hfr2 i).trans (hfr3 i)) with pc_eq := rfl }
            have hliveF : ∀ i : Lane, s3.regs.mask 126 i = true → takenPred i = false →
                LaneLiveRel cfg w vram s3 i (pc + 1) env (vmsF i) := by
              intro i hex3t _
              have hex2t : s2.regs.mask 126 i = true := by rw [← hmask3 126 (by omega)]; exact hex3t
              have hex1t : s1.regs.mask 126 i = true := by rw [← hmask2]; exact hex2t
              have hext : s.regs.mask 126 i = true := by
                cases hx : s.regs.mask 126 i
                · rw [(hinact1 i hx).1] at hex1t; cases hex1t
                · rfl
              have hc_i := hact1 i hext (hlive i hext)
              by_cases hcu : (vms i).cu ≤ 0
              · simp only [hcu, ↓reduceIte] at hc_i; rw [hc_i.1] at hex1t; cases hex1t
              · simp only [hcu, ↓reduceIte] at hc_i
                exact { hc_i.2.congr_frame ((hfr2 i).trans (hfr3 i)) with pc_eq := rfl }
            have h4 := splitCode_spec p cfg w vram fuel (jumpTargetPc pc off) (pc + 1) maskDepth
              env takenCode fallCode s3 takenPred vmsT vmsF hdBounds.2.2 ihT ihF hinv3
              hvcc_pred hliveT hliveF
            rcases h4 with ⟨hinv4, hexec4, hmask4, hinact4, hact4⟩
            refine ⟨hinv4, hexec4,
              fun m hm106 hm126 hmlt =>
                (hmask4 m hm106 hm126 hmlt).trans
                  ((hmask3 m hm106).trans ((congrFun hmask2 m).trans (hmask1 m hm106 hm126))),
              fun i hexf => by
                have hex1f := (hinact1 i hexf).1
                have hex2f : s2.regs.mask 126 i = false := by rw [hmask2]; exact hex1f
                have hex3f : s3.regs.mask 126 i = false := by rw [hmask3 126 (by omega)]; exact hex2f
                exact (hinact1 i hexf).2.trans ((hfr2 i).trans ((hfr3 i).trans (hinact4 i hex3f))),
              ?_⟩
            intro i hext
            have hrel0 := hlive i hext
            have hc_i := hact1 i hext hrel0
            unfold runFuel stepInsn
            rw [hrel0.pc_eq, ite_eq_right (show ¬ (pc ≥ p.numSlots) by omega), hslot]
            by_cases hcu : (vms i).cu ≤ 0
            · simp only [hcu, ↓reduceIte] at hc_i ⊢
              have hex2f : s2.regs.mask 126 i = false := by rw [hmask2]; exact hc_i.1
              have hex3f : s3.regs.mask 126 i = false := by rw [hmask3 126 (by omega)]; exact hex2f
              exact ⟨.outOfCompute, vms i, rfl,
                hc_i.2.congr_frame ((hfr2 i).trans ((hfr3 i).trans (hinact4 i hex3f)))⟩
            · simp only [hcu, ↓reduceIte] at hc_i ⊢
              have hex2t : s2.regs.mask 126 i = true := by rw [hmask2]; exact hc_i.1
              have hex3t : s3.regs.mask 126 i = true := by rw [hmask3 126 (by omega)]; exact hex2t
              have hbr := hact4 i hex3t
              cases hcond : evalJcc64 cond ((vms i).getReg dst) (sext32To64 imm)
              · simp only [Insn.slots, takenPred, vmsT, vmsF, VmState.getReg] at hbr hcond ⊢
                simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hbr ⊢
                simpa [hrel0.pc_eq] using hbr
              · simp only [Insn.slots, takenPred, vmsT, vmsF, VmState.getReg] at hbr hcond ⊢
                simp only [hcond, ↓reduceIte] at hbr ⊢
                simpa [hrel0.pc_eq] using hbr
      | _ => simp at h

theorem emitEpilogue_spec (cfg : Rdna2AbiLayout) {numWaves : Nat}
    (hv : cfg.validForWaves numWaves = true)
    (w : Fin numWaves) (vram : Vram) (s : SyncWaveState)
    (hinv : WaveStructInv cfg w s) :
    let sOut := syncRunCode vram emitEpilogue s
    WaveStructInv cfg w sOut ∧
    ∀ (i : Lane) {exitCode : ExitCode} {finalVm : VmState},
      LaneHaltedRel cfg w vram s i exitCode finalVm →
      let base := laneRowDwordBase cfg w i
      BytesMatchDwords 16 finalVm.mem.input.data
        (fun k => gl0Read vram sOut.gl0Dirty (base + k.toUInt64)) ∧
      join64 (gl0Read vram sOut.gl0Dirty (base + 54)) (gl0Read vram sOut.gl0Dirty (base + 55)) =
        finalVm.getReg 0 ∧
      join64 (gl0Read vram sOut.gl0Dirty (base + 56)) (gl0Read vram sOut.gl0Dirty (base + 57)) =
        finalVm.cu.toUInt64 ∧
      gl0Read vram sOut.gl0Dirty (base + 58) = exitCode.toUInt32 := by
  have hvUnp := hv
  simp only [Rdna2AbiLayout.validForWaves, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hvUnp
  have hwLt := w.isLt
  have usize : UInt64.size = 18446744073709551616 := rfl
  have u32size : UInt32.size = 4294967296 := rfl
  have hkOff : ∀ (v0 : Lane → UInt32),
      v0 = (fun i => (laneRowByteOff w i).toUInt32) →
      ∀ (k0 : Nat), k0 < 64 →
        ∀ i : Lane,
          (v0 i).toUInt64 + (0 : UInt32).toUInt64 + (4 * k0).toUInt64 =
            (laneRowByteOff w i + 4 * k0).toUInt64 := by
    intro v0 hv0 k0 hk0 i
    have hiLt := i.isLt
    rw [hv0]; unfold laneRowByteOff
    apply UInt64.toNat_inj.mp
    have hk4 : ((4 * k0).toUInt64).toNat = 4 * k0 := by
      simp only [Nat.toUInt64]; exact toNat_u64_of_lt (by omega)
    have hrow : (((w.val * 64 + i.val) * 256 + 4 * k0).toUInt64).toNat =
        (w.val * 64 + i.val) * 256 + 4 * k0 := by
      simp only [Nat.toUInt64]; exact toNat_u64_of_lt (by omega)
    have hlhs : (((w.val * 64 + i.val) * 256).toUInt32).toNat = (w.val * 64 + i.val) * 256 := by
      simp only [Nat.toUInt32, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have h0 : (0 : UInt32).toNat = 0 := rfl
    simp only [UInt64.toNat_add, UInt32.toNat_toUInt64, hk4, hrow, hlhs, h0]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  dsimp only [emitEpilogue, Code.ofList, syncRunCode]
  -- step 1: EXEC := s[4:5] = all true
  generalize h1 : syncStepInst vram (.smov 126 4 true) s = s1
  have hs1 := h1.symm.trans (step_smov64 vram 126 4 s hinv.err_none (by decide) (by decide))
  have hinv1 : WaveStructInv cfg w s1 := by
    refine ⟨by rw [hs1]; exact hinv.err_none,
      fun j => by rw [hs1]; exact hinv.sgpr_desc j,
      by rw [hs1]; exact hinv.v0_eq,
      by funext i; rw [hs1]; simp [setMask, hinv.mask4_eq],
      by rw [hs1]; exact hinv.writes_ok,
      by rw [hs1]; exact hinv.reads_ok⟩
  have hexec1 : s1.regs.mask 126 = fun _ => true := by
    funext i; rw [hs1]; simp [setMask, readMaskOp, hinv.mask4_eq]
  -- step 2: store r0 (v2, v3) at 216 (dword 54, 55)
  generalize h2 : syncStepInst vram (.buffer true 2 2 0 0 128 216) s1 = s2
  have hb2 := syncStepInst_buffer_store2 vram cfg hv w s1 2 0 216 (fun _ => 54) hinv1
    (by omega) (fun i _ => ⟨by omega, hkOff _ hinv1.v0_eq 54 (by omega) i⟩)
  rw [h2] at hb2
  rw [step_waitStore vram s2 hb2.1.err_none]
  -- step 3: store cu (v24, v25) at 224 (dword 56, 57)
  generalize h3 : syncStepInst vram (.buffer true 2 24 0 0 128 224) s2 = s3
  have hb3 := syncStepInst_buffer_store2 vram cfg hv w s2 24 0 224 (fun _ => 56) hb2.1
    (by omega) (fun i _ => ⟨by omega, hkOff _ hb2.1.v0_eq 56 (by omega) i⟩)
  rw [h3] at hb3
  rw [step_waitStore vram s3 hb3.1.err_none]
  -- step 4: store code (v26) at 232 (dword 58)
  generalize h4 : syncStepInst vram (.buffer true 1 26 0 0 128 232) s3 = s4
  have hb4 := syncStepInst_buffer_store1 vram cfg hv w s3 26 0 232 (fun _ => 58) hb3.1
    (by omega) (fun i _ => ⟨by omega, hkOff _ hb3.1.v0_eq 58 (by omega) i⟩)
  rw [h4] at hb4
  rw [step_waitStore vram s4 hb4.1.err_none]
  have hex2 : s2.regs.mask 126 = fun _ => true := by rw [hb2.2.1]; exact hexec1
  have hex3 : s3.regs.mask 126 = fun _ => true := by rw [hb3.2.1]; exact hex2
  have hvgpr3_s : s3.regs.vgpr = s.regs.vgpr := by rw [hb3.2.1, hb2.2.1, hs1]; rfl
  have hvgpr2_s : s2.regs.vgpr = s.regs.vgpr := by rw [hb2.2.1, hs1]; rfl
  have hvgpr1_s : s1.regs.vgpr = s.regs.vgpr := by rw [hs1]; rfl
  have hdirty1_s : s1.gl0Dirty = s.gl0Dirty := by rw [hs1]
  refine ⟨hb4.1, ?_⟩
  intro i exitCode finalVm hhalt
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hhalt.input_mem.congr_fun (fun k hk => by
      rw [hb4.2.2.2 i k (by omega) (congrFun hex3 i), beq_false_of_ne (by omega)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hb3.2.2.2 i k (by omega) (congrFun hex2 i), beq_false_of_ne (by omega),
          beq_false_of_ne (by omega)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hb2.2.2.2 i k (by omega) (congrFun hexec1 i), beq_false_of_ne (by omega),
          beq_false_of_ne (by omega), hdirty1_s]; rfl)
  · have h54 : gl0Read vram s4.gl0Dirty (laneRowDwordBase cfg w i + (54 : Nat).toUInt64) =
        s.regs.vgpr 2 i := by
      rw [hb4.2.2.2 i 54 (by omega) (congrFun hex3 i),
          hb3.2.2.2 i 54 (by omega) (congrFun hex2 i),
          hb2.2.2.2 i 54 (by omega) (congrFun hexec1 i), hvgpr1_s]; rfl
    have h55 : gl0Read vram s4.gl0Dirty (laneRowDwordBase cfg w i + (55 : Nat).toUInt64) =
        s.regs.vgpr 3 i := by
      rw [hb4.2.2.2 i 55 (by omega) (congrFun hex3 i),
          hb3.2.2.2 i 55 (by omega) (congrFun hex2 i),
          hb2.2.2.2 i 55 (by omega) (congrFun hexec1 i), hvgpr1_s]; rfl
    change join64 (gl0Read vram s4.gl0Dirty (laneRowDwordBase cfg w i + (54 : Nat).toUInt64))
      (gl0Read vram s4.gl0Dirty (laneRowDwordBase cfg w i + (55 : Nat).toUInt64)) = _
    rw [h54, h55]; exact hhalt.r0_eq
  · have h56 : gl0Read vram s4.gl0Dirty (laneRowDwordBase cfg w i + (56 : Nat).toUInt64) =
        s.regs.vgpr 24 i := by
      rw [hb4.2.2.2 i 56 (by omega) (congrFun hex3 i),
          hb3.2.2.2 i 56 (by omega) (congrFun hex2 i), hvgpr2_s]; rfl
    have h57 : gl0Read vram s4.gl0Dirty (laneRowDwordBase cfg w i + (57 : Nat).toUInt64) =
        s.regs.vgpr 25 i := by
      rw [hb4.2.2.2 i 57 (by omega) (congrFun hex3 i),
          hb3.2.2.2 i 57 (by omega) (congrFun hex2 i), hvgpr2_s]; rfl
    change join64 (gl0Read vram s4.gl0Dirty (laneRowDwordBase cfg w i + (56 : Nat).toUInt64))
      (gl0Read vram s4.gl0Dirty (laneRowDwordBase cfg w i + (57 : Nat).toUInt64)) = _
    rw [h56, h57]; exact hhalt.cu_eq
  · have h58 : gl0Read vram s4.gl0Dirty (laneRowDwordBase cfg w i + (58 : Nat).toUInt64) =
        s.regs.vgpr 26 i := by
      rw [hb4.2.2.2 i 58 (by omega) (congrFun hex3 i), hvgpr3_s]; rfl
    change gl0Read vram s4.gl0Dirty (laneRowDwordBase cfg w i + (58 : Nat).toUInt64) = _
    rw [h58]; exact hhalt.code_eq

private theorem gl0WriteBatch_mem_sub (wrs : List (UInt64 × UInt32)) (dirty : Gl0Dirty) :
    ∀ kv ∈ gl0WriteBatch wrs dirty, kv ∈ wrs ∨ kv ∈ dirty := by
  induction wrs generalizing dirty with
  | nil => intro kv h; exact Or.inr h
  | cons x rest ih =>
    intro kv h
    unfold gl0WriteBatch at h
    dsimp only [List.foldl] at h
    rcases ih (x :: dirty) kv h with hrest | hcons
    · exact Or.inl (List.mem_cons_of_mem _ hrest)
    · rcases List.mem_cons.mp hcons with rfl | hdirty
      · exact Or.inl (List.mem_cons_self ..)
      · exact Or.inr hdirty

private theorem syncRunCode_dirty_sub_writes (vram : Vram) (c : Code) :
    ∀ (s : SyncWaveState),
      (∀ kv ∈ s.gl0Dirty, kv.1 ∈ s.log.writes) →
      ∀ kv ∈ (syncRunCode vram c s).gl0Dirty, kv.1 ∈ (syncRunCode vram c s).log.writes := by
  have hstep : ∀ (inst : Inst) (s : SyncWaveState),
      (∀ kv ∈ s.gl0Dirty, kv.1 ∈ s.log.writes) →
      ∀ kv ∈ (syncStepInst vram inst s).gl0Dirty, kv.1 ∈ (syncStepInst vram inst s).log.writes := by
    intro inst s hsub kv hkv
    unfold syncStepInst at hkv ⊢
    cases herr : s.regs.err.isSome
    · simp only [herr, Bool.false_eq_true, ↓reduceIte] at hkv ⊢
      cases hev : evalInstCore vram s.gl0Dirty s.regs inst <;> simp only [hev] at hkv ⊢
      · exact hsub kv hkv
      · exact hsub kv hkv
      · exact hsub kv hkv
      · exact hsub kv hkv
      · exact hsub kv hkv
      · exact hsub kv hkv
      · exact hsub kv hkv
      · rename_i wrs
        rcases gl0WriteBatch_mem_sub wrs s.gl0Dirty kv hkv with hw | hd
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨kv, hw, rfl⟩)
        · exact List.mem_append_left _ (hsub kv hd)
    · simp only [herr, ↓reduceIte] at hkv ⊢
      exact hsub kv hkv
  induction c with
  | stop => intro _ h; exact h
  | next inst rest ih =>
    intro s hsub; exact ih _ (hstep inst s hsub)
  | skip cond body rest ihb ihr =>
    intro s hsub; dsimp only [syncRunCode]
    split
    · exact ihr s hsub
    · exact ihr _ (ihb s hsub)

private theorem lookupDirty_none_of_not_mem (dirty : Gl0Dirty) (addr : UInt64)
    (hmiss : ∀ kv ∈ dirty, kv.1 ≠ addr) :
    lookupDirty dirty addr = none := by
  induction dirty with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    unfold lookupDirty
    rw [beq_false_of_ne (hmiss (k, v) (List.mem_cons_self ..))]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ih (fun x hx => hmiss x (List.mem_cons_of_mem _ hx))

private theorem findSome_eq_of_others_none {α β : Type} (xs : List α) (w : α) (f : α → Option β)
    (hw : w ∈ xs) (hnone : ∀ u ∈ xs, u ≠ w → f u = none) :
    xs.findSome? f = f w := by
  induction xs with
  | nil => cases hw
  | cons u us ih =>
    unfold List.findSome?
    by_cases huw : u = w
    · subst huw
      cases hfw : f u with
      | some b => rfl
      | none =>
        have hall : ∀ x ∈ us, f x = none := by
          intro x hx
          by_cases hxu : x = u
          · subst hxu; exact hfw
          · exact hnone x (List.mem_cons_of_mem _ hx) hxu
        clear ih hw hnone hfw
        induction us with
        | nil => rfl
        | cons y ys ihy =>
          unfold List.findSome?
          rw [hall y (List.mem_cons_self ..)]
          exact ihy (fun z hz => hall z (List.mem_cons_of_mem _ hz))
    · rw [hnone u (List.mem_cons_self ..) huw]
      rcases List.mem_cons.mp hw with rfl | htail
      · exact False.elim (huw rfl)
      · exact ih htail (fun x hx => hnone x (List.mem_cons_of_mem _ hx))

private theorem syncCommittedVram_lane_eq (cfg : Rdna2AbiLayout) {numWaves : Nat}
    (hv : cfg.validForWaves numWaves = true)
    (vram : Vram) (code : Code) (waveInit : Fin numWaves → ArchRegs)
    (hinvAll : ∀ u : Fin numWaves,
      WaveStructInv cfg u (syncRunCode vram code (SyncWaveState.init (waveInit u))))
    (w : Fin numWaves) (i : Lane) (addr : UInt64)
    (hfp : laneWriteFootprint cfg w i addr) :
    syncCommittedVram numWaves vram code waveInit addr =
      gl0Read vram (syncRunCode vram code (SyncWaveState.init (waveInit w))).gl0Dirty addr := by
  unfold syncCommittedVram
  rw [gl0Read_eq_lookupDirty]
  congr 1
  apply findSome_eq_of_others_none (List.finRange numWaves) w _ (List.mem_finRange w)
  intro u _ huw
  apply lookupDirty_none_of_not_mem
  intro kv hkv hkeq
  have hsub := syncRunCode_dirty_sub_writes vram code (SyncWaveState.init (waveInit u))
    (fun _ h => by cases h) kv hkv
  rw [hkeq] at hsub
  obtain ⟨iu, hfpU⟩ := (hinvAll u).writes_ok addr hsub
  exact lanes_disjoint_of_valid cfg hv u iu w i addr (fun h => huw (Prod.mk.inj h).1) hfpU hfp

/-- **Flagship End-to-End Multi-Wave Direct `sBPF → gfx1031` Compiler Soundness Theorem**:
    For *every* verified sBPF program `p : VerifiedProgram`, ABI layout `cfg : Rdna2AbiLayout`,
    multi-wave grid size `numWaves`, initial `vram : Vram`, arbitrary hardware `Scratch` launch
    registers `raw : Fin numWaves → Scratch`, and raw `gfx1031` binary `words : Array UInt32`:
    when `compileSbpfToRdna2 p cfg = .ok words`, `cfg.validForWaves numWaves = true`, and
    `DescriptorTableHolds cfg numWaves vram`:
    1. The raw `gfx1031` dwords decode back to a unique structured `code : Code` AST with
       `checkWaitcnt code = true`,
    2. Under *every* interleaved out-of-order concurrent multi-wave weak-memory schedule `sched`
       (`runMultiWaveSchedule`), execution never faults on any `AsyncHazard` or cross-wave data
       race (`ms'.raceFault = false`), and
    3. Whenever all waves halt (`∀ w, (ms'.waves w).ks = []`), `commitMultiWave ms' = some finalVram`
       succeeds and for **every** workgroup `w : Fin numWaves` and Wave64 lane `i : Lane`, there
       exist `exitCode : ExitCode` and `finalVm : VmState` such that:
       - `Sbpf.runFuel p defaultSyscallHandler p.numSlots (laneInitVmState p cfg vram w i) = .halt exitCode finalVm`,
       - `BytesMatchDwords 16 finalVm.mem.input.data (fun k => finalVram (base + k.toUInt64))` (all 64 guest input bytes match!),
       - `join64 (finalVram (base + 54)) (finalVram (base + 55)) = finalVm.getReg 0` (`r0` matches!),
       - `join64 (finalVram (base + 56)) (finalVram (base + 57)) = finalVm.cu.toUInt64` (remaining CU matches!), and
       - `finalVram (base + 58) = exitCode.toUInt32` (`ExitCode` matches!). -/
theorem compileSbpfToRdna2_sound
    (p : VerifiedProgram) (cfg : Rdna2AbiLayout) (words : Array UInt32)
    {numWaves : Nat} (vram : Vram) (raw : Fin numWaves → Scratch)
    (hcomp : compileSbpfToRdna2 p cfg = .ok words)
    (hvalid : cfg.validForWaves numWaves = true)
    (hdesc : DescriptorTableHolds cfg numWaves vram) :
    ∃ code,
      decode words.toList = some code ∧
      checkWaitcnt code = true ∧
      ∀ (sched : List (ConcurrentEvent numWaves))
        {res : Except (Fin numWaves × AsyncHazard) (MultiWaveState numWaves)},
        runMultiWaveSchedule
          (MultiWaveState.init numWaves vram code (waveLaunchRegs cfg raw))
          sched = some res →
        ∃ ms',
          res = .ok ms' ∧
          ms'.raceFault = false ∧
          ((∀ w : Fin numWaves, (ms'.waves w).ks = []) →
            ∃ finalVram,
              commitMultiWave ms' = some finalVram ∧
              ∀ (w : Fin numWaves) (i : Lane),
                let base := laneRowDwordBase cfg w i
                ∃ exitCode finalVm,
                  runFuel p defaultSyscallHandler p.numSlots (laneInitVmState p cfg vram w i) =
                    .halt exitCode finalVm ∧
                  BytesMatchDwords 16 finalVm.mem.input.data
                    (fun k => finalVram (base + k.toUInt64)) ∧
                  join64 (finalVram (base + 54)) (finalVram (base + 55)) = finalVm.getReg 0 ∧
                  join64 (finalVram (base + 56)) (finalVram (base + 57)) = finalVm.cu.toUInt64 ∧
                  finalVram (base + 58) = exitCode.toUInt32) := by
  obtain ⟨code, hcode, hdec, hwait, _, _⟩ := compileSbpfToRdna2_async_safe p cfg words hcomp
  unfold compileSbpfToRdna2Code at hcode
  by_cases hcfgBad : (p.version.manualStackFrameBump || p.cfg.enableStackFrameGaps) = true
  · simp [hcfgBad] at hcode
  have hgap : p.cfg.enableStackFrameGaps = false := by
    cases hg : p.cfg.enableStackFrameGaps
    · rfl
    · simp [hg] at hcfgBad
  simp only [hcfgBad, Bool.false_eq_true, ↓reduceIte] at hcode
  by_cases hszBad : (p.insns.size != p.numSlots || p.numSlots == 0) = true
  · simp [hszBad] at hcode
  simp only [hszBad, Bool.false_eq_true, ↓reduceIte] at hcode
  cases hdag : compileDag p p.numSlots p.entryPc 0 initPtrOrigins with
  | none => simp [hdag] at hcode
  | some body =>
    simp only [hdag, Except.ok.injEq] at hcode
    subst hcode
    let fullCode := emitPrologue.append (body.append emitEpilogue)
    -- Single-wave synchronous simulation for every `w : Fin numWaves`
    have hwaveSim : ∀ w : Fin numWaves,
        let sOut := syncRunCode vram fullCode (SyncWaveState.init (waveLaunchRegs cfg raw w))
        WaveStructInv cfg w sOut ∧
        ∀ i : Lane,
          let base := laneRowDwordBase cfg w i
          ∃ exitCode finalVm,
            runFuel p defaultSyscallHandler p.numSlots (laneInitVmState p cfg vram w i) =
              .halt exitCode finalVm ∧
            BytesMatchDwords 16 finalVm.mem.input.data
              (fun k => gl0Read vram sOut.gl0Dirty (base + k.toUInt64)) ∧
            join64 (gl0Read vram sOut.gl0Dirty (base + 54))
              (gl0Read vram sOut.gl0Dirty (base + 55)) = finalVm.getReg 0 ∧
            join64 (gl0Read vram sOut.gl0Dirty (base + 56))
              (gl0Read vram sOut.gl0Dirty (base + 57)) = finalVm.cu.toUInt64 ∧
            gl0Read vram sOut.gl0Dirty (base + 58) = exitCode.toUInt32 := by
      intro w
      dsimp only [fullCode]
      rw [syncRunCode_append, syncRunCode_append]
      obtain ⟨hinv0, _, hexec0, hlive0⟩ := emitPrologue_spec p cfg vram raw w hvalid hdesc
      have hdagSpec := compileDag_spec p cfg hvalid hgap w vram p.numSlots p.entryPc 0
        initPtrOrigins body hdag
        (syncRunCode vram emitPrologue (SyncWaveState.init (waveLaunchRegs cfg raw w)))
        (fun i => laneInitVmState p cfg vram w i)
        hinv0 (fun i _ => hlive0 i)
      rcases hdagSpec with ⟨hinvBody, _, _, _, hactBody⟩
      obtain ⟨hinvOut, hepiOut⟩ := emitEpilogue_spec cfg hvalid w vram _ hinvBody
      refine ⟨hinvOut, fun i => ?_⟩
      obtain ⟨exitCode, finalVm, hrun, hhalt⟩ := hactBody i (congrFun hexec0 i)
      obtain ⟨hinMem, hr0, hcu, hcodeOut⟩ := hepiOut i hhalt
      exact ⟨exitCode, finalVm, hrun, hinMem, hr0, hcu, hcodeOut⟩
    have hdisj : DisjointLaneFootprints numWaves vram fullCode (waveLaunchRegs cfg raw)
        (laneWriteFootprint cfg) (sharedReadOnly cfg) := by
      refine ⟨lanes_disjoint_of_valid cfg hvalid, ro_disjoint_of_valid cfg hvalid, fun w => ?_⟩
      have hw := (hwaveSim w).1
      exact ⟨hw.err_none, hw.writes_ok, hw.reads_ok⟩
    refine ⟨fullCode, hdec, hwait, ?_⟩
    intro sched res hrun
    obtain ⟨ms', hresOk, hnoRace, hcommit⟩ :=
      concurrentDispatch_confluent_of_disjoint_lanes vram fullCode (waveLaunchRegs cfg raw)
        (laneWriteFootprint cfg) (sharedReadOnly cfg) sched hwait hdisj hrun
    refine ⟨ms', hresOk, hnoRace, ?_⟩
    intro hallDone
    refine ⟨syncCommittedVram numWaves vram fullCode (waveLaunchRegs cfg raw),
      hcommit hallDone, fun w i => ?_⟩
    obtain ⟨exitCode, finalVm, hrunFuel, hinMem, hr0, hcu, hcodeOut⟩ := (hwaveSim w).2 i
    have hcommEq : ∀ k < 64,
        syncCommittedVram numWaves vram fullCode (waveLaunchRegs cfg raw)
          (laneRowDwordBase cfg w i + k.toUInt64) =
        gl0Read vram
          (syncRunCode vram fullCode (SyncWaveState.init (waveLaunchRegs cfg raw w))).gl0Dirty
          (laneRowDwordBase cfg w i + k.toUInt64) := by
      intro k hk
      exact syncCommittedVram_lane_eq cfg hvalid vram fullCode (waveLaunchRegs cfg raw)
        (fun u => (hwaveSim u).1) w i _ ⟨k, hk, rfl⟩
    refine ⟨exitCode, finalVm, hrunFuel,
      hinMem.congr_fun (fun k hk => (hcommEq k (by omega)).symm), ?_, ?_, ?_⟩
    · change join64 (syncCommittedVram numWaves vram fullCode (waveLaunchRegs cfg raw)
          (laneRowDwordBase cfg w i + (54 : Nat).toUInt64))
        (syncCommittedVram numWaves vram fullCode (waveLaunchRegs cfg raw)
          (laneRowDwordBase cfg w i + (55 : Nat).toUInt64)) = _
      rw [hcommEq 54 (by omega), hcommEq 55 (by omega)]; exact hr0
    · change join64 (syncCommittedVram numWaves vram fullCode (waveLaunchRegs cfg raw)
          (laneRowDwordBase cfg w i + (56 : Nat).toUInt64))
        (syncCommittedVram numWaves vram fullCode (waveLaunchRegs cfg raw)
          (laneRowDwordBase cfg w i + (57 : Nat).toUInt64)) = _
      rw [hcommEq 56 (by omega), hcommEq 57 (by omega)]; exact hcu
    · change syncCommittedVram numWaves vram fullCode (waveLaunchRegs cfg raw)
        (laneRowDwordBase cfg w i + (58 : Nat).toUInt64) = _
      rw [hcommEq 58 (by omega)]; exact hcodeOut

#trjitt_verify_axioms compileSbpfToRdna2_sound

end Trjitt.Gpu.Rdna2
