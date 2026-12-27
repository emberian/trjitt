import Trjitt.AxiomGate
import Trjitt.ArenaSlabs
import Trjitt.Ir.PackedIr
import Trjitt.Ir.PackedCodec
import Trjitt.Ir.PackedSem
import Trjitt.Ir.CfgSummary
import Trjitt.Ir.PassBase
import Trjitt.Ir.MacroLiveness
import Trjitt.Ir.FastLiveness
import Trjitt.Ir.FastFrontend

/-!
# Exact `GuestMem` Self-Store Laws & Dead Pure-Def DCE (`Trjitt.Ir.DeadStoreAndCopyDce`)

1. **Exact `GuestMem` Self-Store Idempotence & Disjoint-`r10` Store Preservation Laws:**
   `guestMem_storeWithCfg_b8_eq_self_of_writable_load`, `guestMem_storeWithCfg_b8_idempotent`, and
   `guestMem_storeWithCfg_b8_disjoint_r10`, consumed by the fused forward pass's redundant
   stack-store elimination (`Trjitt.Ir.FusedPipeline`).
2. **`deadDefElimPass`:**
   - Uses liveness in which an operand of a pure definition counts only if the result does (`strongLive`, solved by the
     Briggs–Torczon sparse worklist) + `MacroLiveness.LiveRel` to rewrite any 1-slot non-trapping
     pure register-defining op (`.alu64Imm`/`.alu64Reg` with `aop ∉ {.div, .mod, .sdiv, .smod}`,
     `.alu32Imm`/`.alu32Reg` with `aop ∉ {.div, .mod, .sdiv, .smod, .uhmul, .shmul, .hor64}`,
     `.endian`) whose `dst < 10` is dead at `pc + 1` directly to `.nop 1` (`0` host bytes!).
-/

namespace Trjitt.Ir.DeadStoreAndCopyDce

open Trjitt.Sbpf
open Trjitt.ArenaSlabs
open Trjitt.Ir
open Trjitt.Ir.FastFrontend
open Trjitt.Backend

/-! ## 1. Exact `GuestMem` Self-Store Idempotence & Disjoint-`r10` Store Preservation Laws -/

private theorem readU32LE_set!_disjoint (b : ByteArray) (i off : Nat) (v : UInt8)
    (hdisj : i < off ∨ off + 4 ≤ i) :
    readU32LE (b.set! i v) off = readU32LE b off := by
  unfold readU32LE
  repeat rw [byteArray_get!_set!_ne_pb b i _ v (by omega)]

private theorem byteArray_ext_eq {a b : ByteArray} (hsz : a.size = b.size)
    (hget : ∀ i < a.size, a.get! i = b.get! i) : a = b := by
  cases a with
  | mk da =>
    cases b with
    | mk db =>
      congr 1
      apply Array.ext
      · exact hsz
      · intro i hi1 hi2
        have h1 : da[i]'hi1 = da[i]! := (getElem!_pos da i hi1).symm
        have h2 : db[i]'hi2 = db[i]! := (getElem!_pos db i hi2).symm
        rw [h1, h2]; exact hget i hi1

private theorem u8_toUInt32_lsb_dce (x : UInt8) (k : Nat) :
    x.toUInt32.toBitVec.getLsbD k = (decide (k < 8) && x.toBitVec.getLsbD k) := by
  have h : x.toUInt32.toBitVec = x.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
    have hx : x.toNat < 256 := x.toBitVec.isLt
    change x.toUInt32.toNat = x.toNat % 2 ^ 32
    rw [UInt8.toNat_toUInt32]; exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [h, BitVec.getLsbD_setWidth]
  by_cases hk : k < 8
  · simp [hk, show k < 32 by omega]
  · simp [hk, BitVec.getLsbD_of_ge x.toBitVec k (by omega)]

private theorem u32_shl_lsb_dce (x s : UInt32) (hs : s.toNat < 32) (k : Nat) (hk : k < 32) :
    (x <<< s).toBitVec.getLsbD k = (decide (s.toNat ≤ k) && x.toBitVec.getLsbD (k - s.toNat)) := by
  have hm : (s.toBitVec % 32#32).toNat = s.toNat := by
    rw [BitVec.toNat_umod]; change s.toNat % 32 = s.toNat; exact Nat.mod_eq_of_lt hs
  rw [UInt32.toBitVec_shiftLeft]
  change (x.toBitVec <<< (s.toBitVec % 32#32).toNat).getLsbD k = _
  rw [hm, BitVec.getLsbD_shiftLeft]
  by_cases hlt : k < s.toNat
  · simp [hk, hlt, show ¬ (s.toNat ≤ k) by omega]
  · simp [hk, hlt, show s.toNat ≤ k by omega]

private theorem u32_toUInt64_lsb_dce (x : UInt32) (k : Nat) :
    x.toUInt64.toBitVec.getLsbD k = (decide (k < 32) && x.toBitVec.getLsbD k) := by
  have h : x.toUInt64.toBitVec = x.toBitVec.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
    have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
    change x.toUInt64.toNat = x.toNat % 2 ^ 64
    rw [UInt32.toNat_toUInt64]; exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [h, BitVec.getLsbD_setWidth]
  by_cases hk : k < 32
  · simp [hk, show k < 64 by omega]
  · simp [hk, BitVec.getLsbD_of_ge x.toBitVec k (by omega)]

private theorem u64_shl32_lsb_dce (x : UInt64) (k : Nat) (hk : k < 64) :
    (x <<< 32).toBitVec.getLsbD k = (decide (32 ≤ k) && x.toBitVec.getLsbD (k - 32)) := by
  have hm : ((32 : UInt64).toBitVec % 64#64).toNat = 32 := by decide
  rw [UInt64.toBitVec_shiftLeft]
  change (x.toBitVec <<< ((32 : UInt64).toBitVec % 64#64).toNat).getLsbD k = _
  rw [hm, BitVec.getLsbD_shiftLeft]
  by_cases hlt : k < 32
  · simp [hk, hlt, show ¬ (32 ≤ k) by omega]
  · simp [hk, hlt, show 32 ≤ k by omega]

private theorem readU32LE_lsb_dce (b : ByteArray) (off k : Nat) (hk : k < 32) :
    (readU32LE b off).toBitVec.getLsbD k =
      if k < 8 then (b.get! off).toBitVec.getLsbD k
      else if k < 16 then (b.get! (off + 1)).toBitVec.getLsbD (k - 8)
      else if k < 24 then (b.get! (off + 2)).toBitVec.getLsbD (k - 16)
      else (b.get! (off + 3)).toBitVec.getLsbD (k - 24) := by
  unfold readU32LE
  simp only [UInt32.toBitVec_or, BitVec.getLsbD_or]
  rw [u32_shl_lsb_dce _ 8 (by decide) k hk,
      u32_shl_lsb_dce _ 16 (by decide) k hk,
      u32_shl_lsb_dce _ 24 (by decide) k hk,
      u8_toUInt32_lsb_dce, u8_toUInt32_lsb_dce, u8_toUInt32_lsb_dce, u8_toUInt32_lsb_dce]
  have h8 : (8 : UInt32).toNat = 8 := rfl
  have h16 : (16 : UInt32).toNat = 16 := rfl
  have h24 : (24 : UInt32).toNat = 24 := rfl
  simp only [h8, h16, h24]
  by_cases h1 : k < 8
  · simp [h1, show ¬ (8 ≤ k) by omega, show ¬ (16 ≤ k) by omega, show ¬ (24 ≤ k) by omega]
  · by_cases h2 : k < 16
    · simp [h1, h2, show 8 ≤ k by omega, show k - 8 < 8 by omega,
            show ¬ (16 ≤ k) by omega, show ¬ (24 ≤ k) by omega]
    · by_cases h3 : k < 24
      · simp [h1, h2, h3, show ¬ (k - 8 < 8) by omega, show 16 ≤ k by omega,
              show k - 16 < 8 by omega, show ¬ (24 ≤ k) by omega]
      · simp [h1, h2, h3, show ¬ (k - 8 < 8) by omega, show ¬ (k - 16 < 8) by omega,
              show 24 ≤ k by omega, show k - 24 < 8 by omega]

private theorem readU64LE_eq_bytes_dce {a b : ByteArray} {off : Nat}
    (h : readU64LE a off = readU64LE b off) :
    ∀ d < 8, a.get! (off + d) = b.get! (off + d) := by
  have h32 : ∀ (x y : ByteArray) (p : Nat), readU32LE x p = readU32LE y p →
      ∀ d < 4, x.get! (p + d) = y.get! (p + d) := fun x y p heq d hd => by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    have h1 := congrArg (fun u : UInt32 => u.toBitVec.getLsbD (8 * d + bit)) heq
    rw [readU32LE_lsb_dce x p (8 * d + bit) (by omega),
        readU32LE_lsb_dce y p (8 * d + bit) (by omega)] at h1
    have hd4 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hd4 with rfl | rfl | rfl | rfl
    · simpa [show bit < 8 by omega] using h1
    · simpa [show ¬ (8 + bit < 8) by omega, show 8 + bit < 16 by omega, show 8 + bit - 8 = bit by omega] using h1
    · simpa [show ¬ (16 + bit < 8) by omega, show ¬ (16 + bit < 16) by omega,
             show 16 + bit < 24 by omega, show 16 + bit - 16 = bit by omega] using h1
    · simpa [show ¬ (24 + bit < 8) by omega, show ¬ (24 + bit < 16) by omega,
             show ¬ (24 + bit < 24) by omega, show 24 + bit - 24 = bit by omega] using h1
  have hlo : readU32LE a off = readU32LE b off := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro k hk
    have h1 := congrArg (fun u : UInt64 => u.toBitVec.getLsbD k) h
    unfold readU64LE at h1
    simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, u64_shl32_lsb_dce _ k (by omega),
               u32_toUInt64_lsb_dce] at h1
    simpa [hk, show ¬ (32 ≤ k) by omega] using h1
  have hhi : readU32LE a (off + 4) = readU32LE b (off + 4) := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro k hk
    have h1 := congrArg (fun u : UInt64 => u.toBitVec.getLsbD (32 + k)) h
    unfold readU64LE at h1
    simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, u64_shl32_lsb_dce _ (32 + k) (by omega),
               u32_toUInt64_lsb_dce] at h1
    simpa [show ¬ (32 + k < 32) by omega, show 32 ≤ 32 + k by omega,
           show 32 + k - 32 = k by omega, hk] using h1
  intro d hd
  by_cases hlt4 : d < 4
  · exact h32 a b off hlo d hlt4
  · have hadd : off + 4 + (d - 4) = off + d := by omega
    have := h32 a b (off + 4) hhi (d - 4) (by omega)
    rwa [hadd] at this

/-- Writing back the exact `readU64LE b off` already in `b` is a literal identity (`= b`). -/
theorem writeBytesLE_b8_readU64LE_self (b : ByteArray) (off : Nat) (h : off + 8 ≤ b.size) :
    writeBytesLE b off .b8 (readU64LE b off) = b := by
  apply byteArray_ext_eq (writeBytesLE_size b off .b8 _)
  intro i hi
  rw [writeBytesLE_size] at hi
  by_cases hin : off ≤ i ∧ i < off + 8
  · have hru : readU64LE (writeBytesLE b off .b8 (readU64LE b off)) off = readU64LE b off :=
      readU64LE_writeU64LE_self b off (readU64LE b off) h
    have hb := readU64LE_eq_bytes_dce hru (i - off) (by omega)
    rwa [show off + (i - off) = i by omega] at hb
  · exact writeBytesLE_get!_out b off i .b8 (readU64LE b off) (by
      have h8 : MemWidth.b8.bytes.toNat = 8 := rfl; omega)

private theorem offsetOf_le_size_dce {r : MemRegion} {vaddr len : UInt64} {off : Nat}
    (h : r.offsetOf vaddr len = some off) : off + len.toNat ≤ r.data.size := by
  unfold MemRegion.offsetOf at h
  split at h
  · dsimp only at h; split at h
    · injection h with h; subst h; assumption
    · cases h
  · cases h

private theorem offsetOfGapped_le_size_dce {r : MemRegion} {frameSz : Nat} {vaddr len : UInt64}
    {off : Nat} (h : r.offsetOfGapped frameSz vaddr len = some off) :
    off + len.toNat ≤ r.data.size := by
  unfold MemRegion.offsetOfGapped at h
  split at h
  · exact offsetOf_le_size_dce h
  · split at h
    · dsimp only at h; split at h
      · cases h
      · split at h
        · injection h with h; subst h; assumption
        · cases h
    · cases h

private theorem array_set!_self_eq {α : Type} [Inhabited α] (a : Array α) (idx : Nat)
    (h : idx < a.size) : a.set! idx a[idx]! = a := by
  apply Array.ext
  · simp
  · intro i hi1 hi2
    have h1 : (a.set! idx a[idx]!)[i]'hi1 = (a.set! idx a[idx]!)[i]! := (getElem!_pos _ i hi1).symm
    have h2 : a[i]'hi2 = a[i]! := (getElem!_pos _ i hi2).symm
    rw [h1, h2]
    by_cases he : idx = i
    · subst he; exact getElem_bang_set_bang_self a idx a[idx]! h
    · exact getElem_bang_set_bang_ne a idx i a[idx]! he

private theorem storeExtRegions_b8_eq_self (exts : Array MemRegion) (addr val : UInt64)
    (hwr : ∃ e0, storeExtRegions exts .b8 addr 0 = some e0)
    (hld : loadExtRegions exts .b8 addr = some val) :
    storeExtRegions exts .b8 addr val = some exts := by
  obtain ⟨e0, hwr⟩ := hwr
  unfold storeExtRegions at hwr ⊢
  unfold loadExtRegions at hld
  split at hwr; · cases hwr
  rename_i hne
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hld ⊢
  cases hf : findExtRegionIdx exts addr MemWidth.b8.bytes with
  | none => rw [hf] at hwr; cases hwr
  | some p =>
    rcases p with ⟨idx, off⟩
    simp only [hf] at hwr hld ⊢
    split at hwr
    · rename_i hwrit
      simp only [hwrit, ↓reduceIte]
      have hval := Option.some.inj hld
      subst hval
      have hfb := findExtRegionIdx_bounds hf
      have hle := offsetOf_le_size_dce hfb.2.1
      have h8 : MemWidth.b8.bytes.toNat = 8 := rfl
      have hdata : writeBytesLE exts[idx]!.data off .b8 (readU64LE exts[idx]!.data off) =
          exts[idx]!.data := writeBytesLE_b8_readU64LE_self exts[idx]!.data off (by omega)
      rw [hdata]
      have hrEq : ({ vaddr := exts[idx]!.vaddr, data := exts[idx]!.data, writable := true } : MemRegion) = exts[idx]! := by
        rw [← hwrit]
      rw [hrEq, array_set!_self_eq exts idx hfb.1]
    · cases hwr

/-- **Writable + Matching-Value Store Identity (`guestMem_storeWithCfg_b8_eq_self_of_writable_load`):**
    If `addr` is writable at width `.b8` and `loadWithCfg cfg .b8 addr = some val`, then
    `storeWithCfg cfg .b8 addr val = some m` identically for EVERY `AgaveConfig`! -/
theorem guestMem_storeWithCfg_b8_eq_self_of_writable_load (cfg : AgaveConfig) (m : GuestMem)
    (addr val : UInt64)
    (hwr : ∃ m0, m.storeWithCfg cfg .b8 addr 0 = some m0)
    (hld : m.loadWithCfg cfg .b8 addr = some val) :
    m.storeWithCfg cfg .b8 addr val = some m := by
  obtain ⟨m0, hwr⟩ := hwr
  have h8 : MemWidth.b8.bytes.toNat = 8 := rfl
  unfold GuestMem.storeWithCfg at hwr ⊢
  unfold GuestMem.loadWithCfg at hld
  cases hgap : cfg.enableStackFrameGaps with
  | false =>
    simp only [hgap, Bool.not_false, ↓reduceIte] at hwr hld ⊢
    unfold GuestMem.store at hwr ⊢; unfold GuestMem.load at hld
    cases hs : m.stack.offsetOf addr MemWidth.b8.bytes with
    | some off =>
      simp only [hs] at hwr hld ⊢
      split at hwr
      · rename_i hwrit
        simp only [hwrit, ↓reduceIte]
        have hval := Option.some.inj hld; subst hval
        have hle := offsetOf_le_size_dce hs
        rw [writeBytesLE_b8_readU64LE_self m.stack.data off (by omega)]
        congr 1; rw [← hwrit]
      · cases hwr
    | none =>
      simp only [hs] at hwr hld ⊢
      cases hi : m.input.offsetOf addr MemWidth.b8.bytes with
      | some off =>
        simp only [hi] at hwr hld ⊢
        split at hwr
        · rename_i hwrit
          simp only [hwrit, ↓reduceIte]
          have hval := Option.some.inj hld; subst hval
          have hle := offsetOf_le_size_dce hi
          rw [writeBytesLE_b8_readU64LE_self m.input.data off (by omega)]
          congr 1; rw [← hwrit]
        · cases hwr
      | none =>
        simp only [hi] at hwr hld ⊢
        cases hh : m.heap.offsetOf addr MemWidth.b8.bytes with
        | some off =>
          simp only [hh] at hwr hld ⊢
          split at hwr
          · rename_i hwrit
            simp only [hwrit, ↓reduceIte]
            have hval := Option.some.inj hld; subst hval
            have hle := offsetOf_le_size_dce hh
            rw [writeBytesLE_b8_readU64LE_self m.heap.data off (by omega)]
            congr 1; rw [← hwrit]
          · cases hwr
        | none =>
          simp only [hh] at hwr hld ⊢
          split at hwr; · cases hwr
          rename_i hne
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hld ⊢
          cases hro : m.rodata.offsetOf addr MemWidth.b8.bytes with
          | some _ => simp only [hro] at hwr; cases hwr
          | none =>
            simp only [hro] at hwr hld ⊢
            cases hex : storeExtRegions m.extRegions .b8 addr 0 with
            | none => simp only [hex] at hwr; cases hwr
            | some e0 =>
              have hse := storeExtRegions_b8_eq_self m.extRegions addr val ⟨e0, hex⟩ hld
              rw [hse]
  | true =>
    simp only [hgap, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hwr hld ⊢
    cases hs : m.stack.offsetOfGapped cfg.stackFrameSize addr MemWidth.b8.bytes with
    | some off =>
      simp only [hs] at hwr hld ⊢
      split at hwr
      · rename_i hwrit
        simp only [hwrit, ↓reduceIte]
        have hval := Option.some.inj hld; subst hval
        have hle := offsetOfGapped_le_size_dce hs
        rw [writeBytesLE_b8_readU64LE_self m.stack.data off (by omega)]
        congr 1; rw [← hwrit]
      · cases hwr
    | none =>
      simp only [hs] at hwr hld ⊢
      split at hwr; · cases hwr
      rename_i hnogap
      simp only [hnogap, Bool.false_eq_true, ↓reduceIte] at hld ⊢
      cases hi : m.input.offsetOf addr MemWidth.b8.bytes with
      | some off =>
        simp only [hi] at hwr hld ⊢
        split at hwr
        · rename_i hwrit
          simp only [hwrit, ↓reduceIte]
          have hval := Option.some.inj hld; subst hval
          have hle := offsetOf_le_size_dce hi
          rw [writeBytesLE_b8_readU64LE_self m.input.data off (by omega)]
          congr 1; rw [← hwrit]
        · cases hwr
      | none =>
        simp only [hi] at hwr hld ⊢
        cases hh : m.heap.offsetOf addr MemWidth.b8.bytes with
        | some off =>
          simp only [hh] at hwr hld ⊢
          split at hwr
          · rename_i hwrit
            simp only [hwrit, ↓reduceIte]
            have hval := Option.some.inj hld; subst hval
            have hle := offsetOf_le_size_dce hh
            rw [writeBytesLE_b8_readU64LE_self m.heap.data off (by omega)]
            congr 1; rw [← hwrit]
          · cases hwr
        | none =>
          simp only [hh] at hwr hld ⊢
          split at hwr; · cases hwr
          rename_i hne
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hld ⊢
          cases hro : m.rodata.offsetOf addr MemWidth.b8.bytes with
          | some _ => simp only [hro] at hwr; cases hwr
          | none =>
            simp only [hro] at hwr hld ⊢
            cases hex : storeExtRegions m.extRegions .b8 addr 0 with
            | none => simp only [hex] at hwr; cases hwr
            | some e0 =>
              have hse := storeExtRegions_b8_eq_self m.extRegions addr val ⟨e0, hex⟩ hld
              rw [hse]

private theorem offsetOfGapped_congr_layout {r1 r2 : MemRegion} {frameSz : Nat} {vaddr len : UInt64}
    (hv : r1.vaddr = r2.vaddr) (hsz : r1.data.size = r2.data.size) :
    r1.offsetOfGapped frameSz vaddr len = r2.offsetOfGapped frameSz vaddr len := by
  unfold MemRegion.offsetOfGapped
  rw [memRegion_offsetOf_congr_layout hv hsz, hv, hsz]

private theorem isStackGapFault_congr_layout {r1 r2 : MemRegion} {cfg : AgaveConfig} {vaddr len : UInt64}
    (hv : r1.vaddr = r2.vaddr) (hsz : r1.data.size = r2.data.size) :
    r1.isStackGapFault cfg vaddr len = r2.isStackGapFault cfg vaddr len := by
  unfold MemRegion.isStackGapFault; rw [hv, hsz]

/-- Writability at `addr` depends ONLY on `ExtMemLayoutEq` (and is independent of the stored value),
    so any succeeding store preserves writability! -/
theorem guestMem_storeWithCfg_writable_of_layout (cfg : AgaveConfig) {m m' : GuestMem}
    (hlay : ExtMemLayoutEq m m') (addr v1 v2 : UInt64)
    (hwr : ∃ m0, m.storeWithCfg cfg .b8 addr v1 = some m0) :
    ∃ m0', m'.storeWithCfg cfg .b8 addr v2 = some m0' := by
  obtain ⟨⟨s1, s2, s3, i1, i2, i3, h1, h2, h3, r1, r2, _⟩, hext⟩ := hlay
  obtain ⟨m0, hwr⟩ := hwr
  have hextStore :
      (∃ e0, storeExtRegions m.extRegions .b8 addr v1 = some e0) →
      ∃ e0', storeExtRegions m'.extRegions .b8 addr v2 = some e0' := fun ⟨e0, he⟩ => by
    unfold storeExtRegions at he ⊢
    have hemp : m.extRegions.isEmpty = m'.extRegions.isEmpty := by simp [Array.isEmpty, hext.1]
    rw [← hemp]
    split at he; · cases he
    rename_i hne; simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [← findExtRegionIdx_congr_layout hext addr MemWidth.b8.bytes]
    cases hf : findExtRegionIdx m.extRegions addr MemWidth.b8.bytes with
    | none => simp only [hf] at he; cases he
    | some p =>
      rcases p with ⟨idx, off⟩
      simp only [hf] at he ⊢
      have hfb := findExtRegionIdx_bounds hf
      have hi1 : idx < m.extRegions.size := hfb.1
      have hi2 : idx < m'.extRegions.size := hext.1 ▸ hi1
      have hwrEq : m.extRegions[idx]!.writable = m'.extRegions[idx]!.writable := by
        rw [getElem!_pos _ idx hi1, getElem!_pos _ idx hi2]; exact (hext.2 idx hi1 hi2).2.2
      rw [← hwrEq]
      split at he
      · rename_i hwrit; simp only [hwrit, ↓reduceIte]; exact ⟨_, rfl⟩
      · cases he
  unfold GuestMem.storeWithCfg at hwr ⊢
  cases hgap : cfg.enableStackFrameGaps with
  | false =>
    simp only [hgap, Bool.not_false, ↓reduceIte] at hwr ⊢
    unfold GuestMem.store at hwr ⊢; dsimp only at hwr ⊢
    rw [← memRegion_offsetOf_congr_layout s1 s2, ← s3,
        ← memRegion_offsetOf_congr_layout i1 i2, ← i3,
        ← memRegion_offsetOf_congr_layout h1 h2, ← h3,
        ← memRegion_offsetOf_congr_layout r1 r2]
    cases hs : m.stack.offsetOf addr MemWidth.b8.bytes with
    | some _ =>
      simp only [hs] at hwr ⊢
      split at hwr
      · rename_i hwrit; simp only [hwrit, ↓reduceIte]; exact ⟨_, rfl⟩
      · cases hwr
    | none =>
      simp only [hs] at hwr ⊢
      cases hi : m.input.offsetOf addr MemWidth.b8.bytes with
      | some _ =>
        simp only [hi] at hwr ⊢
        split at hwr
        · rename_i hwrit; simp only [hwrit, ↓reduceIte]; exact ⟨_, rfl⟩
        · cases hwr
      | none =>
        simp only [hi] at hwr ⊢
        cases hh : m.heap.offsetOf addr MemWidth.b8.bytes with
        | some _ =>
          simp only [hh] at hwr ⊢
          split at hwr
          · rename_i hwrit; simp only [hwrit, ↓reduceIte]; exact ⟨_, rfl⟩
          · cases hwr
        | none =>
          simp only [hh] at hwr ⊢
          have hemp : m.extRegions.isEmpty = m'.extRegions.isEmpty := by simp [Array.isEmpty, hext.1]
          rw [← hemp]
          split at hwr; · cases hwr
          rename_i hne; simp only [hne, Bool.false_eq_true, ↓reduceIte]
          cases hro : m.rodata.offsetOf addr MemWidth.b8.bytes with
          | some _ => simp only [hro] at hwr; cases hwr
          | none =>
            simp only [hro] at hwr ⊢
            cases hex : storeExtRegions m.extRegions .b8 addr v1 with
            | none => simp only [hex] at hwr; cases hwr
            | some e0 =>
              obtain ⟨e0', he'⟩ := hextStore ⟨e0, hex⟩
              simp only [he']; exact ⟨_, rfl⟩
  | true =>
    simp only [hgap, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hwr ⊢
    rw [← offsetOfGapped_congr_layout s1 s2, ← s3,
        ← isStackGapFault_congr_layout s1 s2,
        ← memRegion_offsetOf_congr_layout i1 i2, ← i3,
        ← memRegion_offsetOf_congr_layout h1 h2, ← h3,
        ← memRegion_offsetOf_congr_layout r1 r2]
    cases hs : m.stack.offsetOfGapped cfg.stackFrameSize addr MemWidth.b8.bytes with
    | some _ =>
      simp only [hs] at hwr ⊢
      split at hwr
      · rename_i hwrit; simp only [hwrit, ↓reduceIte]; exact ⟨_, rfl⟩
      · cases hwr
    | none =>
      simp only [hs] at hwr ⊢
      split at hwr; · cases hwr
      rename_i hnogap; simp only [hnogap, Bool.false_eq_true, ↓reduceIte]
      cases hi : m.input.offsetOf addr MemWidth.b8.bytes with
      | some _ =>
        simp only [hi] at hwr ⊢
        split at hwr
        · rename_i hwrit; simp only [hwrit, ↓reduceIte]; exact ⟨_, rfl⟩
        · cases hwr
      | none =>
        simp only [hi] at hwr ⊢
        cases hh : m.heap.offsetOf addr MemWidth.b8.bytes with
        | some _ =>
          simp only [hh] at hwr ⊢
          split at hwr
          · rename_i hwrit; simp only [hwrit, ↓reduceIte]; exact ⟨_, rfl⟩
          · cases hwr
        | none =>
          simp only [hh] at hwr ⊢
          have hemp : m.extRegions.isEmpty = m'.extRegions.isEmpty := by simp [Array.isEmpty, hext.1]
          rw [← hemp]
          split at hwr; · cases hwr
          rename_i hne; simp only [hne, Bool.false_eq_true, ↓reduceIte]
          cases hro : m.rodata.offsetOf addr MemWidth.b8.bytes with
          | some _ => simp only [hro] at hwr; cases hwr
          | none =>
            simp only [hro] at hwr ⊢
            cases hex : storeExtRegions m.extRegions .b8 addr v1 with
            | none => simp only [hex] at hwr; cases hwr
            | some e0 =>
              obtain ⟨e0', he'⟩ := hextStore ⟨e0, hex⟩
              simp only [he']; exact ⟨_, rfl⟩

/-- **Universal 8-Byte Store Idempotence (`guestMem_storeWithCfg_b8_idempotent`):**
    After any succeeding `.b8` store `m.storeWithCfg cfg .b8 addr val = some m'`,
    re-storing the exact same value at `addr` succeeds with `some m'` identically! -/
theorem guestMem_storeWithCfg_b8_idempotent (cfg : AgaveConfig) {m m' : GuestMem}
    (addr val : UInt64) (h : m.storeWithCfg cfg .b8 addr val = some m') :
    m'.storeWithCfg cfg .b8 addr val = some m' :=
  guestMem_storeWithCfg_b8_eq_self_of_writable_load cfg m' addr val
    (guestMem_storeWithCfg_writable_of_layout cfg (extMemLayoutEq_guestMem_storeWithCfg h) addr val 0 ⟨m', h⟩)
    (guestMem_loadWithCfg_storeWithCfg_b8_self cfg m m' addr val h)

/-- **Universal Disjoint-`r10` Store-Idempotence Preservation (`guestMem_storeWithCfg_b8_disjoint_r10`):**
    Any non-overlapping `r10`-relative store preserves an existing writable same-value `.b8` slot! -/
theorem guestMem_storeWithCfg_b8_disjoint_r10 (cfg : AgaveConfig)
    {m m' : GuestMem} (r10 : UInt64) (off1 off2 : Int16) (w : MemWidth) (val v1 : UInt64)
    (hself : m.storeWithCfg cfg .b8 (r10 + sextInt64 off1.toInt) v1 = some m)
    (hstore : m.storeWithCfg cfg w (r10 + sextInt64 off2.toInt) val = some m')
    (hdisj : off1.toInt + 8 ≤ off2.toInt ∨ off2.toInt + (w.bytes.toNat : Int) ≤ off1.toInt) :
    m'.storeWithCfg cfg .b8 (r10 + sextInt64 off1.toInt) v1 = some m' :=
  guestMem_storeWithCfg_b8_eq_self_of_writable_load cfg m' _ v1
    (guestMem_storeWithCfg_writable_of_layout cfg (extMemLayoutEq_guestMem_storeWithCfg hstore) _ v1 0 ⟨m, hself⟩)
    (guestMem_loadWithCfg_storeWithCfg_b8_disjoint_r10 cfg m m' r10 off1 off2 w val v1
      (guestMem_loadWithCfg_storeWithCfg_b8_self cfg m m _ v1 hself) hstore hdisj)

/-! ## 2. `deadDefElimPass` (`FastLiveness`-Accelerated `LiveRel` Pure-Def DCE → `.nop 1`) -/

/-- Non-trapping 64-bit ALU op check (returns `some _` unconditionally in `evalAlu64`). -/
@[inline] def isPureAlu64Op : AluOp → Bool
  | .div | .mod | .sdiv | .smod => false
  | _ => true

/-- Non-trapping 32-bit ALU op check (returns `some _` unconditionally in `evalAlu32`). -/
@[inline] def isPureAlu32Op : AluOp → Bool
  | .div | .mod | .sdiv | .smod | .uhmul | .shmul | .hor64 => false
  | _ => true

/-- Extract `dst < 10` for any 1-slot pure non-trapping register-defining op (`0xFF` otherwise). -/
@[inline] def pureDefDst (op : IrOpView) : UInt8 :=
  match op with
  | .alu64Imm aop dst _ | .alu64Reg aop dst _ =>
    if isPureAlu64Op aop && dst.toNat < 10 then dst else 0xFF
  | .alu32Imm aop dst _ | .alu32Reg aop dst _ =>
    if isPureAlu32Op aop && dst.toNat < 10 then dst else 0xFF
  | .endian _ dst =>
    if dst.toNat < 10 then dst else 0xFF
  | _ => 0xFF

private theorem evalAlu64_pure_isSome (ver : Version) (aop : AluOp) (isImm : Bool) (a b : UInt64)
    (hp : isPureAlu64Op aop = true) : ∃ v, evalAlu64 ver aop isImm a b = some v := by
  cases aop with
  | div | mod | sdiv | smod => simp [isPureAlu64Op] at hp
  | sub => unfold evalAlu64; dsimp only; split <;> exact ⟨_, rfl⟩
  | _ => unfold evalAlu64; dsimp only; exact ⟨_, rfl⟩

private theorem evalAlu32_pure_isSome (ver : Version) (aop : AluOp) (isImm : Bool) (a b : UInt64)
    (hp : isPureAlu32Op aop = true) : ∃ v, evalAlu32 ver aop isImm a b = some v := by
  cases aop with
  | div | mod | sdiv | smod | uhmul | shmul | hor64 => simp [isPureAlu32Op] at hp
  | mul => unfold evalAlu32; dsimp only; split <;> exact ⟨_, rfl⟩
  | mov => unfold evalAlu32; dsimp only; split <;> exact ⟨_, rfl⟩
  | _ => unfold evalAlu32; dsimp only; exact ⟨_, rfl⟩

/-! ### Liveness that asks who reads the result

An operand of a pure definition is needed only if the definition's own result is. One solution of these equations finds every definition that
becomes dead once another one is gone, and it is also the ordinary liveness of the program that is left (`strongLive_eq`). -/

open FastLiveness

/-- What must be live in front of slot `pc`. -/
@[inline] def strongReq (p : PackedIrProg) (exitMask : UInt16) (s : LVarU16Slab) (pc : Nat) : UInt16 :=
  let d := pureDefDst (p.getSlot pc)
  if d.toNat < 10 && (s.get (pc + 1) &&& regBit d) == 0 then s.get (pc + 1) else fastSlotLiveReq p exitMask s pc

/-- Fuse the dead-definition test with the liveness transfer. A single
    dispatch suffices for both. Only direct calls need the high word. -/
@[inline] private def demand (use kill out : UInt16) : UInt16 :=
  (use ||| (out &&& ~~~kill)) &&& allRegsMask

@[inline] private def defDemand (op : IrOpView) (exitMask out : UInt16) : UInt16 :=
  let d := pureDefDst op
  if d.toNat < 10 && (out &&& regBit d) == 0 then out
  else
    let (u, k) := liveSlotUseDef exitMask op
    demand u k out

open IrOpView in
private def strongReqPacked (p : PackedIrProg) (exitMask : UInt16) (s : LVarU16Slab) (pc : Nat) : UInt16 :=
  let (lo, hi) := p.getSlotRaw pc
  let dst := byte2 lo
  let src := byte3 lo
  match byte0 lo with
  | 0 => demand 0 allRegsMask 0
  | 1 => defDemand (.alu64Imm (aluOpOfU8 (byte1 lo)) dst 0) exitMask (s.get (pc + 1))
  | 2 => defDemand (.alu64Reg (aluOpOfU8 (byte1 lo)) dst src) exitMask (s.get (pc + 1))
  | 3 => defDemand (.alu32Imm (aluOpOfU8 (byte1 lo)) dst 0) exitMask (s.get (pc + 1))
  | 4 => defDemand (.alu32Reg (aluOpOfU8 (byte1 lo)) dst src) exitMask (s.get (pc + 1))
  | 5 => defDemand (.endian (endianOfU8 (byte1 lo)) dst) exitMask (s.get (pc + 1))
  | 6 => demand 0 (Ir.regBit dst) (s.get (pc + 2))
  | 7 | 25 => demand (Ir.regBit src) (Ir.regBit dst) (s.get (pc + 1))
  | 8 | 26 => demand (Ir.regBit dst ||| Ir.regBit src) 0 (s.get (pc + 1))
  | 9 | 24 | 27 => demand (Ir.regBit dst) 0 (s.get (pc + 1))
  | 10 => demand 0 0 (s.get (jumpTargetPc pc (Int16.ofUInt16 (half2 lo))))
  | 11 | 13 => demand (Ir.regBit dst) 0 (s.get (jumpTargetPc pc (Int16.ofUInt16 (half2 lo))) ||| s.get (pc + 1))
  | 12 | 14 => demand (Ir.regBit dst ||| Ir.regBit src) 0
      (s.get (jumpTargetPc pc (Int16.ofUInt16 (half2 lo))) ||| s.get (pc + 1))
  | 15 => demand calleeSavedMask 0 (s.get (word0 hi).toNat)
  | 18 => demand exitMask allRegsMask 0
  | 19 => demand 0 0 (s.get (pc + 1))
  | 20 => demand (Ir.regBit 10) (Ir.regBit 10) (s.get (pc + 1))
  | 21 => demand (Ir.regBit 10) (Ir.regBit dst) (s.get (pc + 1))
  | 22 => demand (Ir.regBit 10 ||| Ir.regBit dst) 0 (s.get (pc + 1))
  | 23 => demand (Ir.regBit 10) 0 (s.get (pc + 1))
  | _ => demand allRegsMask 0 allRegsMask

@[csimp] private theorem strongReq_eq_packed : strongReq = strongReqPacked := by
  funext p m s pc
  unfold strongReq fastSlotLiveReq strongReqPacked PackedIrProg.getSlot
  cases p.getSlotRaw pc with
  | mk lo hi =>
    dsimp only
    unfold IrOpView.decodeSlot
    generalize IrOpView.byte0 lo = tag
    split <;> try rfl
    simp [pureDefDst, liveSlotUseDef]
    decide

#trjitt_verify_axioms strongReq_eq_packed

private theorem get_mask (s : LVarU16Slab) (v : Nat) : s.get v &&& lvarMask11 = s.get v := by
  unfold LVarU16Slab.get
  split
  · exact and_allRegsMask_idem _
  · rfl

private theorem strongReq_mask (p : PackedIrProg) (m : UInt16) (s : LVarU16Slab) (pc : Nat) : strongReq p m s pc &&& lvarMask11 = strongReq p m s pc := by
  unfold strongReq
  dsimp only
  split
  · exact get_mask s _
  · exact fastSlotLiveReq_mask11 p m s pc

private theorem pure_succ {p : PackedIrProg} {pc : Nat} (h : (pureDefDst (p.getSlot pc)).toNat < 10) : slotSucc0 p pc = pc + 1 := by
  unfold slotSucc0
  generalize p.getSlot pc = op at h ⊢
  cases op <;> first | rfl | (exfalso; revert h; simp [pureDefDst])

/-- The ordinary equation of a pure definition: its operands, and what is live behind it but for its result. -/
private theorem pure_req {p : PackedIrProg} {pc : Nat} (m : UInt16) (h : (pureDefDst (p.getSlot pc)).toNat < 10) :
    ∃ u : UInt16, ∀ s : LVarU16Slab, fastSlotLiveReq p m s pc = (u ||| (s.get (pc + 1) &&& ~~~regBit (pureDefDst (p.getSlot pc)))) &&& allRegsMask := by
  have name {c : Bool} {d : Reg} (h : (if c then d else 0xFF).toNat < 10) : (if c then d else 0xFF) = d := by
    cases c
    · exact absurd (show (0xFF : UInt8).toNat < 10 from h) (by decide)
    · rfl
  refine ⟨(liveSlotUseDef m (p.getSlot pc)).1, fun s => ?_⟩
  unfold fastSlotLiveReq
  generalize p.getSlot pc = op at h ⊢
  cases op with
  | alu64Imm a d i =>
    rw [show pureDefDst (.alu64Imm a d i) = d from name h]
    simp only [liveSlotUseDef, IrOpView.slotSpan]; split <;> rfl
  | alu32Imm a d i =>
    rw [show pureDefDst (.alu32Imm a d i) = d from name h]
    simp only [liveSlotUseDef, IrOpView.slotSpan]; split <;> rfl
  | alu64Reg a d i =>
    rw [show pureDefDst (.alu64Reg a d i) = d from name h]
    simp only [liveSlotUseDef, IrOpView.slotSpan]; split
    · rfl
    · split <;> rfl
  | alu32Reg a d i =>
    rw [show pureDefDst (.alu32Reg a d i) = d from name h]
    simp only [liveSlotUseDef, IrOpView.slotSpan]; split
    · rfl
    · split <;> rfl
  | endian k d =>
    by_cases hd : d.toNat < 10
    · rw [show pureDefDst (.endian k d) = d by simp only [pureDefDst, hd, ↓reduceIte]]; rfl
    · simp only [pureDefDst, hd, ↓reduceIte] at h; exact absurd h (by decide)
  | _ => exact absurd h (by simp [pureDefDst])

/-- A set without `d` survives a definition of `d`. -/
private theorem sub_req {u o o' d : UInt16} (ho : o &&& lvarMask11 = o) (hs : maskSub16 o o') (hd : o &&& d = 0) :
    maskSub16 o ((u ||| (o' &&& ~~~d)) &&& allRegsMask) := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 := congrArg (fun x : UInt16 => x.toBitVec.getLsbD i) ho
  have h2 := congrArg (fun x : UInt16 => x.toBitVec.getLsbD i) hs
  have h3 := congrArg (fun x : UInt16 => x.toBitVec.getLsbD i) hd
  rw [show allRegsMask = lvarMask11 from rfl]
  generalize lvarMask11 = k at h1 ⊢
  simp only [UInt16.toBitVec_and, UInt16.toBitVec_or, UInt16.toBitVec_not, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and] at h1 h2 h3 ⊢
  cases ho : o.toBitVec.getLsbD i
  · rfl
  · rw [ho] at h1 h2 h3
    have h3 : d.toBitVec.getLsbD i = false := by simpa using h3
    simp only [Bool.true_and] at h1 h2
    simp [h1, h2, h3]

private theorem dead_mono {o o' d : UInt16} (hs : maskSub16 o o') (hd : o' &&& d = 0) : o &&& d = 0 := by
  unfold maskSub16 at hs
  rw [← hs, UInt16.and_assoc, hd, UInt16.and_zero]

private theorem strongReq_local (p : PackedIrProg) (hn : p.numSlots < 2 ^ 31) (m : UInt16) : ReqLocal (dependencies p) (strongReq p m) := by
  intro s₁ s₂ pc hpc h1 h2 hag
  have hb := CsrPreds.build2_sound p.numSlots hn (slotSucc0 p) (slotSucc1 p)
  have hf := fastSlotLiveReq_local p hn m s₁ s₂ pc hpc h1 h2 hag
  rw [fastSlotLiveReq_mask11, fastSlotLiveReq_mask11] at hf
  rw [strongReq_mask, strongReq_mask]
  unfold strongReq
  dsimp only
  rw [hf]
  by_cases hd : (pureDefDst (p.getSlot pc)).toNat < 10
  · rw [lvarGet_eq_of_succ (g := dependencies p) hb.2 hb.1 (hb.1 ▸ hpc) (h1.trans hb.1) (h2.trans hb.1) hag (.inl (pure_succ hd))]
  · simp only [hd, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem strongReq_mono (p : PackedIrProg) (m : UInt16) : ReqMono p.numSlots (strongReq p m) := by
  intro s₁ s₂ pc hpc h1 h2 hle
  have hf := fastSlotLiveReq_mono p m s₁ s₂ pc hpc h1 h2 hle
  rw [fastSlotLiveReq_mask11, fastSlotLiveReq_mask11] at hf
  rw [strongReq_mask, strongReq_mask]
  have hg := lvarGet_mono hle (pc + 1)
  unfold strongReq
  dsimp only
  by_cases hd : (pureDefDst (p.getSlot pc)).toNat < 10
  · simp only [hd, decide_true, Bool.true_and, beq_iff_eq]
    split
    · rename_i d1
      split
      · exact hg
      · obtain ⟨u, hu⟩ := pure_req m hd
        rw [hu]; exact sub_req (get_mask _ _) hg d1
    · rename_i d1
      rw [ite_eq_right fun d2 => d1 (dead_mono hg d2)]; exact hf
  · simp only [hd, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact hf

/-- The least solution. -/
def strongLive (p : PackedIrProg) (fl : ProgFlags) (g : CsrPreds) (hg : g = dependencies p) (hn : p.numSlots < 2 ^ 31) : UInt16 × ByteArray :=
  have e : g.numNodes = p.numSlots := by rw [hg]; rfl
  let mask : UInt16 := if fl.hasIntCalls then 0x003F else exitUseMask
  (mask, (solveLVarWorklist g (by omega) (strongReq p mask) (LVarU16Slab.empty p.numSlots) e.symm).buf)

/-- Without a loop that brings something new, one sweep from the end is all. -/
theorem solve_of_seed {g : CsrPreds} {hCap : g.numNodes < 2 ^ 32} {req : LVarU16Slab → Nat → UInt16} {s0 : LVarU16Slab} {hEq : s0.cap = g.numNodes}
    (h : (seedBackLoop g req g.numNodes s0 (SparseWorklist.empty g.numNodes hCap)).2.sp = 0) :
    solveLVarWorklist g hCap req s0 hEq = (seedBackLoop g req g.numNodes s0 (SparseWorklist.empty g.numNodes hCap)).1 := by
  unfold solveLVarWorklist
  dsimp only
  rw [drainWorklist, dite_eq_right (by omega)]

/-- Whether slot `q` holds a pure definition whose result `live` does not list behind it. -/
@[inline] def deadAt (p : PackedIrProg) (live : ByteArray) (q : Nat) : Bool :=
  (pureDefDst (p.getSlot q)).toNat < 10 && (getSlotLive live p.numSlots (q + 1) &&& regBit (pureDefDst (p.getSlot q))) == 0

/-- The live mask includes the successor mask at a dead definition and
    includes the ordinary transfer requirements at every other slot.
    Both inclusions allow extra live bits. -/
theorem strongLive_sound (p : PackedIrProg) (fl : ProgFlags) (g : CsrPreds) (hg : g = dependencies p) (hn : p.numSlots < 2 ^ 31) :
    let lv := strongLive p fl g hg hn
    (fl.hasIntCalls = false → lv.1 = exitUseMask) ∧ (fl.hasIntCalls = true → lv.1 = 0x003F) ∧
    ∀ pc, pc < p.numSlots →
      if deadAt p lv.2 pc then maskSub (getSlotLive lv.2 p.numSlots (pc + 1)) (getSlotLive lv.2 p.numSlots pc)
      else maskSub (slotLiveReq p lv.1 lv.2 pc) (getSlotLive lv.2 p.numSlots pc) := by
  subst hg
  refine ⟨fun h => by simp [strongLive, h], fun h => by simp [strongLive, h], fun pc hpc => ?_⟩
  let m : UInt16 := if fl.hasIntCalls then 0x003F else exitUseMask
  let L := solveLVarWorklist (dependencies p) (by show p.numSlots < _; omega) (strongReq p m) (LVarU16Slab.empty p.numSlots) rfl
  have hS := solveLVarWorklist_postFixpoint (dependencies p) (by show p.numSlots < _; omega) (strongReq p m) (strongReq_local p hn m)
    (LVarU16Slab.empty p.numSlots) rfl
  have hc : L.cap = p.numSlots := hS.1
  have hr : maskSub16 (strongReq p m L pc &&& lvarMask11) (L.get pc) := hS.2.2.2.2 pc hpc
  show if deadAt p L.buf pc then _ else maskSub (slotLiveReq p m L.buf pc) (getSlotLive L.buf p.numSlots pc)
  change if deadAt p L.buf pc then maskSub (getSlotLive L.buf p.numSlots (pc + 1)) (getSlotLive L.buf p.numSlots pc) else _
  rw [strongReq_mask] at hr
  unfold strongReq at hr
  dsimp only at hr
  rw [lvarGet_eq_getSlotLive L p.numSlots pc hc, lvarGet_eq_getSlotLive L p.numSlots (pc + 1) hc, fastSlotLiveReq_eq_slotLiveReq p m L hc] at hr
  unfold deadAt
  split at hr
  · rename_i h; rw [ite_eq_left h]; exact hr
  · rename_i h; rw [ite_eq_right h]; exact hr

/-- Single linear sweep rewriting every dead 1-slot pure register def (`dst < 10` dead at `pc + 1`)
    to `.nop 1` (`0` host machine bytes, `0` cycles, exact `1` CU). -/
private def deadDefSweepLoop (orig : PackedIrProg) (live : ByteArray) :
    Nat → Nat → PackedIrProg → PackedIrProg
  | 0, _, prog => prog
  | rem + 1, pc, prog =>
    let op := orig.getSlot pc
    let d := pureDefDst op
    let prog' :=
      if d.toNat < 10 && (getSlotLive live orig.numSlots (pc + 1) &&& regBit d) == 0 then
        prog.setSlot pc (.nop 1)
      else prog
    deadDefSweepLoop orig live rem (pc + 1) prog'

/-- The liveness solution is fixed. The only other input to a decision is the
    current slot, which no earlier iteration has touched. -/
private def sweepOwned (live : ByteArray) : Nat → Nat → PackedIrProg → PackedIrProg
  | 0, _, acc => acc
  | rem + 1, pc, acc =>
    let d := pureDefDst (acc.getSlot pc)
    let next := if d.toNat < 10 && (getSlotLive live acc.numSlots (pc + 1) &&& regBit d) == 0 then
                  acc.setSlot pc (.nop 1)
                else acc
    sweepOwned live rem (pc + 1) next

private theorem sweepOwned_eq (orig : PackedIrProg) (live : ByteArray) (rem pc : Nat)
    (acc : PackedIrProg) (hn : acc.numSlots = orig.numSlots)
    (ht : ∀ q, pc ≤ q → acc.getSlot q = orig.getSlot q) :
    deadDefSweepLoop orig live rem pc acc = sweepOwned live rem pc acc := by
  induction rem generalizing pc acc with
  | zero => rfl
  | succ rem ih =>
    rw [deadDefSweepLoop, sweepOwned]
    dsimp only
    rw [ht pc (Nat.le_refl _), hn]
    apply ih
    · split
      · rw [PackedIrProg.setSlot_numSlots, hn]
      · exact hn
    · intro q hq
      split
      · rw [PackedIrProg.getSlot_setSlot_ne _ _ _ _ (by omega)]
        exact ht q (by omega)
      · exact ht q (by omega)

private def sweepDefs (p : PackedIrProg) (live : ByteArray) :=
  deadDefSweepLoop p live p.numSlots 0 p

private def sweepDefsOwned (p : PackedIrProg) (live : ByteArray) :=
  sweepOwned live p.numSlots 0 p

@[csimp] private theorem sweepDefs_eq_owned : sweepDefs = sweepDefsOwned := by
  funext p live
  exact sweepOwned_eq p live p.numSlots 0 p rfl (fun _ _ => rfl)

#trjitt_verify_axioms sweepDefs_eq_owned

def runDeadDefElim (p : PackedIrProg) : PackedIrProg :=
  if h : p.slots.size = 16 * p.numSlots ∧ p.numSlots < 2 ^ 31 then
    let fl := scanProgFlags p
    if fl.hasMacroOp then p
    else sweepDefs p (strongLive p fl (dependencies p) rfl h.2).2
  else p

/-- In a program where no edge brings news from below, the sweep reads the solution of one pass from the end. For the kernel. -/
theorem runDeadDefElim_straight {p : PackedIrProg} (hs : p.slots.size = 16 * p.numSlots) (hn : p.numSlots < 2 ^ 31)
    (hm : (scanProgFlags p).hasMacroOp = false) {m : UInt16} (hx : (if (scanProgFlags p).hasIntCalls then 0x003F else exitUseMask) = m)
    (h : (seedBackLoop (dependencies p) (strongReq p m) p.numSlots (LVarU16Slab.empty p.numSlots) (SparseWorklist.empty p.numSlots (Nat.lt_trans hn (by decide)))).2.sp = 0) :
    runDeadDefElim p = deadDefSweepLoop p (seedBackLoop (dependencies p) (strongReq p m) p.numSlots (LVarU16Slab.empty p.numSlots)
      (SparseWorklist.empty p.numSlots (Nat.lt_trans hn (by decide)))).1.buf p.numSlots 0 p := by
  subst hx
  unfold runDeadDefElim strongLive
  rw [dite_eq_left ⟨hs, hn⟩]
  dsimp only
  rw [hm, ite_eq_right (by decide), solve_of_seed (g := dependencies p) (hCap := by show p.numSlots < _; omega) (hEq := rfl) h]
  rfl

private theorem deadDefSweepLoop_hdr (orig : PackedIrProg) (live : ByteArray) :
    ∀ rem pc prog, ProgHeaderEq prog orig →
      ProgHeaderEq (deadDefSweepLoop orig live rem pc prog) orig
  | 0, _, _, h => h
  | rem + 1, pc, prog, h => by
    unfold deadDefSweepLoop; dsimp only
    apply deadDefSweepLoop_hdr
    split
    · exact h.setSlot pc (.nop 1)
    · exact h

private theorem deadDefSweepLoop_slot (orig : PackedIrProg) (live : ByteArray)
    (hszOrig : orig.slots.size = 16 * orig.numSlots) :
    ∀ rem pc prog q,
      pc + rem ≤ orig.numSlots →
      ProgHeaderEq prog orig →
      (q < pc → (deadDefSweepLoop orig live rem pc prog).getSlot q = prog.getSlot q) ∧
      (pc ≤ q → q < pc + rem →
        (deadDefSweepLoop orig live rem pc prog).getSlot q =
          if (pureDefDst (orig.getSlot q)).toNat < 10 &&
             (getSlotLive live orig.numSlots (q + 1) &&& regBit (pureDefDst (orig.getSlot q))) == 0
          then .nop 1 else prog.getSlot q) ∧
      (pc + rem ≤ q → (deadDefSweepLoop orig live rem pc prog).getSlot q = prog.getSlot q)
  | 0, pc, prog, q, _, _ =>
    ⟨fun _ => rfl, fun h1 h2 => by omega, fun _ => rfl⟩
  | rem + 1, pc, prog, q, hle, hhdr => by
    unfold deadDefSweepLoop; dsimp only
    let cond := (pureDefDst (orig.getSlot pc)).toNat < 10 &&
                (getSlotLive live orig.numSlots (pc + 1) &&& regBit (pureDefDst (orig.getSlot pc))) == 0
    let prog1 := if cond then prog.setSlot pc (.nop 1) else prog
    have hhdr1 : ProgHeaderEq prog1 orig := by
      dsimp only [prog1]; split
      · exact hhdr.setSlot pc (.nop 1)
      · exact hhdr
    have ih := deadDefSweepLoop_slot orig live hszOrig rem (pc + 1) prog1 q (by omega) hhdr1
    have hgetNe : ∀ x, x ≠ pc → prog1.getSlot x = prog.getSlot x := fun x hne => by
      dsimp only [prog1]; split
      · exact PackedIrProg.getSlot_setSlot_ne prog pc x (.nop 1) (Ne.symm hne)
      · rfl
    refine ⟨fun hlt => ?_, fun h1 h2 => ?_, fun hge => ?_⟩
    · rw [ih.1 (by omega), hgetNe q (by omega)]
    · by_cases heq : q = pc
      · subst heq
        rw [ih.1 (by omega)]
        dsimp only [prog1, cond]
        split
        · have h16 : 16 * q + 16 ≤ prog.slots.size := by rw [hhdr.slotsSz_eq, hszOrig]; omega
          exact PackedIrProg.getSlot_setSlot_self prog q (.nop 1) h16 trivial
        · rfl
      · rw [ih.2.1 (by omega) (by omega), hgetNe q heq]
    · rw [ih.2.2 (by omega), hgetNe q (by omega)]

private theorem runDeadDefElim_hdr (p : PackedIrProg) :
    ProgHeaderEq (runDeadDefElim p) p := by
  unfold runDeadDefElim
  split
  · dsimp only; split
    · exact ProgHeaderEq.refl p
    · exact deadDefSweepLoop_hdr p _ p.numSlots 0 p (ProgHeaderEq.refl p)
  · exact ProgHeaderEq.refl p

/-- A dead pure definition occupies exactly one slot, just like its replacement.
    The header, both liveness edges (even out of bounds), and call classification
    are unchanged. No such claim is made about the live registers. -/
theorem deadDef_structure (p : PackedIrProg) :
    ProgHeaderEq (runDeadDefElim p) p ∧
    dependencies (runDeadDefElim p) = dependencies p ∧
    scanProgFlags (runDeadDefElim p) = scanProgFlags p := by
  have hdr := runDeadDefElim_hdr p
  refine ⟨hdr, ?_⟩
  let q := runDeadDefElim p
  have slots (i : Nat) : q.getSlot i = p.getSlot i ∨
      (q.getSlot i = .nop 1 ∧ (pureDefDst (p.getSlot i)).toNat < 10) := by
    unfold q runDeadDefElim sweepDefs
    split
    · rename_i h
      dsimp only
      split
      · exact .inl rfl
      · have hs := deadDefSweepLoop_slot p (strongLive p (scanProgFlags p) (dependencies p) rfl h.2).2
          h.1 p.numSlots 0 p i (by omega) (ProgHeaderEq.refl p)
        by_cases hi : i < p.numSlots
        · rw [hs.2.1 (Nat.zero_le i) (by omega)]
          split
          · rename_i ht
            exact .inr ⟨rfl, of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1⟩
          · exact .inl rfl
        · exact .inl (hs.2.2 (by omega))
    · exact .inl rfl
  have hn : q.numSlots = p.numSlots := hdr.numSlots_eq
  have edges (i : Nat) : slotSucc0 q i = slotSucc0 p i ∧ slotSucc1 q i = slotSucc1 p i := by
    unfold slotSucc0 slotSucc1
    rw [hn]
    rcases slots i with h | ⟨h, hd⟩
    · rw [h]; exact ⟨rfl, rfl⟩
    · rw [h]
      generalize p.getSlot i = op at hd ⊢
      cases op <;> first | exact ⟨rfl, rfl⟩ | simp [pureDefDst] at hd
  have flags (n i : Nat) (fl : ProgFlags) :
      scanProgFlagsLoop q n i fl = scanProgFlagsLoop p n i fl := by
    induction n generalizing i fl with
    | zero => rfl
    | succ n ih =>
      rw [scanProgFlagsLoop, scanProgFlagsLoop, ih]
      congr 1
      rcases slots i with h | ⟨h, hd⟩
      · rw [h]
      · rw [h]
        generalize p.getSlot i = op at hd ⊢
        cases op <;> first | rfl | simp [pureDefDst] at hd
  change dependencies q = _ ∧ scanProgFlags q = _
  constructor
  · unfold dependencies
    rw [hn, funext (fun i => (edges i).1), funext (fun i => (edges i).2)]
  · unfold scanProgFlags
    rw [hn, flags]

/-- What the sweep does to a slot: nothing, or a pure definition becomes `.nop 1`. -/
theorem runDeadDefElim_pure (p : PackedIrProg) (i : Nat) :
    (runDeadDefElim p).getSlot i = p.getSlot i ∨
      ((runDeadDefElim p).getSlot i = .nop 1 ∧ (pureDefDst (p.getSlot i)).toNat < 10) := by
  unfold runDeadDefElim sweepDefs
  split
  · rename_i h
    dsimp only
    split
    · exact .inl rfl
    · have hs := deadDefSweepLoop_slot p (strongLive p (scanProgFlags p) (dependencies p) rfl h.2).2
        h.1 p.numSlots 0 p i (by omega) (ProgHeaderEq.refl p)
      by_cases hi : i < p.numSlots
      · rw [hs.2.1 (Nat.zero_le i) (by omega)]
        split
        · rename_i ht
          exact .inr ⟨rfl, of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1⟩
        · exact .inl rfl
      · exact .inl (hs.2.2 (by omega))
  · exact .inl rfl

/-- Every slot of the swept program is the input slot or `.nop 1`. -/
theorem runDeadDefElim_slot (p : PackedIrProg) (i : Nat) :
    (runDeadDefElim p).getSlot i = p.getSlot i ∨ (runDeadDefElim p).getSlot i = .nop 1 :=
  (runDeadDefElim_pure p i).imp_right And.left

#trjitt_verify_axioms runDeadDefElim_pure
#trjitt_verify_axioms runDeadDefElim_slot

/-- The program without its dead definitions, and what is live in it. -/
def sweepLive (p : PackedIrProg) (fl : ProgFlags) (g : CsrPreds) (hg : g = dependencies p) (hn : p.numSlots < 2 ^ 31) : PackedIrProg × UInt16 × ByteArray :=
  let lv := strongLive p fl g hg hn
  (sweepDefs p lv.2, lv)

theorem sweepLive_prog {p : PackedIrProg} {fl : ProgFlags} {g : CsrPreds} (hg : g = dependencies p) (hf : fl = scanProgFlags p)
    (hs : p.slots.size = 16 * p.numSlots) (hn : p.numSlots < 2 ^ 31) (hm : fl.hasMacroOp = false) :
    (sweepLive p fl g hg hn).1 = runDeadDefElim p := by
  subst hg hf
  unfold sweepLive runDeadDefElim
  simp only [hs, hn, hm, and_self, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]

/-- One slot of the swept program. -/
private theorem swept_slot {p : PackedIrProg} (live : ByteArray) (hs : p.slots.size = 16 * p.numSlots) {q : Nat} (hq : q < p.numSlots) :
    (deadDefSweepLoop p live p.numSlots 0 p).getSlot q = if deadAt p live q then .nop 1 else p.getSlot q :=
  (deadDefSweepLoop_slot p live hs p.numSlots 0 p q (by omega) (ProgHeaderEq.refl p)).2.1 (Nat.zero_le _) (by omega)

/-- **No second look is needed**: the solution that found the dead definitions is the ordinary liveness of the program without them. -/
theorem sweepLive_live {p : PackedIrProg} {fl : ProgFlags} {g : CsrPreds} (hg : g = dependencies p) (hf : fl = scanProgFlags p)
    (hs : p.slots.size = 16 * p.numSlots) (hn : p.numSlots < 2 ^ 31) (hm : fl.hasMacroOp = false) :
    (sweepLive p fl g hg hn).2 = computeVerifiedLiveness (runDeadDefElim p) fl := by
  have hq : runDeadDefElim p = (deadDefSweepLoop p (strongLive p fl g hg hn).2 p.numSlots 0 p) := (sweepLive_prog hg hf hs hn hm).symm
  subst hg
  obtain ⟨hdr, hdep, -⟩ := deadDef_structure p
  let q := runDeadDefElim p
  have hN : q.numSlots = p.numSlots := hdr.numSlots_eq
  let m : UInt16 := if fl.hasIntCalls then 0x003F else exitUseMask
  let z := LVarU16Slab.empty p.numSlots
  let L := solveLVarWorklist (dependencies p) (by show p.numSlots < _; omega) (strongReq p m) z rfl
  let M := solveLVarWorklist (dependencies p) (by show p.numSlots < _; omega) (fastSlotLiveReq q m) z rfl
  have hloc : ReqLocal (dependencies p) (fastSlotLiveReq q m) := by
    have h := fastSlotLiveReq_local q (hN ▸ hn) m
    change ReqLocal (dependencies q) _ at h
    rwa [hdep] at h
  have hmono : ReqMono p.numSlots (fastSlotLiveReq q m) := hN ▸ fastSlotLiveReq_mono q m
  obtain ⟨lc, l0, lr, lp⟩ := solveLVarWorklist_postFixpoint (dependencies p) (by show p.numSlots < _; omega) (strongReq p m) (strongReq_local p hn m) z rfl
  obtain ⟨mc, m0, mr, mp⟩ := solveLVarWorklist_postFixpoint (dependencies p) (by show p.numSlots < _; omega) (fastSlotLiveReq q m) hloc z rfl
  change L.cap = p.numSlots at lc
  change M.cap = p.numSlots at mc
  have dead (u : Nat) : deadAt p L.buf u = ((pureDefDst (p.getSlot u)).toNat < 10 && (L.get (u + 1) &&& regBit (pureDefDst (p.getSlot u))) == 0) := by
    unfold deadAt; rw [lvarGet_eq_getSlotLive L p.numSlots (u + 1) lc]
  have slot (u : Nat) (hu : u < p.numSlots) : q.getSlot u = if deadAt p L.buf u then .nop 1 else p.getSlot u := by
    show (runDeadDefElim p).getSlot u = _
    rw [hq]; exact swept_slot _ hs hu
  have gone (s : LVarU16Slab) (u : Nat) (hu : u < p.numSlots) (h : deadAt p L.buf u = true) : fastSlotLiveReq q m s u = s.get (u + 1) := by
    unfold fastSlotLiveReq
    rw [slot u hu, ite_eq_left h]
    simp only [liveSlotUseDef, IrOpView.slotSpan]
    show (0 ||| (s.get (u + 1) &&& ~~~0)) &&& lvarMask11 = _
    rw [show s.get (u + 1) &&& ~~~(0 : UInt16) = s.get (u + 1) from UInt16.and_neg_one, UInt16.zero_or, get_mask]
  have kept (s : LVarU16Slab) (u : Nat) (hu : u < p.numSlots) (h : ¬ deadAt p L.buf u = true) : fastSlotLiveReq q m s u = fastSlotLiveReq p m s u := by
    unfold fastSlotLiveReq
    rw [slot u hu, ite_eq_right h]
  have lq : IsPostFixpoint p.numSlots (fastSlotLiveReq q m) L := by
    refine ⟨lc, fun u hu => ?_⟩
    have h := lp.2 u hu
    change maskSub16 (strongReq p m L u &&& lvarMask11) (L.get u) at h
    by_cases hd : deadAt p L.buf u = true
    · rw [gone L u hu hd]
      have hd' := hd
      rw [dead] at hd'
      unfold strongReq at h; dsimp only at h; rwa [ite_eq_left hd'] at h
    · rw [kept L u hu hd]
      have hd' := hd
      rw [dead] at hd'
      unfold strongReq at h; dsimp only at h; rwa [ite_eq_right hd'] at h
  have hML : LVarU16Slab.Le M L := solveLVarWorklist_le_anyPostFixpoint _ _ _ hmono z L rfl l0 lq
  have ms : IsPostFixpoint p.numSlots (strongReq p m) M := by
    refine ⟨mc, fun u hu => ?_⟩
    have h := mp.2 u hu
    change maskSub16 (fastSlotLiveReq q m M u &&& lvarMask11) (M.get u) at h
    rw [strongReq_mask]
    rw [fastSlotLiveReq_mask11] at h
    unfold strongReq; dsimp only
    by_cases hd : deadAt p L.buf u = true
    · rw [gone M u hu hd] at h
      rw [dead, Bool.and_eq_true, beq_iff_eq] at hd
      rw [ite_eq_left (by rw [Bool.and_eq_true, beq_iff_eq]; exact ⟨hd.1, dead_mono (lvarGet_mono hML _) hd.2⟩)]
      exact h
    · rw [kept M u hu hd] at h
      split
      · rename_i hc
        rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        obtain ⟨w, hw⟩ := pure_req m hc.1
        rw [hw] at h
        exact maskSub16_trans (sub_req (get_mask _ _) (maskSub16_refl _) hc.2) h
      · exact h
  have hLM : LVarU16Slab.Le L M := solveLVarWorklist_le_anyPostFixpoint _ _ _ (strongReq_mono p m) z M rfl m0 ms
  have e : L.buf = M.buf := LVarU16Slab.eq_buf_of_get_eq lr mr fun i _ => LVarU16Slab.Le.antisymm_get hLM hML i
  rw [computeVerifiedLiveness_eq_sparse]
  show (m, L.buf) = (m, fastSparseLivenessFixpoint q m (zeroByteArray (2 * q.numSlots)) _)
  rw [e]
  unfold fastSparseLivenessFixpoint
  rw [dite_eq_left (hN ▸ hn)]
  dsimp only
  have same : ∀ (g : CsrPreds) (s : LVarU16Slab) (h1 : g.numNodes < 2 ^ 32) (h2 : s.cap = g.numNodes), g = dependencies p → s = z →
      (solveLVarWorklist g h1 (fastSlotLiveReq q m) s h2).buf = M.buf := by rintro _ _ _ _ rfl rfl; rfl
  exact congrArg (Prod.mk m) (same _ _ _ _ hdep (show LVarU16Slab.empty q.numSlots = z by rw [hN])).symm

#trjitt_verify_axioms deadDef_structure
#trjitt_verify_axioms strongLive_sound
#trjitt_verify_axioms runDeadDefElim_straight
#trjitt_verify_axioms sweepLive_prog
#trjitt_verify_axioms sweepLive_live

private theorem stepPackedIr_normal_dce (prog : PackedIrProg) (sys : SyscallHandler) (st : PackedIrState)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < prog.numSlots)
    (hcold : ¬ (st.coldMidBlock && !prog.isLeader st.vm.pc) = true) :
    stepPackedIr prog sys st =
      stepOpView prog sys (prog.getSlot st.vm.pc) { st with coldMidBlock := false } false := by
  unfold stepPackedIr
  have hcf : (st.coldMidBlock && !prog.isLeader st.vm.pc) = false := by
    cases hb : (st.coldMidBlock && !prog.isLeader st.vm.pc)
    · rfl
    · exact absurd hb hcold
  simp only [hcu, show ¬ (st.vm.pc ≥ prog.numSlots) by omega, hcf, Bool.false_eq_true, ↓reduceIte]

private theorem liveRel_nop_vs_deadDef {p : PackedIrProg} {fl : ProgFlags} {live : ByteArray}
    {s2 s1 : PackedIrState} (dst : Reg) (val : UInt64)
    (hR : LiveRel p fl live (fun _ => (.any, .any))
            { s2 with coldMidBlock := false } { s1 with coldMidBlock := false })
    (hdstLt : dst.toNat < 10)
    (hdead : (getSlotLive live p.numSlots (s1.vm.pc + 1) &&& regBit dst) = 0)
    (hsub : maskSub (getSlotLive live p.numSlots (s1.vm.pc + 1))
                    (getSlotLive live p.numSlots s1.vm.pc)) :
    LiveRel p fl live (fun _ => (.any, .any))
      { s2 with vm := { s2.vm with cu := s2.vm.cu - 1, pc := s2.vm.pc + 1 }, coldMidBlock := false }
      ({ s1 with vm := { s1.vm with cu := s1.vm.cu - 1 }, coldMidBlock := false }.setReg dst val (s1.vm.pc + 1)) := by
  have hrl : RegAgreeOn (getSlotLive live p.numSlots s1.vm.pc) s2.vm s1.vm := by
    simpa using hR.regsLive
  have hwf1' : RegsWf ({ s1.vm with cu := s1.vm.cu - 1 }.setReg dst val) := by
    unfold RegsWf VmState.setReg; rw [array_set_bang_size]; exact hR.wf1
  refine
    { pcEq := congrArg (· + 1) hR.pcEq
      cuEq := congrArg (· - 1) hR.cuEq
      framesEq := hR.framesEq
      memEq := hR.memEq
      faultVaddrEq := hR.faultVaddrEq
      faultLenEq := hR.faultLenEq
      faultKindEq := hR.faultKindEq
      returnDataEq := hR.returnDataEq
      returnProgramIdEq := hR.returnProgramIdEq
      regsSizeEq := by simp only [PackedIrState.setReg, VmState.setReg, array_set_bang_size]; exact hR.regsSizeEq
      regsHiEq := fun i hi hlt => by
        simp only [PackedIrState.setReg, VmState.setReg] at hlt ⊢
        rw [array_set_bang_size] at hlt
        rw [getElem_bang_set_bang_ne s1.vm.regs dst.toNat i val (by omega)]
        exact hR.regsHiEq i hi hlt
      coldEq := rfl
      coldWinsNone := fun h => by cases h
      wf2 := hR.wf2
      wf1 := hwf1'
      valid2 := PackedIrState.valid_of_vm_update hR.valid2 rfl (memLayoutEq_refl _)
      valid1 := PackedIrState.valid_setReg
        (PackedIrState.valid_of_vm_update hR.valid1 rfl (memLayoutEq_refl _)) dst val (s1.vm.pc + 1)
      noFrames := hR.noFrames
      noCold := fun _ => rfl
      regsLive := by
        simp only [PackedIrState.setReg, Bool.false_eq_true, ↓reduceIte]
        intro r hr hbit
        have hne : r ≠ dst := fun heq => by subst heq; exact hbit hdead
        change s2.vm.getReg r = ({ s1.vm with cu := s1.vm.cu - 1 }.setReg dst val).getReg r
        rw [vmState_getReg_setReg_ne { s1.vm with cu := s1.vm.cu - 1 } dst r val hne]
        exact regAgreeOn_mono hsub hrl r hr hbit
      winSpec2 := fun _ => ⟨trivial, trivial⟩ }

/-- **Pass B2 (`deadDefElimPass`):** Universal zero-validator backward-liveness pure dead-def
    elimination pass (`FastLiveness`-accelerated, `MacroLiveness.LiveRel`-verified, `0` host bytes!). -/
def deadDefElimPass : VerifiedPackedPass packedSemantics.runFuel where
  name       := "deadDefElim"
  run        := runDeadDefElim
  entryPc_eq := fun p => (runDeadDefElim_hdr p).entryPc_eq
  wf         := fun p hwf => (runDeadDefElim_hdr p).wf hwf
  sound      := fun p sys hsys fuel vm hentry => by
    unfold runDeadDefElim sweepDefs
    by_cases hsz : p.slots.size = 16 * p.numSlots ∧ p.numSlots < 2 ^ 31
    · rw [dite_eq_left hsz]
      dsimp only
      let fl := scanProgFlags p
      by_cases hmac : fl.hasMacroOp = true
      · simp only [fl, hmac, ↓reduceIte]; exact OutcomeObsEq.refl _
      · have hmacF : fl.hasMacroOp = false := by
          cases hb : fl.hasMacroOp
          · rfl
          · exact absurd hb hmac
        simp only [fl, hmacF, Bool.false_eq_true, ↓reduceIte]
        have hliveSound := strongLive_sound p fl (dependencies p) rfl hsz.2
        let lv := strongLive p fl (dependencies p) rfl hsz.2
        let exitMask := lv.1
        let live := lv.2
        let p2 := deadDefSweepLoop p live p.numSlots 0 p
        have hhdrP : ProgHeaderEq p2 p := deadDefSweepLoop_hdr p live p.numSlots 0 p (ProgHeaderEq.refl p)
        have hhdrM : MacroHeaderEq p2 p fl.hasCallReg :=
          { versionEq  := hhdrP.version_eq
            cfgEq      := hhdrP.cfg_eq
            numSlotsEq := hhdrP.numSlots_eq
            entryPcEq  := hhdrP.entryPc_eq
            rawTextEq  := hhdrP.rawText_eq
            leadersEq  := fun _ => hhdrP.leaders_eq }
        have hslot : ∀ q, p2.getSlot q =
            if q < p.numSlots then
              if (pureDefDst (p.getSlot q)).toNat < 10 &&
                 (getSlotLive live p.numSlots (q + 1) &&& regBit (pureDefDst (p.getSlot q))) == 0
              then .nop 1 else p.getSlot q
            else p.getSlot q := fun q => by
          have hs := deadDefSweepLoop_slot p live hsz.1 p.numSlots 0 p q (by omega) (ProgHeaderEq.refl p)
          by_cases hq : q < p.numSlots
          · simp only [hq, ↓reduceIte]; exact hs.2.1 (Nat.zero_le _) (by omega)
          · simp only [hq, ↓reduceIte]; exact hs.2.2 (by omega)
        have hemp : ∀ q, (p2.getSlot q == .empty) = (p.getSlot q == .empty) := fun q => by
          rw [hslot q]; split
          · split
            · rename_i hcond
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              cases hop : p.getSlot q with
              | empty => rw [hop] at hcond; exact absurd hcond.1 (by decide)
              | _ => rfl
            · rfl
          · rfl
        let wsSpec : WinSpecFn := fun _ => (.any, .any)
        have hwinOk : ∀ pc op, WinStepOk wsSpec pc op := fun pc op => by
          cases op <;> simp [WinStepOk, wsSpec, WinExpect.le]
        apply packedStepSim_runState (LiveRel p fl live wsSpec)
          (fun _ _ h => liveRel_vmObsEq h) _ fuel { vm := vm } { vm := vm }
          (liveRel_init p fl live wsSpec vm hentry)
        intro s2 s1 hR0
        by_cases hcase : s1.vm.cu ≤ 0 ∨ s1.vm.pc ≥ p.numSlots ∨ (s1.coldMidBlock && !p.isLeader s1.vm.pc) = true
        · exact liveStep_boundary_or_cold hhdrM hemp hsys hR0 hcase
        · have hcu : ¬ s1.vm.cu ≤ 0 := fun h => hcase (Or.inl h)
          have hpc : s1.vm.pc < p.numSlots := Nat.lt_of_not_ge fun h => hcase (Or.inr (Or.inl h))
          have hcold : ¬ (s1.coldMidBlock && !p.isLeader s1.vm.pc) = true := fun h => hcase (Or.inr (Or.inr h))
          have hlivePc := hliveSound.2.2 s1.vm.pc hpc
          by_cases hrew : ((pureDefDst (p.getSlot s1.vm.pc)).toNat < 10 &&
              (getSlotLive live p.numSlots (s1.vm.pc + 1) &&& regBit (pureDefDst (p.getSlot s1.vm.pc))) == 0) = true
          · -- Rewritten dead pure def (`p2` steps `.nop 1`, `p` steps pure ALU/endian!)
            apply packedStepSim_of_lockstep
            have hsub : maskSub (getSlotLive live p.numSlots (s1.vm.pc + 1)) (getSlotLive live p.numSlots s1.vm.pc) := by
              rwa [ite_eq_left (show deadAt p live s1.vm.pc = true from hrew)] at hlivePc
            have hcu2 : ¬ s2.vm.cu ≤ 0 := fun h => hcu (hR0.cuEq ▸ h)
            have hpc2 : s2.vm.pc < p2.numSlots := by rw [hR0.pcEq, hhdrM.numSlotsEq]; exact hpc
            have hcold2 : ¬ (s2.coldMidBlock && !p2.isLeader s2.vm.pc) = true := by
              cases hcr : fl.hasCallReg with
              | false => rw [hR0.coldEq, hR0.noCold hcr]; simp
              | true => rw [hR0.coldEq, hR0.pcEq, hhdrM.isLeader_eq hcr]; exact hcold
            rw [stepPackedIr_normal_dce p2 sys s2 hcu2 hpc2 hcold2,
                stepPackedIr_normal_dce p sys s1 hcu hpc hcold]
            have hslot2 : p2.getSlot s2.vm.pc = .nop 1 := by
              rw [hR0.pcEq, hslot s1.vm.pc]; simp [hpc, hrew]
            rw [hslot2]
            have hR := liveRel_clearCold hR0
            have hnotLt2 : ¬ (s2.vm.cu.toInt < ((1 : Nat) : Int)) := by
              have hgt : ¬ s2.vm.cu.toInt ≤ 0 := fun h => hcu2 (Int64.le_iff_toInt_le.mpr h)
              omega
            have hnop2 : stepOpView p2 sys (.nop 1) { s2 with coldMidBlock := false } false =
                .cont { s2 with vm := { s2.vm with cu := s2.vm.cu - 1, pc := s2.vm.pc + 1 }, coldMidBlock := false } := by
              have h1 : Int64.ofInt (1 : Nat) = (1 : Int64) := rfl
              have hmax1 : Nat.max 1 (1 : UInt8).toNat = 1 := rfl
              have hmax11 : Nat.max 1 1 = 1 := rfl
              unfold stepOpView stepMacroFixed stepMacroCond
              simp only [IrOpView.slotSpan, Bool.false_and, hmax1, hmax11, hnotLt2, ↓reduceIte, Nat.le_refl, h1]
            rw [hnop2]
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrew
            obtain ⟨hdLt, hdead⟩ := hrew
            cases hop : p.getSlot s1.vm.pc with
            | alu64Imm aop dst imm =>
              rw [hop] at hdLt hdead
              dsimp only [pureDefDst] at hdLt hdead
              by_cases hc : (isPureAlu64Op aop && dst.toNat < 10) = true
              · simp only [hc, ↓reduceIte] at hdLt hdead
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                obtain ⟨v, hv⟩ := evalAlu64_pure_isSome p.version aop true
                  ({ s1.vm with cu := s1.vm.cu - 1 }.getReg dst) (sext32To64 imm) hc.1
                simp only [stepOpView, IrOpView.slotSpan, Bool.false_and, hv]
                exact liveRel_nop_vs_deadDef dst v hR hc.2 hdead hsub
              · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hdLt; exact absurd hdLt (by decide)
            | alu64Reg aop dst src =>
              rw [hop] at hdLt hdead
              dsimp only [pureDefDst] at hdLt hdead
              by_cases hc : (isPureAlu64Op aop && dst.toNat < 10) = true
              · simp only [hc, ↓reduceIte] at hdLt hdead
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                obtain ⟨v, hv⟩ := evalAlu64_pure_isSome p.version aop false
                  ({ s1.vm with cu := s1.vm.cu - 1 }.getReg dst) ({ s1.vm with cu := s1.vm.cu - 1 }.getReg src) hc.1
                simp only [stepOpView, IrOpView.slotSpan, Bool.false_and, hv]
                exact liveRel_nop_vs_deadDef dst v hR hc.2 hdead hsub
              · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hdLt; exact absurd hdLt (by decide)
            | alu32Imm aop dst imm =>
              rw [hop] at hdLt hdead
              dsimp only [pureDefDst] at hdLt hdead
              by_cases hc : (isPureAlu32Op aop && dst.toNat < 10) = true
              · simp only [hc, ↓reduceIte] at hdLt hdead
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                obtain ⟨v, hv⟩ := evalAlu32_pure_isSome p.version aop true
                  ({ s1.vm with cu := s1.vm.cu - 1 }.getReg dst) (sext32To64 imm) hc.1
                simp only [stepOpView, IrOpView.slotSpan, Bool.false_and, hv]
                exact liveRel_nop_vs_deadDef dst v hR hc.2 hdead hsub
              · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hdLt; exact absurd hdLt (by decide)
            | alu32Reg aop dst src =>
              rw [hop] at hdLt hdead
              dsimp only [pureDefDst] at hdLt hdead
              by_cases hc : (isPureAlu32Op aop && dst.toNat < 10) = true
              · simp only [hc, ↓reduceIte] at hdLt hdead
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                obtain ⟨v, hv⟩ := evalAlu32_pure_isSome p.version aop false
                  ({ s1.vm with cu := s1.vm.cu - 1 }.getReg dst) ({ s1.vm with cu := s1.vm.cu - 1 }.getReg src) hc.1
                simp only [stepOpView, IrOpView.slotSpan, Bool.false_and, hv]
                exact liveRel_nop_vs_deadDef dst v hR hc.2 hdead hsub
              · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hdLt; exact absurd hdLt (by decide)
            | endian k dst =>
              rw [hop] at hdLt hdead
              dsimp only [pureDefDst] at hdLt hdead
              by_cases hc : dst.toNat < 10
              · simp only [hc, ↓reduceIte] at hdLt hdead
                simp only [stepOpView, IrOpView.slotSpan, Bool.false_and]
                exact liveRel_nop_vs_deadDef dst _ hR hc hdead hsub
              · simp only [hc, ↓reduceIte] at hdLt; exact absurd hdLt (by decide)
            | _ =>
              rw [hop] at hdLt; dsimp only [pureDefDst] at hdLt; exact absurd hdLt (by decide)
          · -- Untouched slot: handled universally by `MacroLiveness.liveStep_untouched_op`!
            have hsame : p2.getSlot s1.vm.pc = p.getSlot s1.vm.pc := by
              rw [hslot s1.vm.pc]; simp [hpc, hrew]
            have hreq : maskSub (slotLiveReq p exitMask live s1.vm.pc) (getSlotLive live p.numSlots s1.vm.pc) := by
              rwa [ite_eq_right (show ¬ deadAt p live s1.vm.pc = true from hrew)] at hlivePc
            exact liveStep_untouched_op hhdrM hemp hsys rfl hmacF ⟨hliveSound.1, hliveSound.2.1⟩
              hcu hpc hcold hreq hR0 hsame (hwinOk s1.vm.pc (p.getSlot s1.vm.pc))
    · rw [dite_eq_right hsz]; exact OutcomeObsEq.refl _

theorem deadDefElimPass_numSlots_eq (p : PackedIrProg) :
    (deadDefElimPass.run p).numSlots = p.numSlots :=
  (runDeadDefElim_hdr p).numSlots_eq

#trjitt_verify_axioms writeBytesLE_b8_readU64LE_self
#trjitt_verify_axioms guestMem_storeWithCfg_b8_eq_self_of_writable_load
#trjitt_verify_axioms guestMem_storeWithCfg_writable_of_layout
#trjitt_verify_axioms guestMem_storeWithCfg_b8_idempotent
#trjitt_verify_axioms guestMem_storeWithCfg_b8_disjoint_r10
#trjitt_verify_axioms deadDefElimPass
#trjitt_verify_axioms deadDefElimPass_numSlots_eq

end Trjitt.Ir.DeadStoreAndCopyDce
