import Trjitt.Backend.X64DriverHelpers

/-!
# The plan of a program, for the driver

In a plan of `buildMachPlan` block `i` has id `i`, starts where a block starts (`planned_starts`), and has one cold descriptor if it charges units
(`planned_descs`). Relaxation does not grow the code (`finalize_size_le`), which gives `DriverFits` from the size of the image.
-/

namespace Trjitt.Backend.X64DriverTotal
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Backend
open Trjitt.Tactics.FrameSpec
open Trjitt.Backend.X64Emit
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.CodeSep
open Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64LayoutProofs
open Trjitt.Backend.X64DriverWalk
open Trjitt.Backend.MachPlanSliceProofs

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-! ## Descriptors of a planned program -/

/-- Blocks are numbered in order, and the charging blocks are the described ones. -/
structure DescsOk (blks : Array MachBlock) (descs : Array ColdOocBlockDesc) : Prop where
  id    : ∀ k, k < blks.size → blks[k]!.blockId = k.toUInt32
  sound : ∀ j, j < descs.size → ∃ k, k < blks.size ∧ descs[j]! = X64Stream.header blks[k]!
  full  : ∀ k, k < blks.size → 0 < blks[k]!.blockMaxCu.toNat →
            ∃ j, j < descs.size ∧ descs[j]! = X64Stream.header blks[k]!

theorem push_get_lt {α : Type} [Inhabited α] (xs : Array α) (v : α) {i : Nat} (h : i < xs.size) :
    (xs.push v)[i]! = xs[i]! := X64LayoutProofs.push_get!_lt xs v h

theorem push_get_eq {α : Type} [Inhabited α] (xs : Array α) (v : α) :
    (xs.push v)[xs.size]! = v := X64LayoutProofs.push_get!_eq xs v

/-- One more block, described when it charges. -/
theorem DescsOk.push {blks : Array MachBlock} {descs : Array ColdOocBlockDesc}
    (h : DescsOk blks descs) {b : MachBlock} (hb : b.blockId = blks.size.toUInt32) {cu : Nat}
    (hcu : 0 < b.blockMaxCu.toNat → cu > 0) :
    DescsOk (blks.push b) (if cu > 0 then descs.push (X64Stream.header b) else descs) := by
  have hid : ∀ k, k < (blks.push b).size → (blks.push b)[k]!.blockId = k.toUInt32 := by
    intro k hk
    rw [Array.size_push] at hk
    by_cases hlt : k < blks.size
    · rw [push_get_lt _ _ hlt]; exact h.id k hlt
    · have : k = blks.size := by omega
      subst this; rw [push_get_eq]; exact hb
  split
  · refine ⟨hid, fun j hj => ?_, fun k hk hc => ?_⟩
    · rw [Array.size_push] at hj
      by_cases hlt : j < descs.size
      · obtain ⟨k, hk, e⟩ := h.sound j hlt
        exact ⟨k, by rw [Array.size_push]; omega, by
          rw [push_get_lt _ _ hlt, push_get_lt _ _ hk]; exact e⟩
      · have : j = descs.size := by omega
        subst this
        exact ⟨blks.size, by rw [Array.size_push]; omega, by rw [push_get_eq, push_get_eq]⟩
    · rw [Array.size_push] at hk
      by_cases hlt : k < blks.size
      · rw [push_get_lt _ _ hlt] at hc ⊢
        obtain ⟨j, hj, e⟩ := h.full k hlt hc
        exact ⟨j, by rw [Array.size_push]; omega, by rw [push_get_lt _ _ hj]; exact e⟩
      · have : k = blks.size := by omega
        subst this
        exact ⟨descs.size, by rw [Array.size_push]; omega, by rw [push_get_eq, push_get_eq]⟩
  · rename_i hz
    refine ⟨hid, fun j hj => ?_, fun k hk hc => ?_⟩
    · obtain ⟨k, hk, e⟩ := h.sound j hj
      exact ⟨k, by rw [Array.size_push]; omega, by rw [push_get_lt _ _ hk]; exact e⟩
    · rw [Array.size_push] at hk
      by_cases hlt : k < blks.size
      · rw [push_get_lt _ _ hlt] at hc ⊢; exact h.full k hlt hc
      · have : k = blks.size := by omega
        subst this
        rw [push_get_eq] at hc
        exact absurd (hcu hc) hz

theorem buildMachBlocksLoop_descs (ir : PackedIrProg) (cfg : CfgSummary) (live : Option BitSet) :
    ∀ rem i blks oocs faults d, DescsOk blks oocs →
      DescsOk (buildMachBlocksLoop ir cfg live rem i blks oocs faults d).1
        (buildMachBlocksLoop ir cfg live rem i blks oocs faults d).2.1
  | 0, _, _, _, _, _, h => h
  | rem + 1, i, blks, oocs, faults, d, h => by
    unfold buildMachBlocksLoop
    split
    · dsimp only
      split
      · refine buildMachBlocksLoop_descs ir cfg live rem (i + 1) _ _ _ _ ?_
        refine h.push (b := (buildOneMachBlock ir cfg i blks.size.toUInt32 cfg.blockStart[i]!
          cfg.blockEnd[i]! oocs faults d).1) rfl ?_
        intro hpos
        change 0 < (sumBlockMaxCuLoop ir _ _ _ 0).toUInt32.toNat at hpos
        exact Nat.pos_of_ne_zero fun hz => by rw [hz] at hpos; exact absurd hpos (by decide)
      · exact buildMachBlocksLoop_descs ir cfg live rem (i + 1) _ _ _ _ h
    · exact h

theorem planned_descs (ir : PackedIrProg) (cfg : CfgSummary) :
    DescsOk (buildMachPlan ir cfg).blocks (buildMachPlan ir cfg).coldOocDescs := by
  unfold buildMachPlan
  exact buildMachBlocksLoop_descs _ _ _ _ _ _ _ _ _
    ⟨fun k hk => absurd hk (Nat.not_lt_zero k), fun k hk => absurd hk (Nat.not_lt_zero k),
      fun k hk => absurd hk (Nat.not_lt_zero k)⟩

/-! ## Canonical plans -/

/-- Every plan of `buildMachPlan` has distinct block starts inside the program. -/
theorem planned_starts (ir : PackedIrProg) (cfg : CfgSummary) (hir : PackedIrWf ir)
    (hn : ir.numSlots < 2 ^ 32) :
    StartsWf ir (X64Stream.ofPlan (buildMachPlan ir cfg)) where
  lt := fun i hi => by
    rw [ofPlan_headers_size] at hi
    rw [ofPlan_block _ i hi, localBlock_startPc, getElem!_pos _ i hi]
    have h := (buildMachPlan_wf ir cfg hir hn).blocks_cov _ (Array.getElem_mem_toList hi)
    omega
  inj := fun i j hi hj e => by
    rw [ofPlan_headers_size] at hi hj
    rw [ofPlan_block _ i hi, ofPlan_block _ j hj, localBlock_startPc, localBlock_startPc] at e
    exact buildMachPlan_startPc_inj ir cfg hn hi hj e

/-- Blocks start at different slots, so there are no more of them than slots. -/
theorem planned_index_le (ir : PackedIrProg) (cfg : CfgSummary) (hir : PackedIrWf ir) (hn : ir.numSlots < 2 ^ 32) :
    (buildMachPlan ir cfg).blocks.size ≤ ir.numSlots :=
  buildMachPlan_blocks_le ir cfg hn fun b hb => by
    have h := (buildMachPlan_wf ir cfg hir hn).blocks_cov b hb
    omega

#trjitt_verify_axioms planned_starts
#trjitt_verify_axioms planned_index_le

/-! ## Relaxation does not grow the code -/

theorem forIn_range_idx {β : Type} (P : Nat → β → Prop) (n : Nat) (init : β)
    (f : Nat → β → Id (ForInStep β)) (h0 : P 0 init)
    (hf : ∀ k s, k < n → P k s → ∃ s', f k s = pure (.yield s') ∧ P (k + 1) s') :
    P n (forIn [0:n] init f : Id β).run := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have key : ∀ m k init, k + m = n → P k init →
      P n (forIn (List.range' k m 1) init f : Id β).run := by
    intro m
    induction m with
    | zero => intro k init hk h; rw [show n = k by omega]; exact h
    | succ m ih =>
      intro k init hk h
      obtain ⟨s', e, h'⟩ := hf k init (by omega) h
      rw [List.range'_succ, List.forIn_cons, e]
      exact ih (k + 1) s' (by omega) h'
  have := key n 0 init (by omega) h0
  simpa [Std.Legacy.Range.size] using this

theorem appendByteSlice_le (out src : ByteArray) {cursor limit : Nat} (hs : limit ≤ src.size) :
    (appendByteSlice out src cursor limit).size ≤ out.size + (limit - cursor) := by
  unfold appendByteSlice
  split
  · change (src.copySlice cursor out out.size (limit - cursor) false).data.size ≤ out.data.size + _
    unfold ByteArray.copySlice
    dsimp only
    simp only [Array.size_append, Array.size_extract]
    have e : out.size = out.data.size := rfl
    have e' : src.size = src.data.size := rfl
    omega
  · omega

/-- **The image is no longer than the pass-one buffer.** -/
theorem finalize_size_le {cb : CodeBuf} (hwf : X64RelaxFixupsWf cb) (offs : Array UInt32)
    (ptid : UInt32) : (finalizeX64CodeBuf cb offs ptid).1.size ≤ cb.bytes.size := by
  unfold finalizeX64CodeBuf
  dsimp only
  split
  · change (applyX64Rel32Fixups cb offs ptid).size ≤ _
    rw [applyX64Rel32Fixups_size (pcTableTargetId := ptid)]; exact Nat.le_refl _
  · simp only [Id.run_bind, Id.run_pure]
    generalize (forIn (m := Id) [0:cb.fixupCount]
      (Array.replicate cb.fixupCount false, _) _).run = F
    refine Nat.le_trans (appendByteSlice_le _ _ (Nat.le_refl _)) ?_
    generalize hG : (forIn (m := Id) [0:cb.fixupCount] (ByteArray.emptyWithCapacity _, 0) _).run = G
    have h : G.1.size ≤ G.2 ∧ G.2 ≤ cb.bytes.size ∧ ∀ i, cb.fixupCount ≤ i →
        i < cb.fixups.size → G.2 ≤ cb.fixups[i]!.1.toNat := by
      rw [← hG]
      refine forIn_range_idx (fun k (s : ByteArray × Nat) => s.1.size ≤ s.2 ∧
        s.2 ≤ cb.bytes.size ∧ ∀ i, k ≤ i → i < cb.fixups.size → s.2 ≤ cb.fixups[i]!.1.toNat)
        cb.fixupCount _ _ ⟨Nat.zero_le _, Nat.zero_le _, fun _ _ _ => Nat.zero_le _⟩ ?_
      rintro k ⟨out, cur⟩ hk ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3 ⊢
      have hk' : k < cb.fixups.size := hk
      have hcur := h3 k (Nat.le_refl _) hk'
      have hb := (hwf.inBounds k hk').1
      rw [← getElem!_pos _ k hk'] at hb
      have hnext : ∀ i, k + 1 ≤ i → i < cb.fixups.size →
          cb.fixups[k]!.1.toNat + 4 ≤ cb.fixups[i]!.1.toNat := fun i hi hin =>
        Nat.le_trans (hwf.ordered_lt (by omega) hin) (x64FixupSpanStart_le _)
      change ∃ s', (if F.1[k]! = true then _ else _) = _ ∧ _
      have e : cb.fixupAt k = cb.fixups[k]! := rfl
      split
      · split
        · refine ⟨_, rfl, ?_, ?_, ?_⟩
          · have := appendByteSlice_le out cb.bytes (cursor := cur)
              (limit := cb.fixups[k]!.1.toNat - 1) (by omega)
            simp only [ByteArray.size_push, e]; omega
          · simp only [e]; omega
          · simpa only [e] using hnext
        · refine ⟨_, rfl, ?_, ?_, ?_⟩
          · have := appendByteSlice_le out cb.bytes (cursor := cur)
              (limit := cb.fixups[k]!.1.toNat - 2) (by omega)
            simp only [ByteArray.size_push, e]; omega
          · simp only [e]; omega
          · simpa only [e] using hnext
      · refine ⟨_, rfl, ?_, ?_, ?_⟩
        · have := appendByteSlice_le out cb.bytes (cursor := cur)
            (limit := cb.fixups[k]!.1.toNat) (by omega)
          simp only [ByteArray.size_push, e]; omega
        · simp only [e]; omega
        · simpa only [e] using hnext
    obtain ⟨h1, h2, _⟩ := h
    omega

theorem appendByteSlice_go_size (src : ByteArray) : ∀ (rem idx : Nat) (acc : ByteArray),
    (appendByteSlice.go src rem idx acc).size = acc.size + rem
  | 0, _, _ => rfl
  | rem + 1, idx, acc => by
    rw [appendByteSlice.go, appendByteSlice_go_size src rem, ByteArray.size_push]; omega

theorem appendByteSlice_ge (out src : ByteArray) (cursor limit : Nat) :
    out.size + (limit - cursor) ≤ (appendByteSlice out src cursor limit).size := by
  unfold appendByteSlice
  split
  · split
    · rename_i hs
      change out.data.size + _ ≤
        (src.copySlice cursor out out.size (limit - cursor) false).data.size
      unfold ByteArray.copySlice
      dsimp only
      simp only [Array.size_append, Array.size_extract]
      have e : out.size = out.data.size := rfl
      have e' : src.size = src.data.size := rfl
      omega
    · rw [appendByteSlice_go_size]; exact Nat.le_refl _
  · omega

/-- **The pass-one buffer is at most three times the image**: a rewritten branch keeps two of its
    at most six bytes. This holds for every buffer, so a bound on the image bounds the buffer. -/
theorem finalize_size_ge (cb : CodeBuf) (offs : Array UInt32) (ptid : UInt32) :
    cb.bytes.size ≤ 3 * (finalizeX64CodeBuf cb offs ptid).1.size := by
  unfold finalizeX64CodeBuf
  dsimp only
  split
  · change _ ≤ 3 * (applyX64Rel32Fixups cb offs ptid).size
    rw [applyX64Rel32Fixups_size (pcTableTargetId := ptid)]; omega
  · simp only [Id.run_bind, Id.run_pure]
    generalize (forIn (m := Id) [0:cb.fixupCount]
      (Array.replicate cb.fixupCount false, _) _).run = F
    generalize hG : (forIn (m := Id) [0:cb.fixupCount] (ByteArray.emptyWithCapacity _, 0) _).run = G
    have h : G.2 ≤ 3 * G.1.size := by
      rw [← hG]
      refine forIn_range_idx (fun _ (s : ByteArray × Nat) => s.2 ≤ 3 * s.1.size)
        cb.fixupCount _ _ (Nat.zero_le _) ?_
      rintro k ⟨out, cur⟩ _ h1
      dsimp only at h1 ⊢
      change ∃ s', (if F.1[k]! = true then _ else _) = _ ∧ _
      split
      · split
        · refine ⟨_, rfl, ?_⟩
          have := appendByteSlice_ge out cb.bytes cur ((cb.fixupAt k).1.toNat - 1)
          simp only [ByteArray.size_push]; omega
        · refine ⟨_, rfl, ?_⟩
          have := appendByteSlice_ge out cb.bytes cur ((cb.fixupAt k).1.toNat - 2)
          simp only [ByteArray.size_push]; omega
      · refine ⟨_, rfl, ?_⟩
        have := appendByteSlice_ge out cb.bytes cur (cb.fixupAt k).1.toNat
        simp only [ByteArray.size_push]; omega
    have := appendByteSlice_ge G.1 cb.bytes G.2 cb.bytes.size
    omega

/-- `DriverFits` from the size of the image alone, given the number of target ids. -/
theorem DriverFits.of_code {ir : PackedIrProg} {plan : MachPlan}
    (hcode : 3 * (compileX64 ir plan).code.size < 2 ^ 31)
    (hids : (compileX64CodeBuf ir plan).2.size < 2 ^ 32) : DriverFits ir plan := by
  refine ⟨Nat.lt_of_le_of_lt ?_ hcode, hids⟩
  rw [compileX64_code]
  exact finalize_size_ge _ _ _

/-- The compiled image of a program that fits is below 2 GiB. -/
theorem DriverFits.image {ir : PackedIrProg} {plan : MachPlan} (h : DriverFits ir plan) :
    (compileX64 ir plan).code.size < 2 ^ 31 := by
  rw [compileX64_code]
  exact Nat.lt_of_le_of_lt (finalize_size_le (wf_compiled h) _ _) h.bytes

#trjitt_verify_axioms finalize_size_le
#trjitt_verify_axioms finalize_size_ge
#trjitt_verify_axioms DriverFits.of_code
#trjitt_verify_axioms DriverFits.image

/-- The offset of a target id in the relaxed image. -/
def finalAt (ir : PackedIrProg) (plan : MachPlan) (tid : Nat) : Nat :=
  x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
    (compileX64CodeBuf ir plan).2[tid]!.toNat

end Trjitt.Backend.X64DriverTotal
