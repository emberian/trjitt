import Trjitt.Backend.X64DriverHelpers

/-!
# Which descriptor a block's debit branches to

The driver maps block ids to out-of-compute targets through `oocMap`. For a plan of
`buildMachPlan` block `i` has id `i`, and every block that charges compute units has exactly one
descriptor, with the block's own bounds and charge. So the debit of block `i` branches to the
descriptor of block `i` (`planned_ooc`), whose code is placed by `compiled_ooc`.
-/

namespace Trjitt.Backend.X64DriverTotal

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

/-! ## The map -/

theorem oocMap_spec (ir : PackedIrProg) (inp : X64Stream.Input) :
    (oocMap ir inp).size = inp.headers.size ∧ ∀ x, x < inp.headers.size →
      ((oocMap ir inp)[x]! = 0xFFFFFFFF ∧
        ∀ j, j < inp.info.coldOocDescs.size → inp.info.coldOocDescs[j]!.blockId.toNat ≠ x) ∨
      ∃ j, j < inp.info.coldOocDescs.size ∧ inp.info.coldOocDescs[j]!.blockId.toNat = x ∧
        (oocMap ir inp)[x]! = oocId ir inp j := by
  let step : Nat → Array UInt32 → Array UInt32 := fun i arr =>
    if inp.info.coldOocDescs[i]!.blockId.toNat < arr.size then
      arr.set! inp.info.coldOocDescs[i]!.blockId.toNat (oocId ir inp i) else arr
  let g : Nat → Array UInt32 := fun k => Nat.rec (Array.replicate inp.headers.size 0xFFFFFFFF)
    (fun i a => step i a) k
  have hg : oocMap ir inp = g inp.info.coldOocDescs.size := by
    unfold oocMap
    simp only [Id.run_bind, Id.run_pure]
    refine forIn_range_states inp.info.coldOocDescs.size g _ fun i _ => ?_
    change _ = pure (ForInStep.yield (step i (g i)))
    simp only [step]
    split <;> rfl
  have key : ∀ k, (g k).size = inp.headers.size ∧ ∀ x, x < inp.headers.size →
      ((g k)[x]! = 0xFFFFFFFF ∧ ∀ j, j < k → inp.info.coldOocDescs[j]!.blockId.toNat ≠ x) ∨
      ∃ j, j < k ∧ inp.info.coldOocDescs[j]!.blockId.toNat = x ∧ (g k)[x]! = oocId ir inp j := by
    intro k
    induction k with
    | zero =>
      refine ⟨Array.size_replicate, fun x hx => Or.inl ⟨?_, fun j hj => absurd hj (Nat.not_lt_zero j)⟩⟩
      change (Array.replicate inp.headers.size (0xFFFFFFFF : UInt32))[x]! = _
      rw [getElem!_pos _ x (by rw [Array.size_replicate]; exact hx), Array.getElem_replicate]
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      have e : g (k + 1) = step k (g k) := rfl
      rw [e]
      simp only [step]
      split
      · rename_i hlt
        refine ⟨by rw [set!_size]; exact h1, fun x hx => ?_⟩
        by_cases hd : inp.info.coldOocDescs[k]!.blockId.toNat = x
        · right
          exact ⟨k, by omega, hd, by rw [← hd, set!_get!_eq _ hlt]⟩
        · rw [set!_get!_ne _ hd]
          rcases h2 x hx with ⟨a, b⟩ | ⟨j, a, b, c⟩
          · exact Or.inl ⟨a, fun j hj => by
              by_cases hjk : j = k
              · subst hjk; exact hd
              · exact b j (by omega)⟩
          · exact Or.inr ⟨j, by omega, b, c⟩
      · rename_i hlt
        refine ⟨h1, fun x hx => ?_⟩
        rcases h2 x hx with ⟨a, b⟩ | ⟨j, a, b, c⟩
        · exact Or.inl ⟨a, fun j hj => by
            by_cases hjk : j = k
            · subst hjk; omega
            · exact b j (by omega)⟩
        · exact Or.inr ⟨j, by omega, b, c⟩
  rw [hg]
  exact key _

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

/-- Blocks are disjoint and nonempty, so block `i` starts at slot `i` or later. -/
theorem planned_index_le (ir : PackedIrProg) (cfg : CfgSummary) (hn : ir.numSlots < 2 ^ 32) :
    ∀ i, i < (buildMachPlan ir cfg).blocks.size →
      i ≤ (buildMachPlan ir cfg).blocks[i]!.startPc.toNat
  | 0, _ => Nat.zero_le _
  | i + 1, hi => by
    have h1 := planned_index_le ir cfg hn i (by omega)
    have h2 := buildMachPlan_blocks_disjoint ir cfg hn (show i < i + 1 by omega) hi
    have h3 := buildMachPlan_block_lt ir cfg _
      (Array.getElem_mem_toList (show i < (buildMachPlan ir cfg).blocks.size by omega))
    rw [← getElem!_pos _ i (by omega)] at h3
    omega

/-- **The debit of a charging block branches to its own descriptor.** -/
theorem planned_ooc (ir : PackedIrProg) (cfg : CfgSummary) (hir : PackedIrWf ir)
    (h : DriverFits ir (buildMachPlan ir cfg)) {i : Nat}
    (hi : i < (buildMachPlan ir cfg).blocks.size)
    (hc : 0 < (buildMachPlan ir cfg).blocks[i]!.blockMaxCu.toNat) :
    ∃ j, j < (buildMachPlan ir cfg).coldOocDescs.size ∧
      oocTgtAt ir (X64Stream.ofPlan (buildMachPlan ir cfg)) i =
        some (oocId ir (X64Stream.ofPlan (buildMachPlan ir cfg)) j) ∧
      (buildMachPlan ir cfg).coldOocDescs[j]! =
        X64Stream.header (buildMachPlan ir cfg).blocks[i]! := by
  have hf := fixedIds_lt h
  have hn : ir.numSlots < 2 ^ 32 := by unfold fixedIds at hf; omega
  have D := planned_descs ir cfg
  have hw := (buildMachPlan_wf ir cfg hir hn).blocks_cov _ (Array.getElem_mem_toList hi)
  rw [← getElem!_pos _ i hi] at hw
  have hle := planned_index_le ir cfg hn i hi
  have hbid : (buildMachPlan ir cfg).blocks[i]!.blockId.toNat = i := by
    rw [D.id i hi]; exact toUInt32_toNat_of_lt (by omega)
  have hblk : ((X64Stream.ofPlan (buildMachPlan ir cfg)).block i).blockId.toNat = i := by
    rw [ofPlan_block _ i hi]; exact hbid
  obtain ⟨hsz, hspec⟩ := oocMap_spec ir (X64Stream.ofPlan (buildMachPlan ir cfg))
  have hi' : i < (X64Stream.ofPlan (buildMachPlan ir cfg)).headers.size := by
    rw [ofPlan_headers_size]; exact hi
  have hraw : oocRawAt ir (X64Stream.ofPlan (buildMachPlan ir cfg)) i =
      (oocMap ir (X64Stream.ofPlan (buildMachPlan ir cfg)))[i]! := by
    unfold oocRawAt
    rw [hblk, ite_eq_left (by rw [hsz]; exact hi')]
  rcases hspec i hi' with ⟨_, hno⟩ | ⟨j, hj, hjb, he⟩
  · obtain ⟨j, hj, e⟩ := D.full i hi hc
    refine absurd ?_ (hno j hj)
    change (buildMachPlan ir cfg).coldOocDescs[j]!.blockId.toNat = i
    rw [e]; exact hbid
  · have hj' : j < (buildMachPlan ir cfg).coldOocDescs.size := hj
    refine ⟨j, hj', ?_, ?_⟩
    · unfold oocTgtAt
      rw [hraw, he, ite_eq_right]
      intro hb
      have hv := congrArg UInt32.toNat (beq_iff_eq.mp hb)
      rw [oocId_toNat ir _ hf hj] at hv
      change ir.numSlots + 20 + j = 4294967295 at hv
      change ir.numSlots + 20 + (buildMachPlan ir cfg).coldOocDescs.size < 2 ^ 32 at hf
      omega
    · obtain ⟨k, hk, e⟩ := D.sound j hj'
      have hkb : (buildMachPlan ir cfg).coldOocDescs[j]!.blockId.toNat = i := hjb
      rw [e] at hkb
      have hk2 : (buildMachPlan ir cfg).blocks[k]!.blockId.toNat = i := hkb
      rw [D.id k hk] at hk2
      have hkl := planned_index_le ir cfg hn k hk
      have hkw := (buildMachPlan_wf ir cfg hir hn).blocks_cov _ (Array.getElem_mem_toList hk)
      rw [← getElem!_pos _ k hk] at hkw
      rw [toUInt32_toNat_of_lt (by omega)] at hk2
      rw [e, hk2]

#trjitt_verify_axioms oocMap_spec
#trjitt_verify_axioms planned_descs
#trjitt_verify_axioms planned_starts
#trjitt_verify_axioms planned_ooc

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

/-! ## The covered block, with nothing left to assume about the driver -/

section Payoff

open ZellicX86
open Trjitt.Tactics
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Step
open Trjitt.Emit.X64Stepper
open Trjitt.Emit.X64Encoder
open Trjitt.Backend.CodeSep
open Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64LayoutProofs
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64Rel
open Trjitt.Backend.CfgTraceSim

/-- The offset of a target id in the relaxed image. -/
def finalAt (ir : PackedIrProg) (plan : MachPlan) (tid : Nat) : Nat :=
  x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2
    (compileX64CodeBuf ir plan).2[tid]!.toNat

/-- **A funded entry into a covered block of a planned program.** `coveredBlock_trace_compiled_wf`
    at the driver's own state, kind, routes and target ids for block `i`. Control starts at the
    offset the final table binds to the block's pc and ends at the one it binds to the jump's
    target. What remains are facts about the block (no vector state to clear, no loop selected,
    covered slots ending in `ja`) and the size of the program. -/
theorem coveredBlock_compiled (a : X64Arch) (base : Addr) (L : X64Site)
    (ir : PackedIrProg) (cfg : CfgSummary) (hir : PackedIrWf ir)
    (h : DriverFits ir (buildMachPlan ir cfg))
    {i : Nat}
    (hi : i < (buildMachPlan ir cfg).blocks.size) {pcJ cuJ len : Nat} {off : Int16}
    (sys : SyscallHandler)
    {entry : PackedIrState → X64Arch.MachineState → Prop}
    {halt : ExitCode → VmState → X64Arch.MachineState → Prop}
    (hclear : clearAt ir (drvInp (buildMachPlan ir cfg)) i = 0)
    (hord : LoopSuperblock.select? ir ((drvInp (buildMachPlan ir cfg)).block i)
      (kindAt ir (drvInp (buildMachPlan ir cfg)) i)
      (if childOocAt ir (drvInp (buildMachPlan ir cfg)) i == 0xffffffff then none
        else childAt (drvInp (buildMachPlan ir cfg)) i) = none)
    (hs : ((drvInp (buildMachPlan ir cfg)).block i).slices.isEmpty = true)
    (hrun : Run (coveredIn (buildMachPlan ir cfg)) ir
      (blockEnv (hotPlan (drvInp (buildMachPlan ir cfg)))
        ((drvInp (buildMachPlan ir cfg)).block i) (drvXmm ir (drvInp (buildMachPlan ir cfg))))
      (buildMachPlan ir cfg).blocks[i]!.startPc.toNat 0 pcJ cuJ len)
    (hja : ir.getSlot pcJ = .ja off) (hpcJ : pcJ < (buildMachPlan ir cfg).blocks[i]!.endPc.toNat)
    (hend : (buildMachPlan ir cfg).blocks[i]!.endPc.toNat ≤ pcJ + 1)
    (hcostLo : len + 1 ≤ (buildMachPlan ir cfg).blocks[i]!.blockMaxCu.toNat)
    (hcost31 : (buildMachPlan ir cfg).blocks[i]!.blockMaxCu.toNat < 2 ^ 31)
    {st : PackedIrState} {ms : X64Arch.MachineState}
    (hpc : st.vm.pc = (buildMachPlan ir cfg).blocks[i]!.startPc.toNat)
    (hcold : st.coldMidBlock = false)
    (hfund : ((buildMachPlan ir cfg).blocks[i]!.blockMaxCu.toNat : Int) ≤ st.vm.cu.toInt)
    (hrel : X64Boundary ms.1 st 0)
    (hat : X64At a.profile.feat base (compileX64 ir (buildMachPlan ir cfg)).code
      (finalAt ir (buildMachPlan ir cfg) (buildMachPlan ir cfg).blocks[i]!.startPc.toNat) ms.1)
    (hI : Inv a.profile.feat L st ms.1)
    (hentry : ∀ (st' : PackedIrState) (mt : X64Arch.MachineState),
      st'.vm.pc = jumpTargetPc pcJ off → st'.coldMidBlock = false → X64Boundary mt.1 st' 0 →
      X64At a.profile.feat base (compileX64 ir (buildMachPlan ir cfg)).code
        (finalAt ir (buildMachPlan ir cfg) (jumpId ir (jumpTargetPc pcJ off))) mt.1 →
      Inv a.profile.feat L st' mt.1 → entry st' mt) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN a.machine k ms mt ∧
      CfgTrace a.machine Bnd ir (buildMachPlan ir cfg) sys entry halt
        (buildMachPlan ir cfg).blocks[i]!.blockMaxCu.toNat st mt := by
  have hf := fixedIds_lt h
  have hn : ir.numSlots < 2 ^ 32 := by unfold fixedIds at hf; omega
  have hsw := planned_starts ir cfg hir hn
  have hi' : i < (drvInp (buildMachPlan ir cfg)).headers.size := by
    rw [ofPlan_headers_size]; exact hi
  have hblk := ofPlan_block (buildMachPlan ir cfg) i hi
  have eS : ((drvInp (buildMachPlan ir cfg)).block i).startPc =
      (buildMachPlan ir cfg).blocks[i]!.startPc := by rw [hblk]; rfl
  have eE : ((drvInp (buildMachPlan ir cfg)).block i).endPc =
      (buildMachPlan ir cfg).blocks[i]!.endPc := by rw [hblk]; rfl
  have eC : ((drvInp (buildMachPlan ir cfg)).block i).blockMaxCu =
      (buildMachPlan ir cfg).blocks[i]!.blockMaxCu := by rw [hblk]; rfl
  obtain ⟨j, hj, hooc, _⟩ := planned_ooc ir cfg hir h hi (by omega)
  have LB := compiled_block h hsw hi'
  have LO := compiled_ooc h (i := j) hj
  have hl := labelSt_eq ir (drvInp (buildMachPlan ir cfg)) hclear
  rw [hl] at LB
  have hT : ((est ir (drvInp (buildMachPlan ir cfg)) i).markTargetHere
      ((drvInp (buildMachPlan ir cfg)).block i).startPc).targets =
      drvTargets ir (drvInp (buildMachPlan ir cfg)) := by
    rw [markTargetHere_targets]
    exact (walk_blockIn ir _ 0 i _).targets.trans (hot_ok ir _ i).targets
  have hJ := compiled_jump h (jumpTargetPc pcJ off)
  have hId := jumpId_eq h hT (jumpTargetPc pcJ off)
  have hB := compiled_bound h hsw hi' (jumpTargetPc pcJ off)
  rw [hl] at hB
  have hcov := (buildMachPlan_wf ir cfg hir hn).blocks_cov _ (Array.getElem_mem_toList hi)
  rw [← getElem!_pos _ i hi] at hcov
  have hext : X64Ext (emitX64Block ir (hotPlan (drvInp (buildMachPlan ir cfg)))
      (est ir (drvInp (buildMachPlan ir cfg)) i) i ((drvInp (buildMachPlan ir cfg)).block i)
      (nextPcAt (drvInp (buildMachPlan ir cfg)) i)
      (some (oocId ir (drvInp (buildMachPlan ir cfg)) j))
      (kindAt ir (drvInp (buildMachPlan ir cfg)) i) (hot ir (drvInp (buildMachPlan ir cfg)) i).2
      (routeAt ir (drvInp (buildMachPlan ir cfg)) i (hot ir (drvInp (buildMachPlan ir cfg)) i).1)
      (childOocAt ir (drvInp (buildMachPlan ir cfg)) i) (drvXmm ir (drvInp (buildMachPlan ir cfg)))
      (childAt (drvInp (buildMachPlan ir cfg)) i)).cb
      (compileX64CodeBuf ir (buildMachPlan ir cfg)).1 := by
    rw [← hooc]; exact LB.ext
  rw [← eS] at hrun hpc hat
  rw [← eE] at hpcJ hend
  rw [← eC] at hcostLo hcost31 hfund ⊢
  refine coveredBlock_trace_compiled_wf a base L ir (hotPlan (drvInp (buildMachPlan ir cfg)))
    (buildMachPlan ir cfg) (est ir (drvInp (buildMachPlan ir cfg)) i) i
    ((drvInp (buildMachPlan ir cfg)).block i) (nextPcAt (drvInp (buildMachPlan ir cfg)) i)
    (oocId ir (drvInp (buildMachPlan ir cfg)) j) (kindAt ir (drvInp (buildMachPlan ir cfg)) i)
    (hot ir (drvInp (buildMachPlan ir cfg)) i).2
    (routeAt ir (drvInp (buildMachPlan ir cfg)) i (hot ir (drvInp (buildMachPlan ir cfg)) i).1)
    (childOocAt ir (drvInp (buildMachPlan ir cfg)) i) (drvXmm ir (drvInp (buildMachPlan ir cfg)))
    (childAt (drvInp (buildMachPlan ir cfg)) i) sys hclear (fun _ => hord) hs hrun hja hpcJ hend
    (by rw [eE] at hpcJ; omega) hcostLo hcost31 LB.wf hext h.bytes h.image LO.lt LO.valid LO.inside
    (by rw [hId]; exact hJ.1) (by rw [hId]; exact hJ.2.1) ?_ (by rw [hId]; exact hJ.2.2)
    hpc hcold hfund hrel (by rw [← LB.offset]; exact hat) hI (by rw [hId]; exact hentry)
  rw [boundOffset_get _ _ (by rw [hT]; rfl), hId]
  exact hB

#trjitt_verify_axioms coveredBlock_compiled

end Payoff

end Trjitt.Backend.X64DriverTotal
