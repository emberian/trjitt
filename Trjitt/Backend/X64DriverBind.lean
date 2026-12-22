import Trjitt.Backend.X64DriverChain

/-!
# Final bindings of the fixed ids

The shared code, the cold stepper and the tables bind each helper label once, so the offset a
label gets is the one the final target table holds. `tail_*` give the stretch from each helper
to the end; `remap_mono` and `inside_of_next` place a bound offset inside the relaxed image.
-/

namespace Trjitt.Backend.X64DriverTotal

open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64Emit
open Trjitt.Backend.X64ColdStepper
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.CodeSep
open Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64LayoutProofs
open Trjitt.Backend.X64DriverWalk

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-! ## Relaxed offsets -/

theorem saved_le_span {cb : CodeBuf} (hwf : X64RelaxFixupsWf cb) {i : Nat}
    (hi : i < cb.fixups.size) (offs : Array UInt32) :
    x64FixupSaved offs cb.fixups[i]! + x64FixupSpanStart cb.fixups[i]! ≤
      cb.fixups[i]!.1.toNat + 4 := by
  have hb := hwf.inBounds i hi
  rw [← getElem!_pos _ i hi] at hb
  dsimp only at hb
  generalize cb.fixups[i]! = f at hb
  obtain ⟨p, t, k⟩ := f
  dsimp only at hb
  unfold x64FixupSaved x64FixupSpanStart x64FixupShrinks
  dsimp only
  by_cases h2 : k = fixupKindJmpRelax
  · have := hb.2.1 h2
    subst h2
    simp only [beq_self_eq_true, ↓reduceIte]
    (repeat' split) <;> omega
  · by_cases h3 : k = fixupKindJccRelax
    · have := hb.2.2 h3
      subst h3
      simp only [show (fixupKindJccRelax == fixupKindJmpRelax) = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      (repeat' split) <;> omega
    · simp only [beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h3, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte]
      omega

/-- Relaxation keeps the order of offsets, from an instruction boundary on. -/
theorem remap_mono {cb : CodeBuf} (hwf : X64RelaxFixupsWf cb) (offs : Array UInt32)
    {lo hi : Nat} (hle : lo ≤ hi) (hv : ValidX64TargetOff cb lo) :
    x64RemapOff cb offs lo ≤ x64RemapOff cb offs hi := by
  let F := fun (off k : Nat) => foldRange k 0 (fun i acc =>
    if cb.fixups[i]!.1.toNat + 4 ≤ off then acc + x64FixupSaved offs cb.fixups[i]! else acc)
  have key : ∀ k, k ≤ cb.fixups.size →
      F hi k + lo ≤ F lo k + hi ∧
      (∀ j, j < cb.fixups.size → k ≤ j → lo ≤ x64FixupSpanStart cb.fixups[j]! →
        F hi k + lo ≤ F lo k + x64FixupSpanStart cb.fixups[j]!) := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨by simpa [F] using hle, fun j _ _ h => by simpa [F] using h⟩
    | succ k ih =>
      intro hk
      obtain ⟨i1, i3⟩ := ih (by omega)
      have hs := saved_le_span hwf (by omega : k < cb.fixups.size) offs
      have eh : F hi (k + 1) = if cb.fixups[k]!.1.toNat + 4 ≤ hi then
          F hi k + x64FixupSaved offs cb.fixups[k]! else F hi k := by simp [F]
      have el : F lo (k + 1) = if cb.fixups[k]!.1.toNat + 4 ≤ lo then
          F lo k + x64FixupSaved offs cb.fixups[k]! else F lo k := by simp [F]
      by_cases h : cb.fixups[k]!.1.toNat + 4 ≤ lo
      · rw [eh, el, ite_eq_left (by omega), ite_eq_left h]
        exact ⟨by omega, fun j hj hkj hl => by have := i3 j hj (by omega) hl; omega⟩
      · have hsp : lo ≤ x64FixupSpanStart cb.fixups[k]! :=
          (hv.2 k (by omega)).resolve_left h
        have h3 := i3 k (by omega) (Nat.le_refl _) hsp
        rw [eh, el, ite_eq_right h]
        split
        · refine ⟨by omega, fun j hj hkj _ => ?_⟩
          have := hwf.ordered_lt (i := k) (j := j) (by omega) hj
          omega
        · exact ⟨i1, fun j hj hkj hl => i3 j hj (by omega) hl⟩
  have h := (key cb.fixups.size (Nat.le_refl _)).1
  have hs := x64SavedUpTo_le_self hwf offs lo
  have eh : F hi cb.fixups.size = x64SavedUpTo cb offs hi := rfl
  have el : F lo cb.fixups.size = x64SavedUpTo cb offs lo := rfl
  rw [eh, el] at h
  unfold x64RemapOff
  omega

/-- A cursor with fixup-free code behind it relaxes to an offset inside the image. -/
theorem inside_of_next {b b' cb : CodeBuf} (offs : Array UInt32) (ptid : UInt32)
    (hw : CodeBufFixupsWf b) (hfix : b'.fixups = b.fixups) (hlt : b.bytes.size < b'.bytes.size)
    (ext : X64Ext b' cb) (wf : X64RelaxFixupsWf cb) :
    x64RemapOff cb offs b.bytes.size < (finalizeX64CodeBuf cb offs ptid).1.size := by
  have h := (emittedAt_final offs ptid hw hfix (Nat.le_of_lt hlt) ext wf).1
  have := h.2.1
  omega

/-! ## Numeric ids -/

section Ids

variable (ir : PackedIrProg) (inp : X64Stream.Input)

/-- Id `i` is one of the fixed ids at the offsets `ks` past the guest pcs. -/
def At (ks : List Nat) (i : Nat) : Prop := ∃ k ∈ ks, i = ir.numSlots + k

theorem At.left {ks ls : List Nat} {i : Nat} : At ir ks i → At ir (ks ++ ls) i :=
  fun ⟨k, h, e⟩ => ⟨k, List.mem_append_left _ h, e⟩

theorem At.right {ks ls : List Nat} {i : Nat} : At ir ls i → At ir (ks ++ ls) i :=
  fun ⟨k, h, e⟩ => ⟨k, List.mem_append_right _ h, e⟩

theorem fixed_toNat {k : Nat} (h : fixedIds ir inp < 2 ^ 32) (hk : k < 20) :
    (ir.numSlots + k).toUInt32.toNat = ir.numSlots + k :=
  toUInt32_toNat_of_lt (by unfold fixedIds at h; omega)

theorem oocId_toNat {i : Nat} (h : fixedIds ir inp < 2 ^ 32)
    (hi : i < inp.info.coldOocDescs.size) :
    (oocId ir inp i).toNat = ir.numSlots + 20 + i := by
  unfold fixedIds at h
  change ((ir.numSlots + 20).toUInt32 + i.toUInt32).toNat = _
  rw [UInt32.toNat_add, toUInt32_toNat_of_lt (by omega), toUInt32_toNat_of_lt (by omega)]
  omega

/-! ## From each helper to the end -/

/-- What a stretch of shared code hands on: the skip-free targets and the ids it binds. -/
structure Tail (ks : List Nat) (s : EmitState) : Prop where
  skip  : s.targets.skip = 0
  reach : Reach (At ir ks) s (sEnd ir inp)

theorem Tail.cons {ks : List Nat} {j : List Nat} {s t : EmitState}
    (h : Reach (At ir j) s t) (hs : s.targets.skip = 0) (T : Tail ir inp ks t) :
    Tail ir inp (j ++ ks) s :=
  ⟨hs, (h.mono fun _ => At.left ir).trans (T.reach.mono fun _ => At.right ir)⟩

/-- Below 4 Gi ids and 4 GiB of code at the end, hence everywhere before. -/
theorem small_of_reach {M : Nat → Prop} {s t : EmitState} (h : Reach M s t) (hS : Small t) :
    Small s :=
  ⟨Nat.lt_of_le_of_lt h.tab.size hS.1, Nat.lt_of_le_of_lt h.tab.cb.le hS.2⟩

/-- A state of the shared code: what later phases need of it. -/
structure Stage (s : EmitState) : Prop where
  skip : s.targets.skip = 0
  base : fixedIds ir inp ≤ s.targetOffs.size
  tab  : TabOk s.cb s.targetOffs

theorem Stage.next {M : Nat → Prop} {s t : EmitState} (h : Stage ir inp s) (r : Reach M s t)
    (hS : t.cb.bytes.size < 2 ^ 32) : Stage ir inp t :=
  ⟨by rw [r.targets]; exact h.skip, Nat.le_trans h.base r.tab.size, r.tab.ok hS h.tab⟩

variable (hfix : fixedIds ir inp < 2 ^ 32) (hsk : (sFault ir inp).targets.skip = 0)
  (hS : Small (sEnd ir inp))
include hfix hsk

omit hsk in
theorem at_one {k : Nat} (hk : k < 20) {i : Nat} (h : i = (ir.numSlots + k).toUInt32.toNat) :
    At ir [k] i := ⟨k, List.mem_singleton_self k, by rw [h, fixed_toNat ir inp hfix hk]⟩

omit hfix hsk in
theorem skip_next {M : Nat → Prop} {s t : EmitState} (hs : s.targets.skip = 0)
    (r : Reach M s t) : t.targets.skip = 0 := by rw [r.targets]; exact hs

theorem r_overrun : Reach (At ir [9]) (sFault ir inp) (sOverrun ir inp) :=
  (reach_overrun _ hsk).mono fun _ => at_one ir inp hfix (k := 9) (by decide)

theorem sk_overrun : (sOverrun ir inp).targets.skip = 0 := skip_next hsk (r_overrun ir inp hfix hsk)

theorem r_epilogue : Reach (At ir [0]) (sOverrun ir inp) (sEpilogue ir inp) :=
  (reach_epilogue _ (sk_overrun ir inp hfix hsk)).mono fun _ =>
    at_one ir inp hfix (k := 0) (by decide)

theorem sk_epilogue : (sEpilogue ir inp).targets.skip = 0 :=
  skip_next (sk_overrun ir inp hfix hsk) (r_epilogue ir inp hfix hsk)

theorem r_faultShared : Reach (At ir [3]) (sEpilogue ir inp) (sFaultShared ir inp) :=
  (reach_faultShared _ (sk_epilogue ir inp hfix hsk)).mono fun _ =>
    at_one ir inp hfix (k := 3) (by decide)

theorem sk_faultShared : (sFaultShared ir inp).targets.skip = 0 :=
  skip_next (sk_epilogue ir inp hfix hsk) (r_faultShared ir inp hfix hsk)

theorem r_oocPure : Reach (At ir [5, 6]) (sFaultShared ir inp) (sOocPure ir inp) :=
  (reach_oocPure _ (sk_faultShared ir inp hfix hsk)).mono fun _ h => h.elim
    (fun h => At.left ir (ks := [5]) (ls := [6]) (at_one ir inp hfix (k := 5) (by decide) h))
    (fun h => At.right ir (ks := [5]) (ls := [6]) (at_one ir inp hfix (k := 6) (by decide) h))

theorem sk_oocPure : (sOocPure ir inp).targets.skip = 0 :=
  skip_next (sk_faultShared ir inp hfix hsk) (r_oocPure ir inp hfix hsk)

theorem r_refresh : Reach (At ir [18]) (sOocPure ir inp) (sRefresh ir inp) :=
  (reach_refresh _ (sk_oocPure ir inp hfix hsk)).mono fun _ =>
    at_one ir inp hfix (k := 18) (by decide)

theorem sk_refresh : (sRefresh ir inp).targets.skip = 0 :=
  skip_next (sk_oocPure ir inp hfix hsk) (r_refresh ir inp hfix hsk)

theorem r_load : Reach (At ir [1]) (sRefresh ir inp) (sLoad ir inp) :=
  (reach_load _ (sk_refresh ir inp hfix hsk)).mono fun _ =>
    at_one ir inp hfix (k := 1) (by decide)

theorem sk_load : (sLoad ir inp).targets.skip = 0 :=
  skip_next (sk_refresh ir inp hfix hsk) (r_load ir inp hfix hsk)

theorem r_store : Reach (At ir [2]) (sLoad ir inp) (sStore ir inp) :=
  (reach_store _ (sk_load ir inp hfix hsk)).mono fun _ =>
    at_one ir inp hfix (k := 2) (by decide)

theorem sk_store : (sStore ir inp).targets.skip = 0 :=
  skip_next (sk_load ir inp hfix hsk) (r_store ir inp hfix hsk)

theorem r_syscall : Reach (At ir [8]) (sStore ir inp) (sSyscall ir inp) :=
  (reach_syscall _ (sk_store ir inp hfix hsk)).mono fun _ =>
    at_one ir inp hfix (k := 8) (by decide)

theorem sk_syscall : (sSyscall ir inp).targets.skip = 0 :=
  skip_next (sk_store ir inp hfix hsk) (r_syscall ir inp hfix hsk)

theorem r_extLoad : Reach (At ir [10]) (sSyscall ir inp) (sExtLoad ir inp) :=
  (reach_extLoad _ (sk_syscall ir inp hfix hsk)).mono fun _ =>
    at_one ir inp hfix (k := 10) (by decide)

theorem sk_extLoad : (sExtLoad ir inp).targets.skip = 0 :=
  skip_next (sk_syscall ir inp hfix hsk) (r_extLoad ir inp hfix hsk)

theorem r_extStore : Reach (At ir [11]) (sExtLoad ir inp) (sExtStore ir inp) :=
  (reach_extStore _ (sk_extLoad ir inp hfix hsk)).mono fun _ =>
    at_one ir inp hfix (k := 11) (by decide)

theorem sk_extStore : (sExtStore ir inp).targets.skip = 0 :=
  skip_next (sk_extLoad ir inp hfix hsk) (r_extStore ir inp hfix hsk)

theorem r_runEntry : Reach (At ir [12, 13, 14]) (sExtStore ir inp) (sRunEntry ir inp) :=
  (reach_runEntry _ (sk_extStore ir inp hfix hsk)).mono fun i h => by
    rcases h with h | h | h
    · exact ⟨12, by simp, by rw [h]; exact fixed_toNat ir inp hfix (k := 12) (by decide)⟩
    · exact ⟨13, by simp, by rw [h]; exact fixed_toNat ir inp hfix (k := 13) (by decide)⟩
    · exact ⟨14, by simp, by rw [h]; exact fixed_toNat ir inp hfix (k := 14) (by decide)⟩

theorem sk_runEntry : (sRunEntry ir inp).targets.skip = 0 :=
  skip_next (sk_extStore ir inp hfix hsk) (r_runEntry ir inp hfix hsk)

theorem r_midEntry : Reach (At ir [19]) (sRunEntry ir inp) (sMidEntry ir inp) :=
  (reach_midEntry _ (sk_runEntry ir inp hfix hsk)).mono fun _ =>
    at_one ir inp hfix (k := 19) (by decide)

theorem sk_midEntry : (sMidEntry ir inp).targets.skip = 0 :=
  skip_next (sk_runEntry ir inp hfix hsk) (r_midEntry ir inp hfix hsk)

omit hfix hsk in
theorem core_targets : (sCore ir inp).targets = (sMidEntry ir inp).targets := by
  unfold sCore corePhase
  split
  · have h := markTargetHere_targets (sMidEntry ir inp) (drvTargets ir inp).coldStepCore
    revert h
    generalize (sMidEntry ir inp).markTargetHere (drvTargets ir inp).coldStepCore = m
    intro h
    rcases m with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
    exact h
  · rfl

theorem sk_core : (sCore ir inp).targets.skip = 0 := by
  rw [core_targets]; exact sk_midEntry ir inp hfix hsk

theorem r_faultTable : Reach (At ir [4]) (sCore ir inp) (sFaultTable ir inp) :=
  (reach_faultTable _ (sk_core ir inp hfix hsk)).mono fun _ =>
    at_one ir inp hfix (k := 4) (by decide)

theorem sk_faultTable : (sFaultTable ir inp).targets.skip = 0 :=
  skip_next (sk_core ir inp hfix hsk) (r_faultTable ir inp hfix hsk)

theorem r_pool : Reach (At ir [17]) (sFaultTable ir inp) (sPool ir inp) :=
  (reach_pool _ (sk_faultTable ir inp hfix hsk)).mono fun _ =>
    at_one ir inp hfix (k := 17) (by decide)

theorem sk_pool : (sPool ir inp).targets.skip = 0 :=
  skip_next (sk_faultTable ir inp hfix hsk) (r_pool ir inp hfix hsk)

theorem r_end : Reach (At ir [7]) (sPool ir inp) (sEnd ir inp) :=
  (reach_pcTable _ _ _ (sk_pool ir inp hfix hsk)).mono fun _ =>
    at_one ir inp hfix (k := 7) (by decide)

theorem t_pool : Tail ir inp [7] (sPool ir inp) :=
  ⟨sk_pool ir inp hfix hsk, r_end ir inp hfix hsk⟩

theorem t_faultTable : Tail ir inp [17, 7] (sFaultTable ir inp) :=
  .cons ir inp (r_pool ir inp hfix hsk) (sk_faultTable ir inp hfix hsk) (t_pool ir inp hfix hsk)

theorem t_core : Tail ir inp [4, 17, 7] (sCore ir inp) :=
  .cons ir inp (r_faultTable ir inp hfix hsk) (sk_core ir inp hfix hsk) (t_faultTable ir inp hfix hsk)

include hS

theorem r_core : Reach (At ir [16]) (sMidEntry ir inp) (sCore ir inp) :=
  (reach_core _ _ (sk_midEntry ir inp hfix hsk)
    (small_of_reach (t_core ir inp hfix hsk).reach hS).1).mono fun _ =>
      at_one ir inp hfix (k := 16) (by decide)

theorem t_midEntry : Tail ir inp [16, 4, 17, 7] (sMidEntry ir inp) :=
  .cons ir inp (r_core ir inp hfix hsk hS) (sk_midEntry ir inp hfix hsk) (t_core ir inp hfix hsk)

theorem t_runEntry : Tail ir inp [19, 16, 4, 17, 7] (sRunEntry ir inp) :=
  .cons ir inp (r_midEntry ir inp hfix hsk) (sk_runEntry ir inp hfix hsk)
    (t_midEntry ir inp hfix hsk hS)

theorem t_extStore : Tail ir inp [12, 13, 14, 19, 16, 4, 17, 7] (sExtStore ir inp) :=
  .cons ir inp (r_runEntry ir inp hfix hsk) (sk_extStore ir inp hfix hsk)
    (t_runEntry ir inp hfix hsk hS)

theorem t_extLoad : Tail ir inp [11, 12, 13, 14, 19, 16, 4, 17, 7] (sExtLoad ir inp) :=
  .cons ir inp (r_extStore ir inp hfix hsk) (sk_extLoad ir inp hfix hsk)
    (t_extStore ir inp hfix hsk hS)

theorem t_syscall : Tail ir inp [10, 11, 12, 13, 14, 19, 16, 4, 17, 7] (sSyscall ir inp) :=
  .cons ir inp (r_extLoad ir inp hfix hsk) (sk_syscall ir inp hfix hsk)
    (t_extLoad ir inp hfix hsk hS)

theorem t_store : Tail ir inp [8, 10, 11, 12, 13, 14, 19, 16, 4, 17, 7] (sStore ir inp) :=
  .cons ir inp (r_syscall ir inp hfix hsk) (sk_store ir inp hfix hsk) (t_syscall ir inp hfix hsk hS)

theorem t_load : Tail ir inp [2, 8, 10, 11, 12, 13, 14, 19, 16, 4, 17, 7] (sLoad ir inp) :=
  .cons ir inp (r_store ir inp hfix hsk) (sk_load ir inp hfix hsk) (t_store ir inp hfix hsk hS)

theorem t_refresh : Tail ir inp [1, 2, 8, 10, 11, 12, 13, 14, 19, 16, 4, 17, 7] (sRefresh ir inp) :=
  .cons ir inp (r_load ir inp hfix hsk) (sk_refresh ir inp hfix hsk) (t_load ir inp hfix hsk hS)

theorem t_oocPure : Tail ir inp [18, 1, 2, 8, 10, 11, 12, 13, 14, 19, 16, 4, 17, 7]
    (sOocPure ir inp) :=
  .cons ir inp (r_refresh ir inp hfix hsk) (sk_oocPure ir inp hfix hsk) (t_refresh ir inp hfix hsk hS)

theorem t_faultShared : Tail ir inp [5, 6, 18, 1, 2, 8, 10, 11, 12, 13, 14, 19, 16, 4, 17, 7]
    (sFaultShared ir inp) :=
  .cons ir inp (r_oocPure ir inp hfix hsk) (sk_faultShared ir inp hfix hsk)
    (t_oocPure ir inp hfix hsk hS)

theorem t_epilogue : Tail ir inp [3, 5, 6, 18, 1, 2, 8, 10, 11, 12, 13, 14, 19, 16, 4, 17, 7]
    (sEpilogue ir inp) :=
  .cons ir inp (r_faultShared ir inp hfix hsk) (sk_epilogue ir inp hfix hsk)
    (t_faultShared ir inp hfix hsk hS)

theorem t_overrun : Tail ir inp [0, 3, 5, 6, 18, 1, 2, 8, 10, 11, 12, 13, 14, 19, 16, 4, 17, 7]
    (sOverrun ir inp) :=
  .cons ir inp (r_epilogue ir inp hfix hsk) (sk_overrun ir inp hfix hsk)
    (t_epilogue ir inp hfix hsk hS)

/-- All the shared code: every fixed helper id except the depth-fault label. -/
theorem t_fault : Tail ir inp [9, 0, 3, 5, 6, 18, 1, 2, 8, 10, 11, 12, 13, 14, 19, 16, 4, 17, 7]
    (sFault ir inp) :=
  .cons ir inp (r_overrun ir inp hfix hsk) hsk (t_overrun ir inp hfix hsk hS)

end Ids

#trjitt_verify_axioms remap_mono
#trjitt_verify_axioms inside_of_next
#trjitt_verify_axioms t_fault

end Trjitt.Backend.X64DriverTotal
