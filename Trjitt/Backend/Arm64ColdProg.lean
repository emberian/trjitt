import Trjitt.Backend.Arm64Sym
import Trjitt.Backend.Arm64DriverIds
import Trjitt.Backend.Arm64CallLinks

/-!
# Emitted ARM64 code with its own labels

The shared cold stepper allocates its branch targets and binds them while it emits. `L` is one step of such an
emission, `emitL` runs a list of them, and `LAt` is the list in the relocated image, where a label is the fact that
its id lands there. `placed` goes from one to the other.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64OpSimAlu Trjitt.Backend.Arm64OpSim
open Trjitt.Backend.Arm64Relocation Trjitt.Backend.Arm64BranchHost Trjitt.Backend.Arm64IsaLemmas

/-- One step of an emission that owns target ids. -/
inductive L where
  /-- A word. -/
  | w (op : BitVec 32)
  /-- A word with a fixup. -/
  | fx (op : BitVec 32) (tgt : UInt32) (kind : UInt8)
  /-- A 64-bit constant. -/
  | mv (rd : BitVec 5) (u : UInt64)
  /-- The binding of the `k`-th own id. -/
  | lab (k : Nat)
  /-- An allocation. -/
  | al

/-- The id of the `k`-th own label, in an emission that started with `n` ids. -/
abbrev lid (n k : Nat) : UInt32 := (n + k).toUInt32

abbrev Out := CodeBuf × Array UInt32

/-- One step. -/
def L.run (n : Nat) (p : Out) : L → Out
  | .w op => (p.1.emitArm64Word op, p.2)
  | .fx op tgt kind => (emitFixupWord p.1 op tgt kind, p.2)
  | .mv rd u => (emitMovImm64ToBuf p.1 rd u, p.2)
  | .lab k => (p.1, p.2.set! (lid n k).toNat p.1.bytes.size.toUInt32)
  | .al => (p.1, p.2.push 0)

def emitL (n : Nat) (is : List L) (p : Out) : Out := is.foldl (L.run n) p

/-- Words of a step. -/
def L.len : L → Nat
  | .w _ | .fx .. => 1
  | .mv _ u => measureMovImm64Words u
  | _ => 0

def len : List L → Nat
  | [] => 0
  | x :: r => x.len + len r

theorem emitL_append (n : Nat) (xs ys : List L) (p : Out) : emitL n (xs ++ ys) p = emitL n ys (emitL n xs p) := List.foldl_append ..

theorem len_append (xs ys : List L) : len (xs ++ ys) = len xs + len ys := by
  induction xs with
  | nil => simp [len]
  | cons x xs ih => simp only [List.cons_append, len, ih]; omega

theorem run_size (n : Nat) (p : Out) (x : L) : (x.run n p).1.bytes.size = p.1.bytes.size + 4 * x.len := by
  cases x <;> simp [L.run, L.len]

theorem emitL_size (n : Nat) (is : List L) : ∀ p : Out, (emitL n is p).1.bytes.size = p.1.bytes.size + 4 * len is := by
  induction is with
  | nil => intro p; rfl
  | cons x r ih => intro p; rw [show emitL n (x :: r) p = emitL n r (x.run n p) from rfl, ih, run_size, len]; omega

/-! ## Every label bound once -/

def labs : List L → List Nat
  | [] => []
  | .lab k :: r => k :: labs r
  | _ :: r => labs r

def allocs : List L → Nat
  | [] => 0
  | .al :: r => allocs r + 1
  | _ :: r => allocs r

theorem labs_append (xs ys : List L) : labs (xs ++ ys) = labs xs ++ labs ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [labs, ih]

theorem allocs_append (xs ys : List L) : allocs (xs ++ ys) = allocs xs + allocs ys := by
  induction xs with
  | nil => simp [allocs]
  | cons x xs ih => cases x <;> simp only [List.cons_append, allocs, ih] <;> omega

/-- The label operations alone: `some k` binds, `none` allocates. -/
def ops : List L → List (Option Nat)
  | [] => []
  | .lab k :: r => some k :: ops r
  | .al :: r => none :: ops r
  | _ :: r => ops r

theorem ops_append (xs ys : List L) : ops (xs ++ ys) = ops xs ++ ops ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [ops, ih]

/-- With `c` ids allocated and those of `seen` bound, every further label is allocated and new. -/
def chk : Nat → List Nat → List (Option Nat) → Bool
  | _, _, [] => true
  | c, seen, some k :: r => decide (k < c) && !seen.contains k && chk c (k :: seen) r
  | c, seen, none :: r => chk (c + 1) seen r

theorem set!_size (o : Array UInt32) (i : Nat) (v : UInt32) : (o.set! i v).size = o.size := by
  rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]

theorem set!_ne (o : Array UInt32) {i j : Nat} (v : UInt32) (h : i ≠ j) : (o.set! i v)[j]! = o[j]! := Arm64Driver.set_get_ne v h

theorem set!_self (o : Array UInt32) {i : Nat} (v : UInt32) (h : i < o.size) : (o.set! i v)[i]! = v := Arm64Driver.set_get v h

theorem emitL_offs_size (n : Nat) (is : List L) : ∀ p : Out, (emitL n is p).2.size = p.2.size + allocs is := by
  induction is with
  | nil => intro p; rfl
  | cons x r ih =>
    intro p
    rw [show emitL n (x :: r) p = emitL n r (x.run n p) from rfl, ih]
    cases x <;> simp only [L.run, allocs, set!_size, Array.size_push] <;> omega

theorem lid_toNat {n k : Nat} (h : n + k < 2 ^ 32) : (lid n k).toNat = n + k := UInt32.toNat_ofNat_of_lt' h

/-- An id already bound, or not one of the piece's own, keeps its offset. -/
theorem emitL_keep (n : Nat) (is : List L) : ∀ (c : Nat) (seen : List Nat) (p : Out), chk c seen (ops is) = true → p.2.size = n + c →
    n + c + allocs is < 2 ^ 32 → ∀ j, j < p.2.size → (j < n ∨ ∃ k ∈ seen, j = n + k) → (emitL n is p).2[j]! = p.2[j]! := by
  induction is with
  | nil => intros; rfl
  | cons x xs ih =>
    intro c seen p hc hs h32 j hj hn
    rw [show emitL n (x :: xs) p = emitL n xs (x.run n p) from rfl]
    cases x with
    | w op => exact ih c seen (L.run n p (.w op)) hc hs h32 j hj hn
    | fx op t kd => exact ih c seen (L.run n p (.fx op t kd)) hc hs h32 j hj hn
    | mv rd u => exact ih c seen (L.run n p (.mv rd u)) hc hs h32 j hj hn
    | lab k =>
      simp only [ops, chk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      have hk : k ∉ seen := by simpa using h2
      have h32 : n + c + allocs xs < 2 ^ 32 := h32
      have hl : (lid n k).toNat = n + k := lid_toNat (by omega)
      rw [ih c (k :: seen) _ h3 (by simp only [L.run, set!_size]; exact hs) h32 j (by simp only [L.run, set!_size]; exact hj)
        (hn.imp id fun ⟨k', m, e⟩ => ⟨k', List.mem_cons_of_mem _ m, e⟩)]
      refine set!_ne _ _ ?_
      rw [hl]
      rcases hn with hn | ⟨k', m, e⟩
      · omega
      · intro e'; exact hk (by rwa [show k = k' by omega])
    | al =>
      have h32 : n + c + (allocs xs + 1) < 2 ^ 32 := h32
      rw [ih (c + 1) seen _ hc (by simp only [L.run, Array.size_push]; omega) (by omega) j (by simp only [L.run, Array.size_push]; omega) hn]
      simp only [L.run]
      rw [getElem!_pos (p.2.push 0) j (by rw [Array.size_push]; omega), getElem!_pos p.2 j hj, Array.getElem_push_lt]

/-! ## In the image -/

variable {base : BitVec 64} {img : ByteArray}

/-- Word `i` of the image is `op`. -/
def WordIs (base : BitVec 64) (img : ByteArray) (i : Nat) (op : BitVec 32) : Prop :=
  ∀ s : ArmState, CodeBuf.LoadedArm64 s base img → fetch_inst (wordAddr base i) s = some op

/-- How far a fixup kind reaches, in words. -/
def bitsOf (kind : UInt8) : Nat := (kindBits kind).getD 18

/-- Word `i` is `op`, patched to aim at word `j`. -/
structure FixIs (base : BitVec 64) (img : ByteArray) (i : Nat) (op : BitVec 32) (kind : UInt8) (j : Nat) : Prop where
  word : WordIs base img i (patchArm64Word (UInt32.ofBitVec op) kind (4 * i) (4 * j)).toBitVec
  lo   : -(2 ^ bitsOf kind : Int) ≤ (j : Int) - i
  hi   : (j : Int) - i < 2 ^ bitsOf kind

/-- From word `i` on the image loads the constant `u`. -/
def MovIs (base : BitVec 64) (img : ByteArray) (i : Nat) (rd : BitVec 5) (u : UInt64) : Prop :=
  rd ≠ 31#5 → ∀ s : ArmState, r .ERR s = .None → AtWord base img i s → ∃ k t, StepN arm64HostMachine k s t ∧
    Arm64Frame defaultZoneMap (regBit rd.toNat) 0 s t ∧ AtWord base img (i + measureMovImm64Words u) t ∧ r (.GPR rd) t = u.toBitVec

/-- The piece sits in the image from word `i` on, and its labels land where they stand. -/
def LAt (base : BitVec 64) (img : ByteArray) (T : UInt32 → Nat) (n : Nat) : Nat → List L → Prop
  | _, [] => True
  | i, .w op :: r => WordIs base img i op ∧ LAt base img T n (i + 1) r
  | i, .fx op tgt kind :: r => FixIs base img i op kind (T tgt) ∧ LAt base img T n (i + 1) r
  | i, .mv rd u :: r => MovIs base img i rd u ∧ LAt base img T n (i + measureMovImm64Words u) r
  | i, .lab k :: r => T (lid n k) = i ∧ LAt base img T n i r
  | i, .al :: r => LAt base img T n i r

theorem lat_append {T : UInt32 → Nat} {n : Nat} {xs ys : List L} : ∀ {i : Nat},
    LAt base img T n i (xs ++ ys) ↔ LAt base img T n i xs ∧ LAt base img T n (i + len xs) ys := by
  induction xs with
  | nil => intro i; simp [LAt, len]
  | cons x xs ih =>
    intro i
    cases x <;> simp only [List.cons_append, LAt, ih, len, L.len, _root_.and_assoc, Nat.add_assoc, Nat.zero_add]

/-- A kind without a table entry reaches as far as `ADR`. -/
theorem relocOk_none {b cb : CodeBuf} {offs : Array UInt32} {op : BitVec 32} {tgt : UInt32} {kind : UInt8} {q : Nat} (R : relocOk cb offs = true)
    (ext : CodeBufExtends (emitFixupWord b op tgt kind) cb) (hk : kindBits kind = none) (hs : b.bytes.size = 4 * q) :
    BranchSite b cb offs tgt q (wordOf offs tgt) 18 := by
  have hle := ext.bytesPrefix.1
  rw [emitFixupWord_size] at hle
  have hsm := relocOk_small R
  have hm : (b.bytes.size.toUInt32, tgt, kind) ∈ cb.fixups.toList :=
    ext.mem_fixups (by simp [emitFixupWord, CodeBuf.emitArm64Word, CodeBuf.emitU32LE])
  have ha : b.bytes.size.toUInt32.toNat = 4 * q := by
    rw [← hs]; simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : b.bytes.size < 2 ^ 32)]
  have hr := R
  simp only [relocOk, Bool.and_eq_true] at hr
  have hf := List.all_eq_true.mp hr.2 _ hm
  simp only [reaches, hk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ha] at hf
  obtain ⟨⟨⟨_, hb⟩, hal⟩, hlo, hhi⟩ := hf
  refine ⟨relocOk_wf R, hs, by omega, hb, by unfold wordOf; omega, ?_, ?_⟩ <;> unfold wordOf <;> omega

/-- **Linking.** The final table agrees with the piece's own on the ids it owns. -/
theorem placed {n : Nat} {cb : CodeBuf} {offs : Array UInt32} (R : relocOk cb offs = true) (is : List L) : ∀ (c : Nat) (seen : List Nat) (p : Out) (i : Nat),
    chk c seen (ops is) = true → p.2.size = n + c → n + c + allocs is < 2 ^ 32 → CodeBufFixupsWf p.1 → p.1.bytes.size = 4 * i →
    CodeBufExtends (emitL n is p).1 cb → (∀ j, n ≤ j → j < (emitL n is p).2.size → offs[j]! = (emitL n is p).2[j]!) →
    LAt base (applyArm64Fixups cb offs) (wordOf offs) n i is := by
  have small := relocOk_small R
  induction is with
  | nil => intros; trivial
  | cons x xs ih =>
    intro c seen p i hc hs h32 hw hz ext hk
    rw [show emitL n (x :: xs) p = emitL n xs (x.run n p) from rfl] at ext hk
    have hz' := run_size n p x
    have hle := ext.bytesPrefix.1
    rw [emitL_size] at hle
    -- what the step wrote reaches the final buffer
    have grow : ∀ (is : List L) (q : Out), (emitL n is q).1.bytes.size < 2 ^ 32 → CodeBufExtends q.1 (emitL n is q).1 := by
      intro is
      induction is with
      | nil => intro q _; exact .refl _
      | cons x r ih =>
        intro q hq
        rw [show emitL n (x :: r) q = emitL n r (x.run n q) from rfl] at hq ⊢
        refine CodeBufExtends.trans ?_ (ih _ hq)
        rw [emitL_size, run_size] at hq
        cases x with
        | w op => exact .emitArm64Word _ _
        | fx op t kd => exact .emitFixupWord _ _ _ _ (by simp only [L.len] at hq; omega)
        | mv rd u => exact (show Arm64Driver.Grew q.1 (emitMovImm64ToBuf q.1 rd u) from inferInstance).ext (by simp only [L.len] at hq; simp; omega)
        | _ => exact .refl _
    have e := (grow xs _ (Nat.lt_of_le_of_lt ext.bytesPrefix.1 small)).trans ext
    cases x with
    | w op =>
      simp only [L.run, L.len] at *
      exact ⟨fun s hl => fetch_emitted_word hw hz e hl, ih c seen (p.1.emitArm64Word op, p.2) (i + 1) hc hs h32 (hw.emitArm64Word _) (hz'.trans (by omega)) ext hk⟩
    | fx op tgt kind =>
      simp only [L.run, L.len] at *
      refine ⟨?_, ih c seen (emitFixupWord p.1 op tgt kind, p.2) (i + 1) hc hs h32 (hw.emitFixupWord _ _ _ (by omega)) (hz'.trans (by omega)) ext hk⟩
      have site : BranchSite p.1 cb offs tgt i (wordOf offs tgt) (bitsOf kind) := by
        unfold bitsOf
        cases hb : kindBits kind with
        | some b => exact relocOk_site R e hb hz hz
        | none => exact relocOk_none R e hb hz
      exact ⟨fun s hl => Arm64SlowMem.fetch_fixup site e hl, site.lo, site.hi⟩
    | mv rd u =>
      simp only [L.run, L.len] at *
      refine ⟨fun hrd s he ha => ?_, ih c seen (emitMovImm64ToBuf p.1 rd u, p.2) _ hc hs h32 ?_ (hz'.trans (by omega)) ext hk⟩
      · obtain ⟨t, ⟨⟨k, hr⟩, hf, hh⟩, hv⟩ := run_mov hrd u ⟨he, hw, hz, ha⟩ e
        exact ⟨k, t, hr, hf, hh.at', hv⟩
      · exact (show Arm64Driver.Grew p.1 (emitMovImm64ToBuf p.1 rd u) from inferInstance).wf (by simp; omega) hw
    | lab k =>
      simp only [L.run, L.len] at *
      simp only [ops, chk, Bool.and_eq_true, decide_eq_true_eq] at hc
      have h32 : n + c + allocs xs < 2 ^ 32 := h32
      have hl : (lid n k).toNat = n + k := lid_toNat (by omega)
      refine ⟨?_, ih c (k :: seen) (p.1, p.2.set! (lid n k).toNat p.1.bytes.size.toUInt32) i hc.2 (by rw [set!_size]; exact hs) h32 hw hz ext hk⟩
      show offs[(lid n k).toNat]!.toNat / 4 = i
      rw [hl, hk _ (Nat.le_add_right _ _) (by rw [emitL_offs_size, set!_size]; omega),
        emitL_keep n xs c (k :: seen) _ hc.2 (by rw [set!_size]; exact hs) h32 _ (by rw [set!_size]; omega) (.inr ⟨k, List.mem_cons_self, rfl⟩), hl,
        set!_self _ _ (by omega), hz]
      show (UInt32.ofNat (4 * i)).toNat / 4 = i
      rw [UInt32.toNat_ofNat_of_lt' (show _ < 2 ^ 32 by omega)]; omega
    | al =>
      simp only [L.run, L.len] at *
      exact ih (c + 1) seen (p.1, p.2.push 0) i hc (by rw [Array.size_push]; omega) (by simp only [allocs] at h32; omega) hw hz ext hk

#trjitt_verify_axioms placed

end Trjitt.Backend.Arm64Cold
