-- SPDX-License-Identifier: Apache-2.0
import Trjitt.RunReads
import Trjitt.Analysis.SysInstance
import Trjitt.Sha256Congr
import Trjitt.Ir.SlotSpecHost

/-!
# What the built-in system calls read

`readsOf` and `storesOf` say, call by call, which bytes of the program's memory a system call of `solanaBuiltinSyscallHandler` reads and stores to. This is the list that a host
marks for its calls:

| call | reads | stores to |
|---|---|---|
| `sol_memcpy_`, `sol_memmove_` | the source | the destination |
| `sol_memset_` | | the destination |
| `sol_memcmp_` | both operands | the result |
| `sol_log_` | the text, for it has to be UTF-8 | |
| `sol_log_data` | the descriptor array and every payload slice | |
| `sol_set_return_data` | the data | |
| `sol_get_return_data` | | the data and the program's address |
| `sol_sha256` | the list of slices and all that they point to | the hash |
| `sol_create_program_address`, `sol_try_find_program_address` | the list of seeds, the seeds, the program's address | the address, and the bump |
| `sol_get_sysvar` | the sysvar's address | the data |
| `sol_get_clock_sysvar`, `sol_get_rent_sysvar` | | the sysvar |

`sol_panic_`, `sol_log_pubkey`, `sol_log_64_`, `sol_log_compute_units_` and `sol_get_stack_height` read nothing: what they say goes to the log. A host that keeps logs does not run early.

`builtin_like`: with that the handler keeps the promise of `run_reads`. `run_reads_builtin` is `run_reads` with nothing left to promise, for programs that call no other.
-/

namespace Trjitt.RunReads
open Sbpf Analysis Ir.SlotSpec SvmSyscalls

/-! ## Slices -/

/-- The first byte of a slice that a system call is given. The stack is translated in one piece, across its gaps. -/
def sliceSpot (cfg : AgaveConfig) (m : GuestMem) (v l : UInt64) : Option Spot :=
  match m.stack.sliceOffset cfg v l with
  | some o => some (.flat .stack o)
  | none => restOf m l v

/-- The bytes of the slice `[v, v + l)`. -/
def Slice (cfg : AgaveConfig) (m : GuestMem) (v l : UInt64) (p : Spot) : Prop := (l == 0) = false ∧ ∃ q, sliceSpot cfg m v l = some q ∧ Covers q l.toNat p

theorem SameLayout.slice {m n : GuestMem} (h : SameLayout m n) (cfg : AgaveConfig) (v l : UInt64) : sliceSpot cfg m v l = sliceSpot cfg n v l := by
  have hs := h.flat .stack
  have hi := h.flat .input
  have hh := h.flat .heap
  have hr := h.flat .rodata
  simp only [getRegion] at hs hi hh hr
  simp only [sliceSpot, restOf, MemRegion.sliceOffset, MemRegion.offsetOf, hs.vaddr, hs.size, hi.vaddr, hi.size, hh.vaddr, hh.size, hr.vaddr, hr.size, findExtRegionIdx_congr_layout h.ext]

theorem SameLayout.aligned {m n : GuestMem} (h : SameLayout m n) (c : SyscallCfg) (v l : UInt64) (a : Nat) : hostAligned c m v l a = hostAligned c n v l a := by
  have hs := h.flat .stack
  have hi := h.flat .input
  have hh := h.flat .heap
  have hr := h.flat .rodata
  simp only [getRegion] at hs hi hh hr
  simp only [hostAligned, hostOffset, MemRegion.sliceOffset, MemRegion.offsetOf, hs.vaddr, hs.size, hi.vaddr, hi.size, hh.vaddr, hh.size, hr.vaddr, hr.size, findExtRegionIdx_congr_layout h.ext]

theorem SameLayout.located {m n : GuestMem} (h : SameLayout m n) (cfg : AgaveConfig) (v l : UInt64) : locateWrite cfg m v l = locateWrite cfg n v l := by
  have hs := h.flat .stack
  have hi := h.flat .input
  have hh := h.flat .heap
  have hr := h.flat .rodata
  simp only [getRegion] at hs hi hh hr
  simp only [locateWrite, MemRegion.sliceOffset, MemRegion.offsetOf, hs.vaddr, hs.size, hi.vaddr, hi.size, hh.vaddr, hh.size, hr.vaddr, hr.size, findExtRegionIdx_congr_layout h.ext]

theorem rest_bound {m : GuestMem} {v l : UInt64} {q : Spot} (h : restOf m l v = some q) : q.off + l.toNat ≤ (regionAt m q).data.size ∧ ∀ i o, q = .ext i o → i < m.extRegions.size := by
  unfold restOf at h
  split at h
  · rename_i o e; cases h; exact ⟨offsetOf_bound _ _ _ _ e, fun _ _ h => by cases h⟩
  · split at h
    · rename_i o e; cases h; exact ⟨offsetOf_bound _ _ _ _ e, fun _ _ h => by cases h⟩
    · split at h
      · rename_i o e; cases h; exact ⟨offsetOf_bound _ _ _ _ e, fun _ _ h => by cases h⟩
      · rw [Option.map_eq_some_iff] at h
        obtain ⟨⟨i, o⟩, e, h⟩ := h
        cases h
        obtain ⟨a, b, -⟩ := findExtRegionIdx_bounds e
        exact ⟨offsetOf_bound _ _ _ _ b, fun _ _ h => by cases h; exact a⟩

theorem slice_bound {cfg : AgaveConfig} {m : GuestMem} {v l : UInt64} {q : Spot} (h : sliceSpot cfg m v l = some q) :
    q.off + l.toNat ≤ (regionAt m q).data.size ∧ ∀ i o, q = .ext i o → i < m.extRegions.size := by
  unfold sliceSpot at h
  split at h
  · rename_i o e; cases h; exact ⟨MemRegion.sliceOffset_fit e, fun _ _ h => by cases h⟩
  · exact rest_bound h

theorem resolve_eq (cfg : AgaveConfig) (m : GuestMem) (v l : UInt64) :
    resolveReadSlice cfg m v l = if l == 0 then some (ByteArray.empty, 0) else (sliceSpot cfg m v l).map fun q => ((regionAt m q).data, q.off) := by
  unfold resolveReadSlice sliceSpot restOf
  cases l == 0 with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases m.stack.sliceOffset cfg v l with
    | some o => rfl
    | none =>
      cases m.input.offsetOf v l with
      | some o => rfl
      | none =>
        cases m.heap.offsetOf v l with
        | some o => rfl
        | none =>
          cases m.rodata.offsetOf v l with
          | some o => rfl
          | none => cases findExtRegionIdx m.extRegions v l <;> rfl

/-- A region that a system call may store to. -/
def Spot.shut (m : GuestMem) (q : Spot) : Bool := q.isRodata || !(regionAt m q).writable

theorem flip_ite {α : Type} (b : Bool) (x y : α) : (if b = true then x else y) = if (!b) = true then y else x := by cases b <;> rfl

theorem dst_eq {α : Type} (cfg : AgaveConfig) (m : GuestMem) (v l : UInt64) (f : ByteArray → Nat → ByteArray) (g : GuestMem → α) (z : α) :
    (match locateWrite cfg m v l with
      | some (d, off) => if (d.region m).writable then g (m.setSlice d (f (d.region m).data off)) else z
      | none => z) =
    match sliceSpot cfg m v l with
      | some q => if q.shut m = true then z else g (setAt m q (f (regionAt m q).data q.off))
      | none => z := by
  unfold locateWrite sliceSpot restOf
  cases m.stack.sliceOffset cfg v l with
  | some o => simp only [SliceDst.region, Spot.shut, Spot.isRodata, regionAt, getRegion, Bool.false_or]; exact flip_ite _ _ _
  | none =>
    cases m.input.offsetOf v l with
    | some o => simp only [SliceDst.region, Spot.shut, Spot.isRodata, regionAt, getRegion, Bool.false_or]; exact flip_ite _ _ _
    | none =>
      cases m.heap.offsetOf v l with
      | some o => simp only [SliceDst.region, Spot.shut, Spot.isRodata, regionAt, getRegion, Bool.false_or]; exact flip_ite _ _ _
      | none =>
        cases m.rodata.offsetOf v l with
        | some o => simp only [Spot.shut, Spot.isRodata, Bool.true_or, ↓reduceIte]
        | none =>
          cases findExtRegionIdx m.extRegions v l with
          | none => rfl
          | some p => simp only [Option.map_some, SliceDst.region, Spot.shut, Spot.isRodata, regionAt, Bool.false_or]; exact flip_ite _ _ _

theorem SameLayout.shut {m n : GuestMem} (h : SameLayout m n) (q : Spot) : q.shut m = q.shut n := by unfold Spot.shut; rw [(h.region q).writable]

/-! ## The same slice of two memories -/

section
variable {cfg : AgaveConfig} {m n : GuestMem}

/-- Two buffers with the same `l` bytes at `o`. -/
structure SameBytes (b b' : ByteArray) (o : Nat) (l : UInt64) : Prop where
  size : b.size = b'.size
  fit : (l == 0) = false → o + l.toNat ≤ b.size
  bytes : ∀ k, k < l.toNat → b.get! (o + k) = b'.get! (o + k)

theorem resolve_pair (hl : SameLayout m n) (v l : UInt64) (hr : ∀ p, Slice cfg m v l p → byteAt m p = byteAt n p) :
    (resolveReadSlice cfg m v l = none ∧ resolveReadSlice cfg n v l = none) ∨
      ∃ b b' o, resolveReadSlice cfg m v l = some (b, o) ∧ resolveReadSlice cfg n v l = some (b', o) ∧ SameBytes b b' o l := by
  rw [resolve_eq, resolve_eq, ← hl.slice]
  cases hz : l == 0 with
  | true => exact .inr ⟨_, _, _, rfl, rfl, ⟨rfl, (fun h => by rw [hz] at h; cases h), fun _ _ => rfl⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hq : sliceSpot cfg m v l with
    | none => exact .inl ⟨rfl, rfl⟩
    | some q =>
      refine .inr ⟨_, _, _, rfl, rfl, ⟨(hl.region q).size, fun _ => (slice_bound hq).1, fun k hk => ?_⟩⟩
      have := hr (q.plus k) ⟨hz, q, hq, k, hk, rfl⟩
      cases q <;> exact this

/-- Whether there is such a slice does not depend on the bytes. -/
theorem resolve_there (hl : SameLayout m n) (v l : UInt64) : (resolveReadSlice cfg m v l = none ∧ resolveReadSlice cfg n v l = none) ∨
    ∃ x y, resolveReadSlice cfg m v l = some x ∧ resolveReadSlice cfg n v l = some y := by
  rw [resolve_eq, resolve_eq, ← hl.slice]
  cases l == 0 with
  | true => exact .inr ⟨_, _, rfl, rfl⟩
  | false => cases sliceSpot cfg m v l with
    | none => exact .inl ⟨rfl, rfl⟩
    | some q => exact .inr ⟨_, _, rfl, rfl⟩

theorem read_pair (hl : SameLayout m n) (v l : UInt64) (hr : ∀ p, Slice cfg m v l p → byteAt m p = byteAt n p) : readGuestSlice cfg n v l = readGuestSlice cfg m v l := by
  unfold readGuestSlice
  rcases resolve_pair hl v l hr with ⟨h1, h2⟩ | ⟨b, b', o, h1, h2, h3⟩
  · rw [h1, h2]
  · rw [h1, h2]
    dsimp only
    cases hz : l == 0 with
    | true => rfl
    | false =>
      have := h3.fit hz
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [extract_congr (n := l.toNat) (h3.size ▸ this) this fun k hk => (h3.bytes k hk).symm]

theorem set_pair (hl : SameLayout m n) {v l : UInt64} {f f' : ByteArray → Nat → ByteArray} (hz : (l == 0) = false)
    (hf : ∀ a b o, a.size = b.size → o + l.toNat ≤ a.size → (f a o).size = a.size ∧ (f' b o).size = b.size ∧
      ∀ i, (o ≤ i ∧ i < o + l.toNat → (f a o).get! i = (f' b o).get! i) ∧ (¬ (o ≤ i ∧ i < o + l.toNat) → (f a o).get! i = a.get! i ∧ (f' b o).get! i = b.get! i)) :
    let g := fun (m : GuestMem) (f : ByteArray → Nat → ByteArray) => match sliceSpot cfg m v l with
      | some q => if q.shut m = true then none else some (setAt m q (f (regionAt m q).data q.off))
      | none => none
    (g m f = none ∧ g n f' = none) ∨ ∃ m' n', g m f = some m' ∧ g n f' = some n' ∧ Follow (Slice cfg m v l) m n m' n' := by
  dsimp only
  rw [← hl.slice]
  cases hq : sliceSpot cfg m v l with
  | none => exact .inl ⟨rfl, rfl⟩
  | some q =>
    dsimp only
    rw [← hl.shut]
    cases hs : q.shut m with
    | true => exact .inl ⟨rfl, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨b1, b2⟩ := slice_bound hq
      obtain ⟨f1, f2, f3⟩ := hf _ _ q.off (hl.region q).size b1
      have := follow_set hl (q := q) (fun o e => by rw [e] at hs; cases hs) b2 (len := l.toNat) f1 f2 f3
      have e : Slice cfg m v l = Covers q l.toNat := funext fun p => propext
        ⟨fun ⟨_, q', h1, h2⟩ => by rw [hq] at h1; cases h1; exact h2, fun h => ⟨hz, q, hq, h⟩⟩
      rw [e]
      exact .inr ⟨_, _, rfl, rfl, this⟩

theorem still_empty (hl : SameLayout m n) {W : Spot → Prop} (hW : ∀ p, ¬ W p) : Follow W m n m n := ⟨hl, fun p h => (hW p h).elim, fun _ _ => ⟨rfl, rfl⟩⟩

theorem blit_eq (m : GuestMem) (v l : UInt64) (b : ByteArray) (o : Nat) (hz : (l == 0) = false) : blitGuestSliceFrom cfg m v b o l =
    match sliceSpot cfg m v l with
      | some q => if q.shut m = true then none else some (setAt m q (blitBytesSlice (regionAt m q).data q.off b o l.toNat))
      | none => none := by
  unfold blitGuestSliceFrom
  rw [hz]
  exact dst_eq cfg m v l (fun d off => blitBytesSlice d off b o l.toNat) some none

theorem fill_eq (m : GuestMem) (v l : UInt64) (x : UInt8) (hz : (l == 0) = false) : fillGuestSlice cfg m v l x =
    match sliceSpot cfg m v l with
      | some q => if q.shut m = true then none else some (setAt m q (fillBytes (regionAt m q).data q.off l.toNat x))
      | none => none := by
  unfold fillGuestSlice
  rw [hz]
  exact dst_eq cfg m v l (fun d off => fillBytes d off l.toNat x) some none

theorem blit_pair (hl : SameLayout m n) (v l : UInt64) {b b' : ByteArray} {o : Nat} (hb : SameBytes b b' o l) :
    (blitGuestSliceFrom cfg m v b o l = none ∧ blitGuestSliceFrom cfg n v b' o l = none) ∨
      ∃ m' n', blitGuestSliceFrom cfg m v b o l = some m' ∧ blitGuestSliceFrom cfg n v b' o l = some n' ∧ Follow (Slice cfg m v l) m n m' n' := by
  cases hz : l == 0 with
  | true => exact .inr ⟨m, n, ite_eq_left hz, ite_eq_left hz, still_empty hl fun p h => by have := h.1; rw [hz] at this; cases this⟩
  | false =>
    rw [blit_eq m v l b o hz, blit_eq n v l b' o hz]
    refine set_pair hl hz (f := fun d off => blitBytesSlice d off b o l.toNat) (f' := fun d off => blitBytesSlice d off b' o l.toNat) fun d d' q hs hq => ⟨blitBytesSlice_size _ _ _ _ _, blitBytesSlice_size _ _ _ _ _, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · have hf := hb.fit hz
      rw [blit_get! d q b o l.toNat i hf hq (by omega), blit_get! d' q b' o l.toNat i (hb.size ▸ hf) (hs ▸ hq) (by omega), ite_eq_left hi, ite_eq_left hi]
      exact hb.bytes _ (by omega)
    · exact ⟨blit_outside _ _ _ _ _ _ hi, blit_outside _ _ _ _ _ _ hi⟩

theorem fill_pair (hl : SameLayout m n) (v l : UInt64) (x : UInt8) :
    (fillGuestSlice cfg m v l x = none ∧ fillGuestSlice cfg n v l x = none) ∨
      ∃ m' n', fillGuestSlice cfg m v l x = some m' ∧ fillGuestSlice cfg n v l x = some n' ∧ Follow (Slice cfg m v l) m n m' n' := by
  cases hz : l == 0 with
  | true => exact .inr ⟨m, n, ite_eq_left hz, ite_eq_left hz, still_empty hl fun p h => by have := h.1; rw [hz] at this; cases this⟩
  | false =>
    rw [fill_eq m v l x hz, fill_eq n v l x hz]
    refine set_pair hl hz (f := fun d off => fillBytes d off l.toNat x) (f' := fun d off => fillBytes d off l.toNat x) fun d d' q hs hq => ⟨fillBytes_size _ _ _ _, fillBytes_size _ _ _ _, fun i => ?_⟩
    rw [fill_get!, fill_get!]
    constructor
    · intro hi; rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    · intro hi; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact ⟨rfl, rfl⟩

/-- The same bytes `b` written to both. -/
theorem write_pair (hl : SameLayout m n) (v : UInt64) (b : ByteArray) :
    (writeGuestSlice cfg m v b = none ∧ writeGuestSlice cfg n v b = none) ∨
      ∃ m' n', writeGuestSlice cfg m v b = some m' ∧ writeGuestSlice cfg n v b = some n' ∧ Follow (Slice cfg m v (UInt64.ofNat b.size)) m n m' n' := by
  unfold writeGuestSlice
  cases hz : b.size == 0 with
  | true =>
    refine .inr ⟨m, n, rfl, rfl, still_empty hl fun p h => ?_⟩
    have := h.1
    rw [show b.size = 0 by simpa using hz] at this
    cases this
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hb : b.size ≥ UInt64.size
    · rw [ite_eq_left hb, ite_eq_left hb]; exact .inl ⟨rfl, rfl⟩
    · rw [ite_eq_right hb, ite_eq_right hb]
      exact blit_pair hl v _ ⟨rfl, fun _ => by rw [toNat_ofNat_size hb]; omega, fun _ _ => rfl⟩

theorem canWrite_eq (m : GuestMem) (v l : UInt64) : canWriteGuestSlice cfg m v l = if l == 0 then true else
    match sliceSpot cfg m v l with
      | some q => if q.shut m = true then false else true
      | none => false := by
  have e : (match locateWrite cfg m v l with | some (d, _) => (d.region m).writable | none => false) =
      match locateWrite cfg m v l with | some (d, _) => if (d.region m).writable then true else false | none => false := by
    cases locateWrite cfg m v l with
    | none => rfl
    | some p => obtain ⟨d, o⟩ := p; dsimp only; cases (d.region m).writable <;> rfl
  unfold canWriteGuestSlice
  cases l == 0 with
  | true => rfl
  | false => exact e.trans (dst_eq cfg m v l (fun d _ => d) (fun _ => true) false)

theorem canWrite_pair (hl : SameLayout m n) (v l : UInt64) : canWriteGuestSlice cfg n v l = canWriteGuestSlice cfg m v l := by
  rw [canWrite_eq, canWrite_eq, ← hl.slice]
  cases sliceSpot cfg m v l with
  | none => rfl
  | some q => dsimp only; rw [← hl.shut]

theorem setAt_layout (m : GuestMem) (q : Spot) {d : ByteArray} (h : d.size = (regionAt m q).data.size) : SameLayout m (setAt m q d) := by
  cases q with
  | ext i o => exact ⟨fun r => by cases r <;> exact ⟨rfl, rfl, rfl⟩, extRegionsLayoutEq_set_data _ _ _ h⟩
  | flat r o =>
    refine ⟨fun r' => ?_, by cases r <;> exact extRegionsLayoutEq_refl _⟩
    cases r <;> cases r' <;> first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, h.symm, rfl⟩

/-- A slice is where it was after a write. -/
theorem blit_layout {v l : UInt64} {b : ByteArray} {o : Nat} {m' : GuestMem} (h : blitGuestSliceFrom cfg m v b o l = some m') : SameLayout m m' := by
  cases hz : l == 0 with
  | true => unfold blitGuestSliceFrom at h; rw [ite_eq_left hz] at h; cases h; exact SameLayout.refl _
  | false =>
    rw [blit_eq m v l b o hz] at h
    split at h
    · split at h
      · cases h
      · cases h; exact setAt_layout m _ (blitBytesSlice_size _ _ _ _ _)
    · cases h

theorem write_layout {v : UInt64} {b : ByteArray} {m' : GuestMem} (h : writeGuestSlice cfg m v b = some m') : SameLayout m m' := by
  unfold writeGuestSlice at h
  split at h
  · cases h; exact SameLayout.refl _
  · split at h
    · cases h
    · exact blit_layout h

theorem Slice.moved {m' : GuestMem} (h : SameLayout m m') (v l : UInt64) : Slice cfg m' v l = Slice cfg m v l := by unfold Slice; rw [h.slice]

end

/-! ## Reads and stores, call by call -/

/-- All that a list of `k` pointers and lengths at `v` points to. -/
def Pointed (cfg : AgaveConfig) (m : GuestMem) (v k : UInt64) (p : Spot) : Prop :=
  ∃ descs o i, resolveReadSlice cfg m v (k * 16) = some (descs, o) ∧ i < k.toNat ∧ Slice cfg m (readU64LE descs (o + i * 16)) (readU64LE descs (o + i * 16 + 8)) p

def readsOf (c : SyscallCfg) (h : UInt32) (s : VmState) (p : Spot) : Prop :=
  let S := fun v l => Slice c.vm s.mem v l p
  if h = SYS_SOL_LOG ∨ h = SYS_SOL_SET_RETURN_DATA then S (s.getReg 1) (s.getReg 2)
  else if h = SYS_SOL_MEMCPY ∨ h = SYS_SOL_MEMMOVE then S (s.getReg 2) (s.getReg 3)
  else if h = SYS_SOL_MEMCMP then S (s.getReg 1) (s.getReg 3) ∨ S (s.getReg 2) (s.getReg 3)
  else if h = SYS_SOL_LOG_DATA ∨ h = SYS_SOL_SHA256 then S (s.getReg 1) (s.getReg 2 * 16) ∨ Pointed c.vm s.mem (s.getReg 1) (s.getReg 2) p
  else if h = SYS_SOL_CREATE_PROGRAM_ADDRESS ∨ h = SYS_SOL_TRY_FIND_PROGRAM_ADDRESS then
    S (s.getReg 1) (s.getReg 2 * 16) ∨ Pointed c.vm s.mem (s.getReg 1) (s.getReg 2) p ∨ S (s.getReg 3) 32
  else if h = SYS_SOL_GET_SYSVAR then S (s.getReg 1) 32
  else False

/-- How much `sol_get_return_data` copies. -/
def returned (s : VmState) : UInt64 := if s.returnData.size.toUInt64 < s.getReg 2 then s.returnData.size.toUInt64 else s.getReg 2

/-- The table has the range that `sol_get_sysvar` asks for. -/
def sysvarThere (c : SyscallCfg) (s : VmState) : Bool :=
  match readGuestSlice c.vm s.mem (s.getReg 1) 32 with
  | none => false
  | some id => match c.sysvars.find id with
    | none => false
    | some d => !decide (d.size < (s.getReg 3 + s.getReg 4).toNat)

/-- `sol_create_program_address` finds one. -/
def createsAddress (c : SyscallCfg) (s : VmState) : Bool :=
  match pdaInputs c s 16 with
  | none => false
  | some (seeds, pid) => !c.crypto.onCurve (c.crypto.sha256 (seeds ++ pid ++ pdaMarker))

/-- And `sol_try_find_program_address`. -/
def findsAddress (c : SyscallCfg) (s : VmState) : Bool :=
  match pdaInputs c s 15 with
  | none => false
  | some (seeds, pid) => (pdaFind c.crypto seeds pid 0 255).isSome

/-- Where a call that goes on has stored. -/
def storesTo (c : SyscallCfg) (h : UInt32) (s : VmState) (p : Spot) : Prop :=
  let S := fun v l => Slice c.vm s.mem v l p
  if h = SYS_SOL_MEMCPY ∨ h = SYS_SOL_MEMMOVE ∨ h = SYS_SOL_MEMSET then S (s.getReg 1) (s.getReg 3)
  else if h = SYS_SOL_MEMCMP then S (s.getReg 4) 4
  else if h = SYS_SOL_SHA256 then S (s.getReg 3) 32
  else if h = SYS_SOL_GET_RETURN_DATA then (returned s == 0) = false ∧ (S (s.getReg 1) (returned s) ∨ S (s.getReg 3) 32)
  else if h = SYS_SOL_GET_RENT_SYSVAR then S (s.getReg 1) 24
  else if h = SYS_SOL_GET_CLOCK_SYSVAR then S (s.getReg 1) 40
  else if h = SYS_SOL_GET_SYSVAR then sysvarThere c s = true ∧ S (s.getReg 2) (s.getReg 4)
  else if h = SYS_SOL_CREATE_PROGRAM_ADDRESS then createsAddress c s = true ∧ S (s.getReg 4) 32
  else if h = SYS_SOL_TRY_FIND_PROGRAM_ADDRESS then findsAddress c s = true ∧ (S (s.getReg 4) 32 ∨ S (s.getReg 5) 1)
  else False

/-- `sol_try_find_program_address` got as far as the address. -/
def halfFound (c : SyscallCfg) (s : VmState) : Bool :=
  match pdaInputs c s 15 with
  | none => false
  | some (seeds, pid) => match pdaFind c.crypto seeds pid 0 255 with
    | none => false
    | some (k, h) => match consumeCu s (pdaUnits * (k.toUInt64 + 1)) with
      | none => false
      | some _ => pdaOutsApart c.vm s.mem (s.getReg 4) (s.getReg 5) && (writeGuestSlice c.vm s.mem (s.getReg 4) h).isSome

/-- A call that ends the program stores nothing, with one exception: `sol_try_find_program_address` that can store the address and not the bump. -/
def haltStores (c : SyscallCfg) (h : UInt32) (s : VmState) (e : ExitCode) (p : Spot) : Prop :=
  h = SYS_SOL_TRY_FIND_PROGRAM_ADDRESS ∧ e = .syscallAbort ∧ halfFound c s = true ∧ Slice c.vm s.mem (s.getReg 4) 32 p

/-- **What the built-in calls read and store.** -/
def builtinView (c : SyscallCfg) : SysView where
  rd := readsOf c
  wr h s p := match solanaBuiltinSyscallHandler c h s with
    | .cont _ => storesTo c h s p
    | .halt e _ => haltStores c h s e p

/-- Two outcomes that go together; `B` is where the call stores if it goes on, `H` where if it ends the program. -/
def Fine (H : ExitCode → Spot → Prop) (B : Spot → Prop) (m n : GuestMem) : StepOutcome → StepOutcome → Prop
  | .cont x, .cont y => y = withMem x y.mem ∧ Follow B m n x.mem y.mem
  | .halt e x, .halt e' y => e = e' ∧ y = withMem x y.mem ∧ Follow (H e) m n x.mem y.mem
  | _, _ => False

theorem fine_goes {c : SyscallCfg} {h : UInt32} {s : VmState} {n : GuestMem} {o' : StepOutcome} (H : Fine (haltStores c h s) (storesTo c h s) s.mem n (solanaBuiltinSyscallHandler c h s) o') :
    Goes ((builtinView c).wr h s) s.mem n (solanaBuiltinSyscallHandler c h s) o' := by
  have e : (builtinView c).wr h s = fun p => match solanaBuiltinSyscallHandler c h s with | .cont _ => storesTo c h s p | .halt e _ => haltStores c h s e p := rfl
  rw [e]
  revert H
  cases solanaBuiltinSyscallHandler c h s <;> cases o' <;> exact id

theorem haltStores_none {c : SyscallCfg} {h : UInt32} {s : VmState} (hh : h ≠ SYS_SOL_TRY_FIND_PROGRAM_ADDRESS) : haltStores c h s = fun _ _ => False :=
  funext fun _ => funext fun _ => propext ⟨fun x => hh x.1, False.elim⟩

@[simp] theorem withMem_getReg (s : VmState) (n : GuestMem) (r : Reg) : (withMem s n).getReg r = s.getReg r := rfl
@[simp] theorem withMem_mem (s : VmState) (n : GuestMem) : (withMem s n).mem = n := rfl

section
variable {c : SyscallCfg} {s : VmState} {n : GuestMem} {H : ExitCode → Spot → Prop} {B : Spot → Prop}

theorem fine_halt (hl : SameLayout s.mem n) (e : ExitCode) (k : Int64) (hH : ∀ p, ¬ H e p := by exact fun _ h => h) : Fine H B s.mem n (.halt e { s with cu := k }) (.halt e { withMem s n with cu := k }) := ⟨rfl, rfl, still_empty hl hH⟩

theorem fine_on (hl : SameLayout s.mem n) {k : Int64} {v : UInt64} {rd rp : ByteArray} (hB : ∀ p, ¬ B p) :
    Fine H B s.mem n (.cont (({ s with cu := k, returnData := rd, returnProgramId := rp } : VmState).setReg 0 v)) (.cont (({ withMem s n with cu := k, returnData := rd, returnProgramId := rp } : VmState).setReg 0 v)) :=
  ⟨rfl, still_empty hl hB⟩

theorem fine_put {k : Int64} {v : UInt64} {m' n' : GuestMem} {W : Spot → Prop} (h : Follow W s.mem n m' n') (hB : ∀ p, B p ↔ W p) :
    Fine H B s.mem n (.cont (({ s with cu := k, mem := m' } : VmState).setReg 0 v)) (.cont (({ withMem s n with cu := k, mem := n' } : VmState).setReg 0 v)) :=
  ⟨rfl, h.layout, fun p hp => h.stored p ((hB p).mp hp), fun p hp => h.kept p fun x => hp ((hB p).mpr x)⟩

theorem consume_pair (s : VmState) (n : GuestMem) (cost : UInt64) : (consumeCu s cost = none ∧ consumeCu (withMem s n) cost = none) ∨
    ∃ k, consumeCu s cost = some { s with cu := k } ∧ consumeCu (withMem s n) cost = some { withMem s n with cu := k } := by
  unfold consumeCu
  by_cases h : (s.cu < 0 || cost > s.cu.toUInt64) = true
  · exact .inl ⟨ite_eq_left h, ite_eq_left h⟩
  · exact .inr ⟨_, ite_eq_right h, ite_eq_right h⟩

/-- A sysvar call that writes `b`. -/
theorem fine_sysvar (hl : SameLayout s.mem n) {k : Int64} (v : UInt64) (b : ByteArray) (r0 : UInt64) (hB : ∀ p, B p ↔ Slice c.vm s.mem v (UInt64.ofNat b.size) p) (hH : ∀ p, ¬ H .syscallAbort p := by exact fun _ h => h) :
    Fine H B s.mem n (sysvarWrite c { s with cu := k } v b r0) (sysvarWrite c { withMem s n with cu := k } v b r0) := by
  unfold sysvarWrite
  simp only [withMem_mem]
  rcases write_pair (cfg := c.vm) hl v b with ⟨h1, h2⟩ | ⟨m', n', h1, h2, h3⟩
  · rw [h1, h2]; exact fine_halt hl _ _ hH
  · rw [h1, h2]; exact fine_put h3 hB

theorem fine_none (hl : SameLayout s.mem n) {k : Int64} (v : UInt64) (r0 : UInt64) (hB : ∀ p, ¬ B p) (hH : ∀ p, ¬ H .syscallAbort p := by exact fun _ h => h) :
    Fine H B s.mem n (sysvarWrite c { s with cu := k } v ByteArray.empty r0) (sysvarWrite c { withMem s n with cu := k } v ByteArray.empty r0) :=
  fine_sysvar hl v _ r0 (fun p => ⟨fun h => (hB p h).elim, fun h => by have := h.1; cases this⟩) hH

theorem fine_typed (hl : SameLayout s.mem n) {id : ByteArray} {size len : Nat} {cost : UInt64} (hs : size ≤ len) (hB : ∀ p, B p ↔ Slice c.vm s.mem (s.getReg 1) (UInt64.ofNat len) p) :
    Fine (fun _ _ => False) B s.mem n (typedSysvar c id size len cost s) (typedSysvar c id size len cost (withMem s n)) := by
  unfold typedSysvar
  rcases consume_pair s n cost with ⟨h1, h2⟩ | ⟨k, h1, h2⟩
  · rw [h1, h2]; exact fine_halt hl _ _
  · rw [h1, h2]
    simp only [withMem_mem, withMem_getReg]
    simp only [← hl.aligned c]
    split
    · exact fine_halt hl _ _
    · split
      · exact fine_halt hl _ _
      · rename_i d _
        split
        · exact fine_halt hl _ _
        · rename_i hd
          have hd : d.size = size := by simpa using hd
          have hsz : (d ++ zeroBytes (len - size)).size = len := by
            have : (zeroBytes (len - size)).size = len - size := by simp [zeroBytes, ByteArray.size]
            rw [ByteArray.size_append, hd, this]; omega
          exact fine_sysvar hl _ _ _ fun p => by rw [hsz]; exact hB p

end

/-! ## The calls -/

section
variable {c : SyscallCfg} {s : VmState} {n : GuestMem}

local notation "F" h => Fine (fun _ _ => False) (storesTo c h s) s.mem n (solanaBuiltinSyscallHandler c h s) (solanaBuiltinSyscallHandler c h (withMem s n))

theorem log_fine (hl : SameLayout s.mem n) (hr : ∀ p, readsOf c SYS_SOL_LOG s p → byteAt s.mem p = byteAt n p) : F SYS_SOL_LOG := by
  rw [builtin_log, builtin_log]
  show Fine _ _ _ _ _ (match consumeCu (withMem s n) (if s.getReg 2 ≥ 100 then s.getReg 2 else 100) with
    | none => .halt .syscallAbort { withMem s n with cu := 0 }
    | some st1 => match resolveReadSlice c.vm st1.mem (s.getReg 1) (s.getReg 2) with
      | none => .halt .syscallAbort st1
      | some (buf, off) => if !isValidUtf8Slice buf off (s.getReg 2).toNat then .halt .syscallAbort st1 else .cont (st1.setReg 0 0))
  rcases consume_pair s n (if s.getReg 2 ≥ 100 then s.getReg 2 else 100) with ⟨h1, h2⟩ | ⟨k, h1, h2⟩
  · rw [h1, h2]; exact fine_halt hl _ _
  · rw [h1, h2]
    simp only [withMem_mem]
    rcases resolve_pair (cfg := c.vm) hl (s.getReg 1) (s.getReg 2) hr with ⟨g1, g2⟩ | ⟨b, b', o, g1, g2, g3⟩
    · rw [g1, g2]; exact fine_halt hl _ _
    · rw [g1, g2]
      dsimp only
      have e : isValidUtf8Slice b' o (s.getReg 2).toNat = isValidUtf8Slice b o (s.getReg 2).toNat := utf8Go_congr b' b _ _ fun k hk => (g3.bytes k hk).symm
      rw [e]
      split
      · exact fine_halt hl _ _
      · exact fine_on (rd := s.returnData) (rp := s.returnProgramId) hl fun p => id

theorem panic_fine (hl : SameLayout s.mem n) : F SYS_SOL_PANIC := by
  rw [builtin_panic, builtin_panic]
  simp only [withMem_getReg]
  rcases consume_pair s n (s.getReg 2) with ⟨h1, h2⟩ | ⟨k, h1, h2⟩
  · rw [h1, h2]; exact fine_halt hl _ _
  · rw [h1, h2]
    simp only [withMem_mem]
    rcases resolve_there (cfg := c.vm) hl (s.getReg 1) (s.getReg 2) with ⟨g1, g2⟩ | ⟨x, y, g1, g2⟩ <;> rw [g1, g2] <;> exact fine_halt hl _ _

theorem pubkey_fine (hl : SameLayout s.mem n) : F SYS_SOL_LOG_PUBKEY := by
  rw [builtin_logPubkey, builtin_logPubkey]
  simp only [withMem_getReg]
  rcases consume_pair s n 100 with ⟨h1, h2⟩ | ⟨k, h1, h2⟩
  · rw [h1, h2]; exact fine_halt hl _ _
  · rw [h1, h2]
    simp only [withMem_mem]
    rcases resolve_there (cfg := c.vm) hl (s.getReg 1) 32 with ⟨g1, g2⟩ | ⟨x, y, g1, g2⟩ <;> rw [g1, g2]
    · exact fine_halt hl _ _
    · exact fine_on (rd := s.returnData) (rp := s.returnProgramId) hl fun p => id

theorem fixed_fine {h : UInt32} (hh : h = SYS_SOL_LOG_64 ∨ h = SYS_SOL_LOG_COMPUTE_UNITS) (hl : SameLayout s.mem n) : F h := by
  rw [builtin_logFixed c h hh, builtin_logFixed c h hh]
  have hB : ∀ p, ¬ storesTo c h s p := by rcases hh with rfl | rfl <;> exact fun p => id
  rcases consume_pair s n 100 with ⟨h1, h2⟩ | ⟨k, h1, h2⟩ <;> rw [h1, h2]
  · exact fine_halt hl _ _
  · exact fine_on (rd := s.returnData) (rp := s.returnProgramId) hl hB

theorem height_fine (hl : SameLayout s.mem n) : F SYS_SOL_GET_STACK_HEIGHT := by
  have e : ∀ u, solanaBuiltinSyscallHandler c SYS_SOL_GET_STACK_HEIGHT u =
      match consumeCu u 100 with | none => .halt .syscallAbort { u with cu := 0 } | some u1 => .cont (u1.setReg 0 c.stackHeight.toUInt64) := fun _ => rfl
  rw [e, e]
  rcases consume_pair s n 100 with ⟨h1, h2⟩ | ⟨k, h1, h2⟩ <;> rw [h1, h2]
  · exact fine_halt hl _ _
  · exact fine_on (rd := s.returnData) (rp := s.returnProgramId) hl fun p => id

/-- The effect of a memory call on two memories. -/
theorem mem_fine {h : UInt32} (hh : isMemHash h = true) (hl : SameLayout s.mem n)
    (H : (∃ e, memEffect c h (s.getReg 1) (s.getReg 2) (s.getReg 3) (s.getReg 4) s.mem = .error e ∧ memEffect c h (s.getReg 1) (s.getReg 2) (s.getReg 3) (s.getReg 4) n = .error e) ∨
      ∃ m' n', memEffect c h (s.getReg 1) (s.getReg 2) (s.getReg 3) (s.getReg 4) s.mem = .ok m' ∧ memEffect c h (s.getReg 1) (s.getReg 2) (s.getReg 3) (s.getReg 4) n = .ok n' ∧
        Follow (storesTo c h s) s.mem n m' n') : F h := by
  rw [builtin_mem_eq c h hh, builtin_mem_eq c h hh]
  unfold memCall
  simp only [withMem_getReg]
  rcases consume_pair s n (memOpCuCost (s.getReg 3)) with ⟨h1, h2⟩ | ⟨k, h1, h2⟩ <;> rw [h1, h2]
  · exact fine_halt hl _ _
  · simp only [withMem_mem]
    rcases H with ⟨e, g1, g2⟩ | ⟨m', n', g1, g2, g3⟩ <;> rw [g1, g2]
    · exact fine_halt hl _ _
    · exact fine_put g3 fun p => Iff.rfl

theorem copy_fine {h : UInt32} (hh : h = SYS_SOL_MEMCPY ∨ h = SYS_SOL_MEMMOVE) (hl : SameLayout s.mem n) (hr : ∀ p, readsOf c h s p → byteAt s.mem p = byteAt n p) : F h := by
  have hm : isMemHash h = true := by rcases hh with rfl | rfl <;> decide
  have hr : ∀ p, Slice c.vm s.mem (s.getReg 2) (s.getReg 3) p → byteAt s.mem p = byteAt n p := by rcases hh with rfl | rfl <;> exact hr
  have hW : storesTo c h s = Slice c.vm s.mem (s.getReg 1) (s.getReg 3) := by rcases hh with rfl | rfl <;> rfl
  have a1 : (h == SYS_SOL_MEMSET) = false := by rcases hh with rfl | rfl <;> decide
  have a2 : (h == SYS_SOL_MEMCMP) = false := by rcases hh with rfl | rfl <;> decide
  refine mem_fine hm hl ?_
  rw [hW]
  simp only [memEffect, a1, a2, Bool.false_eq_true, ↓reduceIte]
  split
  · exact .inl ⟨_, rfl, rfl⟩
  · rcases resolve_pair (cfg := c.vm) hl (s.getReg 2) (s.getReg 3) hr with ⟨g1, g2⟩ | ⟨b, b', o, g1, g2, g3⟩ <;> rw [g1, g2]
    · exact .inl ⟨_, rfl, rfl⟩
    · dsimp only
      rcases blit_pair (cfg := c.vm) hl (s.getReg 1) (s.getReg 3) g3 with ⟨k1, k2⟩ | ⟨m', n', k1, k2, k3⟩ <;> rw [k1, k2]
      · exact .inl ⟨_, rfl, rfl⟩
      · exact .inr ⟨m', n', rfl, rfl, k3⟩

theorem set_fine (hl : SameLayout s.mem n) : F SYS_SOL_MEMSET := by
  refine mem_fine (by decide) hl ?_
  have hW : storesTo c SYS_SOL_MEMSET s = Slice c.vm s.mem (s.getReg 1) (s.getReg 3) := rfl
  rw [hW]
  simp only [memEffect, beq_self_eq_true, ↓reduceIte]
  rcases fill_pair (cfg := c.vm) hl (s.getReg 1) (s.getReg 3) (s.getReg 2).toUInt8 with ⟨k1, k2⟩ | ⟨m', n', k1, k2, k3⟩ <;> rw [k1, k2]
  · exact .inl ⟨_, rfl, rfl⟩
  · exact .inr ⟨m', n', rfl, rfl, k3⟩

theorem diff_congr {a a' b b' : ByteArray} {o o' : Nat} {l : UInt64} (h : SameBytes a a' o l) (h' : SameBytes b b' o' l) :
    compareBytesDiffAt a' o b' o' l.toNat = compareBytesDiffAt a o b o' l.toNat := by
  have go : ∀ (k i j : Nat), (∀ x, x < k → a.get! (i + x) = a'.get! (i + x)) → (∀ x, x < k → b.get! (j + x) = b'.get! (j + x)) → compareBytesDiffAt.go a' b' i j k = compareBytesDiffAt.go a b i j k := by
    intro k
    induction k with
    | zero => intro i j _ _; rfl
    | succ k ih =>
      intro i j h1 h2
      have e1 := h1 0 (by omega)
      have e2 := h2 0 (by omega)
      rw [Nat.add_zero] at e1 e2
      unfold compareBytesDiffAt.go
      rw [e1, e2, ih (i + 1) (j + 1) (fun x hx => by have := h1 (x + 1) (by omega); rwa [show i + 1 + x = i + (x + 1) by omega])
        (fun x hx => by have := h2 (x + 1) (by omega); rwa [show j + 1 + x = j + (x + 1) by omega])]
  exact go _ _ _ h.bytes h'.bytes

theorem cmp_fine (hl : SameLayout s.mem n) (hr : ∀ p, readsOf c SYS_SOL_MEMCMP s p → byteAt s.mem p = byteAt n p) : F SYS_SOL_MEMCMP := by
  refine mem_fine (by decide) hl ?_
  have hW : storesTo c SYS_SOL_MEMCMP s = Slice c.vm s.mem (s.getReg 4) 4 := rfl
  have a1 : (SYS_SOL_MEMCMP == SYS_SOL_MEMSET) = false := by decide
  rw [hW]
  simp only [memEffect, a1, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  rcases resolve_pair (cfg := c.vm) hl (s.getReg 1) (s.getReg 3) (fun p hp => hr p (.inl hp)) with ⟨g1, g2⟩ | ⟨a, a', o, g1, g2, g3⟩ <;> rw [g1, g2]
  · exact .inl ⟨_, rfl, rfl⟩
  dsimp only
  rcases resolve_pair (cfg := c.vm) hl (s.getReg 2) (s.getReg 3) (fun p hp => hr p (.inr hp)) with ⟨f1, f2⟩ | ⟨b, b', o', f1, f2, f3⟩ <;> rw [f1, f2]
  · exact .inl ⟨_, rfl, rfl⟩
  dsimp only
  simp only [diff_congr g3 f3, ← hl.aligned c]
  rcases write_pair (cfg := c.vm) hl (s.getReg 4) (le32Bytes (compareBytesDiffAt a o b o' (s.getReg 3).toNat).toUInt32) with ⟨k1, k2⟩ | ⟨m', n', k1, k2, k3⟩ <;> rw [k1, k2]
  · exact .inl ⟨_, rfl, rfl⟩
  dsimp only
  split
  · exact .inl ⟨_, rfl, rfl⟩
  · exact .inr ⟨m', n', rfl, rfl, k3⟩

theorem setReturn_fine (hl : SameLayout s.mem n) (hr : ∀ p, readsOf c SYS_SOL_SET_RETURN_DATA s p → byteAt s.mem p = byteAt n p) : F SYS_SOL_SET_RETURN_DATA := by
  have e : ∀ u, solanaBuiltinSyscallHandler c SYS_SOL_SET_RETURN_DATA u =
      match consumeCu u (u.getReg 2 / 250 + 100) with
      | none => .halt .syscallAbort { u with cu := 0 }
      | some st1 =>
        if u.getReg 2 > MAX_RETURN_DATA then .halt .syscallAbort st1
        else match readGuestSlice c.vm st1.mem (u.getReg 1) (u.getReg 2) with
          | none => .halt .syscallAbort st1
          | some payload =>
            let pid := if st1.returnProgramId.size == 32 then st1.returnProgramId else zeroPubkey32
            .cont ({ st1 with returnData := payload, returnProgramId := pid }.setReg 0 0) := fun _ => rfl
  rw [e, e]
  simp only [withMem_getReg]
  rcases consume_pair s n (s.getReg 2 / 250 + 100) with ⟨h1, h2⟩ | ⟨k, h1, h2⟩ <;> rw [h1, h2]
  · exact fine_halt hl _ _
  simp only [withMem_mem]
  simp only [read_pair hl (s.getReg 1) (s.getReg 2) hr]
  split
  · exact fine_halt hl _ _
  · split
    · exact fine_halt hl _ _
    · exact fine_on hl fun p => id

theorem getReturn_fine (hl : SameLayout s.mem n) : F SYS_SOL_GET_RETURN_DATA := by
  have e : ∀ u, solanaBuiltinSyscallHandler c SYS_SOL_GET_RETURN_DATA u =
      match consumeCu u 100 with
      | none => .halt .syscallAbort { u with cu := 0 }
      | some st1 =>
        if returned { st1 with regs := u.regs } == 0 then .cont (st1.setReg 0 st1.returnData.size.toUInt64)
        else match consumeCu st1 ((returned { st1 with regs := u.regs } + 32) / 250) with
          | none => .halt .syscallAbort { st1 with cu := 0 }
          | some st2 =>
            match blitGuestSliceFrom c.vm st2.mem (u.getReg 1) st2.returnData 0 (returned { st1 with regs := u.regs }) with
            | none => .halt .syscallAbort st2
            | some mem1 =>
              match writeGuestSlice c.vm mem1 (u.getReg 3) (if st2.returnProgramId.size == 32 then st2.returnProgramId else zeroPubkey32) with
              | none => .halt .syscallAbort st2
              | some mem2 => .cont ({ st2 with mem := mem2 }.setReg 0 st1.returnData.size.toUInt64) := fun _ => rfl
  rw [e, e]
  simp only [withMem_getReg]
  rcases consume_pair s n 100 with ⟨h1, h2⟩ | ⟨k, h1, h2⟩ <;> rw [h1, h2]
  · exact fine_halt hl _ _
  have r1 : ∀ k, returned { ({ s with cu := k } : VmState) with regs := s.regs } = returned s := fun _ => rfl
  have r2 : ∀ k, returned { ({ withMem s n with cu := k } : VmState) with regs := (withMem s n).regs } = returned s := fun _ => rfl
  simp only [withMem_mem] at r1 r2 ⊢
  simp only [r1, r2]
  have hW : ∀ p, storesTo c SYS_SOL_GET_RETURN_DATA s p ↔ (returned s == 0) = false ∧ (Slice c.vm s.mem (s.getReg 1) (returned s) p ∨ Slice c.vm s.mem (s.getReg 3) 32 p) := fun _ => Iff.rfl
  cases hz : returned s == 0 with
  | true => exact fine_on (rd := s.returnData) (rp := s.returnProgramId) hl fun p hp => by have := ((hW p).mp hp).1; rw [hz] at this; cases this
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases consume_pair { s with cu := k } n ((returned s + 32) / 250) with ⟨f1, f2⟩ | ⟨k', f1, f2⟩
    · have f2 : consumeCu { withMem s n with cu := k } ((returned s + 32) / 250) = none := f2
      simp only [withMem_mem] at f2
      rw [f1, f2]; exact fine_halt hl _ _
    have f2 : consumeCu { withMem s n with cu := k } ((returned s + 32) / 250) = some { withMem s n with cu := k' } := f2
    simp only [withMem_mem] at f2
    rw [f1, f2]
    simp only [withMem_mem]
    have hb : SameBytes s.returnData s.returnData 0 (returned s) := ⟨rfl, fun _ => by
      have : (returned s).toNat ≤ s.returnData.size := by
        have a : s.returnData.size.toUInt64.toNat ≤ s.returnData.size := by simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_le _ _
        unfold returned
        split
        · exact a
        · rename_i h; have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp h); omega
      omega, fun _ _ => rfl⟩
    show Fine _ _ _ _ (match blitGuestSliceFrom c.vm s.mem (s.getReg 1) s.returnData 0 (returned s) with | none => _ | some m => _) (match blitGuestSliceFrom c.vm n (s.getReg 1) s.returnData 0 (returned s) with | none => _ | some m => _)
    rcases blit_pair (cfg := c.vm) hl (s.getReg 1) (returned s) hb with ⟨g1, g2⟩ | ⟨m1, n1, g1, g2, g3⟩ <;> rw [g1, g2]
    · exact fine_halt hl _ _
    dsimp only
    have hp : (if s.returnProgramId.size == 32 then s.returnProgramId else zeroPubkey32).size = 32 := by
      split
      · rename_i h; simpa using h
      · rfl
    show Fine _ _ _ _ (match writeGuestSlice c.vm m1 (s.getReg 3) (if s.returnProgramId.size == 32 then s.returnProgramId else zeroPubkey32) with | none => _ | some m => _)
      (match writeGuestSlice c.vm n1 (s.getReg 3) (if s.returnProgramId.size == 32 then s.returnProgramId else zeroPubkey32) with | none => _ | some m => _)
    rcases write_pair (cfg := c.vm) g3.layout (s.getReg 3) (if s.returnProgramId.size == 32 then s.returnProgramId else zeroPubkey32) with ⟨j1, j2⟩ | ⟨m2, n2, j1, j2, j3⟩ <;> rw [j1, j2]
    · exact fine_halt hl _ _
    · rw [hp, Slice.moved (blit_layout g1)] at j3
      exact fine_put (g3.trans j3) fun p => (hW p).trans ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩

theorem abort_fine {h : UInt32} (e : ∀ u, solanaBuiltinSyscallHandler c h u = .halt .syscallAbort u) (hl : SameLayout s.mem n) : F h := by
  rw [e, e]; exact fine_halt hl _ s.cu

/-! ### Calls that are given a list of slices -/

theorem descs_pair {a b : ByteArray} {o : Nat} {k : UInt64} (hk : (k * 16).toNat = 16 * k.toNat) (h : SameBytes a b o (k * 16)) {i : Nat} (hi : i < k.toNat) :
    readU64LE b (o + i * 16) = readU64LE a (o + i * 16) ∧ readU64LE b (o + i * 16 + 8) = readU64LE a (o + i * 16 + 8) :=
  desc_congr (n := k.toNat) (fun j hj => (h.bytes j (by omega)).symm) hi

theorem feed_pair (hl : SameLayout s.mem n) {a b : ByteArray} {o : Nat} {k : UInt64} (hk : (k * 16).toNat = 16 * k.toNat) (hd : SameBytes a b o (k * 16))
    (hr : ∀ i, i < k.toNat → ∀ p, Slice c.vm s.mem (readU64LE a (o + i * 16)) (readU64LE a (o + i * 16 + 8)) p → byteAt s.mem p = byteAt n p) :
    ∀ (j i : Nat) (cu : Int64) (sha : Sha256State), i + j = k.toNat →
      (∃ e x, sha256FeedSlices c.vm a o j i { s with cu := cu } sha = .error (e, { s with cu := x }) ∧ sha256FeedSlices c.vm b o j i { withMem s n with cu := cu } sha = .error (e, { withMem s n with cu := x })) ∨
      ∃ x sha', sha256FeedSlices c.vm a o j i { s with cu := cu } sha = .ok ({ s with cu := x }, sha') ∧ sha256FeedSlices c.vm b o j i { withMem s n with cu := cu } sha = .ok ({ withMem s n with cu := x }, sha')
  | 0, i, cu, sha, _ => .inr ⟨cu, sha, rfl, rfl⟩
  | j + 1, i, cu, sha, hj => by
    obtain ⟨e1, e2⟩ := descs_pair hk hd (i := i) (by omega)
    simp only [sha256FeedSlices, e1, e2]
    generalize hlen : readU64LE a (o + i * 16 + 8) = len
    generalize hptr : readU64LE a (o + i * 16) = ptr
    have hr' := hr i (by omega)
    rw [hlen, hptr] at hr'
    rcases consume_pair { s with cu := cu } n (if len / 2 ≥ 10 then len / 2 else 10) with ⟨f1, f2⟩ | ⟨x, f1, f2⟩
    · rw [f1, show consumeCu { withMem s n with cu := cu } (if len / 2 ≥ 10 then len / 2 else 10) = none from f2]
      exact .inl ⟨_, _, rfl, rfl⟩
    · rw [f1, show consumeCu { withMem s n with cu := cu } (if len / 2 ≥ 10 then len / 2 else 10) = some { withMem s n with cu := x } from f2]
      simp only [withMem_mem]
      cases len == 0 with
      | true => exact feed_pair hl hk hd hr j (i + 1) x sha (by omega)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rcases resolve_pair (cfg := c.vm) hl ptr len hr' with ⟨g1, g2⟩ | ⟨d, d', q, g1, g2, g3⟩ <;> rw [g1, g2]
        · exact .inl ⟨_, _, rfl, rfl⟩
        · dsimp only
          rw [← update_congr (a := d) (b := d') (i := q) (j := q) (n := len.toNat) g3.bytes]
          exact feed_pair hl hk hd hr j (i + 1) x _ (by omega)

theorem sha_fine (hl : SameLayout s.mem n) (hr : ∀ p, readsOf c SYS_SOL_SHA256 s p → byteAt s.mem p = byteAt n p) : F SYS_SOL_SHA256 := by
  have a1 : (SYS_SOL_SHA256 == SYS_SOL_LOG_PUBKEY) = false := by decide
  have a2 : (SYS_SOL_SHA256 == SYS_SOL_LOG_DATA) = false := by decide
  have a3 : (SYS_SOL_SHA256 == SYS_SOL_GET_STACK_HEIGHT) = false := by decide
  have a4 : (SYS_SOL_SHA256 == SYS_SOL_SET_RETURN_DATA) = false := by decide
  have a5 : (SYS_SOL_SHA256 == SYS_SOL_GET_RETURN_DATA) = false := by decide
  have hrd : ∀ p, readsOf c SYS_SOL_SHA256 s p ↔ Slice c.vm s.mem (s.getReg 1) (s.getReg 2 * 16) p ∨ Pointed c.vm s.mem (s.getReg 1) (s.getReg 2) p := fun _ => Iff.rfl
  show Fine _ _ _ _ (handleMainnetSyscall c SYS_SOL_SHA256 s) (handleMainnetSyscall c SYS_SOL_SHA256 (withMem s n))
  unfold handleMainnetSyscall
  generalize sha256Init = S0
  simp only [a1, a2, a3, a4, a5, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, withMem_getReg]
  by_cases hmx : s.getReg 2 > MAX_SHA256_SLICES
  · simp only [hmx, ↓reduceIte]; exact fine_halt hl _ s.cu
  simp only [hmx, ↓reduceIte]
  have hk := mul16_toNat (UInt64.not_lt.mp hmx) (by decide)
  rcases consume_pair s n 85 with ⟨h1, h2⟩ | ⟨k, h1, h2⟩ <;> rw [h1, h2]
  · exact fine_halt hl _ _
  simp only [withMem_mem]
  simp only [canWrite_pair hl, ← hl.aligned c]
  split
  · exact fine_halt hl _ _
  rcases resolve_pair (cfg := c.vm) hl (s.getReg 1) (s.getReg 2 * 16) (fun p hp => hr p ((hrd p).mpr (.inl hp))) with ⟨g1, g2⟩ | ⟨a, b, o, g1, g2, g3⟩ <;> rw [g1, g2]
  · exact fine_halt hl _ _
  dsimp only
  split
  · exact fine_halt hl _ _
  rcases feed_pair (c := c) hl hk g3 (fun i hi p hp => hr p ((hrd p).mpr (.inr ⟨a, o, i, g1, hi, hp⟩))) (s.getReg 2).toNat 0 k S0 (by omega) with ⟨e', x, f1, f2⟩ | ⟨x, sha', f1, f2⟩ <;> simp only [withMem_mem] at f2 <;> rw [f1, f2]
  · exact fine_halt hl _ _
  simp only [withMem_mem]
  have hsz := sha256Final_size sha'
  generalize sha256Final sha' = digest at hsz ⊢
  rcases write_pair (cfg := c.vm) hl (s.getReg 3) digest with ⟨j1, j2⟩ | ⟨m', n', j1, j2, j3⟩ <;> rw [j1, j2]
  · exact fine_halt hl _ _
  · rw [hsz] at j3
    exact fine_put j3 fun p => Iff.rfl

theorem sum_pair {a b : ByteArray} {o : Nat} {k : UInt64} (hk : (k * 16).toNat = 16 * k.toNat) (hd : SameBytes a b o (k * 16)) :
    ∀ (j i : Nat) (acc : UInt64), i + j = k.toNat → logDataSumLengths b o j i acc = logDataSumLengths a o j i acc
  | 0, _, _, _ => rfl
  | j + 1, i, acc, hj => by
    simp only [logDataSumLengths, (descs_pair hk hd (i := i) (by omega)).2]
    rw [sum_pair hk hd j (i + 1) _ (by omega)]

theorem valid_pair (hl : SameLayout s.mem n) {a b : ByteArray} {o : Nat} {k : UInt64} (hk : (k * 16).toNat = 16 * k.toNat) (hd : SameBytes a b o (k * 16)) :
    ∀ (j i : Nat), i + j = k.toNat → logDataValidateSlices c.vm n b o j i = logDataValidateSlices c.vm s.mem a o j i
  | 0, _, _ => rfl
  | j + 1, i, hj => by
    obtain ⟨e1, e2⟩ := descs_pair hk hd (i := i) (by omega)
    simp only [logDataValidateSlices, e1, e2]
    rw [valid_pair hl hk hd j (i + 1) (by omega)]
    rcases resolve_there (cfg := c.vm) hl (readU64LE a (o + i * 16)) (readU64LE a (o + i * 16 + 8)) with ⟨g1, g2⟩ | ⟨x, y, g1, g2⟩ <;> rw [g1, g2] <;> rfl

/-- Each payload selected by the descriptor array is the same on a replay that
    agrees on the read set. This also covers empty slices and failed translations. -/
theorem logData_payload_pair (hl : SameLayout s.mem n)
    (hr : ∀ p, readsOf c SYS_SOL_LOG_DATA s p → byteAt s.mem p = byteAt n p)
    {d : ByteArray} {o i : Nat}
    (hd : resolveReadSlice c.vm s.mem (s.getReg 1) (s.getReg 2 * 16) = some (d, o))
    (hi : i < (s.getReg 2).toNat) :
    readGuestSlice c.vm n (readU64LE d (o + i * 16)) (readU64LE d (o + i * 16 + 8)) =
    readGuestSlice c.vm s.mem (readU64LE d (o + i * 16)) (readU64LE d (o + i * 16 + 8)) :=
  read_pair hl _ _ fun p hp => hr p (Or.inr (show Pointed c.vm s.mem (s.getReg 1) (s.getReg 2) p from
    ⟨d, o, i, hd, hi, hp⟩))

#trjitt_verify_axioms logData_payload_pair

theorem logData_fine (hl : SameLayout s.mem n) (hr : ∀ p, readsOf c SYS_SOL_LOG_DATA s p → byteAt s.mem p = byteAt n p) : F SYS_SOL_LOG_DATA := by
  have e : ∀ u, solanaBuiltinSyscallHandler c SYS_SOL_LOG_DATA u =
      match consumeCu u 100 with
      | none => .halt .syscallAbort { u with cu := 0 }
      | some st1 =>
        if u.getReg 2 > MAX_LOG_DATA_SLICES then .halt .syscallAbort st1
        else match resolveReadSlice c.vm st1.mem (u.getReg 1) (u.getReg 2 * 16) with
          | none => .halt .syscallAbort st1
          | some (descs, dOff) =>
            if !hostAligned c st1.mem (u.getReg 1) (u.getReg 2 * 16) 8 then .halt .syscallAbort st1 else
            match logDataSumLengths descs dOff (u.getReg 2).toNat 0 0 with
            | none => .halt .syscallAbort { st1 with cu := 0 }
            | some totalBytes =>
              if totalBytes > 0xFFFFFFFFFFFFFFFF - u.getReg 2 * 100 then .halt .syscallAbort { st1 with cu := 0 }
              else match consumeCu st1 (u.getReg 2 * 100 + totalBytes) with
                | none => .halt .syscallAbort { st1 with cu := 0 }
                | some st2 => if !logDataValidateSlices c.vm st2.mem descs dOff (u.getReg 2).toNat 0 then .halt .syscallAbort st2 else .cont (st2.setReg 0 0) := fun _ => rfl
  rw [e, e]
  simp only [withMem_getReg]
  rcases consume_pair s n 100 with ⟨h1, h2⟩ | ⟨k, h1, h2⟩ <;> rw [h1, h2]
  · exact fine_halt hl _ _
  simp only [withMem_mem]
  by_cases hmx : s.getReg 2 > MAX_LOG_DATA_SLICES
  · simp only [hmx, ↓reduceIte]; exact fine_halt hl _ _
  simp only [hmx, ↓reduceIte]
  simp only [← hl.aligned c]
  have hk := mul16_toNat (UInt64.not_lt.mp hmx) (by decide)
  rcases resolve_pair (cfg := c.vm) hl (s.getReg 1) (s.getReg 2 * 16) (fun p hp => hr p (Or.inl hp)) with ⟨g1, g2⟩ | ⟨a, b, o, g1, g2, g3⟩ <;> rw [g1, g2]
  · exact fine_halt hl _ _
  dsimp only
  split
  · exact fine_halt hl _ _
  rw [sum_pair hk g3 _ 0 0 (by omega)]
  split
  · exact fine_halt hl _ _
  rename_i total _
  by_cases ht : total > 0xFFFFFFFFFFFFFFFF - s.getReg 2 * 100
  · simp only [ht, ↓reduceIte]; exact fine_halt hl _ _
  simp only [ht, ↓reduceIte]
  rcases consume_pair { s with cu := k } n (s.getReg 2 * 100 + total) with ⟨f1, f2⟩ | ⟨x, f1, f2⟩
  · have f2 : consumeCu { withMem s n with cu := k } (s.getReg 2 * 100 + total) = none := f2
    simp only [withMem_mem] at f2
    rw [f1, f2]; exact fine_halt hl _ _
  have f2 : consumeCu { withMem s n with cu := k } (s.getReg 2 * 100 + total) = some { withMem s n with cu := x } := f2
  simp only [withMem_mem] at f2
  rw [f1, f2]
  simp only [withMem_mem]
  simp only [valid_pair (c := c) hl hk g3 (s.getReg 2).toNat 0 (by omega)]
  split
  · exact fine_halt hl _ _
  · exact fine_on (rd := s.returnData) (rp := s.returnProgramId) hl fun p => id

theorem seeds_pair (hl : SameLayout s.mem n) {a b : ByteArray} {o : Nat} {k : UInt64} (hk : (k * 16).toNat = 16 * k.toNat) (hd : SameBytes a b o (k * 16))
    (hr : ∀ i, i < k.toNat → ∀ p, Slice c.vm s.mem (readU64LE a (o + i * 16)) (readU64LE a (o + i * 16 + 8)) p → byteAt s.mem p = byteAt n p) :
    ∀ (j i : Nat) (acc : ByteArray), i + j = k.toNat → pdaSeedBytes c.vm n b o j i acc = pdaSeedBytes c.vm s.mem a o j i acc
  | 0, _, _, _ => rfl
  | j + 1, i, acc, hj => by
    obtain ⟨e1, e2⟩ := descs_pair hk hd (i := i) (by omega)
    simp only [pdaSeedBytes, e1, e2]
    rw [read_pair (cfg := c.vm) hl _ _ (hr i (by omega))]
    split
    · rfl
    · split
      · rfl
      · exact seeds_pair hl hk hd hr j (i + 1) _ (by omega)

theorem inputs_pair (hl : SameLayout s.mem n) {mx : UInt64} (hmx : mx.toNat < 2 ^ 32)
    (hr : ∀ p, Slice c.vm s.mem (s.getReg 1) (s.getReg 2 * 16) p ∨ Pointed c.vm s.mem (s.getReg 1) (s.getReg 2) p ∨ Slice c.vm s.mem (s.getReg 3) 32 p → byteAt s.mem p = byteAt n p) :
    pdaInputs c (withMem s n) mx = pdaInputs c s mx := by
  unfold pdaInputs pdaRead
  simp only [withMem_getReg, withMem_mem]
  simp only [← hl.aligned c]
  split
  · rfl
  by_cases h : s.getReg 2 > mx
  · simp only [h, ↓reduceIte]
  simp only [h, ↓reduceIte]
  have hk := mul16_toNat (UInt64.not_lt.mp h) hmx
  rcases resolve_pair (cfg := c.vm) hl (s.getReg 1) (s.getReg 2 * 16) (fun p hp => hr p (.inl hp)) with ⟨g1, g2⟩ | ⟨a, b, o, g1, g2, g3⟩ <;> rw [g1, g2]
  dsimp only
  rw [seeds_pair (c := c) hl hk g3 (fun i hi p hp => hr p (.inr (.inl ⟨a, o, i, g1, hi, hp⟩))) _ 0 _ (by omega), read_pair (cfg := c.vm) hl _ _ fun p hp => hr p (.inr (.inr hp))]

theorem create_fine (hcr : c.crypto.Sized) (hl : SameLayout s.mem n) (hr : ∀ p, readsOf c SYS_SOL_CREATE_PROGRAM_ADDRESS s p → byteAt s.mem p = byteAt n p) : F SYS_SOL_CREATE_PROGRAM_ADDRESS := by
  have e : ∀ u, solanaBuiltinSyscallHandler c SYS_SOL_CREATE_PROGRAM_ADDRESS u =
      match pdaInputs c u 16 with
      | none => .halt .syscallAbort u
      | some (seeds, pid) =>
        match consumeCu u pdaUnits with
        | none => .halt .syscallAbort { u with cu := 0 }
        | some st1 =>
          if c.crypto.onCurve (c.crypto.sha256 (seeds ++ pid ++ pdaMarker)) then sysvarWrite c st1 (u.getReg 4) ByteArray.empty 1
          else sysvarWrite c st1 (u.getReg 4) (c.crypto.sha256 (seeds ++ pid ++ pdaMarker)) 0 := fun _ => rfl
  have hW : ∀ p, storesTo c SYS_SOL_CREATE_PROGRAM_ADDRESS s p ↔ createsAddress c s = true ∧ Slice c.vm s.mem (s.getReg 4) 32 p := fun _ => Iff.rfl
  rw [e, e, inputs_pair hl (by decide) hr]
  simp only [withMem_getReg]
  cases hi : pdaInputs c s 16 with
  | none => exact fine_halt hl _ s.cu
  | some x =>
    obtain ⟨seeds, pid⟩ := x
    dsimp only
    rcases consume_pair s n pdaUnits with ⟨h1, h2⟩ | ⟨k, h1, h2⟩ <;> rw [h1, h2]
    · exact fine_halt hl _ _
    dsimp only
    have hc : createsAddress c s = !c.crypto.onCurve (c.crypto.sha256 (seeds ++ pid ++ pdaMarker)) := by unfold createsAddress; rw [hi]
    cases ho : c.crypto.onCurve (c.crypto.sha256 (seeds ++ pid ++ pdaMarker)) with
    | true =>
      simp only [↓reduceIte]
      exact fine_none hl _ _ fun p hp => by have := ((hW p).mp hp).1; rw [hc, ho] at this; cases this
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact fine_sysvar hl _ _ _ fun p => by rw [hcr]; exact (hW p).trans ⟨fun h => h.2, fun h => ⟨by rw [hc, ho]; rfl, h⟩⟩

theorem apart_pair (hl : SameLayout s.mem n) (a b : UInt64) : pdaOutsApart c.vm n a b = pdaOutsApart c.vm s.mem a b := by unfold pdaOutsApart; rw [hl.located, hl.located]

theorem find_fine (hcr : c.crypto.Sized) (hl : SameLayout s.mem n) (hr : ∀ p, readsOf c SYS_SOL_TRY_FIND_PROGRAM_ADDRESS s p → byteAt s.mem p = byteAt n p) :
    Fine (haltStores c SYS_SOL_TRY_FIND_PROGRAM_ADDRESS s) (storesTo c SYS_SOL_TRY_FIND_PROGRAM_ADDRESS s) s.mem n (solanaBuiltinSyscallHandler c SYS_SOL_TRY_FIND_PROGRAM_ADDRESS s)
      (solanaBuiltinSyscallHandler c SYS_SOL_TRY_FIND_PROGRAM_ADDRESS (withMem s n)) := by
  have e : ∀ u, solanaBuiltinSyscallHandler c SYS_SOL_TRY_FIND_PROGRAM_ADDRESS u =
      match pdaInputs c u 15 with
      | none => .halt .syscallAbort u
      | some (seeds, pid) =>
        match pdaFind c.crypto seeds pid 0 255 with
        | none =>
          match consumeCu u (pdaUnits * 256) with
          | none => .halt .syscallAbort { u with cu := 0 }
          | some st1 => sysvarWrite c st1 (u.getReg 4) ByteArray.empty 1
        | some (k, h) =>
          match consumeCu u (pdaUnits * (k.toUInt64 + 1)) with
          | none => .halt .syscallAbort { u with cu := 0 }
          | some st1 =>
            if !pdaOutsApart c.vm st1.mem (u.getReg 4) (u.getReg 5) then .halt .syscallAbort st1
            else match writeGuestSlice c.vm st1.mem (u.getReg 4) h with
              | none => .halt .syscallAbort st1
              | some m1 => sysvarWrite c { st1 with mem := m1 } (u.getReg 5) (ByteArray.mk #[(255 - k).toUInt8]) 0 := fun _ => rfl
  have hW : ∀ p, storesTo c SYS_SOL_TRY_FIND_PROGRAM_ADDRESS s p ↔ findsAddress c s = true ∧ (Slice c.vm s.mem (s.getReg 4) 32 p ∨ Slice c.vm s.mem (s.getReg 5) 1 p) := fun _ => Iff.rfl
  rw [e, e, inputs_pair hl (by decide) hr]
  simp only [withMem_getReg]
  cases hi : pdaInputs c s 15 with
  | none => exact fine_halt hl _ s.cu fun p hp => by have := hp.2.2.1; simp only [halfFound, hi] at this; cases this
  | some x =>
    obtain ⟨seeds, pid⟩ := x
    dsimp only
    have hc : findsAddress c s = (pdaFind c.crypto seeds pid 0 255).isSome := by unfold findsAddress; rw [hi]
    cases hf : pdaFind c.crypto seeds pid 0 255 with
    | none =>
      dsimp only
      rcases consume_pair s n (pdaUnits * 256) with ⟨h1, h2⟩ | ⟨k, h1, h2⟩ <;> rw [h1, h2]
      · exact fine_halt hl _ _ fun p hp => by have := hp.2.2.1; simp only [halfFound, hi, hf] at this; cases this
      · exact fine_none hl _ _ (fun p hp => by have := ((hW p).mp hp).1; rw [hc, hf] at this; cases this) fun p hp => by
          have := hp.2.2.1; simp only [halfFound, hi, hf] at this; cases this
    | some y =>
      obtain ⟨j, d⟩ := y
      dsimp only
      rcases consume_pair s n (pdaUnits * (j.toUInt64 + 1)) with ⟨h1, h2⟩ | ⟨k, h1, h2⟩ <;> rw [h1, h2]
      · exact fine_halt hl _ _ fun p hp => by have := hp.2.2.1; simp only [halfFound, hi, hf, h1] at this; cases this
      simp only [withMem_mem]
      simp only [apart_pair hl]
      cases ha : pdaOutsApart c.vm s.mem (s.getReg 4) (s.getReg 5) with
      | false => exact fine_halt hl _ _ fun p hp => by have := hp.2.2.1; simp only [halfFound, hi, hf, h1, ha, Bool.false_and] at this; cases this
      | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rcases write_pair (cfg := c.vm) hl (s.getReg 4) d with ⟨g1, g2⟩ | ⟨m1, n1, g1, g2, g3⟩ <;> rw [g1, g2]
      · exact fine_halt hl _ _ fun p hp => by have := hp.2.2.1; simp only [halfFound, hi, hf, h1, ha, g1, Bool.true_and, Option.isSome_none] at this; cases this
      dsimp only
      rw [pdaFind_size hcr _ _ _ _ hf] at g3
      unfold sysvarWrite
      dsimp only
      rcases write_pair (cfg := c.vm) g3.layout (s.getReg 5) (ByteArray.mk #[(255 - j).toUInt8]) with ⟨j1, j2⟩ | ⟨m2, n2, j1, j2, j3⟩ <;> rw [j1, j2]
      · exact ⟨rfl, rfl, g3.congr fun p => ⟨fun h => ⟨rfl, rfl, by simp only [halfFound, hi, hf, h1, ha, g1, Bool.true_and, Option.isSome_some], h⟩, fun h => h.2.2.2⟩⟩
      · rw [Slice.moved (write_layout g1)] at j3
        exact fine_put (g3.trans j3) fun p => (hW p).trans ⟨fun h => h.2, fun h => ⟨by rw [hc, hf]; rfl, h⟩⟩

theorem getSysvar_fine (hl : SameLayout s.mem n) (hr : ∀ p, readsOf c SYS_SOL_GET_SYSVAR s p → byteAt s.mem p = byteAt n p) : F SYS_SOL_GET_SYSVAR := by
  have e : ∀ u, solanaBuiltinSyscallHandler c SYS_SOL_GET_SYSVAR u = getSysvar c u := fun _ => rfl
  have hW : ∀ p, storesTo c SYS_SOL_GET_SYSVAR s p ↔ sysvarThere c s = true ∧ Slice c.vm s.mem (s.getReg 2) (s.getReg 4) p := fun _ => Iff.rfl
  rw [e, e]
  unfold getSysvar
  simp only [withMem_getReg]
  rcases consume_pair s n (100 + memOpCuCost (s.getReg 4)) with ⟨h1, h2⟩ | ⟨k, h1, h2⟩ <;> rw [h1, h2]
  · exact fine_halt hl _ _
  simp only [withMem_mem]
  simp only [canWrite_pair hl, read_pair (cfg := c.vm) hl (s.getReg 1) 32 hr]
  split
  · exact fine_halt hl _ _
  split
  · exact fine_halt hl _ _
  cases hi : readGuestSlice c.vm s.mem (s.getReg 1) 32 with
  | none => exact fine_halt hl _ _
  | some id =>
    dsimp only
    by_cases hov : s.getReg 3 + s.getReg 4 < s.getReg 3
    · simp only [hov, ↓reduceIte]; exact fine_halt hl _ _
    simp only [hov, ↓reduceIte]
    cases hf : c.sysvars.find id with
    | none => exact fine_none hl _ _ fun p hp => by have := ((hW p).mp hp).1; simp only [sysvarThere, hi, hf] at this; cases this
    | some d =>
      dsimp only
      by_cases hd : d.size < (s.getReg 3 + s.getReg 4).toNat
      · simp only [hd, ↓reduceIte]
        exact fine_none hl _ _ fun p hp => by have := ((hW p).mp hp).1; simp only [sysvarThere, hi, hf, hd, decide_true, Bool.not_true] at this; cases this
      · simp only [hd, ↓reduceIte]
        refine fine_sysvar hl _ _ _ fun p => (hW p).trans ?_
        have hsz : UInt64.ofNat (d.extract (s.getReg 3).toNat (s.getReg 3 + s.getReg 4).toNat).size = s.getReg 4 := by
          have h3 := (s.getReg 3).toNat_lt
          have h4 := (s.getReg 4).toNat_lt
          have ha : (s.getReg 3 + s.getReg 4).toNat = (s.getReg 3).toNat + (s.getReg 4).toNat := by
            have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hov)
            rw [UInt64.toNat_add] at this ⊢
            omega
          rw [ByteArray.size_extract, ha, Nat.min_eq_left (by omega), Nat.add_sub_cancel_left]
          exact UInt64.ofNat_toNat
        rw [hsz]
        exact ⟨fun h => h.2, fun h => ⟨by simp only [sysvarThere, hi, hf, hd, decide_false, Bool.not_false], h⟩⟩

end

/-- **The built-in calls keep the promise**, with the reads and stores of the table. -/
theorem builtin_like (c : SyscallCfg) (hcr : c.crypto.Sized) : SysLike (builtinView c) (solanaBuiltinSyscallHandler c) (solanaBuiltinSyscallHandler c) := by
  intro h s t ha hr
  obtain ⟨e, hl⟩ := ha
  generalize t.mem = n at e hl hr ⊢
  subst e
  have hr : ∀ p, readsOf c h s p → byteAt s.mem p = byteAt n p := hr
  refine fine_goes ?_
  by_cases h19 : h = SYS_SOL_TRY_FIND_PROGRAM_ADDRESS; · subst h19; exact find_fine hcr hl hr
  rw [haltStores_none h19]
  by_cases h1 : h = SYS_SOL_LOG; · subst h1; exact log_fine hl hr
  by_cases h2 : h = SYS_SOL_PANIC; · subst h2; exact panic_fine hl
  by_cases h3 : h = SYS_SOL_LOG_PUBKEY; · subst h3; exact pubkey_fine hl
  by_cases h4 : h = SYS_SOL_LOG_64; · exact fixed_fine (.inl h4) hl
  by_cases h5 : h = SYS_SOL_LOG_COMPUTE_UNITS; · exact fixed_fine (.inr h5) hl
  by_cases h6 : h = SYS_SOL_GET_STACK_HEIGHT; · subst h6; exact height_fine hl
  by_cases h7 : h = SYS_SOL_MEMCPY; · exact copy_fine (.inl h7) hl hr
  by_cases h8 : h = SYS_SOL_MEMMOVE; · exact copy_fine (.inr h8) hl hr
  by_cases h9 : h = SYS_SOL_MEMSET; · subst h9; exact set_fine hl
  by_cases h10 : h = SYS_SOL_MEMCMP; · subst h10; exact cmp_fine hl hr
  by_cases h11 : h = SYS_SOL_SET_RETURN_DATA; · subst h11; exact setReturn_fine hl hr
  by_cases h12 : h = SYS_SOL_GET_RETURN_DATA; · subst h12; exact getReturn_fine hl
  by_cases h13 : h = SYS_SOL_SHA256; · subst h13; exact sha_fine hl hr
  by_cases h14 : h = SYS_SOL_LOG_DATA; · subst h14; exact logData_fine hl hr
  by_cases h15 : h = SYS_SOL_GET_RENT_SYSVAR; · subst h15; exact fine_typed (id := SYSVAR_RENT_ID) (size := 17) (len := 24) (cost := 124) hl (by decide) fun p => Iff.rfl
  by_cases h16 : h = SYS_SOL_GET_CLOCK_SYSVAR; · subst h16; exact fine_typed (id := SYSVAR_CLOCK_ID) (size := 40) (len := 40) (cost := 140) hl (by decide) fun p => Iff.rfl
  by_cases h17 : h = SYS_SOL_GET_SYSVAR; · subst h17; exact getSysvar_fine hl hr
  by_cases h18 : h = SYS_SOL_CREATE_PROGRAM_ADDRESS; · subst h18; exact create_fine hcr hl hr
  refine abort_fine (fun u => ?_) hl
  by_cases h0 : h = SYS_ABORT
  · subst h0; exact builtin_abort c u
  unfold solanaBuiltinSyscallHandler handleMainnetSyscall handleSysvarSyscall handlePdaSyscall
  simp only [beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h3, beq_eq_false_iff_ne.mpr h4, beq_eq_false_iff_ne.mpr h5,
    beq_eq_false_iff_ne.mpr h6, beq_eq_false_iff_ne.mpr h7, beq_eq_false_iff_ne.mpr h8, beq_eq_false_iff_ne.mpr h9, beq_eq_false_iff_ne.mpr h10, beq_eq_false_iff_ne.mpr h11,
    beq_eq_false_iff_ne.mpr h12, beq_eq_false_iff_ne.mpr h13, beq_eq_false_iff_ne.mpr h14, beq_eq_false_iff_ne.mpr h15, beq_eq_false_iff_ne.mpr h16, beq_eq_false_iff_ne.mpr h17,
    beq_eq_false_iff_ne.mpr h18, beq_eq_false_iff_ne.mpr h19, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

/-- **A program that calls no other**, on the built-in system calls: nothing is left to promise. -/
theorem run_reads_builtin {prog : VerifiedProgram} {c : SyscallCfg} (hcr : c.crypto.Sized) (n : Nat) {s t : VmState} (ha : Alike s t)
    (hr : ∀ p, runReads prog (builtinView c) (solanaBuiltinSyscallHandler c) n s p → byteAt s.mem p = byteAt t.mem p) :
    Goes (runWrites prog (builtinView c) (solanaBuiltinSyscallHandler c) n s) s.mem t.mem (runFuel prog (solanaBuiltinSyscallHandler c) n s) (runFuel prog (solanaBuiltinSyscallHandler c) n t) :=
  run_reads (builtin_like c hcr) n ha hr

#trjitt_verify_axioms run_reads_builtin

end Trjitt.RunReads
