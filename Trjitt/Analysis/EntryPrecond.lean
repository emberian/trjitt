import Trjitt.Analysis.Contract
import Trjitt.Analysis.SerializeLayout

/-!
# Entry preconditions over `serializeSolanaInput`

`callShape` is the entry shape of one serialized call `(programId, accounts, ixData)`: the
serialized buffer is the template, and the only bytes a call may vary are the key, owner,
lamports and data bytes of the non-duplicate accounts and the instruction bytes after a fixed
prefix (the discriminator).

`callShape_holds`: every call with the same shape (`SameShape`: same number of accounts, the
same duplicate structure, and per non-duplicate account the same data length and flags), the
same instruction length and the same instruction prefix serializes to an entry state that
satisfies the shape. So one analysis of `callShape` covers all of them
(`analyze_serialized_run`), and a never-written account reads back from the final buffer with
the lamports and data it was serialized with (`never_writes_serialized_account`).
-/

namespace Trjitt.Analysis

open Trjitt.Sbpf Trjitt.Ir.SlotSpec
open Trjitt.SvmSyscalls (SolanaAccountInput serializeSolanaInput serializeSolanaInputWithSlack rentOffset)

/-- Marker of input position `p`: non-zero on account payload bytes and on instruction bytes
    past the first `known`. -/
def shapeMaskByte (accts : Array SolanaAccountInput) (ix : ByteArray) (known p : Nat) : UInt8 :=
  if InAcctPayload 10240 accts p ∨
      (ixOff 10240 accts + known ≤ p ∧ p < ixOff 10240 accts + ix.size) then 1 else 0

def shapeMask (accts : Array SolanaAccountInput) (ix : ByteArray) (known n : Nat) : ByteArray :=
  ⟨(Array.range n).map (shapeMaskByte accts ix known)⟩

theorem shapeMask_size (accts : Array SolanaAccountInput) (ix : ByteArray) (known n : Nat) :
    (shapeMask accts ix known n).size = n := by
  show ((Array.range n).map _).size = n
  rw [Array.size_map, Array.size_range]

theorem shapeMask_get! (accts : Array SolanaAccountInput) (ix : ByteArray) (known n i : Nat)
    (hi : i < n) : (shapeMask accts ix known n).get! i = shapeMaskByte accts ix known i := by
  show ((Array.range n).map (shapeMaskByte accts ix known))[i]! = _
  rw [getElem!_pos _ i (by rw [Array.size_map, Array.size_range]; exact hi)]
  rw [Array.getElem_map, Array.getElem_range]

/- The buffer is owned by the loop. The same duplicate decision determines the
   payload and the next record offset. fillBytes clips to the requested size,
   including when n ends in the middle of a record. -/
private def maskLoop (a : Array SolanaAccountInput) (ix : ByteArray) (known : Nat) :
    Nat → Nat → Nat → ByteArray → ByteArray
  | 0, _, off, b => markRange b (off + 8 + known) (ix.size - known)
  | k + 1, i, off, b =>
    match dupIdx a i with
    | some _ => maskLoop a ix known k (i + 1) (off + 8) b
    | none =>
      let len := a[i]!.data.size
      let b := markRange b (off + 8) 72
      let b := markRange b (off + 88) len
      maskLoop a ix known k (i + 1) (off + (rentOffset 0 len 10240 + 8)) b

def shapeMaskFast (a : Array SolanaAccountInput) (ix : ByteArray) (known n : Nat) : ByteArray :=
  maskLoop a ix known a.size 0 8 (zeroByteArray n)

private def payloadBefore (a : Array SolanaAccountInput) (i p : Nat) : Prop :=
  ∃ j, j < i ∧ dupIdx a j = none ∧
    ((acctOff 10240 a j + 8 ≤ p ∧ p < acctOff 10240 a j + 80) ∨
     (acctOff 10240 a j + 88 ≤ p ∧ p < acctOff 10240 a j + 88 + a[j]!.data.size))

private theorem payload_succ (a : Array SolanaAccountInput) (i p : Nat) :
    payloadBefore a (i + 1) p ↔ payloadBefore a i p ∨
      (dupIdx a i = none ∧
        ((acctOff 10240 a i + 8 ≤ p ∧ p < acctOff 10240 a i + 80) ∨
         (acctOff 10240 a i + 88 ≤ p ∧ p < acctOff 10240 a i + 88 + a[i]!.data.size))) := by
  constructor
  · rintro ⟨j, hj, h⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
    · exact .inl ⟨j, hj, h⟩
    · exact .inr h
  · rintro (⟨j, hj, h⟩ | h)
    · exact ⟨j, by omega, h⟩
    · exact ⟨i, by omega, h⟩

open scoped Classical in
private theorem maskLoop_eq (a : Array SolanaAccountInput) (ix : ByteArray) (known n k i : Nat)
    (b : ByteArray) (hi : i + k = a.size) (hs : b.size = n)
    (hb : ∀ p < n, b.get! p = if payloadBefore a i p then 1 else 0) :
    maskLoop a ix known k i (acctOff 10240 a i) b = shapeMask a ix known n := by
  classical
  induction k generalizing i b with
  | zero =>
    simp only [Nat.add_zero] at hi
    subst i
    rw [maskLoop]
    apply ByteArray.ext_getElem
    · rw [markRange_size, hs, shapeMask_size]
    · intro p h1 h2
      let m := markRange b (acctOff 10240 a a.size + 8 + known) (ix.size - known)
      have e₁ : m.get! p = m[p] := getElem!_pos m.data p h1
      have e₂ : (shapeMask a ix known n).get! p = (shapeMask a ix known n)[p] :=
        getElem!_pos (shapeMask a ix known n).data p h2
      change m[p] = _
      rw [← e₁, ← e₂]
      unfold m
      have hp : p < n := by rw [shapeMask_size] at h2; exact h2
      rw [shapeMask_get! _ _ _ _ _ hp]
      unfold markRange shapeMaskByte ixOff ixLenOff
      rw [fill_get!, hs, hb p hp]
      have he : InAcctPayload 10240 a p ↔ payloadBefore a a.size p := Iff.rfl
      simp only [he, hp, and_true]
      by_cases h : payloadBefore a a.size p
      · simp [h]
      · simp only [h, false_or, ↓reduceIte]
        split <;> split <;> first | rfl | omega
  | succ k ih =>
    rw [maskLoop]
    cases hd : dupIdx a i with
    | some j =>
      have he := ih (i + 1) b (by omega) hs (fun p hp => by
        simp only [payload_succ, hd, reduceCtorEq, false_and, or_false, hb p hp])
      simpa only [acctOff, recSize, hd] using he
    | none =>
      let b' := markRange (markRange b (acctOff 10240 a i + 8) 72)
        (acctOff 10240 a i + 88) a[i]!.data.size
      have he := ih (i + 1) b' (by omega) (by simp only [b', markRange_size, hs]) (fun p hp => by
        simp only [b', payload_succ, hd, true_and, markRange, fill_get!,
          SvmSyscalls.fillBytes_size, hs, hb p hp]
        grind)
      simpa only [acctOff, recSize, hd, Nat.add_assoc] using he

@[csimp] theorem shapeMask_eq_fast : shapeMask = shapeMaskFast := by
  funext a ix known n
  exact (maskLoop_eq a ix known n a.size 0 _ (Nat.zero_add _) (zeroByteArray_size n)
    (fun p _ => by simp [payloadBefore, zeroByteArray_get!])).symm

/-- The entry shape of the serialized call `(pid, accts, ix)` on top of the non-input state
    `base` (registers, pc, stack, heap, rodata), with the first `known` instruction bytes
    fixed. -/
def callShape (base : VmState) (pid : ByteArray) (accts : Array SolanaAccountInput)
    (ix : ByteArray) (known : Nat) : EntryShape :=
  { tmpl := withInput base (serializeSolanaInput pid accts ix).1
    marks := {
      regs := zeroByteArray 16
      stack := zeroByteArray base.mem.stack.data.size
      heap := zeroByteArray base.mem.heap.data.size
      input := shapeMask accts ix known (serializeSolanaInput pid accts ix).1.size } }

theorem regionRel_zero (r : MemRegion) : RegionRel (zeroByteArray r.data.size) r r :=
  ⟨rfl, rfl, rfl, zeroByteArray_size _, fun _ _ _ => rfl⟩

/-- **Every call of the same shape satisfies the entry precondition.** -/
theorem callShape_holds (base : VmState) (pid : ByteArray) (A B : Array SolanaAccountInput)
    (ixA ixB : ByteArray) (known : Nat) (cu : Int64)
    (hregs : 11 ≤ base.regs.size) (hframes : base.frames = #[])
    (hext : base.mem.extRegions = #[])
    (hs : SameShape A B) (hix : ixA.size = ixB.size)
    (hpre : ∀ k, k < known → ixA.get! k = ixB.get! k) :
    (callShape base pid A ixA known).Holds
      { withInput base (serializeSolanaInput pid B ixB).1 with cu := cu } := by
  have hsize := serialize_congr_size 10240 pid pid ixA ixB hs hix
  refine ⟨⟨rfl, ?_, ?_, ?_⟩, hext⟩
  · refine ⟨rfl, ?_, ?_⟩
    · show (#[] : Array FMark).size = base.frames.size
      rw [hframes]; rfl
    · intro i hi
      have : base.frames.size = 0 := by rw [hframes]; rfl
      exact absurd hi (by show ¬ i < base.frames.size; omega)
  · exact ⟨rfl, hregs, Nat.le_trans (by decide : 11 ≤ 16) (Nat.le_of_eq (zeroByteArray_size 16).symm),
      fun _ _ => rfl⟩
  · refine MemRel.mkFlat (regionRel_zero _) ?_ (regionRel_zero _) rfl hext hext rfl
    refine ⟨rfl, rfl, hsize.symm, shapeMask_size _ _ _ _, ?_⟩
    intro i hi hm
    have hi' : i < (serializeSolanaInputWithSlack 10240 pid A ixA).1.size := hi
    have hm' : shapeMaskByte A ixA known i = 0 := by
      have := hm
      rw [show (callShape base pid A ixA known).init.T.input =
        shapeMask A ixA known (serializeSolanaInputWithSlack 10240 pid A ixA).1.size from rfl,
        shapeMask_get! A ixA known _ i hi'] at this
      exact this
    have hout : ¬ (InAcctPayload 10240 A i ∨
        (ixOff 10240 A + known ≤ i ∧ i < ixOff 10240 A + ixA.size)) := by
      intro hc
      simp only [shapeMaskByte, hc, ↓reduceIte] at hm'
      exact absurd hm' (by decide)
    have hpay : ∀ j, j < A.size → dupIdx A j = none →
        ¬ (acctOff 10240 A j + 8 ≤ i ∧ i < acctOff 10240 A j + 80) :=
      fun j hj hd hc => hout (Or.inl ⟨j, hj, hd, Or.inl hc⟩)
    show (serializeSolanaInputWithSlack 10240 pid B ixB).1.get! i =
      (serializeSolanaInputWithSlack 10240 pid A ixA).1.get! i
    refine (serialize_congr_get! 10240 pid pid ixA ixB hs hix i ?_ ?_ ?_ ?_ ?_ ?_).symm
    · intro j k hj hd hk hp
      exact absurd ⟨by omega, by omega⟩ (hpay j hj hd)
    · intro j k hj hd hk hp
      exact absurd ⟨by omega, by omega⟩ (hpay j hj hd)
    · intro j k hj hd hk hp
      exact absurd ⟨by omega, by omega⟩ (hpay j hj hd)
    · intro j k hj hd hk hp
      exact absurd (Or.inl ⟨j, hj, hd, Or.inr ⟨by omega, by omega⟩⟩) hout
    · intro k hk hp
      by_cases hkn : k < known
      · exact hpre k hkn
      · exact absurd (Or.inr ⟨by omega, by omega⟩) hout
    · intro _ _ _; rfl

/-- **One analysis covers every call of the shape.** -/
theorem analyze_serialized_run (prog : VerifiedProgram) (sys : SyscallHandler)
    (hsys : SysContract prog sys) (base : VmState) (pid : ByteArray)
    (A : Array SolanaAccountInput) (ixA : ByteArray) (known budget fuel : Nat) (res : Summary)
    (h : analyze prog (callShape base pid A ixA known) budget fuel = .ok res)
    (hregs : 11 ≤ base.regs.size) (hframes : base.frames = #[])
    (hext : base.mem.extRegions = #[])
    (B : Array SolanaAccountInput) (ixB : ByteArray) (hs : SameShape A B)
    (hix : ixA.size = ixB.size) (hpre : ∀ k, k < known → ixA.get! k = ixB.get! k)
    (cu : Int64) (hcu : (res.maxCu : Int) ≤ cu.toInt) (n : Nat) (hn : res.maxCu ≤ n) :
    ∃ c s', runFuel prog sys n
        { withInput base (serializeSolanaInput pid B ixB).1 with cu := cu } = .halt c s' ∧
      (c = .ok ∨ isSyscallAt prog s'.pc = true) ∧
      (c = .ok →
        s'.cu.toInt ≤ cu.toInt - 1 ∧
        s'.mem.input.data.size = (serializeSolanaInput pid B ixB).1.size ∧
        ∀ i, res.writes.get! i = 0 →
          s'.mem.input.data.get! i = (serializeSolanaInput pid B ixB).1.get! i) :=
  analyze_run prog sys hsys _ budget fuel res h _
    (callShape_holds base pid A B ixA ixB known cu hregs hframes hext hs hix hpre) hcu n hn

/-- The slot of non-duplicate account `i` in the serialized input of `accts`. -/
def acctSlot (accts : Array SolanaAccountInput) (i : Nat) : AcctSlot :=
  { hdr := acctOff 10240 accts i, dataLen := accts[i]!.data.size }

/-- **A never-written account reads back as it was serialized.** For every call `(B, ixB)` of
    the analyzed shape, if no explored path writes account `i`, then on `ExitCode.ok` the final
    input buffer holds, at account `i`'s slot, the lamports, data length and data bytes of
    `B[i]`. A write lock on that account can be treated as a read lock. -/
theorem never_writes_serialized_account (prog : VerifiedProgram) (sys : SyscallHandler)
    (hsys : SysContract prog sys) (base : VmState) (pid : ByteArray)
    (A : Array SolanaAccountInput) (ixA : ByteArray) (known budget fuel : Nat) (res : Summary)
    (h : analyze prog (callShape base pid A ixA known) budget fuel = .ok res)
    (hregs : 11 ≤ base.regs.size) (hframes : base.frames = #[])
    (hext : base.mem.extRegions = #[])
    (B : Array SolanaAccountInput) (ixB : ByteArray) (hs : SameShape A B)
    (hix : ixA.size = ixB.size) (hpre : ∀ k, k < known → ixA.get! k = ixB.get! k)
    (i : Nat) (hi : i < A.size) (hd : dupIdx A i = none)
    (hnw : neverWrites res (acctSlot A i) = true)
    (cu : Int64) (hcu : (res.maxCu : Int) ≤ cu.toInt) (n : Nat) (hn : res.maxCu ≤ n) :
    ∃ c s', runFuel prog sys n
        { withInput base (serializeSolanaInput pid B ixB).1 with cu := cu } = .halt c s' ∧
      (c = .ok ∨ isSyscallAt prog s'.pc = true) ∧
      (c = .ok →
        readU64LE s'.mem.input.data (acctOff 10240 B i + 72) = B[i]!.lamports ∧
        readU64LE s'.mem.input.data (acctOff 10240 B i + 80) = B[i]!.data.size.toUInt64 ∧
        ∀ k, k < B[i]!.data.size →
          s'.mem.input.data.get! (acctOff 10240 B i + 88 + k) = B[i]!.data.get! k) := by
  have hiB : i < B.size := by rw [← hs.1]; exact hi
  have hdB : dupIdx B i = none := by rw [← (hs.2 i hi).1]; exact hd
  have hoff : acctOff 10240 A i = acctOff 10240 B i := hs.acctOff_eq 10240 i (by omega)
  have hlen : A[i]!.data.size = B[i]!.data.size := ((hs.2 i hi).2 hd).1
  obtain ⟨c, s', hr, hend, hok⟩ :=
    never_writes_preserves_account prog sys hsys _ budget fuel res h _
      (callShape_holds base pid A B ixA ixB known cu hregs hframes hext hs hix hpre) hcu
      (acctSlot A i) hnw n hn
  refine ⟨c, s', hr, hend, fun hc => ?_⟩
  obtain ⟨_, hlam, hdl, hdata⟩ := hok hc
  simp only [acctSlot, hoff, hlen] at hlam hdl hdata
  refine ⟨?_, ?_, ?_⟩
  · rw [hlam]; exact serialize_lamports 10240 pid B ixB hiB hdB
  · rw [hdl]; exact serialize_dataLen 10240 pid B ixB hiB hdB
  · intro k hk
    rw [hdata k hk]; exact serialize_data_get! 10240 pid B ixB hiB hdB hk

#trjitt_verify_axioms callShape_holds
#trjitt_verify_axioms analyze_serialized_run
#trjitt_verify_axioms never_writes_serialized_account

end Trjitt.Analysis
