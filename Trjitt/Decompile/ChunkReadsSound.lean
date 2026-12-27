-- SPDX-License-Identifier: Apache-2.0
import Trjitt.AxiomGate
import Trjitt.CallReads
import Trjitt.InnerReads
import Trjitt.Decompile.EarlyKernelSound
import Trjitt.Decompile.AlgebraicFastLane
import Trjitt.Analysis.SerializeLayout
import Trjitt.Analysis.Domain
import Trjitt.Decompile.FissionTapeMem

/-!
# From bytes of a program's memory to chunks of accounts

`run_reads` (`RunReads.lean`) speaks of bytes in a program's memory, and `accountTier` and `chunkMergeOk` (`EarlyKernel.lean`) of accounts and 64-bit masks of chunks. This file takes one to the other.

* `SpotAccountMap`: what every byte of the memory is: a byte of an account's data, lamports, owner, length or executable flag, or the run's own. It covers accounts that are mapped by themselves
  (`acctOfExt`, `baseOff`), headers in regions of their own, and the flat input, whose slices `serialized` lists.
* `HostOwes`: what a host has to keep for a run that read the bytes `R`: marks for data that was read (`MarksReads`), marks for data that others changed (`TracksDirty`), and no room for lamports that were read.
* `spots_same`: **if every account passes `accountTier`, every byte that the early run read is the same at the turn.**
* `chunk_tier_vm_run_sound`: so the run at the turn ends as the early one did, with calls into other programs at any depth. `chunk_tier_builtin_run_sound` for a program that calls no other.
* `chunk_merge_select_commit_sound`: **if what the run stored is marked and `chunkMergeOk` says yes, whole marked chunks and bytewise header writes reconstruct the live run’s full `FastLane.AccountState`.**
* `blind_same_value_store_must_mark_written`: a store of the value that was there needs its mark. `Wrong.diff_loses` is a run that shows it.
* `Witness.disjoint_chunks`: two runs in different chunks of one account.

What a run asks about accounts outside of its program's memory, such as the fee, is not here: see `accountTier_take_sound`. A program that changes the length of an account changes the layout of the next
instruction's input. The host marks all chunks as written then. That the early run itself keeps its layout is a premise of the commit (`hl`).
-/

namespace Trjitt.Decompile.ChunkReads
open Sbpf Analysis Ir.SlotSpec RunReads PathWindow EarlyKernel

/-! ## Chunks -/

private theorem shl_meet : ∀ i j : Fin 64, ((1 : UInt64) <<< (i.1.toUInt64 &&& 63) &&& (1 : UInt64) <<< (j.1.toUInt64 &&& 63)) ≠ 0 ↔ i = j := by decide +kernel

/-- **Two bytes have a bit in common just if they are in the same chunk.** -/
theorem chunkBit_meet_iff (o p s t : UInt64) : (chunkBit o s &&& chunkBit p t) ≠ 0 ↔ chunkIdx o s = chunkIdx p t := by
  have cast : ∀ x y, (chunkIdx x y).toNat.toUInt64 = chunkIdx x y := fun x y => by simp
  have h := shl_meet ⟨_, chunkIdx_lt_64 o s⟩ ⟨_, chunkIdx_lt_64 p t⟩
  dsimp only at h
  rw [cast, cast] at h
  exact h.trans ⟨fun e => UInt64.toNat_inj.mp (Fin.mk.inj e), fun e => Fin.ext (congrArg UInt64.toNat e)⟩

/-- The chunk of byte `o`: chunks of `2 ^ shift` bytes, and all that lies behind the 63rd is in the last one. -/
theorem chunkIdx_ofNat {o : Nat} (ho : o < 2 ^ 64) (s : UInt64) : (chunkIdx (.ofNat o) s).toNat = min (o / 2 ^ (s.toNat % 64)) 63 := by
  have hs : (s &&& 63).toNat = s.toNat % 64 := by rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 6
  have hq : ((UInt64.ofNat o) >>> (s &&& 63)).toNat = o / 2 ^ (s.toNat % 64) := by
    rw [UInt64.toNat_shiftRight, hs, Nat.mod_mod, UInt64.toNat_ofNat_of_lt' ho, Nat.shiftRight_eq_div_pow]
  unfold chunkIdx
  dsimp only
  split
  · rename_i h
    have := UInt64.lt_iff_toNat_lt.mp h
    rw [hq] at this ⊢
    simp only [UInt64.reduceToNat] at this
    omega
  · rename_i h
    have := Nat.not_lt.mp fun x => h (UInt64.lt_iff_toNat_lt.mpr x)
    rw [hq] at this
    simp only [UInt64.reduceToNat] at this ⊢
    omega

/-- The last chunk has no end: a byte is in it from `63 * 2 ^ shift` on. -/
theorem chunkIdx_tail {o : Nat} (ho : o < 2 ^ 64) (s : UInt64) : chunkIdx (.ofNat o) s = 63 ↔ 63 * 2 ^ (s.toNat % 64) ≤ o := by
  rw [← UInt64.toNat_inj, chunkIdx_ofNat ho, ← Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
  simp only [UInt64.reduceToNat]
  omega

/-! ## What a byte of memory is -/

inductive Origin where
  /-- The run's own, or fixed by the message: stack, heap, program, instruction data, keys, flags of the message, padding. -/
  | run
  | exec (a : Nat)
  | lam (a k : Nat)
  | owner (a j : Nat)
  | len (a k : Nat)
  | data (a o : Nat)
  deriving DecidableEq

def Origin.acct : Origin → Option Nat
  | .run => none
  | .exec a | .lam a _ | .owner a _ | .len a _ | .data a _ => some a

inductive Field where
  | exec | lam | owner | len
  /-- Data of the account, from this byte on. -/
  | data (base : Nat)

/-- `size` bytes of a region from `start` on that show a field of account `acct`. -/
structure Slice where
  start : Nat
  size : Nat
  acct : Nat
  field : Field

def Slice.origin (s : Slice) (off : Nat) : Origin :=
  match s.field with
  | .exec => .exec s.acct
  | .lam => .lam s.acct (off - s.start)
  | .owner => .owner s.acct (off - s.start)
  | .len => .len s.acct (off - s.start)
  | .data base => .data s.acct (base + (off - s.start))

def originIn : List Slice → Nat → Origin
  | [], _ => .run
  | s :: ss, off => if s.start ≤ off ∧ off < s.start + s.size then s.origin off else originIn ss off

/-- **How a host shows the accounts of a transaction to a program.** -/
structure SpotAccountMap where
  numAccts : Nat
  /-- The account whose data external region `r` shows, if it shows data. -/
  acctOfExt : Nat → Option Nat := fun _ => none
  /-- The first byte of the data that it shows. -/
  baseOff : Nat → Nat := fun _ => 0
  /-- What an external region shows that is not the data of one account, such as a header. -/
  extSlices : Nat → List Slice := fun _ => []
  input : List Slice := []

def SpotAccountMap.origin (M : SpotAccountMap) : Spot → Origin
  | .ext r off => match M.acctOfExt r with
    | some a => .data a (M.baseOff r + off)
    | none => originIn (M.extSlices r) off
  | .flat .input off => originIn M.input off
  | .flat _ _ => .run

/-- The fields in the 88 bytes before an account's data in the aligned input. -/
def headerSlices (a h : Nat) : List Slice := [⟨h + 3, 1, a, .exec⟩, ⟨h + 40, 32, a, .owner⟩, ⟨h + 72, 8, a, .lam⟩, ⟨h + 80, 8, a, .len⟩]

/-- **The slices of an aligned input**, from byte `h` on: for each account of the instruction which one of the transaction it is and the length of its data, or `none` for one that came before.
The room to grow behind the data, its padding and the rent epoch are the same in every run. -/
def serialized (h : Nat) : List (Option (Nat × Nat)) → List Slice
  | [] => []
  | none :: r => serialized (h + 8) r
  | some (a, n) :: r => headerSlices a h ++ ⟨h + 88, n, a, .data 0⟩ :: serialized (h + 88 + (n + 7) / 8 * 8 + 10240 + 8) r

theorem serialized_data {h a n o : Nat} (ho : o < n) (r : List (Option (Nat × Nat))) : originIn (serialized h (some (a, n) :: r)) (h + 88 + o) = .data a o := by
  simp only [serialized, headerSlices, List.cons_append, List.nil_append, originIn]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  simp only [Slice.origin, Origin.data.injEq, true_and]
  omega

open SvmSyscalls (SolanaAccountInput serializeSolanaInput)

/-- Use the serializer's own duplicate decision, with a host map from
instruction slots to transaction accounts. -/
def records (xs : Array SolanaAccountInput) (idOf : Nat → Nat) (i : Nat) : Option (Nat × Nat) :=
  if dupIdx xs i = none then some (idOf i, xs[i]!.data.size) else none

def SpotAccountMap.serialized (count : Nat) (xs : Array SolanaAccountInput) (idOf : Nat → Nat) : SpotAccountMap :=
  { numAccts := count, input := ChunkReads.serialized 8 ((List.range xs.size).map (records xs idOf)) }

private theorem skip_records (xs : Array SolanaAccountInput) (idOf : Nat → Nat) (i : Nat)
    (r : List (Option (Nat × Nat))) (p : Nat) (hp : acctOff 10240 xs i ≤ p) :
    originIn (serialized 8 (((List.range i).map (records xs idOf)) ++ r)) p =
      originIn (serialized (acctOff 10240 xs i) r) p := by
  induction i generalizing r with
  | zero => rfl
  | succ i ih =>
    rw [List.range_succ, List.map_append, List.append_assoc, ih _ (by rw [acctOff_succ] at hp; omega)]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, records]
    rw [acctOff_succ] at hp ⊢
    cases hd : dupIdx xs i with
    | some j => simp only [hd, reduceCtorEq, ↓reduceIte, serialized, recSize]
    | none =>
      rw [recSize_of_none hd] at hp ⊢
      unfold SvmSyscalls.rentOffset at hp ⊢
      simp only [hd, ↓reduceIte, serialized, headerSlices, List.cons_append, List.nil_append, originIn]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
      congr 2 <;> omega

/-- Locate all fields of any nonduplicate account, including one after
duplicate slots, using the serializer's actual byte offsets. -/
theorem serialized_fields (count : Nat) (xs : Array SolanaAccountInput) (idOf : Nat → Nat)
    {i : Nat} (hi : i < xs.size) (hd : dupIdx xs i = none) :
    let origin := fun k => (SpotAccountMap.serialized count xs idOf).origin (.flat .input (acctOff 10240 xs i + k))
    origin 3 = .exec (idOf i) ∧ (∀ k, k < 32 → origin (40 + k) = .owner (idOf i) k) ∧
    (∀ k, k < 8 → origin (72 + k) = .lam (idOf i) k) ∧
    (∀ k, k < 8 → origin (80 + k) = .len (idOf i) k) ∧
    ∀ o, o < xs[i]!.data.size → origin (88 + o) = .data (idOf i) o := by
  intro origin
  have splitRange : ∀ n, i < n → ∃ tail, List.range n = List.range i ++ i :: tail := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      intro h
      rw [List.range_succ]
      by_cases e : i = n
      · subst n; exact ⟨[], rfl⟩
      obtain ⟨t, ht⟩ := ih (by omega)
      exact ⟨t ++ [n], by rw [ht, List.append_assoc]; rfl⟩
  obtain ⟨tail, eq⟩ := splitRange _ hi
  have atSlot (k : Nat) : origin k = originIn (serialized (acctOff 10240 xs i)
      (some (idOf i, xs[i]!.data.size) :: tail.map (records xs idOf))) (acctOff 10240 xs i + k) := by
    change originIn (serialized 8 ((List.range xs.size).map (records xs idOf))) _ = _
    rw [eq, List.map_append, skip_records xs idOf i _ _ (by omega), List.map_cons,
      show records xs idOf i = some (idOf i, xs[i]!.data.size) from ite_eq_left hd]
  refine ⟨?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun o ho => ?_⟩
  · rw [atSlot]; simp only [serialized, headerSlices, List.cons_append, List.nil_append, originIn]
    rw [ite_eq_left (by omega)]; rfl
  · rw [atSlot]; simp only [serialized, headerSlices, List.cons_append, List.nil_append, originIn]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [Slice.origin, Origin.owner.injEq, true_and]; omega
  · rw [atSlot]; simp only [serialized, headerSlices, List.cons_append, List.nil_append, originIn]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [Slice.origin, Origin.lam.injEq, true_and]; omega
  · rw [atSlot]; simp only [serialized, headerSlices, List.cons_append, List.nil_append, originIn]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [Slice.origin, Origin.len.injEq, true_and]; omega
  · rw [atSlot, ← Nat.add_assoc]; exact serialized_data ho _

/-- The abstract domain transports a fixed, serialized data byte to
the same account and offset as the concrete chunk map. -/
theorem serialized_input_byte {D : AState} {s : VmState} (h : ARel D s)
    (pid ix : ByteArray) (xs : Array SolanaAccountInput) (count : Nat) (idOf : Nat → Nat)
    (image : D.t.mem.input.data = (serializeSolanaInput pid xs ix).1)
    {i o : Nat} (hi : i < xs.size) (hd : dupIdx xs i = none) (ho : o < xs[i]!.data.size)
    (fixed : D.T.input.get! (acctOff 10240 xs i + 88 + o) = 0) :
    let p := Spot.flat .input (acctOff 10240 xs i + 88 + o)
    (SpotAccountMap.serialized count xs idOf).origin p = .data (idOf i) o ∧
      byteAt s.mem p = xs[i]!.data.get! o := by
  refine ⟨?_, (h.input_byte fixed).trans ?_⟩
  · rw [Nat.add_assoc]
    exact (serialized_fields count xs idOf hi hd).2.2.2.2 o ho
  · rw [image]; exact serialize_data_get! 10240 pid xs ix hi hd ho

def InRange (m : GuestMem) (p : Spot) : Prop := p.off < (regionAt m p).data.size

theorem byteAt_out {m : GuestMem} {p : Spot} (h : ¬ InRange m p) : byteAt m p = 0 := by
  show (regionAt m p).data.data[p.off]! = 0
  rw [getElem!_neg (regionAt m p).data.data p.off h]; rfl

theorem inRange_iff {m n : GuestMem} (h : SameLayout m n) (p : Spot) : InRange m p ↔ InRange n p := by
  unfold InRange; rw [(h.region p).size]

/-- Byte `k` of a little-endian number. -/
def byteOf (x k : Nat) : UInt8 := UInt8.ofNat (x >>> (8 * k))

/-- Memory `m` shows the accounts `A`, with the executable flags `x`. -/
def Shows (M : SpotAccountMap) (m : GuestMem) (A : Bank) (x : Nat → Bool) : Prop :=
  ∀ p, InRange m p → match M.origin p with
    | .run => True
    | .exec a => byteAt m p = (x a).toUInt8
    | .lam a k => byteAt m p = byteOf (A a).lam.toNat k
    | .owner a j => byteAt m p = (A a).owner j
    | .len a k => byteAt m p = byteOf (A a).len k
    | .data a o => byteAt m p = (A a).data o

/-! ## What a host keeps -/

/-- The words of one account, as `accountTier` and `chunkMergeOk` take them. -/
structure Words where
  seenVer : UInt64
  ver : UInt64
  ovEq : Bool
  hdrSame : Bool
  dataReadTouched : Bool
  lamLo : UInt64
  lamHi : UInt64
  readChunks : UInt64
  dirtyChunks : UInt64
  writtenChunks : UInt64
  shift : UInt64

def Words.tier (w : Words) (curLam : UInt64) : UInt8 :=
  accountTier w.seenVer w.ver w.ovEq w.hdrSame w.dataReadTouched w.lamLo w.lamHi curLam w.readChunks w.dirtyChunks

def Words.sameVer (w : Words) : Bool := verOk w.seenVer w.ver w.ovEq

/-- The mask has the bit of byte `o`. -/
def Marked (mask shift : UInt64) (o : Nat) : Prop := (mask &&& chunkBit (.ofNat o) shift) ≠ 0

/-- **Data that was read is marked**, in the account's flag and in its mask. -/
def MarksReads (M : SpotAccountMap) (w : Nat → Words) (R : Spot → Prop) : Prop :=
  ∀ p a o, R p → M.origin p = .data a o → (w a).dataReadTouched = true ∧ Marked (w a).readChunks (w a).shift o

/-- **Data that was stored to is marked**, whatever was stored. -/
def MarksWrites (M : SpotAccountMap) (w : Nat → Words) (W : Spot → Prop) : Prop :=
  ∀ p a o, W p → M.origin p = .data a o → Marked (w a).writtenChunks (w a).shift o

/-- **Data that is not what the early run started from is marked.** -/
def TracksDirty (w : Nat → Words) (A B : Bank) : Prop :=
  ∀ a o, (B a).data o ≠ (A a).data o → Marked (w a).dirtyChunks (w a).shift o

/-- What a host owes for a run that read the bytes `R`: `m`, `A` early and `n`, `B` at the turn. -/
structure HostOwes (M : SpotAccountMap) (w : Nat → Words) (R : Spot → Prop) (m n : GuestMem) (A B : Bank) (x y : Nat → Bool) : Prop where
  early : Shows M m A x
  turn : Shows M n B y
  named : ∀ p a, R p → (M.origin p).acct = some a → a < M.numAccts
  /-- What is the run's own is what it was. -/
  own : ∀ p, R p → M.origin p = .run → byteAt m p = byteAt n p
  verEq : ∀ a, (w a).seenVer ≠ overlay_ → (w a).seenVer = (w a).ver → B a = A a ∧ y a = x a
  ovMatch : ∀ a, (w a).seenVer = overlay_ → (w a).ovEq = true → B a = A a ∧ y a = x a
  hdr : ∀ a, (w a).hdrSame = true → HdrSame (B a) (A a) ∧ y a = x a
  /-- A program that sees the lamports leaves them no room. -/
  lam : ∀ p a k, R p → M.origin p = .lam a k → (w a).lamLo = (A a).lam ∧ (w a).lamHi = (A a).lam
  reads : MarksReads M w R
  dirty : TracksDirty w A B

/-- What it means that an account passes. -/
theorem tier_cases {w : Words} {cur : UInt64} (h : w.tier cur ≠ 0) :
    w.sameVer = true ∨ (w.hdrSame = true ∧ w.lamLo ≤ cur ∧ cur ≤ w.lamHi ∧ (w.dataReadTouched = false ∨ (w.readChunks &&& w.dirtyChunks) = 0)) := by
  unfold Words.tier accountTier at h
  unfold Words.sameVer
  by_cases h1 : verOk w.seenVer w.ver w.ovEq = true
  · exact .inl h1
  rw [ite_eq_right h1] at h
  refine .inr ?_
  by_cases h2 : unreadDataOk w.hdrSame w.dataReadTouched w.lamLo w.lamHi cur = true
  · unfold unreadDataOk at h2
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h2
    exact ⟨h2.1.1.1, h2.1.2, h2.2, .inl h2.1.1.2⟩
  rw [ite_eq_right h2] at h
  by_cases h3 : chunksOk w.hdrSame w.lamLo w.lamHi cur w.readChunks w.dirtyChunks = true
  · unfold chunksOk at h3
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h3
    exact ⟨h3.1.1.1, h3.1.1.2, h3.1.2, .inr h3.2⟩
  · rw [ite_eq_right h3] at h; exact absurd rfl h

section
variable {M : SpotAccountMap} {w : Nat → Words} {R W : Spot → Prop} {m n m' n' : GuestMem} {A B P Q : Bank} {x y : Nat → Bool}

theorem HostOwes.whole (h : HostOwes M w R m n A B x y) {a : Nat} (hv : (w a).sameVer = true) : B a = A a ∧ y a = x a := by
  unfold Words.sameVer verOk at hv
  by_cases e : (w a).seenVer = overlay_
  · rw [ite_eq_left (by simpa using e)] at hv; exact h.ovMatch a e hv
  · rw [ite_eq_right (by simpa using e)] at hv; exact h.verEq a e (by simpa using hv)

/-- Data in a chunk that is marked in a mask, which has nothing in common with the chunks of others, is what it was. -/
theorem TracksDirty.same (h : TracksDirty w A B) {a o : Nat} {mask : UInt64} (hm : Marked mask (w a).shift o) (hd : (mask &&& (w a).dirtyChunks) = 0) : (B a).data o = (A a).data o :=
  Classical.byContradiction fun hne => h a o hne (chunks_disjoint_at _ _ _ _ hd hm)

/-- **Every byte that the early run read is the same at the turn**, if every account passes. -/
theorem spots_same (hl : SameLayout m n) (h : HostOwes M w R m n A B x y) (hok : ∀ a, a < M.numAccts → (w a).tier (B a).lam ≠ 0) (p : Spot) (hp : R p) : byteAt m p = byteAt n p := by
  by_cases hin : InRange m p
  · have e1 := h.early p hin
    have e2 := h.turn p ((inRange_iff hl p).mp hin)
    have key : ∀ a, (M.origin p).acct = some a → (B a = A a ∧ y a = x a) ∨ ((HdrSame (B a) (A a) ∧ y a = x a) ∧ (w a).lamLo ≤ (B a).lam ∧ (B a).lam ≤ (w a).lamHi ∧
        ((w a).dataReadTouched = false ∨ ((w a).readChunks &&& (w a).dirtyChunks) = 0)) := fun a ha => by
      rcases tier_cases (hok a (h.named p a hp ha)) with hv | ⟨h1, h2⟩
      · exact .inl (h.whole hv)
      · exact .inr ⟨h.hdr a h1, h2⟩
    cases ho : M.origin p with
    | run => exact h.own p hp ho
    | exec a =>
      rw [ho] at e1 e2 key
      rcases key a rfl with ⟨-, k⟩ | ⟨⟨-, k⟩, -⟩ <;> exact e1.trans ((congrArg Bool.toUInt8 k).symm.trans e2.symm)
    | owner a j =>
      rw [ho] at e1 e2 key
      have k : (B a).owner j = (A a).owner j := by
        rcases key a rfl with ⟨k, -⟩ | ⟨⟨k, -⟩, -⟩
        · rw [k]
        · exact k.1 j
      exact e1.trans (k.symm.trans e2.symm)
    | len a j =>
      rw [ho] at e1 e2 key
      have k : (B a).len = (A a).len := by
        rcases key a rfl with ⟨k, -⟩ | ⟨⟨k, -⟩, -⟩
        · rw [k]
        · exact k.2
      exact e1.trans ((congrArg (byteOf · j) k).symm.trans e2.symm)
    | lam a j =>
      have k : (B a).lam = (A a).lam := by
        obtain ⟨g1, g2⟩ := h.lam p a j hp ho
        rcases key a (by rw [ho]; rfl) with ⟨k, -⟩ | ⟨-, k1, k2, -⟩
        · rw [k]
        · exact UInt64.le_antisymm (g2 ▸ k2) (g1 ▸ k1)
      rw [ho] at e1 e2
      exact e1.trans ((congrArg (fun z : UInt64 => byteOf z.toNat j) k).symm.trans e2.symm)
    | data a o =>
      have k : (B a).data o = (A a).data o := by
        obtain ⟨g1, g2⟩ := h.reads p a o hp ho
        rcases key a (by rw [ho]; rfl) with ⟨k, -⟩ | ⟨-, -, -, k | k⟩
        · rw [k]
        · rw [g1] at k; cases k
        · exact h.dirty.same g2 k
      rw [ho] at e1 e2
      exact e1.trans (k.symm.trans e2.symm)
  · rw [byteAt_out hin, byteAt_out fun g => hin ((inRange_iff hl p).mpr g)]

/-! ## The run at the turn -/

/-- The same end: exit, registers, units and all else but memory. What the early run stored is there, and every other byte is what it was at the turn. -/
structure SameEnd (W : Spot → Prop) (s t : VmState) (code : ExitCode) (s' : VmState) (o : StepOutcome) (t' : VmState) : Prop where
  ends : o = .halt code t'
  regs : t'.regs = s'.regs
  cu : t'.cu = s'.cu
  rest : t' = withMem s' t'.mem
  mem : Follow W s.mem t.mem s'.mem t'.mem

theorem sameEnd_of_goes {W : Spot → Prop} {s t s' : VmState} {code : ExitCode} {o : StepOutcome} (h : Goes W s.mem t.mem (.halt code s') o) : ∃ t', SameEnd W s t code s' o t' := by
  cases o with
  | cont => exact h.elim
  | halt d t' =>
    obtain ⟨rfl, h1, h2⟩ := h
    exact ⟨t', rfl, by rw [h1]; rfl, by rw [h1]; rfl, h1, h2⟩

/-- **An early run whose accounts all pass is the run at the turn**, with its system calls and with the programs that it calls, `d` deep. -/
theorem chunk_tier_vm_run_sound {γ : Type} {Pr : γ → VerifiedProgram} {V : CallView γ} {E : γ → γ → Prop} {K K' : Cpi.Runtime γ} (hK : RuntimeLike V Pr E K K') (d : Nat) {c e : γ} (he : E c e) (fuel : Nat)
    {s t s' : VmState} {code : ExitCode} (ha : RunReads.Alike s t)
    (h : HostOwes M w (runReads (Pr c) (viewOf Pr K V d c) (Cpi.cpi Pr K d c) fuel s) s.mem t.mem A B x y)
    (hok : ∀ a, a < M.numAccts → (w a).tier (B a).lam ≠ 0)
    (hrun : runFuel (Pr c) (Cpi.cpi Pr K d c) fuel s = .halt code s') :
    (∀ p, runReads (Pr c) (viewOf Pr K V d c) (Cpi.cpi Pr K d c) fuel s p → byteAt s.mem p = byteAt t.mem p) ∧
      ∃ t', SameEnd (runWrites (Pr c) (viewOf Pr K V d c) (Cpi.cpi Pr K d c) fuel s) s t code s' (runFuel (Pr c) (Cpi.cpi Pr K' d e) fuel t) t' := by
  have hs := spots_same ha.layout h hok
  have g := run_reads_inner hK d he fuel ha hs
  rw [hrun] at g
  exact ⟨hs, sameEnd_of_goes g⟩

/-- The same for a program that calls no other, on the built-in system calls: nothing is left to promise of them. -/
theorem chunk_tier_builtin_run_sound {prog : VerifiedProgram} {c : SvmSyscalls.SyscallCfg} (hcr : c.crypto.Sized) (fuel : Nat) {s t s' : VmState} {code : ExitCode} (ha : RunReads.Alike s t)
    (h : HostOwes M w (runReads prog (builtinView c) (SvmSyscalls.solanaBuiltinSyscallHandler c) fuel s) s.mem t.mem A B x y)
    (hok : ∀ a, a < M.numAccts → (w a).tier (B a).lam ≠ 0)
    (hrun : runFuel prog (SvmSyscalls.solanaBuiltinSyscallHandler c) fuel s = .halt code s') :
    ∃ t', SameEnd (runWrites prog (builtinView c) (SvmSyscalls.solanaBuiltinSyscallHandler c) fuel s) s t code s' (runFuel prog (SvmSyscalls.solanaBuiltinSyscallHandler c) fuel t) t' := by
  have g := run_reads_builtin hcr fuel ha (spots_same ha.layout h hok)
  rw [hrun] at g
  exact sameEnd_of_goes g

/-! ## The commit -/

/-- The data in `P` is what memory `m'` shows, and what it does not show is as in `A`. -/
structure Leaves (M : SpotAccountMap) (m' : GuestMem) (A P : Bank) : Prop where
  shown : ∀ p a o, InRange m' p → M.origin p = .data a o → (P a).data o = byteAt m' p
  rest : ∀ a o, (∀ p, InRange m' p → M.origin p ≠ .data a o) → (P a).data o = (A a).data o

/-- What the host stores at byte `o` of an account. -/
def commitByte (w : Words) (o : Nat) (post cur : UInt8) : UInt64 := chunkSelect w.writtenChunks (chunkBit (.ofNat o) w.shift) post.toUInt64 cur.toUInt64

theorem commitByte_marked {w : Words} {o : Nat} (h : Marked w.writtenChunks w.shift o) (post cur : UInt8) : commitByte w o post cur = post.toUInt64 := by
  unfold commitByte chunkSelect; exact ite_eq_left (bne_iff_ne.mpr h)

theorem commitByte_unmarked {w : Words} {o : Nat} (h : ¬ Marked w.writtenChunks w.shift o) (post cur : UInt8) : commitByte w o post cur = cur.toUInt64 := by
  unfold commitByte chunkSelect; exact ite_eq_right fun g => h (bne_iff_ne.mp g)

theorem merge_disjoint {w : Words} (h : chunkMergeOk w.writtenChunks 0 w.dirtyChunks = true) : (w.writtenChunks &&& w.dirtyChunks) = 0 := by
  simpa only [chunkMergeOk, UInt64.and_zero, UInt64.xor_zero, beq_iff_eq] using h

/-- **The chunks that the run stored to, on top of what is there now, are what the run at the turn leaves**, at every byte of the data. `P` is what the early run left, `Q` what the run at the turn leaves; `hf` is
what `chunk_tier_vm_run_sound` says of the two. An account whose version is the same needs no second question. -/
theorem chunk_merge_select_data (hm : Shows M m A x) (hn : Shows M n B y) (hl : SameLayout m n) (hl' : SameLayout m m') (hd : TracksDirty w A B) (hf : Follow W m n m' n') (hw : MarksWrites M w W)
    (hP : Leaves M m' A P) (hQ : Leaves M n' B Q) {a : Nat} (hok : B a = A a ∨ chunkMergeOk (w a).writtenChunks 0 (w a).dirtyChunks = true) (o : Nat) :
    commitByte (w a) o ((P a).data o) ((B a).data o) = ((Q a).data o).toUInt64 := by
  have same : Marked (w a).writtenChunks (w a).shift o → (B a).data o = (A a).data o := fun g => by
    rcases hok with k | k
    · rw [k]
    · exact hd.same g (merge_disjoint k)
  by_cases hs : ∃ p, InRange m' p ∧ M.origin p = .data a o
  · obtain ⟨p, hin, ho⟩ := hs
    have hin' := (inRange_iff hf.layout p).mp hin
    have hi := (inRange_iff hl' p).mpr hin
    have e1 := hm p hi
    have e2 := hn p ((inRange_iff hl p).mp hi)
    rw [ho] at e1 e2
    rw [hP.shown p a o hin ho, hQ.shown p a o hin' ho]
    by_cases g : Marked (w a).writtenChunks (w a).shift o
    · rw [commitByte_marked g, hf.same (e1.trans ((same g).symm.trans e2.symm))]
    · rw [commitByte_unmarked g, (hf.kept p fun hp => g (hw p a o hp ho)).2]; exact congrArg UInt8.toUInt64 e2.symm
  · have no : ∀ p, InRange m' p → M.origin p ≠ .data a o := fun p h1 h2 => hs ⟨p, h1, h2⟩
    rw [hP.rest a o no, hQ.rest a o fun p h1 => no p ((inRange_iff hf.layout p).mpr h1)]
    by_cases g : Marked (w a).writtenChunks (w a).shift o
    · rw [commitByte_marked g, same g]
    · rw [commitByte_unmarked g]

/-- In terms of `mergeAccountChunks`, the commit of whole accounts. -/
theorem merge_data {w : Words} {p b q : AcctSt} (h : ∀ o, commitByte w o (p.data o) (b.data o) = (q.data o).toUInt64) (l : UInt64) : (mergeAccountChunks w.writtenChunks w.shift p b l).data = q.data := by
  funext o
  have := h o
  have inj : ∀ {u v : UInt8}, u.toUInt64 = v.toUInt64 → u = v := fun {u v} e => by simpa using congrArg UInt64.toUInt8 e
  refine inj (Eq.trans ?_ this)
  simp only [mergeAccountChunks, commitByte, chunkSelect, Nat.toUInt64_eq]
  split <;> rfl

/-- Apply the early writes at the turn. For named data bytes the host
copies *whole chunks*. For headers and other memory it copies exactly the
write set, retaining unwritten bytes from the live image. -/
noncomputable def commitImage (M : SpotAccountMap) (w : Nat → Words) (W : Spot → Prop)
    (post live : GuestMem) (P B : Bank) (p : Spot) : UInt8 := by
  classical
  exact match M.origin p with
  | .data a o =>
    if a < M.numAccts ∧ InRange post p then
      (mergeAccountChunks (w a).writtenChunks (w a).shift (P a) (B a) (B a).lam).data o
    else if W p then byteAt post p else byteAt live p
  | _ => if W p then byteAt post p else byteAt live p

/-- Decode a whole account using the aligned layout. The two address
functions allow the header and data to be mapped in different regions. -/
def accountAt (image : Spot → UInt8) (header data : Nat → Spot) : FastLane.AccountState :=
  let h := fun k => image (header k)
  let len := (FissionCert.readM h 80 .b8).toNat
  { lamports := FissionCert.readM h 72 .b8
    owner := ⟨Array.ofFn (n := 32) fun i => h (40 + i.val)⟩
    executable := h 3 != 0
    data := ⟨Array.ofFn (n := len) fun i => image (data i.val)⟩ }

def flatAccount (image : Spot → UInt8) (start : Nat) : FastLane.AccountState :=
  accountAt image (fun k => .flat .input (start + k)) (fun o => .flat .input (start + 88 + o))

private theorem array_readback {f : Nat → UInt8} {n : Nat} {b : ByteArray} (size : n = b.size)
    (h : ∀ i, i < n → f i = b.get! i) : (⟨Array.ofFn (n := n) fun i => f i.val⟩ : ByteArray) = b := by
  cases b with
  | mk a =>
    congr 1
    apply Array.ext
    · rw [Array.size_ofFn]; exact size
    intro i hi hi'
    rw [Array.getElem_ofFn, h i (by simpa using hi)]
    exact getElem!_pos a i hi'

/-- The record decoder used by the commit reads back the actual serializer,
including all 32 owner bytes and the executable flag. -/
theorem flatAccount_serialized (pid ix : ByteArray) (xs : Array SolanaAccountInput) {i : Nat}
    (hi : i < xs.size) (hd : dupIdx xs i = none) (owner : xs[i]!.owner.size = 32)
    (len : xs[i]!.data.size < 2 ^ 64) {m : GuestMem} (img : m.input.data = (serializeSolanaInput pid xs ix).1) :
    flatAccount (byteAt m) (acctOff 10240 xs i) =
      ⟨xs[i]!.lamports, xs[i]!.data, xs[i]!.owner, xs[i]!.executable⟩ := by
  let b := acctOff 10240 xs i
  let h := fun j => byteAt m (.flat .input (b + j))
  have byte (j : Nat) : h j = (serializeSolanaInput pid xs ix).1.get! (b + j) := by
    change m.input.data.get! (b + j) = _
    rw [img]
  have word (j : Nat) (v : UInt64) (eq : ∀ k, k < 8 → h (j + k) = leByte v k) :
      FissionCert.readM h j .b8 = v := by
    apply FissionCert.word_ext
    intro k hk
    rw [FissionCert.readM_is _ _ _ k hk, ite_eq_left (show k < MemWidth.b8.bytes.toNat from hk)]
    exact eq k hk
  have lam := word 72 xs[i]!.lamports (fun k hk => by
    rw [byte, ← Nat.add_assoc]; exact serialize_lamports_get! 10240 pid xs ix hi hd hk)
  have size := word 80 xs[i]!.data.size.toUInt64 (fun k hk => by
    rw [byte, ← Nat.add_assoc]; exact serialize_dataLen_get! 10240 pid xs ix hi hd hk)
  have exe : (h 3 != 0) = xs[i]!.executable := by
    rw [byte, show (serializeSolanaInput pid xs ix).1.get! (b + 3) = flagByte xs[i]!.executable from
      serialize_executable 10240 pid xs ix hi hd]
    cases xs[i]!.executable <;> rfl
  have own := array_readback (f := fun j => h (40 + j)) owner.symm (fun j hj => by
    rw [byte, ← Nat.add_assoc]; exact serialize_owner_get! 10240 pid xs ix hi hd hj)
  have dl : (FissionCert.readM h 80 .b8).toNat = xs[i]!.data.size := by
    rw [size]; exact UInt64.toNat_ofNat_of_lt' len
  have dat := array_readback (f := fun j => byteAt m (.flat .input (b + 88 + j))) dl (fun j hj => by
    change m.input.data.get! _ = _
    rw [img]
    exact serialize_data_get! 10240 pid xs ix hi hd (dl ▸ hj))
  have assemble {l l' : UInt64} {d d' a a' : ByteArray} {x x' : Bool}
      (el : l = l') (ed : d = d') (ea : a = a') (ex : x = x') :
      FastLane.AccountState.mk l d a x = FastLane.AccountState.mk l' d' a' x' := by
    rw [el, ed, ea, ex]
  exact assemble lam dat own exe

/-- The byte and record equalities need no post-bank assumption. For clients
using an abstract bank, `data` also identifies every offset, including
bytes outside the visible mapping. -/
structure Committed (M : SpotAccountMap) (w : Nat → Words) (W : Spot → Prop)
    (post live final : GuestMem) (P B : Bank) : Prop where
  bytes : commitImage M w W post live P B = byteAt final
  accounts : ∀ header data, accountAt (commitImage M w W post live P B) header data =
    accountAt (byteAt final) header data
  data : ∀ Q, Leaves M final B Q → ∀ a, a < M.numAccts → ∀ l,
    (mergeAccountChunks (w a).writtenChunks (w a).shift (P a) (B a) l).data = (Q a).data

/-- Reconstruct the actual postimage. The data-bank type omits the
executable flag, so the header comes from the write set and live memory. -/
theorem chunk_merge_select_commit_sound (hm : Shows M m A x) (hn : Shows M n B y)
    (hl : SameLayout m n) (hl' : SameLayout m m') (hd : TracksDirty w A B)
    (hf : Follow W m n m' n') (hw : MarksWrites M w W) (hP : Leaves M m' A P)
    (hok : ∀ a, a < M.numAccts → B a = A a ∨ chunkMergeOk (w a).writtenChunks 0 (w a).dirtyChunks = true) :
    Committed M w W m' n n' P B := by
  classical
  have bytes : commitImage M w W m' n P B = byteAt n' := by
    funext p
    have raw : (if W p then byteAt m' p else byteAt n p) = byteAt n' p := by
      split
      · exact hf.stored p ‹_›
      · exact (hf.kept p ‹_›).2.symm
    unfold commitImage
    cases ho : M.origin p <;> try exact raw
    rename_i a o
    dsimp only
    split
    · rename_i hit
      have hi := (inRange_iff hl' p).mpr hit.2
      have e1 := hm p hi
      have e2 := hn p ((inRange_iff hl p).mp hi)
      rw [ho] at e1 e2
      simp only [mergeAccountChunks]
      split
      · rename_i mark
        have same : (B a).data o = (A a).data o := by
          rcases hok a hit.1 with eq | ok
          · rw [eq]
          · exact hd.same (bne_iff_ne.mp mark) (merge_disjoint ok)
        rw [hP.shown p a o hit.2 ho]
        exact hf.same (e1.trans (same.symm.trans e2.symm))
      · rename_i unmarked
        have off : ¬ W p := fun hp => unmarked (bne_iff_ne.mpr (hw p a o hp ho))
        exact e2.symm.trans (hf.kept p off).2.symm
    · exact raw
  exact ⟨bytes, fun _ _ => by rw [bytes], fun _ hQ a ha l =>
    merge_data (chunk_merge_select_data hm hn hl hl' hd hf hw hP hQ (hok a ha)) l⟩

/-- From the masks to the live VM run and its entire account image. -/
theorem chunk_commit_vm_run_sound {γ : Type} {Pr : γ → VerifiedProgram} {V : CallView γ} {E : γ → γ → Prop} {K K' : Cpi.Runtime γ} (hK : RuntimeLike V Pr E K K') (d : Nat) {c e : γ} (he : E c e) (fuel : Nat)
    {s t s' : VmState} {code : ExitCode} (ha : RunReads.Alike s t) (hl : SameLayout s.mem s'.mem)
    (h : HostOwes M w (runReads (Pr c) (viewOf Pr K V d c) (Cpi.cpi Pr K d c) fuel s) s.mem t.mem A B x y)
    (hw : MarksWrites M w (runWrites (Pr c) (viewOf Pr K V d c) (Cpi.cpi Pr K d c) fuel s))
    (hok : ∀ a, a < M.numAccts → (w a).tier (B a).lam ≠ 0 ∧ ((w a).sameVer = true ∨ chunkMergeOk (w a).writtenChunks 0 (w a).dirtyChunks = true))
    (hrun : runFuel (Pr c) (Cpi.cpi Pr K d c) fuel s = .halt code s') (hP : Leaves M s'.mem A P) :
    ∃ t', SameEnd (runWrites (Pr c) (viewOf Pr K V d c) (Cpi.cpi Pr K d c) fuel s) s t code s' (runFuel (Pr c) (Cpi.cpi Pr K' d e) fuel t) t' ∧
      Committed M w (runWrites (Pr c) (viewOf Pr K V d c) (Cpi.cpi Pr K d c) fuel s) s'.mem t.mem t'.mem P B := by
  obtain ⟨-, t', ht⟩ := chunk_tier_vm_run_sound hK d he fuel ha h (fun a g => (hok a g).1) hrun
  exact ⟨t', ht, chunk_merge_select_commit_sound h.early h.turn ha.layout hl h.dirty ht.mem hw hP
    (fun a g => (hok a g).2.imp_left fun k => (h.whole k).1)⟩

/-- The marks of the transactions that came between, taken together, are marks of what changed: `W` is what one of them stored to, from `m` to `m'`. -/
theorem dirty_of_writes (hm : Shows M m A x) (hl : SameLayout m m') (hk : ∀ p, ¬ W p → byteAt m' p = byteAt m p) (hP : Leaves M m' A P)
    (hw : ∀ p a o, W p → M.origin p = .data a o → Marked (w a).dirtyChunks (w a).shift o) : TracksDirty w A P := by
  intro a o hne
  by_cases hs : ∃ p, InRange m' p ∧ M.origin p = .data a o
  · obtain ⟨p, hin, ho⟩ := hs
    refine hw p a o (Classical.byContradiction fun hp => hne ?_) ho
    have e := hm p ((inRange_iff hl p).mpr hin)
    rw [ho] at e
    rw [hP.shown p a o hin ho, hk p hp]; exact e
  · exact absurd (hP.rest a o fun p h1 h2 => hs ⟨p, h1, h2⟩) hne

/-- **A store of the value that was there needs its mark.** The early run stored to byte `o` what was there already, and by the turn another value is there. What the host stores is what the run at the turn leaves
just if the chunk is marked as written, though the early run's data differs nowhere from what it started with. -/
theorem blind_same_value_store_must_mark_written (hf : Follow W m n m' n') {p : Spot} (hp : W p) (w : Words) (o : Nat) (blind : byteAt m' p = byteAt m p) (moved : byteAt n p ≠ byteAt m p) :
    commitByte w o (byteAt m' p) (byteAt n p) = (byteAt n' p).toUInt64 ↔ Marked w.writtenChunks w.shift o := by
  constructor
  · intro h
    refine Classical.byContradiction fun g => moved ?_
    rw [commitByte_unmarked g, ← hf.stored p hp, blind] at h
    simpa using congrArg UInt64.toUInt8 h
  · intro g
    rw [commitByte_marked g, hf.stored p hp]

end

/-! ## The premises hold together

Two accounts of 4096 bytes that are mapped by themselves, in chunks of 64 bytes. The runs are of real programs, in the runtime `Passing`, with a call into another program allowed. -/

namespace Witness

def slab : ByteArray := ⟨⟨List.replicate 64 0 ++ 5 :: List.replicate 4031 0⟩⟩

def before : GuestMem where
  rodata := ⟨0x100000000, .empty, false⟩
  stack := ⟨0x200000000, .empty, true⟩
  heap := ⟨0x300000000, .empty, true⟩
  input := ⟨0x400000000, .empty, true⟩
  extRegions := #[⟨0x400001000, slab, true⟩, ⟨0x400003000, slab, true⟩]

/-- `r1` points to account 0 and `r3` to account 1. -/
def start (m : GuestMem) : VmState := { regs := #[0, 0x400001000, 0, 0x400003000, 0, 0, 0, 0, 0, 0, 0], pc := 0, cu := 100, frames := #[], mem := m }

def program (l : List Insn) : VerifiedProgram where
  version := .v0
  entryPc := 0
  numSlots := l.length
  insns := (l.map some).toArray
  isLeader := #[]
  blocks := #[]
  pcToBlock := #[]

/-- Loads byte 64 of account 0, stores it to byte 72, stores a 9 to account 1. -/
def reader := program [.ldx .b1 2 1 64, .stx .b1 1 2 72, .stImm .b1 3 0 9, .exit]
/-- Stores `v` to byte `o` of account 0. -/
def writer (o : Int16) (v : Int32) := program [.stImm .b1 1 o v, .exit]

abbrev sys (p : VerifiedProgram) : SyscallHandler := Cpi.cpi (fun _ => p) Passing.runtime 1 before
abbrev view (p : VerifiedProgram) : SysView := viewOf (fun _ => p) Passing.runtime Passing.view 1 before
abbrev runOf (p : VerifiedProgram) (m : GuestMem) : StepOutcome := runFuel p (sys p) 4 (start m)

def last : StepOutcome → VmState
  | .cont s | .halt _ s => s
def goesOn : StepOutcome → Bool
  | .cont _ => true
  | _ => false
def endsOk : StepOutcome → Bool
  | .halt .ok _ => true
  | _ => false

theorem goesOn_eq {o : StepOutcome} (h : goesOn o = true) : o = .cont (last o) := by cases o <;> first | rfl | cases h
theorem endsOk_eq {o : StepOutcome} (h : endsOk o = true) : o = .halt .ok (last o) := by
  cases o with
  | cont => cases h
  | halt c => cases c <;> first | rfl | cases h

/-- The memory that a program leaves. -/
abbrev after (p : VerifiedProgram) (m : GuestMem) : GuestMem := (last (runOf p m)).mem

instance (a b : MemRegion) : Decidable (SameShape a b) :=
  decidable_of_iff (a.vaddr = b.vaddr ∧ a.data.size = b.data.size ∧ a.writable = b.writable) ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩
instance (e f : Array MemRegion) : Decidable (ExtRegionsLayoutEq e f) := by unfold ExtRegionsLayoutEq; infer_instance

/-- The same places, as a question that can be computed. -/
theorem layout_of {m n : GuestMem} (h : (SameShape m.stack n.stack ∧ SameShape m.input n.input ∧ SameShape m.heap n.heap ∧ SameShape m.rodata n.rodata) ∧ ExtRegionsLayoutEq m.extRegions n.extRegions) :
    SameLayout m n := ⟨fun r => by cases r <;> first | exact h.1.1 | exact h.1.2.1 | exact h.1.2.2.1 | exact h.1.2.2.2, h.2⟩

theorem covers_one {q p : Spot} (h : Covers q 1 p) : p = q := by
  obtain ⟨k, hk, rfl⟩ := h
  obtain rfl : k = 0 := by omega
  cases q <;> rfl

section
variable {p : VerifiedProgram} {s : VmState} {n : Nat} {q : Spot}

theorem reads_on {i : Insn} (hi : p.insns[s.pc]! = some i) (hc : goesOn (stepInsn p (sys p) s) = true) (h : runReads p (view p) (sys p) (n + 1) s q) :
    (match i with
      | .ldx w _ src off => ∃ q', spotOf p.cfg s.mem w.bytes (s.getReg src + sextOff off) = some q' ∧ Covers q' w.bytes.toNat q
      | .callSyscall h => (view p).rd h (atCall s) q
      | _ => False) ∨ runReads p (view p) (sys p) n (last (stepInsn p (sys p) s)) q := by
  rw [runReads, goesOn_eq hc] at h
  refine h.imp_left fun g => ?_
  have := g.2.2
  rw [hi] at this
  cases i <;> exact this

theorem writes_on {i : Insn} (hi : p.insns[s.pc]! = some i) (hc : goesOn (stepInsn p (sys p) s) = true) (h : runWrites p (view p) (sys p) (n + 1) s q) :
    (match i with
      | .stx w dst src off => storeSpots p.cfg s.mem w (s.getReg dst + sextOff off) (s.getReg src) q
      | .stImm w dst off imm => storeSpots p.cfg s.mem w (s.getReg dst + sextOff off) (sext32To64 imm) q
      | .callSyscall h => (view p).wr h (atCall s) q
      | _ => False) ∨ runWrites p (view p) (sys p) n (last (stepInsn p (sys p) s)) q := by
  rw [runWrites, goesOn_eq hc] at h
  refine h.imp_left fun g => ?_
  have := g.2.2
  rw [hi] at this
  cases i <;> exact this

theorem reads_exit (hi : p.insns[s.pc]! = some .exit) (hc : endsOk (stepInsn p (sys p) s) = true) : ¬ runReads p (view p) (sys p) (n + 1) s q := by
  rw [runReads, endsOk_eq hc]
  rintro (h | h)
  · have := h.2.2; rw [hi] at this; exact this
  · exact h

theorem writes_exit (hi : p.insns[s.pc]! = some .exit) (hc : endsOk (stepInsn p (sys p) s) = true) : ¬ runWrites p (view p) (sys p) (n + 1) s q := by
  rw [runWrites, endsOk_eq hc]
  rintro (h | h)
  · have := h.2.2; rw [hi] at this; exact this
  · exact h
end

theorem stored_at {cfg : AgaveConfig} {m : GuestMem} {a v : UInt64} {p q : Spot} (h : storeSpots cfg m .b1 a v p) (hq : spotOf cfg m 1 a = some q) : p = q := by
  obtain ⟨q', h1, -, h2⟩ := h
  have := h1.symm.trans hq
  cases this
  exact covers_one h2

theorem reader_reads {p : Spot} (h : runReads reader (view reader) (sys reader) 4 (start before) p) : p = .ext 0 64 := by
  rcases reads_on (i := .ldx .b1 2 1 64) (by decide +kernel) (by decide +kernel) h with ⟨q, h1, h2⟩ | h
  · have := h1.symm.trans (show _ = some (.ext 0 64) by decide +kernel)
    cases this
    exact covers_one h2
  rcases reads_on (i := .stx .b1 1 2 72) (by decide +kernel) (by decide +kernel) h with h | h
  · exact h.elim
  rcases reads_on (i := .stImm .b1 3 0 9) (by decide +kernel) (by decide +kernel) h with h | h
  · exact h.elim
  · exact absurd h (reads_exit (by decide +kernel) (by decide +kernel))

theorem reader_writes {p : Spot} (h : runWrites reader (view reader) (sys reader) 4 (start before) p) : p = .ext 0 72 ∨ p = .ext 1 0 := by
  rcases writes_on (i := .ldx .b1 2 1 64) (by decide +kernel) (by decide +kernel) h with h | h
  · exact h.elim
  rcases writes_on (i := .stx .b1 1 2 72) (by decide +kernel) (by decide +kernel) h with h | h
  · exact .inl (stored_at h (by decide +kernel))
  rcases writes_on (i := .stImm .b1 3 0 9) (by decide +kernel) (by decide +kernel) h with h | h
  · exact .inr (stored_at h (by decide +kernel))
  · exact absurd h (writes_exit (by decide +kernel) (by decide +kernel))

/-- What a writer reads and stores to, given what can be computed of its two steps. -/
theorem writer_spots {o : Int16} {v : Int32} {k : Nat}
    (h1 : goesOn (stepInsn (writer o v) (sys (writer o v)) (start before)) = true) (h2 : endsOk (stepInsn (writer o v) (sys (writer o v)) (last (stepInsn (writer o v) (sys (writer o v)) (start before)))) = true)
    (h3 : (last (stepInsn (writer o v) (sys (writer o v)) (start before))).pc = 1) (h4 : spotOf {} before 1 (0x400001000 + sextOff o) = some (.ext 0 k)) (p : Spot) :
    ¬ runReads (writer o v) (view (writer o v)) (sys (writer o v)) 4 (start before) p ∧ (runWrites (writer o v) (view (writer o v)) (sys (writer o v)) 4 (start before) p → p = .ext 0 k) := by
  have e : (writer o v).insns[(last (stepInsn (writer o v) (sys (writer o v)) (start before))).pc]! = some .exit := by rw [h3]; rfl
  constructor
  · intro h
    rcases reads_on (i := .stImm .b1 1 o v) rfl h1 h with h | h
    · exact h.elim
    · exact absurd h (reads_exit e h2)
  · intro h
    rcases writes_on (i := .stImm .b1 1 o v) rfl h1 h with h | h
    · exact stored_at h h4
    · exact absurd h (writes_exit e h2)

/-- A program leaves what it does not store to. -/
theorem kept (p : VerifiedProgram) (h : endsOk (runOf p before) = true) {q : Spot} (hq : ¬ runWrites p (view p) (sys p) 4 (start before) q) : byteAt (after p before) q = byteAt before q := by
  have g := run_reads_inner (Passing.like p) 1 (SameLayout.refl before) 4 (s := start before) (t := start before) ⟨rfl, SameLayout.refl _⟩ fun _ _ => rfl
  have e : runFuel p (Cpi.cpi (fun _ => p) Passing.runtime 1 before) 4 (start before) = _ := endsOk_eq h
  rw [e] at g
  exact (g.2.2.kept q hq).1

/-! ### Accounts -/

/-- The accounts that a memory shows, with 500 lamports each. -/
def bank (m : GuestMem) : Bank := fun a => ⟨500, fun _ => 0, 4096, fun o => byteAt m (.ext a o)⟩

def map : SpotAccountMap := { numAccts := 2, acctOfExt := some }

theorem bank_shows (m : GuestMem) : Shows map m (bank m) fun _ => false := by
  intro p _
  cases p with
  | ext a o => exact congrArg (fun k => byteAt m (.ext a k)) (Nat.zero_add o).symm
  | flat r o => cases r <;> trivial

theorem bank_leaves {m m' : GuestMem} (h : SameLayout m m') : Leaves map m' (bank m) (bank m') where
  shown p a o _ ho := by
    cases p with
    | ext i k => cases ho; exact congrArg (fun k => byteAt m' (.ext _ k)) (Nat.zero_add k)
    | flat i k => cases i <;> cases ho
  rest a o ho := by
    have no : ¬ InRange m' (.ext a o) := fun g => ho _ g (congrArg (Origin.data a) (Nat.zero_add o))
    show byteAt m' (.ext a o) = byteAt m (.ext a o)
    rw [byteAt_out no, byteAt_out fun g => no ((inRange_iff h _).mp g)]

/-- The host's side, for runs that read data of account 0 only. -/
theorem owes {w : Nat → Words} {R : Spot → Prop} {m n : GuestMem} (hv : ∀ a, (w a).seenVer ≠ overlay_) (hs : ∀ a, (w a).seenVer = (w a).ver → ∀ o, byteAt n (.ext a o) = byteAt m (.ext a o))
    (hR : ∀ p, R p → ∃ o, p = .ext 0 o ∧ (w 0).dataReadTouched = true ∧ Marked (w 0).readChunks (w 0).shift o) (hd : TracksDirty w (bank m) (bank n)) :
    HostOwes map w R m n (bank m) (bank n) (fun _ => false) fun _ => false where
  early := bank_shows m
  turn := bank_shows n
  named p a hp ha := by obtain ⟨o, rfl, -⟩ := hR p hp; cases ha; decide
  own p hp ho := by obtain ⟨o, rfl, -⟩ := hR p hp; cases ho
  verEq a _ h := ⟨by unfold bank; simp only [hs a h], rfl⟩
  ovMatch a h := absurd h (hv a)
  hdr a _ := ⟨⟨fun _ => rfl, rfl⟩, rfl⟩
  lam p a k hp ho := by obtain ⟨o, rfl, -⟩ := hR p hp; cases ho
  reads p a o hp ho := by
    obtain ⟨k, rfl, h1, h2⟩ := hR p hp
    cases ho
    exact ⟨h1, (Nat.zero_add k).symm ▸ h2⟩
  dirty := hd

/-! ### Two runs in different chunks

The early run reads and stores in chunk 1 of account 0. Before its turn another transaction stores a 7 to byte 3072, in chunk 48. -/

def other := writer 3072 7

def words : Nat → Words
  | 0 => ⟨7, 8, false, true, true, 500, 500, chunkBit 64 6, chunkBit 3072 6, chunkBit 72 6, 6⟩
  | _ => ⟨7, 7, false, true, false, 500, 500, 0, 0, chunkBit 0 6, 6⟩

theorem other_ok : endsOk (runOf other before) = true := by decide +kernel
theorem other_writes {p : Spot} : runWrites other (view other) (sys other) 4 (start before) p → p = .ext 0 3072 :=
  (writer_spots (k := 3072) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p).2
theorem other_layout : SameLayout before (after other before) := layout_of (by decide +kernel)

theorem other_dirty : TracksDirty words (bank before) (bank (after other before)) :=
  dirty_of_writes (bank_shows before) other_layout (fun _ h => kept other other_ok h) (bank_leaves other_layout) fun p a o hp ho => by
    rw [other_writes hp] at ho
    cases ho
    show (_ &&& _) ≠ (0 : UInt64)
    decide +kernel

/-- **The early run is taken and its chunk is merged**: account 0 gets the 5 that the run copied to byte 72 and keeps the 7 of the other transaction, as at the turn. -/
theorem disjoint_chunks :
    (words 0).tier (bank (after other before) 0).lam = 3 ∧ (words 1).tier (bank (after other before) 1).lam = 1 ∧ chunkMergeOk (words 0).writtenChunks 0 (words 0).dirtyChunks = true ∧
      (bank before 0).data 3072 = 0 ∧ (bank (after other before) 0).data 3072 = 7 ∧ (bank (after reader before) 0).data 3072 = 0 ∧
      ∃ t', runOf reader (after other before) = .halt .ok t' ∧ t'.regs = (last (runOf reader before)).regs ∧ t'.cu = (last (runOf reader before)).cu ∧
        (∀ a, a < 2 → ∀ l, (mergeAccountChunks (words a).writtenChunks (words a).shift (bank (after reader before) a) (bank (after other before) a) l).data = (bank t'.mem a).data) ∧
        (bank t'.mem 0).data 72 = 5 ∧ (bank t'.mem 0).data 3072 = 7 ∧ (bank t'.mem 1).data 0 = 9 := by
  have hl : SameLayout before (after reader before) := layout_of (by decide +kernel)
  have hR : HostOwes map words (runReads reader (view reader) (sys reader) 4 (start before)) before (after other before) (bank before) (bank (after other before)) (fun _ => false) fun _ => false := by
    refine owes (fun a => ?_) (fun a h o => ?_) (fun p hp => ⟨64, reader_reads hp, rfl, by show (_ &&& _) ≠ (0 : UInt64); decide +kernel⟩) other_dirty
    · cases a <;> exact (by decide +kernel : (7 : UInt64) ≠ overlay_)
    · refine kept other other_ok fun g => ?_
      have := other_writes g
      cases this
      exact absurd h (by decide +kernel)
  have hW : MarksWrites map words (runWrites reader (view reader) (sys reader) 4 (start before)) := fun p a o hp ho => by
    rcases reader_writes hp with rfl | rfl <;> cases ho <;> (show (_ &&& _) ≠ (0 : UInt64)) <;> decide +kernel
  have two : ∀ a, a < 2 → a = 0 ∨ a = 1 := fun a h => by omega
  have ok : ∀ a, a < map.numAccts → (words a).tier (bank (after other before) a).lam ≠ 0 ∧ ((words a).sameVer = true ∨ chunkMergeOk (words a).writtenChunks 0 (words a).dirtyChunks = true) := fun a h => by
    rcases two a h with rfl | rfl
    · exact ⟨by show (words 0).tier 500 ≠ 0; decide +kernel, .inr (by decide +kernel)⟩
    · exact ⟨by show (words 1).tier 500 ≠ 0; decide +kernel, .inl (by decide +kernel)⟩
  have run : runOf reader before = .halt .ok (last (runOf reader before)) := endsOk_eq (by decide +kernel)
  obtain ⟨t', h1, h2⟩ := chunk_commit_vm_run_sound (Passing.like reader) 1 (SameLayout.refl before) 4 (s := start before) (t := start (after other before)) ⟨rfl, other_layout⟩ hl hR hW ok run (bank_leaves hl)
  have e : t' = last (runOf reader (after other before)) := congrArg last h1.ends.symm
  have h3 := h2.data (bank t'.mem) (bank_leaves (by rw [e]; exact layout_of (by decide +kernel)))
  refine ⟨by show (words 0).tier 500 = 3; decide +kernel, by show (words 1).tier 500 = 1; decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    t', h1.ends, h1.regs, h1.cu, h3, ?_, ?_, ?_⟩ <;> rw [e] <;> decide +kernel

end Witness

namespace Wrong
open Witness

/-- Stores a 5 to byte 64 of account 0, which has a 5 there. -/
def blind := writer 64 5
/-- By the turn it is 41. -/
def moved := writer 64 41

/-- What a host keeps that marks as written only what the early run left different, which is nothing. -/
def words : Nat → Words
  | 0 => ⟨7, 8, false, true, true, 500, 500, chunkBit 3072 6, chunkBit 64 6, 0, 6⟩
  | _ => ⟨7, 7, false, true, false, 500, 500, 0, 0, 0, 6⟩

/-- **Marks of differences lose a store.** The host owes nothing else, the account passes, no chunk is in the way, and the early run left every byte as it was. The turn would leave a 5 and the merge leaves 41.
With the mark for the store `chunkMergeOk` says no, and the transaction runs at its turn. -/
theorem diff_loses :
    HostOwes map words (runReads blind (view blind) (sys blind) 4 (start before)) before (after moved before) (bank before) (bank (after moved before)) (fun _ => false) (fun _ => false) ∧
      (words 0).tier (bank (after moved before) 0).lam = 3 ∧ chunkMergeOk (words 0).writtenChunks 0 (words 0).dirtyChunks = true ∧
      (∀ a o, (bank (after blind before) a).data o = (bank before a).data o) ∧
      endsOk (runOf blind before) = true ∧ endsOk (runOf blind (after moved before)) = true ∧ (bank (after blind (after moved before)) 0).data 64 = 5 ∧
      (∀ l, (mergeAccountChunks (words 0).writtenChunks (words 0).shift (bank (after blind before) 0) (bank (after moved before) 0) l).data 64 = 41) ∧
      chunkMergeOk (chunkMark (words 0).writtenChunks 64 6) 0 (words 0).dirtyChunks = false := by
  have hok : endsOk (runOf moved before) = true := by decide +kernel
  have bok : endsOk (runOf blind before) = true := by decide +kernel
  have hw : ∀ {p}, runWrites moved (view moved) (sys moved) 4 (start before) p → p = .ext 0 64 := fun {p} => (writer_spots (k := 64) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p).2
  have hb := fun p => writer_spots (o := 64) (v := 5) (k := 64) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p
  have hl : SameLayout before (after moved before) := layout_of (by decide +kernel)
  refine ⟨owes (fun a => ?_) (fun a h o => ?_) (fun p hp => absurd hp (hb p).1) ?_, by show (words 0).tier 500 = 3; decide +kernel, by decide +kernel, fun a o => ?_, bok, by decide +kernel, by decide +kernel, fun l => ?_, by decide +kernel⟩
  · cases a <;> exact (by decide +kernel : (7 : UInt64) ≠ overlay_)
  · refine kept moved hok fun g => ?_
    have := hw g
    cases this
    exact absurd h (by decide +kernel)
  · refine dirty_of_writes (bank_shows before) hl (fun _ h => kept moved hok h) (bank_leaves hl) fun p a o hp ho => ?_
    rw [hw hp] at ho
    cases ho
    show (_ &&& _) ≠ (0 : UInt64)
    decide +kernel
  · by_cases e : Spot.ext a o = .ext 0 64
    · cases e; show byteAt (after blind before) (.ext 0 64) = byteAt before (.ext 0 64); decide +kernel
    · exact kept blind bok fun g => e ((hb _).2 g)
  · show (if ((words 0).writtenChunks &&& chunkBit (64 : Nat).toUInt64 (words 0).shift) != 0 then byteAt (after blind before) (.ext 0 64) else byteAt (after moved before) (.ext 0 64)) = 41
    decide +kernel

end Wrong

#trjitt_verify_axioms chunkBit_meet_iff
#trjitt_verify_axioms chunkIdx_ofNat
#trjitt_verify_axioms chunkIdx_tail
#trjitt_verify_axioms serialized_data
#trjitt_verify_axioms spots_same
#trjitt_verify_axioms chunk_tier_vm_run_sound
#trjitt_verify_axioms chunk_tier_builtin_run_sound
#trjitt_verify_axioms serialized_fields
#trjitt_verify_axioms serialized_input_byte
#trjitt_verify_axioms flatAccount_serialized
#trjitt_verify_axioms chunk_merge_select_data
#trjitt_verify_axioms chunk_merge_select_commit_sound
#trjitt_verify_axioms merge_data
#trjitt_verify_axioms chunk_commit_vm_run_sound
#trjitt_verify_axioms dirty_of_writes
#trjitt_verify_axioms blind_same_value_store_must_mark_written
#trjitt_verify_axioms Witness.disjoint_chunks
#trjitt_verify_axioms Wrong.diff_loses

end Trjitt.Decompile.ChunkReads
