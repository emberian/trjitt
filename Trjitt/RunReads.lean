-- SPDX-License-Identifier: Apache-2.0
import Trjitt.AxiomGate
import Trjitt.Analysis.NonInterference

/-!
# A run depends on what it read

Two runs of a program start from states that are alike but for bytes in memory. If every byte that the first run reads was the same in both, the second run
does what the first did: the same instructions, registers, compute units and exit, the same bytes at every place that the first run stored to, and every other
byte as it was. This is `run_reads`.

* `Spot`: a byte of guest memory, in one of the four flat regions or in a further region (an account that is mapped by itself).
* `runReads`, `runWrites`: the bytes that a run loads and stores, instruction by instruction, with what each system call reads and writes (`SysView`).
  Any larger set will do as well: a host may mark pieces.
* `SysLike V sys sys'`: **what has to be promised of system calls**, for the early run's handler `sys` and that of the turn `sys'`. They are two, because a call into
  another program works on accounts of the host, which may have changed meanwhile. If two states are alike and have the same bytes at all that `V.rd` names, then
  the calls end alike, with the same bytes where `V.wr` says, and leave all other bytes. So `V.rd` is what a host has to mark for a call. It holds the
  bytes that are copied, hashed, compared or logged, the lists of pointers and lengths themselves, and for a call into another program all that this program reads
  of its accounts, and all that the runtime reads around it (`InnerReads.lean`).
* `coarse_like`: a call that nothing is known of keeps this promise if it counts as reading everything.
-/

namespace Trjitt.RunReads
open Sbpf Analysis Ir.SlotSpec

/-! ## Bytes of memory -/

inductive Spot where
  | flat (r : MemRegionId) (o : Nat)
  | ext (i o : Nat)
  deriving DecidableEq

def Spot.off : Spot → Nat
  | .flat _ o | .ext _ o => o

def Spot.plus : Spot → Nat → Spot
  | .flat r o, k => .flat r (o + k)
  | .ext i o, k => .ext i (o + k)

def regionAt (m : GuestMem) : Spot → MemRegion
  | .flat r _ => getRegion m r
  | .ext i _ => m.extRegions[i]!

def byteAt (m : GuestMem) (p : Spot) : UInt8 := (regionAt m p).data.get! p.off

/-- The `n` bytes from `q` on. -/
def Covers (q : Spot) (n : Nat) (p : Spot) : Prop := ∃ k, k < n ∧ p = q.plus k

structure SameShape (a b : MemRegion) : Prop where
  vaddr : a.vaddr = b.vaddr
  size : a.data.size = b.data.size
  writable : a.writable = b.writable

/-- The same regions at the same places. The bytes may differ. -/
structure SameLayout (m n : GuestMem) : Prop where
  flat : ∀ r, SameShape (getRegion m r) (getRegion n r)
  ext : ExtRegionsLayoutEq m.extRegions n.extRegions

theorem SameLayout.refl (m : GuestMem) : SameLayout m m := ⟨fun _ => ⟨rfl, rfl, rfl⟩, extRegionsLayoutEq_refl _⟩

theorem ext_shape {e f : Array MemRegion} (h : ExtRegionsLayoutEq e f) (i : Nat) : SameShape e[i]! f[i]! := by
  by_cases hi : i < e.size
  · have hj : i < f.size := h.1 ▸ hi
    obtain ⟨a, b, c⟩ := h.2 i hi hj
    rw [getElem!_pos e i hi, getElem!_pos f i hj]
    exact ⟨a, b, c⟩
  · have hj : ¬ i < f.size := h.1 ▸ hi
    rw [getElem!_neg e i hi, getElem!_neg f i hj]
    exact ⟨rfl, rfl, rfl⟩

theorem SameLayout.region {m n : GuestMem} (h : SameLayout m n) (p : Spot) : SameShape (regionAt m p) (regionAt n p) := by
  cases p with
  | flat r o => exact h.flat r
  | ext i o => exact ext_shape h.ext i

/-! ## Where a load or a store goes -/

def restOf (m : GuestMem) (len addr : UInt64) : Option Spot :=
  match m.input.offsetOf addr len with
  | some o => some (.flat .input o)
  | none =>
    match m.heap.offsetOf addr len with
    | some o => some (.flat .heap o)
    | none =>
      match m.rodata.offsetOf addr len with
      | some o => some (.flat .rodata o)
      | none => (findExtRegionIdx m.extRegions addr len).map fun p => .ext p.1 p.2

/-- The first byte of an access of `len` bytes at `addr`. -/
def spotOf (cfg : AgaveConfig) (m : GuestMem) (len addr : UInt64) : Option Spot :=
  if !cfg.enableStackFrameGaps then
    match m.stack.offsetOf addr len with
    | some o => some (.flat .stack o)
    | none => restOf m len addr
  else
    match m.stack.offsetOfGapped cfg.stackFrameSize addr len with
    | some o => some (.flat .stack o)
    | none => if m.stack.isStackGapFault cfg addr len then none else restOf m len addr

theorem SameLayout.spot {m n : GuestMem} (h : SameLayout m n) (cfg : AgaveConfig) (len addr : UInt64) : spotOf cfg m len addr = spotOf cfg n len addr := by
  have hs := h.flat .stack
  have hi := h.flat .input
  have hh := h.flat .heap
  have hr := h.flat .rodata
  simp only [getRegion] at hs hi hh hr
  simp only [spotOf, restOf, MemRegion.offsetOf, MemRegion.offsetOfGapped, MemRegion.isStackGapFault, hs.vaddr, hs.size, hi.vaddr, hi.size, hh.vaddr, hh.size, hr.vaddr, hr.size,
    findExtRegionIdx_congr_layout h.ext]

theorem SameLayout.gap {m n : GuestMem} (h : SameLayout m n) (cfg : AgaveConfig) (addr len : UInt64) :
    m.stack.isStackGapFault cfg addr len = n.stack.isStackGapFault cfg addr len := by
  have hs := h.flat .stack
  simp only [getRegion] at hs
  simp only [MemRegion.isStackGapFault, hs.vaddr, hs.size]

def readAt (m : GuestMem) (w : MemWidth) (p : Spot) : UInt64 := readRegionBytes (regionAt m p) w p.off

def putAt (m : GuestMem) (w : MemWidth) (v : UInt64) : Spot → Option GuestMem
  | .flat r o => storeAt m r o w v
  | .ext i o =>
    if (m.extRegions[i]!).writable then some { m with extRegions := m.extRegions.set! i { m.extRegions[i]! with data := writeBytesLE (m.extRegions[i]!).data o w v } } else none

theorem find_nil (v len : UInt64) : findExtRegionIdx #[] v len = none := by
  unfold findExtRegionIdx findExtRegionIdxGo; rfl

theorem loadExt_eq (e : Array MemRegion) (w : MemWidth) (a : UInt64) :
    (if e.isEmpty then none else loadExtRegions e w a) = (findExtRegionIdx e a w.bytes).map fun p => readRegionBytes e[p.1]! w p.2 := by
  by_cases he : e.isEmpty = true
  · have : e = #[] := by simpa using he
    subst this
    rw [find_nil]; rfl
  · simp only [he, Bool.false_eq_true, ↓reduceIte, loadExtRegions]
    cases findExtRegionIdx e a w.bytes with
    | none => rfl
    | some p => cases w <;> rfl

theorem load_eq (cfg : AgaveConfig) (m : GuestMem) (w : MemWidth) (a : UInt64) : m.loadWithCfg cfg w a = (spotOf cfg m w.bytes a).map (readAt m w) := by
  have hx := loadExt_eq m.extRegions w a
  unfold GuestMem.loadWithCfg GuestMem.load spotOf restOf
  dsimp only
  rw [hx]
  cases hg : cfg.enableStackFrameGaps <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
  · cases h1 : m.stack.offsetOf a w.bytes with
    | some o => cases w <;> rfl
    | none =>
      cases h2 : m.input.offsetOf a w.bytes with
      | some o => cases w <;> rfl
      | none =>
        cases h3 : m.heap.offsetOf a w.bytes with
        | some o => cases w <;> rfl
        | none =>
          cases h4 : m.rodata.offsetOf a w.bytes with
          | some o => cases w <;> rfl
          | none => dsimp only; cases findExtRegionIdx m.extRegions a w.bytes <;> rfl
  · cases h1 : m.stack.offsetOfGapped cfg.stackFrameSize a w.bytes with
    | some o => cases w <;> rfl
    | none =>
      cases hf : m.stack.isStackGapFault cfg a w.bytes
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases h2 : m.input.offsetOf a w.bytes with
        | some o => cases w <;> rfl
        | none =>
          cases h3 : m.heap.offsetOf a w.bytes with
          | some o => cases w <;> rfl
          | none =>
            cases h4 : m.rodata.offsetOf a w.bytes with
            | some o => cases w <;> rfl
            | none => dsimp only; cases findExtRegionIdx m.extRegions a w.bytes <;> rfl
      · rfl

theorem storeExt_eq (m : GuestMem) (w : MemWidth) (a v : UInt64) :
    (match storeExtRegions m.extRegions w a v with | some e => some { m with extRegions := e } | none => none) =
      (findExtRegionIdx m.extRegions a w.bytes).bind fun p => putAt m w v (.ext p.1 p.2) := by
  unfold storeExtRegions
  by_cases he : m.extRegions.isEmpty = true
  · have : m.extRegions = #[] := by simpa using he
    simp only [this, find_nil]; rfl
  · simp only [he, Bool.false_eq_true, ↓reduceIte]
    cases findExtRegionIdx m.extRegions a w.bytes with
    | none => rfl
    | some p => obtain ⟨i, o⟩ := p; simp only [Option.bind_some, putAt]; split <;> simp_all

theorem store_eq (cfg : AgaveConfig) (m : GuestMem) (w : MemWidth) (a v : UInt64) : m.storeWithCfg cfg w a v = (spotOf cfg m w.bytes a).bind (putAt m w v) := by
  have hx := storeExt_eq m w a v
  have hn : m.extRegions.isEmpty = true → findExtRegionIdx m.extRegions a w.bytes = none := fun h => by
    have : m.extRegions = #[] := by simpa using h
    rw [this, find_nil]
  unfold GuestMem.storeWithCfg GuestMem.store spotOf restOf
  dsimp only
  have tail : (if m.extRegions.isEmpty = true then none else match m.rodata.offsetOf a w.bytes with
        | some _ => none
        | none => match storeExtRegions m.extRegions w a v with | some e => some { m with extRegions := e } | none => none) =
      (match m.rodata.offsetOf a w.bytes with
        | some o => some (Spot.flat .rodata o)
        | none => (findExtRegionIdx m.extRegions a w.bytes).map fun (p : Nat × Nat) => Spot.ext p.1 p.2).bind (putAt m w v) := by
    by_cases he : m.extRegions.isEmpty = true
    · rw [ite_eq_left he, hn he]
      cases m.rodata.offsetOf a w.bytes <;> rfl
    · rw [ite_eq_right he]
      cases m.rodata.offsetOf a w.bytes with
      | some o => rfl
      | none => exact hx.trans (by cases findExtRegionIdx m.extRegions a w.bytes <;> rfl)
  cases hg : cfg.enableStackFrameGaps <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
  · cases h1 : m.stack.offsetOf a w.bytes with
    | some o => rfl
    | none =>
      cases h2 : m.input.offsetOf a w.bytes with
      | some o => rfl
      | none =>
        cases h3 : m.heap.offsetOf a w.bytes with
        | some o => rfl
        | none => exact tail
  · cases h1 : m.stack.offsetOfGapped cfg.stackFrameSize a w.bytes with
    | some o => rfl
    | none =>
      cases hf : m.stack.isStackGapFault cfg a w.bytes
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases h2 : m.input.offsetOf a w.bytes with
        | some o => rfl
        | none =>
          cases h3 : m.heap.offsetOf a w.bytes with
          | some o => rfl
          | none => exact tail
      · rfl

/-! ## Two memories side by side -/

/-- From `m`, `n` to `m'`, `n'`: the same bytes at `W`, and every other byte as it was. -/
structure Follow (W : Spot → Prop) (m n m' n' : GuestMem) : Prop where
  layout : SameLayout m' n'
  stored : ∀ p, W p → byteAt m' p = byteAt n' p
  kept : ∀ p, ¬ W p → byteAt m' p = byteAt m p ∧ byteAt n' p = byteAt n p

theorem Follow.still {m n : GuestMem} (h : SameLayout m n) : Follow (fun _ => False) m n m n := ⟨h, fun _ h => h.elim, fun _ _ => ⟨rfl, rfl⟩⟩

theorem Follow.trans {W W' : Spot → Prop} {m n m₁ n₁ m₂ n₂ : GuestMem} (h : Follow W m n m₁ n₁) (h' : Follow W' m₁ n₁ m₂ n₂) : Follow (fun p => W p ∨ W' p) m n m₂ n₂ where
  layout := h'.layout
  stored p hp := by
    by_cases h2 : W' p
    · exact h'.stored p h2
    · obtain ⟨a, b⟩ := h'.kept p h2
      rw [a, b]; exact h.stored p (hp.resolve_right h2)
  kept p hp := by
    obtain ⟨a, b⟩ := h'.kept p fun x => hp (.inr x)
    obtain ⟨c, d⟩ := h.kept p fun x => hp (.inl x)
    exact ⟨a.trans c, b.trans d⟩

theorem Follow.congr {W W' : Spot → Prop} {m n m' n' : GuestMem} (h : Follow W m n m' n') (e : ∀ p, W p ↔ W' p) : Follow W' m n m' n' := by
  have : W = W' := funext fun p => propext (e p)
  rwa [← this]

/-- A byte that was the same is the same. -/
theorem Follow.same {W : Spot → Prop} {m n m' n' : GuestMem} (h : Follow W m n m' n') {p : Spot} (hp : byteAt m p = byteAt n p) : byteAt m' p = byteAt n' p := by
  by_cases hw : W p
  · exact h.stored p hw
  · obtain ⟨a, b⟩ := h.kept p hw; rw [a, b, hp]

theorem read_same {m n : GuestMem} {w : MemWidth} {q : Spot} (h : ∀ p, Covers q w.bytes.toNat p → byteAt m p = byteAt n p) : readAt m w q = readAt n w q := by
  refine readRegionBytes_congr _ _ w q.off fun k hk => ?_
  have := h (q.plus k) ⟨k, hk, rfl⟩
  cases q <;> exact this

theorem flat_stored {a b : ByteArray} (hs : a.size = b.size) (o : Nat) (w : MemWidth) (v : UInt64) (i : Nat) :
    (o ≤ i ∧ i < o + w.bytes.toNat → (writeBytesLE a o w v).get! i = (writeBytesLE b o w v).get! i) ∧
    (¬ (o ≤ i ∧ i < o + w.bytes.toNat) → (writeBytesLE a o w v).get! i = a.get! i ∧ (writeBytesLE b o w v).get! i = b.get! i) :=
  ⟨fun h => writeBytesLE_get!_same a b hs o w v i (.inr h), fun h => ⟨writeBytesLE_get!_out a o w v i (by omega), writeBytesLE_get!_out b o w v i (by omega)⟩⟩

theorem covers_flat {r r' : MemRegionId} {o i n : Nat} : Covers (.flat r o) n (.flat r' i) ↔ r' = r ∧ o ≤ i ∧ i < o + n := by
  constructor
  · rintro ⟨k, hk, e⟩
    simp only [Spot.plus, Spot.flat.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨rfl, by omega, by omega⟩
  · rintro ⟨rfl, h1, h2⟩
    exact ⟨i - o, by omega, by simp only [Spot.plus]; congr 1; omega⟩

theorem covers_ext {j j' o i n : Nat} : Covers (.ext j o) n (.ext j' i) ↔ j' = j ∧ o ≤ i ∧ i < o + n := by
  constructor
  · rintro ⟨k, hk, e⟩
    simp only [Spot.plus, Spot.ext.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨rfl, by omega, by omega⟩
  · rintro ⟨rfl, h1, h2⟩
    exact ⟨i - o, by omega, by simp only [Spot.plus]; congr 1; omega⟩

/-- Replace the bytes of the region that `q` is in. -/
def setAt (m : GuestMem) (q : Spot) (d : ByteArray) : GuestMem :=
  match q with
  | .flat .stack _ => { m with stack := { m.stack with data := d } }
  | .flat .input _ => { m with input := { m.input with data := d } }
  | .flat .heap _ => { m with heap := { m.heap with data := d } }
  | .flat .rodata _ => m
  | .ext i _ => { m with extRegions := m.extRegions.set! i { m.extRegions[i]! with data := d } }

theorem set_at (e : Array MemRegion) (i j : Nat) (r : MemRegion) (hi : i < e.size) : (e.set! i r)[j]! = if j = i then r else e[j]! := by
  by_cases h : j = i
  · subst h; simp [hi]
  · by_cases hj : j < e.size
    · simp [h, hj, Ne.symm h]
    · simp [h, hj]

/-- Two regions that take the same bytes at one place. -/
theorem follow_set {m n : GuestMem} (h : SameLayout m n) {q : Spot} (hq : ∀ o, q ≠ .flat .rodata o) (hin : ∀ i o, q = .ext i o → i < m.extRegions.size) {len : Nat} {d d' : ByteArray}
    (hs : d.size = (regionAt m q).data.size) (hs' : d'.size = (regionAt n q).data.size)
    (hd : ∀ i, (q.off ≤ i ∧ i < q.off + len → d.get! i = d'.get! i) ∧
      (¬ (q.off ≤ i ∧ i < q.off + len) → d.get! i = (regionAt m q).data.get! i ∧ d'.get! i = (regionAt n q).data.get! i)) :
    Follow (Covers q len) m n (setAt m q d) (setAt n q d') := by
  have hsz : d.size = d'.size := by rw [hs, hs', (h.region q).size]
  cases q with
  | flat r o =>
    have hf := h.flat
    simp only [Spot.off, regionAt] at hd hs hs'
    refine ⟨⟨fun r' => ?_, ?_⟩, fun p hp => ?_, fun p hp => ?_⟩
    · have := hf r'
      cases r <;> cases r' <;> first | exact absurd rfl (hq o) | exact this | exact ⟨this.vaddr, hsz, this.writable⟩
    · cases r <;> first | exact absurd rfl (hq o) | exact h.ext
    · cases p with
      | ext i j => obtain ⟨k, -, e⟩ := hp; cases e
      | flat r' i =>
        obtain ⟨rfl, hr⟩ := covers_flat.mp hp
        have := (hd i).1 hr
        cases r' <;> first | exact absurd rfl (hq o) | exact this
    · cases p with
      | ext i j => cases r <;> exact ⟨rfl, rfl⟩
      | flat r' i =>
        by_cases e : r' = r
        · subst e
          have := (hd i).2 fun hr => hp (covers_flat.mpr ⟨rfl, hr⟩)
          cases r' <;> first | exact absurd rfl (hq o) | exact this
        · cases r <;> cases r' <;> first | exact absurd rfl e | exact absurd rfl (hq o) | exact ⟨rfl, rfl⟩
  | ext x o =>
    have hx := hin x o rfl
    have hx' : x < n.extRegions.size := h.ext.1 ▸ hx
    simp only [Spot.off, regionAt] at hd hs hs'
    have hreg := ext_shape h.ext x
    refine ⟨⟨fun r => ?_, ?_⟩, fun p hp => ?_, fun p hp => ?_⟩
    · have := h.flat r
      cases r <;> exact this
    · refine ⟨by simpa [setAt] using h.ext.1, fun i h1 h2 => ?_⟩
      have e1 : (setAt m (.ext x o) d).extRegions[i] = (setAt m (.ext x o) d).extRegions[i]! := (getElem!_pos _ i h1).symm
      have e2 : (setAt n (.ext x o) d').extRegions[i] = (setAt n (.ext x o) d').extRegions[i]! := (getElem!_pos _ i h2).symm
      rw [e1, e2]
      simp only [setAt, set_at _ _ _ _ hx, set_at _ _ _ _ hx']
      by_cases hi : i = x
      · simp only [hi, ↓reduceIte]; exact ⟨hreg.vaddr, hsz, hreg.writable⟩
      · simp only [hi, ↓reduceIte]
        have := ext_shape h.ext i
        exact ⟨this.vaddr, this.size, this.writable⟩
    · cases p with
      | flat r' i => obtain ⟨k, -, e⟩ := hp; cases e
      | ext x' i =>
        obtain ⟨rfl, hr⟩ := covers_ext.mp hp
        have := (hd i).1 hr
        simpa only [byteAt, regionAt, Spot.off, setAt, set_at _ _ _ _ hx, set_at _ _ _ _ hx', ↓reduceIte] using this
    · cases p with
      | flat r' i => cases r' <;> exact ⟨rfl, rfl⟩
      | ext x' i =>
        simp only [byteAt, regionAt, Spot.off, setAt, set_at _ _ _ _ hx, set_at _ _ _ _ hx']
        by_cases e : x' = x
        · subst e
          simp only [↓reduceIte]
          exact (hd i).2 fun hr => hp (covers_ext.mpr ⟨rfl, hr⟩)
        · simp only [e, ↓reduceIte, and_self]

def Spot.isRodata : Spot → Bool
  | .flat .rodata _ => true
  | _ => false

theorem putAt_set (m : GuestMem) (w : MemWidth) (v : UInt64) (q : Spot) : putAt m w v q =
    if (q.isRodata || !(regionAt m q).writable) = true then none else some (setAt m q (writeBytesLE (regionAt m q).data q.off w v)) := by
  cases q with
  | ext i o => simp only [putAt, regionAt, Spot.off, setAt, Spot.isRodata, Bool.false_or]; cases (m.extRegions[i]!).writable <;> rfl
  | flat r o =>
    cases r
    all_goals simp only [putAt, storeAt, regionAt, getRegion, Spot.off, setAt, Spot.isRodata, Bool.false_or, Bool.true_or, ↓reduceIte]
    · cases m.stack.writable <;> rfl
    · cases m.input.writable <;> rfl
    · cases m.heap.writable <;> rfl

/-- A place that an access was sent to is there. -/
theorem spotOf_ext {cfg : AgaveConfig} {m : GuestMem} {len addr : UInt64} {i o : Nat} (h : spotOf cfg m len addr = some (.ext i o)) : i < m.extRegions.size := by
  have hr : restOf m len addr = some (.ext i o) → i < m.extRegions.size := by
    unfold restOf
    repeat' split
    all_goals intro h
    · cases h
    · cases h
    · cases h
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨p, h1, h2⟩ := h
      cases h2
      exact (findExtRegionIdx_bounds h1).1
  unfold spotOf at h
  repeat' split at h
  all_goals first | (cases h; done) | exact hr h

/-- The same store in both. -/
theorem follow_put {m n : GuestMem} (h : SameLayout m n) {w : MemWidth} {v : UInt64} {q : Spot} (hin : ∀ i o, q = .ext i o → i < m.extRegions.size) :
    (putAt m w v q = none ∧ putAt n w v q = none) ∨ ∃ m' n', putAt m w v q = some m' ∧ putAt n w v q = some n' ∧ Follow (Covers q w.bytes.toNat) m n m' n' := by
  have hr := h.region q
  rw [putAt_set, putAt_set, ← hr.writable]
  by_cases hc : (q.isRodata || !(regionAt m q).writable) = true
  · rw [ite_eq_left hc, ite_eq_left hc]; exact .inl ⟨rfl, rfl⟩
  · rw [ite_eq_right hc, ite_eq_right hc]
    refine .inr ⟨_, _, rfl, rfl, follow_set h (fun o e => hc (by rw [e]; rfl)) hin (writeBytesLE_size _ _ _ _) (writeBytesLE_size _ _ _ _) fun i => ?_⟩
    exact flat_stored hr.size q.off w v i

/-! ## One instruction -/

def withMem (s : VmState) (m : GuestMem) : VmState := { s with mem := m }

/-- Two states with the same registers, counters and regions. The bytes in memory may differ. -/
structure Alike (s t : VmState) : Prop where
  rest : t = withMem s t.mem
  layout : SameLayout s.mem t.mem

/-- How two outcomes go together, from the memories `m`, `n`. -/
def Goes (W : Spot → Prop) (m n : GuestMem) : StepOutcome → StepOutcome → Prop
  | .cont s, .cont t => t = withMem s t.mem ∧ Follow W m n s.mem t.mem
  | .halt c s, .halt d t => c = d ∧ t = withMem s t.mem ∧ Follow W m n s.mem t.mem
  | _, _ => False

/-- What a system call reads and writes, on the state that it is made from. -/
structure SysView where
  rd : UInt32 → VmState → Spot → Prop
  wr : UInt32 → VmState → Spot → Prop

/-- **What is promised of system calls.** -/
def SysLike (V : SysView) (sys sys' : SyscallHandler) : Prop :=
  ∀ h s t, Alike s t → (∀ p, V.rd h s p → byteAt s.mem p = byteAt t.mem p) → Goes (V.wr h s) s.mem t.mem (sys h s) (sys' h t)

/-- The state in which a system call finds the program. -/
def atCall (s : VmState) : VmState := { ({ s with cu := s.cu - 1 } : VmState) with pc := s.pc + 1 }

/-- The bytes that the next instruction reads. -/
def stepReads (prog : VerifiedProgram) (V : SysView) (s : VmState) (p : Spot) : Prop :=
  ¬ s.cu ≤ 0 ∧ ¬ s.pc ≥ prog.numSlots ∧
    match prog.insns[s.pc]! with
    | some (.ldx w _ src off) => ∃ q, spotOf prog.cfg s.mem w.bytes (s.getReg src + sextOff off) = some q ∧ Covers q w.bytes.toNat p
    | some (.callSyscall h) => V.rd h (atCall s) p
    | _ => False

def storeSpots (cfg : AgaveConfig) (m : GuestMem) (w : MemWidth) (a v : UInt64) (p : Spot) : Prop :=
  ∃ q, spotOf cfg m w.bytes a = some q ∧ (putAt m w v q).isSome = true ∧ Covers q w.bytes.toNat p

/-- The bytes that it stores to. -/
def stepWrites (prog : VerifiedProgram) (V : SysView) (s : VmState) (p : Spot) : Prop :=
  ¬ s.cu ≤ 0 ∧ ¬ s.pc ≥ prog.numSlots ∧
    match prog.insns[s.pc]! with
    | some (.stx w dst src off) => storeSpots prog.cfg s.mem w (s.getReg dst + sextOff off) (s.getReg src) p
    | some (.stImm w dst off imm) => storeSpots prog.cfg s.mem w (s.getReg dst + sextOff off) (sext32To64 imm) p
    | some (.callSyscall h) => V.wr h (atCall s) p
    | _ => False

set_option maxHeartbeats 1600000 in
theorem step_memFree (prog : VerifiedProgram) (sys sys' : SyscallHandler) (s : VmState) (m : GuestMem) (insn : Insn) (hcu : ¬ s.cu ≤ 0) (hpc : ¬ s.pc ≥ prog.numSlots)
    (hi : prog.insns[s.pc]! = some insn) (hmf : memFree insn = true) : stepInsn prog sys' (withMem s m) = mapVm (fun x => withMem x m) (stepInsn prog sys s) := by
  have hcu' : ¬ (withMem s m).cu ≤ 0 := hcu
  have hpc' : ¬ (withMem s m).pc ≥ prog.numSlots := hpc
  have hi' : prog.insns[(withMem s m).pc]! = some insn := hi
  cases insn <;> first | (cases hmf; done) | skip
  case callReg r =>
    simp only [stepInsn, hcu, hpc, hi, hcu', hpc', hi', ↓reduceIte, Insn.slots]
    simp only [withMem, VmState.getReg, VmState.setReg]
    by_cases h1 : s.frames.size + 1 ≥ prog.cfg.maxCallDepth
    · simp only [h1, ↓reduceIte, mapVm]
    · by_cases h2 : s.regs[r.toNat]! < prog.cfg.textVaddr
      · simp only [h1, h2, ↓reduceIte, mapVm]
      · by_cases h3 : (s.regs[r.toNat]! - prog.cfg.textVaddr).toNat / 8 ≥ prog.numSlots
        · simp only [h1, h2, h3, ↓reduceIte, mapVm]
        · simp only [h1, h2, h3, ↓reduceIte, mapVm]
  all_goals
    simp only [stepInsn, hcu, hpc, hi, hcu', hpc', hi', ↓reduceIte, Insn.slots]
    simp only [withMem, VmState.getReg, VmState.setReg]
    repeat' split
    all_goals first | rfl | simp_all [mapVm]

/-- An outcome that comes to the same whatever is in memory. -/
theorem goes_of_map {o o' : StepOutcome} {m n : GuestMem} {W : Spot → Prop} (h : SameLayout m n) (hW : ∀ p, ¬ W p) (h1 : o = mapVm (fun x => withMem x m) o) (h2 : o' = mapVm (fun x => withMem x n) o) :
    Goes W m n o o' := by
  have still : Follow W m n m n := ⟨h, fun p hp => (hW p hp).elim, fun _ _ => ⟨rfl, rfl⟩⟩
  cases o with
  | cont s =>
    have e : s.mem = m := by injection h1 with h1; rw [h1]; rfl
    subst h2; subst e
    exact ⟨rfl, still⟩
  | halt c s =>
    have e : s.mem = m := by injection h1 with _ h1; rw [h1]; rfl
    subst h2; subst e
    exact ⟨rfl, rfl, still⟩

theorem step_store {prog : VerifiedProgram} {s : VmState} {n : GuestMem} (h : SameLayout s.mem n) (w : MemWidth) (a v : UInt64) {W : Spot → Prop}
    (hW : ∀ p, W p ↔ storeSpots prog.cfg s.mem w a v p) : Goes W s.mem n (storeOutcome prog s w a v) (storeOutcome prog (withMem s n) w a v) := by
  have e1 := store_eq prog.cfg s.mem w a v
  have e2 := store_eq prog.cfg n w a v
  rw [← h.spot] at e2
  have fail : GuestMem.storeWithCfg prog.cfg s.mem w a v = none → GuestMem.storeWithCfg prog.cfg n w a v = none → (∀ p, ¬ W p) →
      Goes W s.mem n (storeOutcome prog s w a v) (storeOutcome prog (withMem s n) w a v) := by
    intro h1 h2 hn
    have g := h.gap prog.cfg a w.bytes
    refine goes_of_map h hn ?_ ?_
    · simp only [storeOutcome, h1]; rfl
    · simp only [storeOutcome, withMem, h1, h2, g]; rfl
  cases hq : spotOf prog.cfg s.mem w.bytes a with
  | none =>
    rw [hq] at e1 e2
    exact fail e1 e2 fun p hp => by obtain ⟨q, h1, -⟩ := (hW p).mp hp; rw [hq] at h1; cases h1
  | some q =>
    rw [hq] at e1 e2
    simp only [Option.bind_some] at e1 e2
    rcases follow_put h (w := w) (v := v) (q := q) (fun i o e => spotOf_ext (e ▸ hq)) with ⟨h1, h2⟩ | ⟨m', n', h1, h2, hf⟩
    · exact fail (e1.trans h1) (e2.trans h2) fun p hp => by
        obtain ⟨q', g1, g2, -⟩ := (hW p).mp hp
        rw [hq] at g1; cases g1; rw [h1] at g2; cases g2
    · have hW' : ∀ p, W p ↔ Covers q w.bytes.toNat p := fun p => (hW p).trans
        ⟨fun ⟨q', g1, _, g3⟩ => by rw [hq] at g1; cases g1; exact g3, fun g => ⟨q, hq, by rw [h1]; rfl, g⟩⟩
      simp only [storeOutcome, withMem, e1.trans h1, e2.trans h2]
      exact ⟨rfl, hf.layout, fun p hp => hf.stored p ((hW' p).mp hp), fun p hp => hf.kept p fun x => hp ((hW' p).mpr x)⟩

/-- **One instruction.** -/
theorem step_reads {prog : VerifiedProgram} {V : SysView} {sys sys' : SyscallHandler} (hsys : SysLike V sys sys') {s t : VmState} (ha : Alike s t)
    (hr : ∀ p, stepReads prog V s p → byteAt s.mem p = byteAt t.mem p) : Goes (stepWrites prog V s) s.mem t.mem (stepInsn prog sys s) (stepInsn prog sys' t) := by
  obtain ⟨e, hl⟩ := ha
  generalize t.mem = n at e hl hr ⊢
  subst e
  by_cases hcu : s.cu ≤ 0
  · refine goes_of_map hl (fun p hp => hp.1 hcu) ?_ ?_ <;> simp only [stepInsn, withMem, hcu, ↓reduceIte] <;> rfl
  by_cases hpc : s.pc ≥ prog.numSlots
  · refine goes_of_map hl (fun p hp => hp.2.1 hpc) ?_ ?_ <;> simp only [stepInsn, withMem, hcu, hpc, ↓reduceIte] <;> rfl
  have hcu' : ¬ (withMem s n).cu ≤ 0 := hcu
  have hpc' : ¬ (withMem s n).pc ≥ prog.numSlots := hpc
  cases hi : prog.insns[s.pc]! with
  | none =>
    refine goes_of_map hl (fun p hp => by have := hp.2.2; rw [hi] at this; exact this) ?_ ?_ <;> simp only [stepInsn, withMem, hcu, hpc, hi, ↓reduceIte] <;> rfl
  | some insn =>
    have hi' : prog.insns[(withMem s n).pc]! = some insn := hi
    have rd : ∀ p, stepReads prog V s p ↔ _ := fun p => ⟨fun h => h.2.2, fun h => ⟨hcu, hpc, h⟩⟩
    have wr : ∀ p, stepWrites prog V s p ↔ _ := fun p => ⟨fun h => h.2.2, fun h => ⟨hcu, hpc, h⟩⟩
    simp only [hi] at rd wr
    cases hmf : memFree insn with
    | true =>
      refine goes_of_map hl (fun p hp => ?_) ?_ (step_memFree prog sys sys' s n insn hcu hpc hi hmf)
      · have := (wr p).mp hp
        cases insn <;> first | exact this | cases hmf
      · exact step_memFree prog sys sys s s.mem insn hcu hpc hi hmf
    | false =>
      cases insn with
      | ldx w dst src off =>
        have e1 := load_eq prog.cfg s.mem w (s.getReg src + sextOff off)
        have e2 := load_eq prog.cfg n w (s.getReg src + sextOff off)
        rw [← hl.spot] at e2
        have e : n.loadWithCfg prog.cfg w (s.getReg src + sextOff off) = s.mem.loadWithCfg prog.cfg w (s.getReg src + sextOff off) := by
          rw [e1, e2]
          cases hq : spotOf prog.cfg s.mem w.bytes (s.getReg src + sextOff off) with
          | none => rfl
          | some q => exact congrArg some (read_same fun p hp => hr p ((rd p).mpr ⟨q, hq, hp⟩)).symm
        have g := hl.gap prog.cfg (s.getReg src + sextOff off) w.bytes
        refine goes_of_map hl (fun p hp => (wr p).mp hp) ?_ ?_
        · rw [stepInsn_ldx prog sys s w dst src off hcu hpc hi]
          cases s.mem.loadWithCfg prog.cfg w (s.getReg src + sextOff off) <;> rfl
        · rw [stepInsn_ldx prog sys s w dst src off hcu hpc hi, stepInsn_ldx prog sys' (withMem s n) w dst src off hcu' hpc' hi']
          show (match n.loadWithCfg prog.cfg w (s.getReg src + sextOff off) with | none => _ | some v => _) = _
          rw [e]
          cases s.mem.loadWithCfg prog.cfg w (s.getReg src + sextOff off) with
          | none => simp only [mapVm, withMem, g]; rfl
          | some v => rfl
      | stx w dst src off =>
        rw [stepInsn_stx prog sys s w dst src off hcu hpc hi, stepInsn_stx prog sys' (withMem s n) w dst src off hcu' hpc' hi']
        exact step_store hl w _ _ wr
      | stImm w dst off imm =>
        rw [stepInsn_stImm prog sys s w dst off imm hcu hpc hi, stepInsn_stImm prog sys' (withMem s n) w dst off imm hcu' hpc' hi']
        exact step_store hl w _ _ wr
      | callSyscall h =>
        have hc := hsys h (atCall s) (atCall (withMem s n)) ⟨rfl, hl⟩ fun p hp => hr p ((rd p).mpr hp)
        have e1 : stepInsn prog sys s = (match sys h (atCall s) with | .cont x => .cont x | .halt c x => .halt c { x with pc := s.pc }) := by
          simp only [stepInsn, hcu, hpc, hi, ↓reduceIte, Insn.slots] <;> rfl
        have e2 : stepInsn prog sys' (withMem s n) = (match sys' h (atCall (withMem s n)) with | .cont x => .cont x | .halt c x => .halt c { x with pc := s.pc }) := by
          simp only [stepInsn, hcu', hpc', hi', ↓reduceIte, Insn.slots] <;> rfl
        have hW : stepWrites prog V s = V.wr h (atCall s) := funext fun p => propext (wr p)
        rw [e1, e2, hW]
        revert hc
        cases sys h (atCall s) <;> cases sys' h (atCall (withMem s n)) <;> intro hc
        · exact hc
        · exact hc.elim
        · exact hc.elim
        · obtain ⟨a, b, c⟩ := hc
          exact ⟨a, by rw [b]; rfl, c⟩
      | _ => cases hmf

/-! ## A run -/

def runReads (prog : VerifiedProgram) (V : SysView) (sys : SyscallHandler) : Nat → VmState → Spot → Prop
  | 0, _, _ => False
  | n + 1, s, p => stepReads prog V s p ∨ match stepInsn prog sys s with
    | .cont s' => runReads prog V sys n s' p
    | .halt _ _ => False

def runWrites (prog : VerifiedProgram) (V : SysView) (sys : SyscallHandler) : Nat → VmState → Spot → Prop
  | 0, _, _ => False
  | n + 1, s, p => stepWrites prog V s p ∨ match stepInsn prog sys s with
    | .cont s' => runWrites prog V sys n s' p
    | .halt _ _ => False

/-- **A run depends on what it read.** `s` is where the early run started and `t` where a run at the turn would. If they are alike, and have the same byte at every place that the early run read,
then the run from `t` ends as the early run did. Where the early run stored, it leaves the bytes that the early run left; every other byte it leaves as it is in `t`. -/
theorem run_reads {prog : VerifiedProgram} {V : SysView} {sys sys' : SyscallHandler} (hsys : SysLike V sys sys') : ∀ (n : Nat) {s t : VmState}, Alike s t →
    (∀ p, runReads prog V sys n s p → byteAt s.mem p = byteAt t.mem p) → Goes (runWrites prog V sys n s) s.mem t.mem (runFuel prog sys n s) (runFuel prog sys' n t)
  | 0, s, t, ha, _ => ⟨rfl, ha.rest, ha.layout, fun _ h => h.elim, fun _ _ => ⟨rfl, rfl⟩⟩
  | n + 1, s, t, ha, hr => by
    have h1 := step_reads hsys ha fun p hp => hr p (.inl hp)
    have hr2 : ∀ s', stepInsn prog sys s = .cont s' → ∀ p, runReads prog V sys n s' p → byteAt s.mem p = byteAt t.mem p := fun s' e p hp => hr p (.inr (by rw [e]; exact hp))
    have hw : ∀ s', stepInsn prog sys s = .cont s' → runWrites prog V sys (n + 1) s = fun p => stepWrites prog V s p ∨ runWrites prog V sys n s' p := fun s' e => by
      funext p; simp only [runWrites, e]
    have hw' : ∀ c s', stepInsn prog sys s = .halt c s' → runWrites prog V sys (n + 1) s = stepWrites prog V s := fun c s' e => by
      funext p; simp only [runWrites, e, or_false]
    unfold runFuel
    revert h1
    cases e1 : stepInsn prog sys s with
    | halt c s' =>
      rw [hw' c s' e1]
      cases stepInsn prog sys' t with
      | halt d t' => exact id
      | cont t' => exact fun h => h.elim
    | cont s' =>
      rw [hw s' e1]
      cases stepInsn prog sys' t with
      | halt d t' => exact fun h => h.elim
      | cont t' =>
        rintro ⟨hs, hf⟩
        have ih := run_reads hsys n (s := s') (t := t') ⟨hs, hf.layout⟩ fun p hp => hf.same (hr2 s' e1 p hp)
        revert ih
        dsimp only
        cases runFuel prog sys n s' <;> cases runFuel prog sys' n t' <;> intro ih
        · exact ⟨ih.1, hf.trans ih.2⟩
        · exact ih.elim
        · exact ih.elim
        · exact ⟨ih.1, ih.2.1, hf.trans ih.2.2⟩

/-! ## A call that nothing is known of -/

/-- It counts as reading and writing everything. -/
def SysView.all : SysView := ⟨fun _ _ _ => True, fun _ _ _ => True⟩

theorem bytes_ext {a b : ByteArray} (h : a.size = b.size) (hb : ∀ i, a.get! i = b.get! i) : a = b := by
  refine ByteArray.ext (Array.ext h fun i h1 h2 => ?_)
  have := hb i
  rwa [show a.get! i = a.data[i]! from rfl, show b.get! i = b.data[i]! from rfl, getElem!_pos a.data i h1, getElem!_pos b.data i h2] at this

theorem mem_ext {m n : GuestMem} (h : SameLayout m n) (hb : ∀ p, byteAt m p = byteAt n p) : m = n := by
  have reg : ∀ {a b : MemRegion}, SameShape a b → (∀ i, a.data.get! i = b.data.get! i) → a = b := by
    rintro ⟨v, d, w⟩ ⟨v', d', w'⟩ ⟨rfl, h2, rfl⟩ h
    rw [show d = d' from bytes_ext h2 h]
  have h1 := reg (h.flat .rodata) fun i => hb (.flat .rodata i)
  have h2 := reg (h.flat .stack) fun i => hb (.flat .stack i)
  have h3 := reg (h.flat .heap) fun i => hb (.flat .heap i)
  have h4 := reg (h.flat .input) fun i => hb (.flat .input i)
  have h5 : m.extRegions = n.extRegions := by
    refine Array.ext h.ext.1 fun i a b => ?_
    have := reg (ext_shape h.ext i) fun j => hb (.ext i j)
    rwa [getElem!_pos _ i a, getElem!_pos _ i b] at this
  obtain ⟨_, _, _, _, _⟩ := m
  obtain ⟨_, _, _, _, _⟩ := n
  simp only [getRegion] at h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5]

/-- **Any handler keeps the promise if its calls count as reading everything**, the same handler early and at the turn. -/
theorem coarse_like (sys : SyscallHandler) : SysLike .all sys sys := by
  intro h s t ha hr
  have e : t = s := by rw [ha.rest, ← mem_ext ha.layout fun p => hr p trivial]; rfl
  subst e
  cases sys h t with
  | cont x => exact ⟨rfl, SameLayout.refl _, fun _ _ => rfl, fun _ h => (h trivial).elim⟩
  | halt c x => exact ⟨rfl, rfl, SameLayout.refl _, fun _ _ => rfl, fun _ h => (h trivial).elim⟩

/-- The views of two handlers, one call apiece. -/
def SysView.pick (c : UInt32 → Bool) (V V' : SysView) : SysView := ⟨fun h => if c h then V.rd h else V'.rd h, fun h => if c h then V.wr h else V'.wr h⟩

#trjitt_verify_axioms run_reads
#trjitt_verify_axioms coarse_like

end Trjitt.RunReads
