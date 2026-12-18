import Trjitt.Decompile.Contract

/-!
# Loads survive stores to apart addresses

A store and a later load whose virtual byte ranges do not overlap commute:
after the store, the load returns what it returned before, under every
configuration, including v0 stacks with frame gaps. Extended regions must
be absent. This is the memory half of the frame rule a function summary
needs: a callee that writes only its own spill slots and the bytes its
caller pointed it at leaves every other load of the caller unchanged.
-/

namespace Trjitt.Decompile.MemFrame
open Sbpf Contract

/-- `m` with the bytes of the flat region `rid` replaced (the read-only image is never
replaced). -/
def setData (m : GuestMem) : MemRegionId → ByteArray → GuestMem
  | .stack, d => { m with stack := { m.stack with data := d } }
  | .input, d => { m with input := { m.input with data := d } }
  | .heap, d => { m with heap := { m.heap with data := d } }
  | .rodata, _ => m

/-- Whether an instruction store may write the flat region `rid`. -/
def writable (m : GuestMem) : MemRegionId → Bool
  | .stack => m.stack.writable
  | .input => m.input.writable
  | .heap => m.heap.writable
  | .rodata => false

theorem getRegion_setData (m : GuestMem) {rid : MemRegionId} (hr : rid ≠ .rodata) (d : ByteArray) :
    (getRegion (setData m rid d) rid).data = d := by
  cases rid <;> first | rfl | exact absurd rfl hr

/-- Virtual byte ranges `[a, a + la)` and `[b, b + lb)` do not overlap. -/
def Apart (a : UInt64) (la : Nat) (b : UInt64) (lb : Nat) : Prop :=
  a.toNat + la ≤ b.toNat ∨ b.toNat + lb ≤ a.toNat

theorem Apart.symm {a b : UInt64} {la lb : Nat} (h : Apart a la b lb) : Apart b lb a la :=
  Or.symm h

/-- The value a load of width `w` reads at physical offset `o`. -/
def readAt (w : MemWidth) (d : ByteArray) (o : Nat) : UInt64 :=
  match w with
  | .b1 => (d.get! o).toUInt64
  | .b2 => (readU16LE d o).toUInt64
  | .b4 => (readU32LE d o).toUInt64
  | .b8 => readU64LE d o

theorem readAt_write (d : ByteArray) (o : Nat) (w : MemWidth) (v : UInt64) (w' : MemWidth)
    (ob : Nat) (h : o + w.bytes.toNat ≤ ob ∨ ob + w'.bytes.toNat ≤ o) :
    readAt w' (writeBytesLE d o w v) ob = readAt w' d ob := by
  cases w' with
  | b1 =>
    rw [show (MemWidth.b1.bytes).toNat = 1 from rfl] at h
    simp only [readAt]
    rw [Ir.writeBytesLE_get!_out d o _ w v (by omega)]
  | b2 =>
    rw [show (MemWidth.b2.bytes).toNat = 2 from rfl] at h
    simp only [readAt, readU16LE]
    repeat rw [Ir.writeBytesLE_get!_out d o _ w v (by omega)]
  | b4 =>
    rw [show (MemWidth.b4.bytes).toNat = 4 from rfl] at h
    simp only [readAt, readU32LE]
    repeat rw [Ir.writeBytesLE_get!_out d o _ w v (by omega)]
  | b8 =>
    rw [show (MemWidth.b8.bytes).toNat = 8 from rfl] at h
    simp only [readAt, readU64LE, readU32LE]
    repeat rw [Ir.writeBytesLE_get!_out d o _ w v (by omega)]

/-! ## Region translation depends only on the layout -/

theorem offsetOf_data (r : MemRegion) (d : ByteArray) (h : d.size = r.data.size) (a len : UInt64) :
    (⟨r.vaddr, d, r.writable⟩ : MemRegion).offsetOf a len = r.offsetOf a len := by
  simp only [MemRegion.offsetOf, h]

theorem offsetOfGapped_data (r : MemRegion) (d : ByteArray) (h : d.size = r.data.size)
    (k : Nat) (a len : UInt64) :
    (⟨r.vaddr, d, r.writable⟩ : MemRegion).offsetOfGapped k a len = r.offsetOfGapped k a len := by
  simp only [MemRegion.offsetOfGapped, MemRegion.offsetOf, h]

theorem gapFault_data (r : MemRegion) (d : ByteArray) (h : d.size = r.data.size)
    (cfg : AgaveConfig) (a len : UInt64) :
    (⟨r.vaddr, d, r.writable⟩ : MemRegion).isStackGapFault cfg a len = r.isStackGapFault cfg a len := by
  simp only [MemRegion.isStackGapFault, h]

/-! ## Where loads and stores land -/

/-- The input, heap and (for loads) read-only part of the dispatch. -/
def rest (m : GuestMem) (a len : UInt64) (ro : Bool) : Option (MemRegionId × Nat) :=
  match m.input.offsetOf a len with
  | some o => some (.input, o)
  | none =>
    match m.heap.offsetOf a len with
    | some o => some (.heap, o)
    | none =>
      if ro then (m.rodata.offsetOf a len).map (.rodata, ·) else none

/-- The region and physical offset a `len`-byte access at `a` uses, in the
dispatch order of `loadWithCfg` (`ro = true`) or `storeWithCfg`. -/
def locate (cfg : AgaveConfig) (m : GuestMem) (a len : UInt64) (ro : Bool) :
    Option (MemRegionId × Nat) :=
  if !cfg.enableStackFrameGaps then
    match m.stack.offsetOf a len with
    | some o => some (.stack, o)
    | none => rest m a len ro
  else
    match m.stack.offsetOfGapped cfg.stackFrameSize a len with
    | some o => some (.stack, o)
    | none => if m.stack.isStackGapFault cfg a len then none else rest m a len ro

theorem load_eq {cfg : AgaveConfig} {m : GuestMem} (he : m.extRegions = #[]) (w : MemWidth)
    (b : UInt64) :
    m.loadWithCfg cfg w b =
      (locate cfg m b w.bytes true).map (fun x => readAt w (getRegion m x.1).data x.2) := by
  unfold GuestMem.loadWithCfg locate rest
  cases hg : cfg.enableStackFrameGaps
  · simp only [Bool.not_false, ↓reduceIte, GuestMem.load, he]
    cases m.stack.offsetOf b w.bytes <;>
    cases m.input.offsetOf b w.bytes <;>
    cases m.heap.offsetOf b w.bytes <;>
    cases m.rodata.offsetOf b w.bytes <;>
    cases w <;> rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, he]
    cases m.stack.offsetOfGapped cfg.stackFrameSize b w.bytes
    · dsimp only
      cases m.stack.isStackGapFault cfg b w.bytes
      · cases m.input.offsetOf b w.bytes <;>
        cases m.heap.offsetOf b w.bytes <;>
        cases m.rodata.offsetOf b w.bytes <;>
        cases w <;> rfl
      · rfl
    · cases w <;> rfl

theorem store_eq {cfg : AgaveConfig} {m m' : GuestMem} {w : MemWidth} {a v : UInt64}
    (he : m.extRegions = #[]) (h : m.storeWithCfg cfg w a v = some m') :
    ∃ rid o, locate cfg m a w.bytes false = some (rid, o) ∧ rid ≠ .rodata ∧
      m' = setData m rid (writeBytesLE (getRegion m rid).data o w v) := by
  unfold GuestMem.storeWithCfg at h
  unfold locate rest
  cases hg : cfg.enableStackFrameGaps
  · simp only [hg, Bool.not_false, ↓reduceIte, GuestMem.store] at h ⊢
    split at h
    · rename_i o ho
      split at h
      · cases h; exact ⟨.stack, o, by rw [ho], by decide, rfl⟩
      · cases h
    · rename_i ho
      rw [ho]; dsimp only
      split at h
      · rename_i o hi
        split at h
        · cases h; exact ⟨.input, o, by rw [hi], by decide, rfl⟩
        · cases h
      · rename_i hi
        rw [hi]; dsimp only
        split at h
        · rename_i o hh
          split at h
          · cases h; exact ⟨.heap, o, by rw [hh], by decide, rfl⟩
          · cases h
        · simp [he] at h
  · simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
    split at h
    · rename_i o ho
      split at h
      · cases h; exact ⟨.stack, o, by rw [ho], by decide, rfl⟩
      · cases h
    · rename_i ho
      rw [ho]; dsimp only
      split at h
      · cases h
      · rename_i hgf
        rw [ite_eq_right hgf]
        split at h
        · rename_i o hi
          split at h
          · cases h; exact ⟨.input, o, by rw [hi], by decide, rfl⟩
          · cases h
        · rename_i hi
          rw [hi]; dsimp only
          split at h
          · rename_i o hh
            split at h
            · cases h; exact ⟨.heap, o, by rw [hh], by decide, rfl⟩
            · cases h
          · simp [he] at h

theorem locate_setData (cfg : AgaveConfig) (m : GuestMem) (rid : MemRegionId) (d : ByteArray)
    (hsz : d.size = (getRegion m rid).data.size) (a len : UInt64) (ro : Bool) :
    locate cfg (setData m rid d) a len ro = locate cfg m a len ro := by
  cases rid <;> simp only [getRegion] at hsz <;>
  first
  | rfl
  | simp only [locate, rest, setData, offsetOf_data _ _ hsz, offsetOfGapped_data _ _ hsz,
      gapFault_data _ _ hsz]

theorem extRegions_setData (m : GuestMem) (rid : MemRegionId) (d : ByteArray) :
    (setData m rid d).extRegions = m.extRegions := by
  cases rid <;> rfl

theorem getRegion_setData_ne (m : GuestMem) {rid rid' : MemRegionId} (h : rid ≠ rid')
    (d : ByteArray) : (getRegion (setData m rid d) rid').data = (getRegion m rid').data := by
  cases rid <;> cases rid' <;> first | rfl | exact absurd rfl h

/-! ## Apart virtual ranges land on apart physical bytes -/

theorem offsetOf_apart {r : MemRegion} {a b la lb : UInt64} {oa ob : Nat}
    (ha : r.offsetOf a la = some oa) (hb : r.offsetOf b lb = some ob)
    (h : Apart a la.toNat b lb.toNat) : oa + la.toNat ≤ ob ∨ ob + lb.toNat ≤ oa := by
  unfold MemRegion.offsetOf at ha hb
  split at ha
  · rename_i hga
    split at hb
    · rename_i hgb
      dsimp only at ha hb
      split at ha
      · split at hb
        · cases ha; cases hb
          rw [UInt64.toNat_sub_of_le _ _ hga, UInt64.toNat_sub_of_le _ _ hgb]
          have hga' := UInt64.le_iff_toNat_le.mp hga
          have hgb' := UInt64.le_iff_toNat_le.mp hgb
          unfold Apart at h
          omega
        · cases hb
      · cases ha
    · cases hb
  · cases ha

theorem offsetOfGapped_apart {r : MemRegion} {k : Nat} {a b la lb : UInt64} {oa ob : Nat}
    (ha : r.offsetOfGapped k a la = some oa) (hb : r.offsetOfGapped k b lb = some ob)
    (h : Apart a la.toNat b lb.toNat) : oa + la.toNat ≤ ob ∨ ob + lb.toNat ≤ oa := by
  unfold MemRegion.offsetOfGapped at ha hb
  by_cases hk : k = 0
  · subst hk
    simp only [beq_self_eq_true, ↓reduceIte] at ha hb
    exact offsetOf_apart ha hb h
  have hkb : (k == 0) = false := beq_false_of_ne hk
  simp only [hkb, Bool.false_eq_true, ↓reduceIte] at ha hb
  split at ha
  · rename_i hga
    split at hb
    · rename_i hgb
      split at ha
      · cases ha
      rename_i hoka
      split at hb
      · cases hb
      rename_i hokb
      split at ha
      · split at hb
        · cases ha; cases hb
          simp only [Bool.or_eq_true, beq_iff_eq, gt_iff_lt, decide_eq_true_eq, not_or,
            Nat.not_lt] at hoka hokb
          have hxa := UInt64.toNat_sub_of_le _ _ hga
          have hyb := UInt64.toNat_sub_of_le _ _ hgb
          have hga' := UInt64.le_iff_toNat_le.mp hga
          have hgb' := UInt64.le_iff_toNat_le.mp hgb
          unfold Apart at h
          generalize (a - r.vaddr).toNat = x at hoka hxa ⊢
          generalize (b - r.vaddr).toNat = y at hokb hyb ⊢
          have hxy : (x + la.toNat ≤ y) ∨ (y + lb.toNat ≤ x) := by omega
          have ex := Nat.div_add_mod x k
          have ey := Nat.div_add_mod y k
          rw [Nat.mul_comm] at ex ey
          by_cases hs : x / k / 2 = y / k / 2
          · have hq : x / k = y / k := by omega
            have hm : x / k * k = y / k * k := by rw [hq]
            rw [hs]
            omega
          · rcases Nat.lt_or_gt_of_ne hs with hlt | hgt
            · left
              have := Nat.mul_le_mul_right k (show x / k / 2 + 1 ≤ y / k / 2 by omega)
              rw [Nat.add_mul, Nat.one_mul] at this
              omega
            · right
              have := Nat.mul_le_mul_right k (show y / k / 2 + 1 ≤ x / k / 2 by omega)
              rw [Nat.add_mul, Nat.one_mul] at this
              omega
        · cases hb
      · cases ha
    · cases hb
  · cases ha

/-- A store and a load in the same region at apart virtual ranges use apart
physical bytes. -/
theorem locate_apart {cfg : AgaveConfig} {m : GuestMem} {a b la lb : UInt64}
    {rid : MemRegionId} {oa ob : Nat}
    (ha : locate cfg m a la false = some (rid, oa)) (hb : locate cfg m b lb true = some (rid, ob))
    (h : Apart a la.toNat b lb.toNat) : oa + la.toNat ≤ ob ∨ ob + lb.toNat ≤ oa := by
  unfold locate rest at ha hb
  cases hg : cfg.enableStackFrameGaps <;>
    simp only [hg, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ha hb
  · split at ha
    · rename_i o hsa
      cases ha
      split at hb
      · rename_i o' hsb; cases hb; exact offsetOf_apart hsa hsb h
      · split at hb <;> (try split at hb) <;> simp_all
    · rename_i hsa
      split at hb
      · cases hb; split at ha <;> (try split at ha) <;> simp_all
      · split at ha
        · rename_i o hia
          cases ha
          split at hb
          · rename_i o' hib; cases hb; exact offsetOf_apart hia hib h
          · split at hb <;> simp_all
        · split at ha
          · rename_i o hha
            cases ha
            split at hb
            · cases hb
            · split at hb
              · rename_i o' hhb; cases hb; exact offsetOf_apart hha hhb h
              · simp_all
          · simp at ha
  · split at ha
    · rename_i o hsa
      cases ha
      split at hb
      · rename_i o' hsb; cases hb; exact offsetOfGapped_apart hsa hsb h
      · split at hb
        · cases hb
        · split at hb <;> (try split at hb) <;> simp_all
    · rename_i hsa
      split at ha
      · cases ha
      split at hb
      · cases hb; split at ha <;> (try split at ha) <;> simp_all
      · split at hb
        · cases hb
        split at ha
        · rename_i o hia
          cases ha
          split at hb
          · rename_i o' hib; cases hb; exact offsetOf_apart hia hib h
          · split at hb <;> simp_all
        · split at ha
          · rename_i o hha
            cases ha
            split at hb
            · cases hb
            · split at hb
              · rename_i o' hhb; cases hb; exact offsetOf_apart hha hhb h
              · simp_all
          · simp at ha

/-! ## The frame law -/

/-- A load whose bytes are apart from a successful store returns what it
returned before the store, under every configuration. -/
theorem load_store_apart {cfg : AgaveConfig} {m m' : GuestMem} {w w' : MemWidth} {a v b : UInt64}
    (he : m.extRegions = #[]) (hs : m.storeWithCfg cfg w a v = some m')
    (h : Apart a w.bytes.toNat b w'.bytes.toNat) :
    m'.loadWithCfg cfg w' b = m.loadWithCfg cfg w' b := by
  obtain ⟨rid, oa, hl, hr, rfl⟩ := store_eq he hs
  have hsz := writeBytesLE_size (getRegion m rid).data oa w v
  rw [load_eq (by rw [extRegions_setData]; exact he), load_eq he, locate_setData _ _ _ _ hsz]
  cases hb : locate cfg m b w'.bytes true with
  | none => rfl
  | some x =>
    obtain ⟨rid', ob⟩ := x
    simp only [Option.map_some]
    congr 1
    by_cases he' : rid = rid'
    · subst he'
      rw [getRegion_setData _ hr]
      exact readAt_write _ _ _ _ _ _ (locate_apart hl hb h)
    · rw [getRegion_setData_ne _ he']

/-- Stores keep the layout and the absence of extended regions. -/
theorem store_layout {cfg : AgaveConfig} {m m' : GuestMem} {w : MemWidth} {a v : UInt64}
    (he : m.extRegions = #[]) (hs : m.storeWithCfg cfg w a v = some m') :
    MemLayoutEq m m' ∧ m'.extRegions = #[] := by
  obtain ⟨rid, oa, -, hr, rfl⟩ := store_eq he hs
  have hsz := writeBytesLE_size (getRegion m rid).data oa w v
  refine ⟨?_, by rw [extRegions_setData]; exact he⟩
  cases rid <;> first | exact absurd rfl hr | simp_all [MemLayoutEq, setData, getRegion]

/-! ## Writable slots -/

/-- A `len`-byte store at `a` lands in a writable region. -/
def Writable (cfg : AgaveConfig) (m : GuestMem) (a len : UInt64) : Prop :=
  ∃ rid o, locate cfg m a len false = some (rid, o) ∧ writable m rid = true

/-- A store to a writable slot succeeds, whatever the value. -/
theorem store_some {cfg : AgaveConfig} {m : GuestMem} {w : MemWidth} {a : UInt64} (v : UInt64)
    (hw : Writable cfg m a w.bytes) :
    ∃ m', m.storeWithCfg cfg w a v = some m' := by
  obtain ⟨rid, o, hl, hwr⟩ := hw
  unfold locate rest at hl
  unfold GuestMem.storeWithCfg
  cases hg : cfg.enableStackFrameGaps <;>
    simp only [hg, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hl ⊢
  · simp only [GuestMem.store]
    split at hl
    · rename_i o' hs; cases hl
      simp only [writable] at hwr; simp [hs, hwr]
    · rename_i hs
      rw [hs]; dsimp only
      split at hl
      · rename_i o' hi; cases hl
        simp only [writable] at hwr; simp [hi, hwr]
      · rename_i hi
        rw [hi]; dsimp only
        split at hl
        · rename_i o' hh; cases hl
          simp only [writable] at hwr; simp [hh, hwr]
        · cases hl
  · split at hl
    · rename_i o' hs; cases hl
      simp only [writable] at hwr; simp [hs, hwr]
    · rename_i hs
      rw [hs]; dsimp only
      split at hl
      · cases hl
      · rename_i hgf
        rw [ite_eq_right hgf]
        split at hl
        · rename_i o' hi; cases hl
          simp only [writable] at hwr; simp [hi, hwr]
        · rename_i hi
          rw [hi]; dsimp only
          split at hl
          · rename_i o' hh; cases hl
            simp only [writable] at hwr; simp [hh, hwr]
          · cases hl

theorem writable_setData (m : GuestMem) (rid rid' : MemRegionId) (d : ByteArray) :
    writable (setData m rid d) rid' = writable m rid' := by
  cases rid <;> cases rid' <;> rfl

/-- Stores keep every slot writable that was. -/
theorem Writable.store {cfg : AgaveConfig} {m m' : GuestMem} {w : MemWidth} {a v b len : UInt64}
    (he : m.extRegions = #[]) (hs : m.storeWithCfg cfg w a v = some m')
    (h : Writable cfg m b len) : Writable cfg m' b len := by
  obtain ⟨rid, oa, -, -, rfl⟩ := store_eq he hs
  obtain ⟨rid', o, hl, hw⟩ := h
  exact ⟨rid', o, by rw [locate_setData _ _ _ _ (writeBytesLE_size ..)]; exact hl,
    by rw [writable_setData]; exact hw⟩

#trjitt_verify_axioms load_store_apart
#trjitt_verify_axioms store_layout
#trjitt_verify_axioms store_some
#trjitt_verify_axioms Writable.store
end Trjitt.Decompile.MemFrame
