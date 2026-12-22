import Trjitt.Backend.X64LazyLinked
import Trjitt.Backend.CodeSep
import Trjitt.Backend.FastFinalize

namespace Trjitt.Backend.X64Lazy
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Emit.X64Encoder
open X64IsaLemmas X64Emit X64CodeBuf X64EmitOps
open Trjitt.Backend.TargetCfgSim

/-- The 14-byte local veneer `JMP qword ptr [rip+0]` followed by its 64-bit target. -/
def veneerCode (b : CodeBuf) (addr : UInt64) : CodeBuf :=
  ((((b.emitU8 0xff).emitU8 0x25).emitU32LE 0).emitU32LE addr.toUInt32).emitU32LE (addr >>> 32).toUInt32

/-- The window test of `finish`: the runtime helper at `base + h` is within rel32 reach of a
    fragment that will be mapped at `dst`. -/
def nearHelper (base dst : UInt64) (h : UInt32) : Bool :=
  dst != 0 && base + h.toUInt64 + 0x70000000 >= dst && base + h.toUInt64 < dst + 0x70000000

/-- One iteration of the first loop of `finish`; `none` is the refusal. -/
def veneerStep (numSlots : Nat) (labels : Std.HashMap Nat UInt32) (base dst : UInt64)
    (helpers : Array UInt32) (s : EmitState) (f : Fixup) : Option EmitState :=
  if f.2.1.toNat < numSlots then
    if !labels.contains f.2.1.toNat then none else some s
  else
    if f.2.1.toNat - numSlots < 32 && s.targetOffs[f.2.1.toNat - numSlots]! == 0 then
      if helpers[f.2.1.toNat - numSlots]! == 0 then none
      else
        if nearHelper base dst helpers[f.2.1.toNat - numSlots]! then
          some (s.setTargetOff f.2.1
            (base + helpers[f.2.1.toNat - numSlots]!.toUInt64 - dst).toUInt32.toNat)
        else
          some ((s.markTargetHere f.2.1).withCb fun b =>
            veneerCode b (base + helpers[f.2.1.toNat - numSlots]!.toUInt64))
    else some s

/-- The first loop of `finish`: check labels, bind near helpers, emit veneers for far ones. -/
def veneerPass (numSlots : Nat) (labels : Std.HashMap Nat UInt32) (base dst : UInt64)
    (helpers : Array UInt32) : List Fixup → EmitState → Option EmitState
  | [], s => some s
  | f :: fs, s =>
    match veneerStep numSlots labels base dst helpers s f with
    | none => none
    | some s1 => veneerPass numSlots labels base dst helpers fs s1

theorem veneerPass_eq_foldlM (numSlots : Nat) (labels : Std.HashMap Nat UInt32) (base dst : UInt64)
    (helpers : Array UInt32) : ∀ (fs : List Fixup) (s : EmitState),
      veneerPass numSlots labels base dst helpers fs s =
        fs.foldlM (veneerStep numSlots labels base dst helpers) s
  | [], _ => rfl
  | f :: fs, s => by
    rw [List.foldlM_cons]
    unfold veneerPass
    cases veneerStep numSlots labels base dst helpers s f with
    | none => rfl
    | some s1 => exact veneerPass_eq_foldlM numSlots labels base dst helpers fs s1

/-- Loop with early exit, as a structural recursion. -/
def loopRec {α σ : Type} (B : α → σ → Id (ForInStep σ)) : List α → σ → σ
  | [], r => r
  | a :: as, r =>
    match B a r with
    | .done r' => r'
    | .yield r' => loopRec B as r'

theorem forIn_eq_loopRec {α σ : Type} (B : α → σ → Id (ForInStep σ)) (l : List α) (r : σ) :
    forIn (m := Id) l r B = pure (loopRec B l r) := by
  induction l generalizing r with
  | nil => rfl
  | cons a as ih =>
    rw [List.forIn_cons]
    unfold loopRec
    cases h : B a r with
    | done r' => rfl
    | yield r' => exact ih r'

theorem loopRec_early (step : EmitState → Fixup → Option EmitState) (g : Nat → Fixup)
    (B : Nat → Option ByteArray × EmitState → Id (ForInStep (Option ByteArray × EmitState)))
    (hB : ∀ i s, B i (none, s) =
      match step s (g i) with
      | none => ForInStep.done (some ByteArray.empty, s)
      | some s' => ForInStep.yield (none, s')) :
    ∀ (l : List Nat) (s : EmitState),
      ((l.map g).foldlM step s = none ∧ (loopRec B l (none, s)).1 = some ByteArray.empty) ∨
      (∃ s', (l.map g).foldlM step s = some s' ∧ loopRec B l (none, s) = (none, s'))
  | [], s => Or.inr ⟨s, rfl, rfl⟩
  | i :: l, s => by
    unfold loopRec
    rw [hB i s]
    simp only [List.map_cons, List.foldlM_cons]
    cases h : step s (g i) with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some s' => exact loopRec_early step g B hB l s'

theorem loopRec_early_of_eq (step : EmitState → Fixup → Option EmitState) (g : Nat → Fixup)
    (B : Nat → Option ByteArray × EmitState → Id (ForInStep (Option ByteArray × EmitState)))
    (hB : ∀ i s, B i (none, s) =
      match step s (g i) with
      | none => ForInStep.done (some ByteArray.empty, s)
      | some s' => ForInStep.yield (none, s'))
    (l : List Nat) (s : EmitState) (r : Option ByteArray × EmitState)
    (hr : loopRec B l (none, s) = r) :
    ((l.map g).foldlM step s = none ∧ r.1 = some ByteArray.empty) ∨
    (∃ s', (l.map g).foldlM step s = some s' ∧ r = (none, s')) := by
  subst hr
  exact loopRec_early step g B hB l s

theorem range'_map_read (fs : FixupSlab) :
    (List.range' 0 fs.size 1).map fs.read = fs.toArray.toList := by
  apply List.ext_getElem
  · simp [FixupSlab.toArray]
  · intro i h1 h2
    simp [FixupSlab.toArray]

/-- Byte offset target id `id` is linked to: a block label inside the fragment for
    `id < numSlots`, else entry `id - numSlots` of the bound target offsets. -/
def linkDestOf (numSlots : Nat) (labels : Std.HashMap Nat UInt32) (offs : Array UInt32)
    (id : UInt32) : UInt32 :=
  if id.toNat < numSlots then labels[id.toNat]! else offs[id.toNat - numSlots]!

/-- Byte offset a linked fixup refers to. -/
def linkDest (numSlots : Nat) (labels : Std.HashMap Nat UInt32) (offs : Array UInt32)
    (f : Fixup) : UInt32 :=
  linkDestOf numSlots labels offs f.2.1

/-- The rel32 word `finish` writes for fixup `f` into an image of `size` bytes. -/
def linkResolver (numSlots : Nat) (labels : Std.HashMap Nat UInt32) (offs : Array UInt32)
    (size : Nat) (_orig : UInt32) (f : Fixup) : Option UInt32 :=
  if f.1.toNat + 4 ≤ size then some (linkDest numSlots labels offs f - f.1 - 4) else none

theorem baWriteU32LE_eq_patchU32LE (b : ByteArray) (pos : Nat) (w : UInt32)
    (h : pos + 4 ≤ b.size) :
    FastByteSlab.baWriteU32LE b pos w = CodeBuf.patchU32LE b pos w := by
  rw [FastFinalize.patchU32LE_eq_fast]
  unfold FastFinalize.patchU32LEFast
  simp only [h, ↓reduceIte]

theorem link_foldl_eq (g : Nat → Fixup) (D : Fixup → UInt32) (size : Nat) :
    ∀ (l : List Nat) (acc : ByteArray), acc.size = size →
      l.foldl (fun acc i => FastByteSlab.baWriteU32LE acc (g i).1.toNat (D (g i) - (g i).1 - 4)) acc =
        foldFixupsU32 (fun _ f => if f.1.toNat + 4 ≤ size then some (D f - f.1 - 4) else none)
          acc (l.map g)
  | [], _, _ => rfl
  | i :: l, acc, hsz => by
    simp only [List.foldl_cons, List.map_cons, foldFixupsU32]
    by_cases hb : (g i).1.toNat + 4 ≤ size
    · simp only [hb, ↓reduceIte]
      rw [baWriteU32LE_eq_patchU32LE _ _ _ (by rw [hsz]; exact hb)]
      exact link_foldl_eq g D size l _ (by rw [CodeBuf.patchU32LE_size, hsz])
    · simp only [hb, ↓reduceIte]
      have hid : FastByteSlab.baWriteU32LE acc (g i).1.toNat (D (g i) - (g i).1 - 4) = acc := by
        unfold FastByteSlab.baWriteU32LE
        rw [hsz]; simp only [hb, ↓reduceIte]
      rw [hid]
      exact link_foldl_eq g D size l acc hsz

/-- **`finish` is the veneer pass followed by a fixup fold.** -/
theorem finish_eq (st : EmitState) (labels : Std.HashMap Nat UInt32)
    (base dst : UInt64) (helpers : Array UInt32) :
    finish st labels base dst helpers =
      match veneerPass st.targets.numSlots labels base dst helpers
          (faults st).cb.fixups.toList (faults st) with
      | none => ByteArray.empty
      | some s' =>
        foldFixupsU32 (linkResolver st.targets.numSlots labels s'.targetOffs s'.cb.bytes.size)
          s'.cb.bytes (faults st).cb.fixups.toList := by
  unfold finish
  simp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', forIn_eq_loopRec]
  have hstart : ([:(faults st).cb.fixupData.size] : Std.Legacy.Range).start = 0 := rfl
  have hsize : ([:(faults st).cb.fixupData.size] : Std.Legacy.Range).size =
      (faults st).cb.fixupData.size := by simp [Std.Legacy.Range.size]
  have hstep : ([:(faults st).cb.fixupData.size] : Std.Legacy.Range).step = 1 := rfl
  rw [hstart, hsize, hstep]
  simp only [pure_bind]
  generalize hr : loopRec _ (List.range' 0 (faults st).cb.fixupData.size 1) (none, faults st) = r
  have key := loopRec_early_of_eq
    (veneerStep st.targets.numSlots labels base dst helpers) (faults st).cb.fixupData.read _
    (fun i s => by
      unfold veneerStep nearHelper
      dsimp only
      by_cases h1 : ((faults st).cb.fixupData.read i).2.1.toNat < st.targets.numSlots
      · simp only [h1, ↓reduceIte]
        by_cases h2 : (!labels.contains ((faults st).cb.fixupData.read i).2.1.toNat) = true
        · simp only [h2, ↓reduceIte]; rfl
        · simp only [h2, ↓reduceIte]; rfl
      · simp only [h1, ↓reduceIte]
        by_cases h3 : (decide (((faults st).cb.fixupData.read i).2.1.toNat - st.targets.numSlots < 32) &&
            s.targetOffs[((faults st).cb.fixupData.read i).2.1.toNat - st.targets.numSlots]! == 0) = true
        · simp only [h3, ↓reduceIte]
          by_cases h4 : (helpers[((faults st).cb.fixupData.read i).2.1.toNat - st.targets.numSlots]! == 0) = true
          · simp only [h4, ↓reduceIte]; rfl
          · simp only [h4, ↓reduceIte]
            by_cases h5 : (dst != 0 &&
                decide (base + helpers[((faults st).cb.fixupData.read i).2.1.toNat - st.targets.numSlots]!.toUInt64 +
                  1879048192 ≥ dst) &&
                decide (base + helpers[((faults st).cb.fixupData.read i).2.1.toNat - st.targets.numSlots]!.toUInt64 <
                  dst + 1879048192)) = true
            · simp only [h5, ↓reduceIte]; rfl
            · simp only [h5, ↓reduceIte]; rfl
        · simp only [h3, ↓reduceIte]; rfl)
    _ _ r hr
  rw [range'_map_read] at key
  rw [veneerPass_eq_foldlM]
  have hfx : (faults st).cb.fixups = (faults st).cb.fixupData.toArray := rfl
  rw [hfx]
  rcases key with ⟨hnone, hfst⟩ | ⟨s', hsome, rfl⟩
  · rw [hnone]
    simp only [hfst]
    rfl
  · rw [hsome]
    dsimp only
    rw [Std.Legacy.Range.forIn_eq_forIn_range', hstart, hsize, hstep,
      List.forIn_pure_yield_eq_foldl]
    simp only [pure_bind]
    have h2 := link_foldl_eq (faults st).cb.fixupData.read
      (linkDest st.targets.numSlots labels s'.targetOffs) s'.cb.bytes.size
      (List.range' 0 (faults st).cb.fixupData.size 1) s'.cb.bytes rfl
    rw [range'_map_read] at h2
    exact h2

#trjitt_verify_axioms finish_eq


/-! ## `EmitState` bookkeeping used by the link pass -/

theorem natToUInt32_toNat {n : Nat} (hn : n < 2 ^ 32) : n.toUInt32.toNat = n := by
  simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hn]

theorem arr_get!_set!_self' (a : Array UInt32) {i : Nat} (x : UInt32) (hi : i < a.size) :
    (a.set! i x)[i]! = x := by
  rw [Array.set!_eq_setIfInBounds, getElem!_pos _ i (by simp [hi]), Array.getElem_setIfInBounds_self]

theorem arr_get!_set!_ne' (a : Array UInt32) {i j : Nat} (x : UInt32) (hne : i ≠ j) :
    (a.set! i x)[j]! = a[j]! := by
  rw [Array.set!_eq_setIfInBounds]
  by_cases hj : j < a.size
  · rw [getElem!_pos _ j (by simp [hj]), Array.getElem_setIfInBounds_ne hj hne, ← getElem!_pos a j hj]
  · rw [getElem!_neg _ j (by simp [hj]), getElem!_neg _ j hj]

@[simp] theorem withCb_cb (st : EmitState) (f : CodeBuf → CodeBuf) : (st.withCb f).cb = f st.cb := by
  cases st; rfl

@[simp] theorem withCb_targets (st : EmitState) (f : CodeBuf → CodeBuf) :
    (st.withCb f).targets = st.targets := by
  cases st; rfl

@[simp] theorem withCb_targetOffs (st : EmitState) (f : CodeBuf → CodeBuf) :
    (st.withCb f).targetOffs = st.targetOffs := by
  cases st; rfl

@[simp] theorem setTargetOff_cb (st : EmitState) (tid : UInt32) (off : Nat) :
    (st.setTargetOff tid off).cb = st.cb := by
  rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
  unfold EmitState.setTargetOff
  dsimp only
  split <;> rfl

@[simp] theorem setTargetOff_targets (st : EmitState) (tid : UInt32) (off : Nat) :
    (st.setTargetOff tid off).targets = st.targets := by
  rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
  unfold EmitState.setTargetOff
  dsimp only
  split <;> rfl

/-- Target ids of a function fragment: `[0, numSlots)` are block labels (kept in the `labels`
    map, never in `targetOffs`), and id `numSlots + k` is entry `k` of `targetOffs`. -/
def LazyTargets (t : FixedTargets) : Prop :=
  t.skip = t.numSlots ∧ t.firstPC = 0 ∧ t.lastPC = 0

theorem lazyTargets_initial (n : Nat) : LazyTargets (initial n).targets := ⟨rfl, rfl, rfl⟩

theorem setTargetOff_targetOffs (st : EmitState) (tid : UInt32) (off : Nat)
    (ht : LazyTargets st.targets) (hge : st.targets.numSlots ≤ tid.toNat) :
    (st.setTargetOff tid off).targetOffs =
      st.targetOffs.set! (tid.toNat - st.targets.numSlots) off.toUInt32 := by
  obtain ⟨hskip, hfirst, hlast⟩ := ht
  have hidx := privateLabel_index st.targets (tid.toNat - st.targets.numSlots)
    (by omega) (by omega)
  rw [hskip, Nat.sub_add_cancel hge] at hidx
  rcases st with ⟨⟨targets, targetOffs, _, _, _, _, _, _, _, _⟩, _⟩
  unfold EmitState.setTargetOff
  dsimp only at hidx ⊢
  rw [hidx]
  split
  · rfl
  · rename_i hlt
    rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_lt hlt)]

@[simp] theorem markTargetHere_cb (st : EmitState) (tid : UInt32) :
    (st.markTargetHere tid).cb = st.cb := setTargetOff_cb st tid _

@[simp] theorem markTargetHere_targets (st : EmitState) (tid : UInt32) :
    (st.markTargetHere tid).targets = st.targets := setTargetOff_targets st tid _

theorem markTargetHere_targetOffs (st : EmitState) (tid : UInt32)
    (ht : LazyTargets st.targets) (hge : st.targets.numSlots ≤ tid.toNat) :
    (st.markTargetHere tid).targetOffs =
      st.targetOffs.set! (tid.toNat - st.targets.numSlots) st.cb.bytes.size.toUInt32 :=
  setTargetOff_targetOffs st tid _ ht hge

/-! ## The veneer -/

/-- `FF 25 00000000` then the absolute 64-bit target, little-endian. -/
def veneerBytes (addr : UInt64) : List UInt8 :=
  ([0xff, 0x25] : List UInt8) ++ CodeBuf.u32LEBytes 0 ++ CodeBuf.u32LEBytes addr.toUInt32 ++
    CodeBuf.u32LEBytes (addr >>> 32).toUInt32

theorem veneerBytes_length (addr : UInt64) : (veneerBytes addr).length = 14 := rfl

theorem veneerCode_bytes (b : CodeBuf) (addr : UInt64) :
    (veneerCode b addr).bytes = CodeBuf.pushBytes b.bytes (veneerBytes addr) := by
  rcases b with ⟨bytes, pcs, fx⟩
  simp [veneerCode, CodeBuf.emitU8, CodeBuf.emitU32LE, CodeBuf.appendWord_eq_pushWord,
    CodeBuf.pushWord, CodeBuf.pushBytes, veneerBytes, CodeBuf.u32LEBytes]

theorem veneerCode_fixups (b : CodeBuf) (addr : UInt64) : (veneerCode b addr).fixups = b.fixups := by
  rcases b with ⟨bytes, pcs, fx⟩; rfl

theorem veneerCode_extends (b : CodeBuf) (addr : UInt64) : CodeBufExtends b (veneerCode b addr) :=
  ((((CodeBufExtends.emitU8 b _).trans (CodeBufExtends.emitU8 _ _)).trans
    (CodeBufExtends.emitU32LE _ _)).trans (CodeBufExtends.emitU32LE _ _)).trans
    (CodeBufExtends.emitU32LE _ _)

theorem veneerCode_sliceAt (b : CodeBuf) (addr : UInt64) :
    CodeBuf.SliceAt (veneerCode b addr).bytes b.bytes.size (veneerBytes addr) := by
  rw [veneerCode_bytes]; exact CodeBuf.sliceAt_pushBytes _ _

/-! ## What one iteration of the veneer pass does -/

section VeneerPass

variable (N : Nat) (labels : Std.HashMap Nat UInt32) (base dst : UInt64) (helpers : Array UInt32)

/-- Either nothing changes, or helper `k = id - N < 32` was unbound and is bound now: to the
    helper itself when near, to a fresh local veneer when far. -/
theorem veneerStep_cases {s s1 : EmitState} {f : Fixup}
    (h : veneerStep N labels base dst helpers s f = some s1) :
    s1 = s ∨
    (N ≤ f.2.1.toNat ∧ f.2.1.toNat - N < 32 ∧ s.targetOffs[f.2.1.toNat - N]! = 0 ∧
      helpers[f.2.1.toNat - N]! ≠ 0 ∧
      ((nearHelper base dst helpers[f.2.1.toNat - N]! = true ∧
          s1 = s.setTargetOff f.2.1
            (base + helpers[f.2.1.toNat - N]!.toUInt64 - dst).toUInt32.toNat) ∨
       (nearHelper base dst helpers[f.2.1.toNat - N]! = false ∧
          s1 = (s.markTargetHere f.2.1).withCb fun b =>
            veneerCode b (base + helpers[f.2.1.toNat - N]!.toUInt64)))) := by
  unfold veneerStep at h
  by_cases h1 : f.2.1.toNat < N
  · simp only [h1, ↓reduceIte] at h
    split at h
    · cases h
    · exact Or.inl (Option.some.inj h).symm
  · simp only [h1, ↓reduceIte] at h
    by_cases h3 : (decide (f.2.1.toNat - N < 32) && s.targetOffs[f.2.1.toNat - N]! == 0) = true
    · simp only [h3, ↓reduceIte] at h
      have h3' := h3
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h3'
      by_cases h4 : (helpers[f.2.1.toNat - N]! == 0) = true
      · simp only [h4, ↓reduceIte] at h; cases h
      · simp only [h4, ↓reduceIte] at h
        have h4' : helpers[f.2.1.toNat - N]! ≠ 0 := fun he => h4 (by rw [he]; rfl)
        refine Or.inr ⟨Nat.le_of_not_lt h1, h3'.1, h3'.2, h4', ?_⟩
        cases h5 : nearHelper base dst helpers[f.2.1.toNat - N]! with
        | true =>
          rw [h5] at h
          exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
        | false =>
          rw [h5] at h
          exact Or.inr ⟨rfl, (Option.some.inj h).symm⟩
    · simp only [h3, ↓reduceIte] at h
      exact Or.inl (Option.some.inj h).symm

theorem veneerStep_label {s s1 : EmitState} {f : Fixup}
    (h : veneerStep N labels base dst helpers s f = some s1) (hlt : f.2.1.toNat < N) :
    labels.contains f.2.1.toNat = true := by
  unfold veneerStep at h
  simp only [hlt, ↓reduceIte] at h
  split at h
  · cases h
  · rename_i hc
    simpa using hc

/-- A fixup whose helper slot is still unbound binds it. -/
theorem veneerStep_binds {s s1 : EmitState} {f : Fixup}
    (h : veneerStep N labels base dst helpers s f = some s1)
    (hge : N ≤ f.2.1.toNat) (hk : f.2.1.toNat - N < 32) (hz : s.targetOffs[f.2.1.toNat - N]! = 0) :
    helpers[f.2.1.toNat - N]! ≠ 0 ∧
    ((nearHelper base dst helpers[f.2.1.toNat - N]! = true ∧
        s1 = s.setTargetOff f.2.1
          (base + helpers[f.2.1.toNat - N]!.toUInt64 - dst).toUInt32.toNat) ∨
     (nearHelper base dst helpers[f.2.1.toNat - N]! = false ∧
        s1 = (s.markTargetHere f.2.1).withCb fun b =>
          veneerCode b (base + helpers[f.2.1.toNat - N]!.toUInt64))) := by
  unfold veneerStep at h
  have h1 : ¬ f.2.1.toNat < N := Nat.not_lt.mpr hge
  have h3 : (decide (f.2.1.toNat - N < 32) && s.targetOffs[f.2.1.toNat - N]! == 0) = true := by
    simp [hk, hz]
  simp only [h1, ↓reduceIte, h3] at h
  by_cases h4 : (helpers[f.2.1.toNat - N]! == 0) = true
  · simp only [h4, ↓reduceIte] at h; cases h
  · simp only [h4, ↓reduceIte] at h
    refine ⟨fun he => h4 (by rw [he]; rfl), ?_⟩
    cases h5 : nearHelper base dst helpers[f.2.1.toNat - N]! with
    | true => rw [h5] at h; exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
    | false => rw [h5] at h; exact Or.inr ⟨rfl, (Option.some.inj h).symm⟩

theorem veneerStep_targets {s s1 : EmitState} {f : Fixup}
    (h : veneerStep N labels base dst helpers s f = some s1) : s1.targets = s.targets := by
  rcases veneerStep_cases N labels base dst helpers h with rfl | ⟨_, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
  · rfl
  · simp
  · simp

theorem veneerStep_extends {s s1 : EmitState} {f : Fixup}
    (h : veneerStep N labels base dst helpers s f = some s1) :
    CodeBufExtends s.cb s1.cb ∧ s1.cb.fixups = s.cb.fixups := by
  rcases veneerStep_cases N labels base dst helpers h with rfl | ⟨_, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
  · exact ⟨CodeBufExtends.refl _, rfl⟩
  · rw [setTargetOff_cb]; exact ⟨CodeBufExtends.refl _, rfl⟩
  · rw [withCb_cb, markTargetHere_cb]
    exact ⟨veneerCode_extends _ _, veneerCode_fixups _ _⟩

/-- Entries of `targetOffs` other than the fixup's own unbound helper slot are untouched. -/
theorem veneerStep_targetOffs_frame {s s1 : EmitState} {f : Fixup} (ht : LazyTargets s.targets)
    (hN : s.targets.numSlots = N)
    (h : veneerStep N labels base dst helpers s f = some s1) (j : Nat)
    (hj : 32 ≤ j ∨ s.targetOffs[j]! ≠ 0 ∨ j ≠ f.2.1.toNat - N ∨ f.2.1.toNat < N) :
    s1.targetOffs[j]! = s.targetOffs[j]! := by
  rcases veneerStep_cases N labels base dst helpers h with rfl | ⟨hge, hk, hz, _, hcase⟩
  · rfl
  · have hne : f.2.1.toNat - N ≠ j := by
      rcases hj with hj | hj | hj | hj
      · omega
      · intro he; rw [he] at hz; exact hj hz
      · exact fun he => hj he.symm
      · omega
    rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rw [setTargetOff_targetOffs s _ _ ht (by rw [hN]; exact hge), hN]
      exact arr_get!_set!_ne' _ _ hne
    · rw [withCb_targetOffs, markTargetHere_targetOffs s _ ht (by rw [hN]; exact hge), hN]
      exact arr_get!_set!_ne' _ _ hne

theorem veneerStep_targetOffs_size {s s1 : EmitState} {f : Fixup} (ht : LazyTargets s.targets)
    (hN : s.targets.numSlots = N)
    (h : veneerStep N labels base dst helpers s f = some s1) :
    s1.targetOffs.size = s.targetOffs.size := by
  rcases veneerStep_cases N labels base dst helpers h with rfl | ⟨hge, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
  · rfl
  · rw [setTargetOff_targetOffs s _ _ ht (by rw [hN]; exact hge)]; simp
  · rw [withCb_targetOffs, markTargetHere_targetOffs s _ ht (by rw [hN]; exact hge)]; simp

end VeneerPass


/-! ## The whole veneer pass -/

/-- Helper slot `k` is bound the way the link fold needs it: either to the helper's own
    displacement from `dst` (near), or to a local veneer, at or past byte `lo`, that jumps to
    the helper (far). -/
def HelperBound (base dst : UInt64) (helpers : Array UInt32) (lo k : Nat) (s : EmitState) : Prop :=
  helpers[k]! ≠ 0 ∧
  if nearHelper base dst helpers[k]! = true then
    s.targetOffs[k]! = (base + helpers[k]!.toUInt64 - dst).toUInt32
  else
    s.targetOffs[k]! ≠ 0 ∧ lo ≤ s.targetOffs[k]!.toNat ∧
    CodeBuf.SliceAt s.cb.bytes s.targetOffs[k]!.toNat (veneerBytes (base + helpers[k]!.toUInt64))

section VeneerPassWhole

variable (N : Nat) (labels : Std.HashMap Nat UInt32) (base dst : UInt64) (helpers : Array UInt32)

theorem veneerPass_frame : ∀ (fs : List Fixup) (s s' : EmitState),
    veneerPass N labels base dst helpers fs s = some s' →
    s'.targets = s.targets ∧ CodeBufExtends s.cb s'.cb ∧ s'.cb.fixups = s.cb.fixups
  | [], s, s', h => by
    cases (Option.some.inj h); exact ⟨rfl, CodeBufExtends.refl _, rfl⟩
  | f :: fs, s, s', h => by
    unfold veneerPass at h
    cases hs : veneerStep N labels base dst helpers s f with
    | none => rw [hs] at h; cases h
    | some s1 =>
      rw [hs] at h
      obtain ⟨ht, he, hf⟩ := veneerPass_frame fs s1 s' h
      have h1 := veneerStep_extends N labels base dst helpers hs
      exact ⟨ht.trans (veneerStep_targets N labels base dst helpers hs), h1.1.trans he,
        hf.trans h1.2⟩

/-- Bound targets (`k ≥ 32`, or already nonzero) keep their offset through the pass. -/
theorem veneerPass_targetOffs : ∀ (fs : List Fixup) (s s' : EmitState),
    LazyTargets s.targets → s.targets.numSlots = N →
    veneerPass N labels base dst helpers fs s = some s' →
    s'.targetOffs.size = s.targetOffs.size ∧
    ∀ j, (32 ≤ j ∨ s.targetOffs[j]! ≠ 0) → s'.targetOffs[j]! = s.targetOffs[j]!
  | [], s, s', _, _, h => by
    cases (Option.some.inj h); exact ⟨rfl, fun _ _ => rfl⟩
  | f :: fs, s, s', ht, hN, h => by
    unfold veneerPass at h
    cases hs : veneerStep N labels base dst helpers s f with
    | none => rw [hs] at h; cases h
    | some s1 =>
      rw [hs] at h
      have htg := veneerStep_targets N labels base dst helpers hs
      obtain ⟨hsz, hfr⟩ := veneerPass_targetOffs fs s1 s' (by rw [htg]; exact ht)
        (by rw [htg]; exact hN) h
      refine ⟨hsz.trans (veneerStep_targetOffs_size N labels base dst helpers ht hN hs),
        fun j hj => ?_⟩
      have h1 : s1.targetOffs[j]! = s.targetOffs[j]! :=
        veneerStep_targetOffs_frame N labels base dst helpers ht hN hs j
          (hj.elim Or.inl (fun h => Or.inr (Or.inl h)))
      rw [hfr j (by rw [h1]; exact hj), h1]

/-- A pass that did not refuse saw a label for every intra-function fixup. -/
theorem veneerPass_labels : ∀ (fs : List Fixup) (s s' : EmitState),
    veneerPass N labels base dst helpers fs s = some s' →
    ∀ f ∈ fs, f.2.1.toNat < N → labels.contains f.2.1.toNat = true
  | [], _, _, _, f, hf, _ => by cases hf
  | g :: fs, s, s', h, f, hf, hlt => by
    unfold veneerPass at h
    cases hs : veneerStep N labels base dst helpers s g with
    | none => rw [hs] at h; cases h
    | some s1 =>
      rw [hs] at h
      rcases List.mem_cons.mp hf with rfl | hf'
      · exact veneerStep_label N labels base dst helpers hs hlt
      · exact veneerPass_labels fs s1 s' h f hf' hlt

theorem veneerStep_helperBound_preserved {s s1 : EmitState} {f : Fixup} {lo k : Nat}
    (ht : LazyTargets s.targets) (hN : s.targets.numSlots = N)
    (h : veneerStep N labels base dst helpers s f = some s1)
    (hb : HelperBound base dst helpers lo k s) : HelperBound base dst helpers lo k s1 := by
  rcases veneerStep_cases N labels base dst helpers h with rfl | ⟨hge, hk, hz, hnz, hcase⟩
  · exact hb
  · by_cases hkk : f.2.1.toNat - N = k
    · subst hkk
      obtain ⟨_, hif⟩ := hb
      rcases hcase with ⟨hnear, rfl⟩ | ⟨hfar, rfl⟩
      · rw [ite_eq_left hnear] at hif
        refine ⟨hnz, ?_⟩
        rw [ite_eq_left hnear, setTargetOff_targetOffs s _ _ ht (by rw [hN]; exact hge), hN]
        by_cases hsz : f.2.1.toNat - N < s.targetOffs.size
        · rw [arr_get!_set!_self' _ _ hsz]
          exact UInt32.ofNat_toNat
        · rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_lt hsz)]
          exact hif
      · rw [ite_eq_right (by rw [hfar]; exact Bool.false_ne_true)] at hif
        exact absurd hz hif.1
    · have hoff : s1.targetOffs[k]! = s.targetOffs[k]! :=
        veneerStep_targetOffs_frame N labels base dst helpers ht hN h k
          (Or.inr (Or.inr (Or.inl (fun he => hkk he.symm))))
      have hext := (veneerStep_extends N labels base dst helpers h).1
      obtain ⟨hnzk, hif⟩ := hb
      refine ⟨hnzk, ?_⟩
      by_cases hnear : nearHelper base dst helpers[k]! = true
      · rw [ite_eq_left hnear] at hif ⊢; rw [hoff]; exact hif
      · rw [ite_eq_right hnear] at hif ⊢
        rw [hoff]
        exact ⟨hif.1, hif.2.1, CodeBuf.sliceAt_mono hext.bytesPrefix hif.2.2⟩

theorem veneerStep_helperBound_new {s s1 : EmitState} {f : Fixup} {lo : Nat}
    (hlo : lo ≤ s.cb.bytes.size)
    (ht : LazyTargets s.targets) (hN : s.targets.numSlots = N)
    (h : veneerStep N labels base dst helpers s f = some s1)
    (hge : N ≤ f.2.1.toNat) (hk : f.2.1.toNat - N < 32) (hz : s.targetOffs[f.2.1.toNat - N]! = 0)
    (hsz : f.2.1.toNat - N < s.targetOffs.size)
    (hpos : 0 < s.cb.bytes.size) (hlt : s.cb.bytes.size < 2 ^ 32) :
    HelperBound base dst helpers lo (f.2.1.toNat - N) s1 := by
  obtain ⟨hnz, ⟨hnear, rfl⟩ | ⟨hfar, rfl⟩⟩ := veneerStep_binds N labels base dst helpers h hge hk hz
  · refine ⟨hnz, ?_⟩
    rw [ite_eq_left hnear, setTargetOff_targetOffs s _ _ ht (by rw [hN]; exact hge), hN,
      arr_get!_set!_self' _ _ hsz]
    exact UInt32.ofNat_toNat
  · refine ⟨hnz, ?_⟩
    rw [ite_eq_right (by rw [hfar]; exact Bool.false_ne_true), withCb_targetOffs,
      markTargetHere_targetOffs s _ ht (by rw [hN]; exact hge), hN, arr_get!_set!_self' _ _ hsz,
      withCb_cb, markTargetHere_cb, natToUInt32_toNat hlt]
    refine ⟨fun he => ?_, hlo, veneerCode_sliceAt _ _⟩
    have := congrArg UInt32.toNat he
    rw [natToUInt32_toNat hlt] at this
    exact absurd this (Nat.pos_iff_ne_zero.mp hpos)

theorem veneerPass_helperBound_preserved {lo k : Nat} : ∀ (fs : List Fixup) (s s' : EmitState),
    LazyTargets s.targets → s.targets.numSlots = N →
    veneerPass N labels base dst helpers fs s = some s' →
    HelperBound base dst helpers lo k s → HelperBound base dst helpers lo k s'
  | [], s, s', _, _, h, hb => by cases (Option.some.inj h); exact hb
  | f :: fs, s, s', ht, hN, h, hb => by
    unfold veneerPass at h
    cases hs : veneerStep N labels base dst helpers s f with
    | none => rw [hs] at h; cases h
    | some s1 =>
      rw [hs] at h
      have htg := veneerStep_targets N labels base dst helpers hs
      exact veneerPass_helperBound_preserved fs s1 s' (by rw [htg]; exact ht) (by rw [htg]; exact hN) h
        (veneerStep_helperBound_preserved N labels base dst helpers ht hN hs hb)

/-- **Every helper a fixup of the fragment refers to ends the pass bound.** -/
theorem veneerPass_helperBound {lo : Nat} : ∀ (fs : List Fixup) (s s' : EmitState),
    LazyTargets s.targets → s.targets.numSlots = N →
    veneerPass N labels base dst helpers fs s = some s' →
    s'.cb.bytes.size < 2 ^ 32 → 0 < s.cb.bytes.size → lo ≤ s.cb.bytes.size →
    ∀ f ∈ fs, N ≤ f.2.1.toNat → f.2.1.toNat - N < 32 → f.2.1.toNat - N < s.targetOffs.size →
      (s.targetOffs[f.2.1.toNat - N]! = 0 ∨ HelperBound base dst helpers lo (f.2.1.toNat - N) s) →
      HelperBound base dst helpers lo (f.2.1.toNat - N) s'
  | [], _, _, _, _, _, _, _, _, f, hf, _, _, _, _ => by cases hf
  | g :: fs, s, s', ht, hN, h, hfin, hpos, hlo, f, hf, hge, hk, hsz, hdisj => by
    unfold veneerPass at h
    cases hs : veneerStep N labels base dst helpers s g with
    | none => rw [hs] at h; cases h
    | some s1 =>
      rw [hs] at h
      have htg := veneerStep_targets N labels base dst helpers hs
      have ht1 : LazyTargets s1.targets := by rw [htg]; exact ht
      have hN1 : s1.targets.numSlots = N := by rw [htg]; exact hN
      have hext1 := (veneerStep_extends N labels base dst helpers hs).1
      have hext2 := (veneerPass_frame N labels base dst helpers fs s1 s' h).2.1
      have hsize1 : s.cb.bytes.size ≤ s1.cb.bytes.size := hext1.bytesPrefix.1
      have hsize2 : s1.cb.bytes.size ≤ s'.cb.bytes.size := hext2.bytesPrefix.1
      have hszs : s1.targetOffs.size = s.targetOffs.size :=
        veneerStep_targetOffs_size N labels base dst helpers ht hN hs
      -- the state after `g`
      have hbind : (N ≤ g.2.1.toNat ∧ g.2.1.toNat - N = f.2.1.toNat - N) →
          HelperBound base dst helpers lo (f.2.1.toNat - N) s1 := by
        rintro ⟨hgeg, hkeq⟩
        rcases hdisj with hz | hb
        · have := veneerStep_helperBound_new N labels base dst helpers hlo ht hN hs hgeg
            (by rw [hkeq]; exact hk) (by rw [hkeq]; exact hz) (by rw [hkeq]; exact hsz) hpos
            (by omega)
          rwa [hkeq] at this
        · exact veneerStep_helperBound_preserved N labels base dst helpers ht hN hs hb
      have hdisj1 : s1.targetOffs[f.2.1.toNat - N]! = 0 ∨
          HelperBound base dst helpers lo (f.2.1.toNat - N) s1 := by
        by_cases hsame : N ≤ g.2.1.toNat ∧ g.2.1.toNat - N = f.2.1.toNat - N
        · exact Or.inr (hbind hsame)
        · rcases hdisj with hz | hb
          · left
            rw [veneerStep_targetOffs_frame N labels base dst helpers ht hN hs (f.2.1.toNat - N)
              (by
                by_cases hgl : g.2.1.toNat < N
                · exact Or.inr (Or.inr (Or.inr hgl))
                · exact Or.inr (Or.inr (Or.inl (fun he => hsame ⟨Nat.le_of_not_lt hgl, he.symm⟩))))]
            exact hz
          · exact Or.inr (veneerStep_helperBound_preserved N labels base dst helpers ht hN hs hb)
      rcases List.mem_cons.mp hf with rfl | hf'
      · exact veneerPass_helperBound_preserved N labels base dst helpers fs s1 s' ht1 hN1 h
          (hbind ⟨hge, rfl⟩)
      · exact veneerPass_helperBound fs s1 s' ht1 hN1 h hfin (by omega) (by omega) f hf' hge hk
          (by rw [hszs]; exact hsz) hdisj1

/-- The pass refuses only for a missing label or a missing helper. -/
theorem veneerPass_isSome : ∀ (fs : List Fixup) (s : EmitState),
    (∀ f ∈ fs, f.2.1.toNat < N → labels.contains f.2.1.toNat = true) →
    (∀ f ∈ fs, N ≤ f.2.1.toNat → f.2.1.toNat - N < 32 → helpers[f.2.1.toNat - N]! ≠ 0) →
    ∃ s', veneerPass N labels base dst helpers fs s = some s'
  | [], s, _, _ => ⟨s, rfl⟩
  | f :: fs, s, hl, hh => by
    have hstep : ∃ s1, veneerStep N labels base dst helpers s f = some s1 := by
      unfold veneerStep
      by_cases h1 : f.2.1.toNat < N
      · have := hl f (List.mem_cons_self ..) h1
        simp [h1, this]
      · simp only [h1, ↓reduceIte]
        by_cases h3 : (decide (f.2.1.toNat - N < 32) && s.targetOffs[f.2.1.toNat - N]! == 0) = true
        · have h3' := h3
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h3'
          have hne := hh f (List.mem_cons_self ..) (Nat.le_of_not_lt h1) h3'.1
          have h4 : (helpers[f.2.1.toNat - N]! == 0) = false := by simpa using hne
          simp only [h3, ↓reduceIte, h4, Bool.false_eq_true]
          split <;> exact ⟨_, rfl⟩
        · simp only [h3, ↓reduceIte]; exact ⟨_, rfl⟩
    obtain ⟨s1, hs1⟩ := hstep
    obtain ⟨s', hs'⟩ := veneerPass_isSome fs s1
      (fun g hg => hl g (List.mem_cons_of_mem _ hg)) (fun g hg => hh g (List.mem_cons_of_mem _ hg))
    exact ⟨s', by unfold veneerPass; rw [hs1]; exact hs'⟩

end VeneerPassWhole

/-! ## `finish`: size, pure spans, patched fields -/

/-- `finish` did not refuse; `s'` is the state after its veneer pass. -/
def FinishLinked (st : EmitState) (labels : Std.HashMap Nat UInt32) (base dst : UInt64)
    (helpers : Array UInt32) (s' : EmitState) : Prop :=
  veneerPass st.targets.numSlots labels base dst helpers (faults st).cb.fixups.toList (faults st) =
    some s'

section Finish

variable {st : EmitState} {labels : Std.HashMap Nat UInt32} {base dst : UInt64}
  {helpers : Array UInt32} {s' : EmitState}

theorem finish_of_linked (hl : FinishLinked st labels base dst helpers s') :
    finish st labels base dst helpers =
      foldFixupsU32 (linkResolver st.targets.numSlots labels s'.targetOffs s'.cb.bytes.size)
        s'.cb.bytes (faults st).cb.fixups.toList := by
  rw [finish_eq]; unfold FinishLinked at hl; rw [hl]

theorem finish_refused
    (h : veneerPass st.targets.numSlots labels base dst helpers (faults st).cb.fixups.toList
      (faults st) = none) :
    finish st labels base dst helpers = ByteArray.empty := by
  rw [finish_eq, h]

theorem finish_size (hl : FinishLinked st labels base dst helpers s') :
    (finish st labels base dst helpers).size = s'.cb.bytes.size := by
  rw [finish_of_linked hl, foldFixupsU32_size]

theorem FinishLinked.extends (hl : FinishLinked st labels base dst helpers s') :
    CodeBufExtends (faults st).cb s'.cb :=
  (veneerPass_frame _ labels base dst helpers _ _ _ hl).2.1

/-- Every fixup-free span emitted before the link pass is in the linked image verbatim. -/
theorem finish_sliceAt_of_pure_span (hl : FinishLinked st labels base dst helpers s')
    {b₀ b₁ : CodeBuf} (hwf0 : CodeBufFixupsWf b₀) (hfix : b₁.fixups = b₀.fixups)
    (hext : CodeBufExtends b₁ (faults st).cb) {off : Nat} {slice : List UInt8}
    (hlo : b₀.bytes.size ≤ off) (hs : CodeBuf.SliceAt b₁.bytes off slice) :
    CodeBuf.SliceAt (finish st labels base dst helpers) off slice := by
  rw [finish_of_linked hl]
  exact foldFixupsU32_sliceAt_disjoint _ _ _ off slice
    (CodeBuf.sliceAt_mono (hext.trans hl.extends).bytesPrefix hs)
    (hext.fixups_disjoint_pure_span hwf0 hfix hlo hs.1)

/-- The veneers appended by the pass are in the linked image verbatim. -/
theorem finish_sliceAt_appended (hl : FinishLinked st labels base dst helpers s')
    (hwf : CodeBufFixupsWf (faults st).cb) {off : Nat} {slice : List UInt8}
    (hlo : (faults st).cb.bytes.size ≤ off) (hs : CodeBuf.SliceAt s'.cb.bytes off slice) :
    CodeBuf.SliceAt (finish st labels base dst helpers) off slice := by
  rw [finish_of_linked hl]
  refine foldFixupsU32_sliceAt_disjoint _ _ _ off slice hs (fun f hf => Or.inr ?_)
  exact Nat.le_trans (hwf.inBounds f hf) hlo

/-- Each rel32 field holds `dest - pos - 4` (in `UInt32`), `dest` being the label offset of an
    intra-function target or the bound offset of any other target. -/
theorem finish_sliceAt_hit (hl : FinishLinked st labels base dst helpers s')
    (hwf : CodeBufFixupsWf (faults st).cb) {f : Fixup}
    (hmem : f ∈ (faults st).cb.fixups.toList) :
    CodeBuf.SliceAt (finish st labels base dst helpers) f.1.toNat
      (CodeBuf.u32LEBytes (linkDest st.targets.numSlots labels s'.targetOffs f - f.1 - 4)) := by
  rw [finish_of_linked hl]
  have hb : f.1.toNat + 4 ≤ s'.cb.bytes.size :=
    Nat.le_trans (hwf.inBounds f hmem) hl.extends.bytesPrefix.1
  exact foldFixupsU32_sliceAt_hit _ _ _ f _ hwf.toDisjoint hmem hb
    (by unfold linkResolver; rw [ite_eq_left hb])

theorem finish_readU32LE_hit (hl : FinishLinked st labels base dst helpers s')
    (hwf : CodeBufFixupsWf (faults st).cb) {f : Fixup}
    (hmem : f ∈ (faults st).cb.fixups.toList) :
    Sbpf.readU32LE (finish st labels base dst helpers) f.1.toNat =
      linkDest st.targets.numSlots labels s'.targetOffs f - f.1 - 4 :=
  CodeBuf.readU32LE_of_sliceAt (finish_sliceAt_hit hl hwf hmem)

/-- The complete linked instruction `opcode ++ rel32` of a fixup emitted as
    `b₁.emitRel32Fixup tgtId kind` right after the opcode bytes `[b₀ → b₁]`. -/
theorem finish_sliceAt_opcode_plus_rel32 (hl : FinishLinked st labels base dst helpers s')
    (hwf : CodeBufFixupsWf (faults st).cb)
    {b₀ b₁ : CodeBuf} {tgtId : UInt32} {kind : UInt8} {opcBytes : List UInt8}
    (hwf0 : CodeBufFixupsWf b₀) (hfix1 : b₁.fixups = b₀.fixups)
    (hsz1 : b₁.bytes.size = b₀.bytes.size + opcBytes.length)
    (hsOpc : CodeBuf.SliceAt b₁.bytes b₀.bytes.size opcBytes)
    (hsize1 : b₁.bytes.size < 2 ^ 32)
    (hext2 : CodeBufExtends (b₁.emitRel32Fixup tgtId kind) (faults st).cb) :
    CodeBuf.SliceAt (finish st labels base dst helpers) b₀.bytes.size
      (opcBytes ++ CodeBuf.u32LEBytes
        (linkDest st.targets.numSlots labels s'.targetOffs (b₁.bytes.size.toUInt32, tgtId, kind) -
          b₁.bytes.size.toUInt32 - 4)) := by
  have hext1 : CodeBufExtends b₁ (faults st).cb :=
    (CodeBufExtends.emitRel32Fixup b₁ tgtId kind hsize1).trans hext2
  have hsOpcFinal := finish_sliceAt_of_pure_span hl hwf0 hfix1 hext1 (Nat.le_refl _) hsOpc
  have hmem2 : (b₁.bytes.size.toUInt32, tgtId, kind) ∈ (b₁.emitRel32Fixup tgtId kind).fixups.toList := by
    simp [CodeBuf.emitRel32Fixup, CodeBuf.emitU32LE]
  have hsDisp := finish_sliceAt_hit hl hwf (hext2.mem_fixups hmem2)
  have hpo : b₁.bytes.size.toUInt32.toNat = b₁.bytes.size := natToUInt32_toNat hsize1
  rw [hpo] at hsDisp
  exact sliceAt_append hsOpcFinal (by rw [← hsz1]; exact hsDisp)

end Finish

#trjitt_verify_axioms veneerPass_helperBound
#trjitt_verify_axioms veneerPass_isSome
#trjitt_verify_axioms finish_sliceAt_of_pure_span
#trjitt_verify_axioms finish_sliceAt_hit
#trjitt_verify_axioms finish_sliceAt_opcode_plus_rel32


/-! ## rel32 arithmetic of the link fold -/

open ZellicX86 Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.X64Step Trjitt.Backend.IndexedWinGuard

theorem le32_map_byteToU8 (v : UInt32) : (le32 v).map byteToU8 = CodeBuf.u32LEBytes v := by
  unfold le32 CodeBuf.u32LEBytes
  simp only [List.map_cons, List.map_nil]
  have hb : ∀ k : Nat, k < 32 → byteToU8 (BitVec.ofNat 8 (v.toNat >>> k)) =
      (v >>> k.toUInt32).toUInt8 := by
    intro k hk; unfold byteToU8; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 8 (v.toNat >>> k)).toNat = (v >>> k.toUInt32).toUInt8.toNat
    simp only [BitVec.toNat_ofNat, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight,
               natToUInt32_toNat (by omega : k < 2 ^ 32), Nat.mod_eq_of_lt hk]
  have h0 : byteToU8 (BitVec.ofNat 8 v.toNat) = v.toUInt8 := by
    simpa using hb 0 (by omega)
  rw [h0, hb 8 (by omega), hb 16 (by omega), hb 24 (by omega)]; rfl

theorem u32_word_toInt (w : UInt32) (e : Int) (hlo : -2147483648 ≤ e) (hhi : e < 2147483648)
    (hw : (w.toNat : Int) = e % 4294967296) : w.toBitVec.toInt = e := by
  rw [BitVec.toInt_eq_toNat_cond]
  have h1 : w.toBitVec.toNat = w.toNat := rfl
  have h2 := w.toNat_lt
  rw [h1]
  split <;> omega

theorem u32_sub_sub4_toNat (a b : UInt32) :
    (a - b - 4).toNat =
      (4294967296 - 4 + (4294967296 - b.toNat + a.toNat) % 4294967296) % 4294967296 := by
  rw [UInt32.toNat_sub, UInt32.toNat_sub]
  rfl

/-- **Intra-image rel32.** The word `tgt - pos - 4` that `finish` writes at byte `pos` makes the
    transfer whose instruction ends at `pos + 4` land on byte `tgt` of the same image, wherever
    the image is mapped, as long as both offsets are below 2 GiB. -/
theorem rel32_intra_target (base : Addr) (pos : Nat) (posU tgt : UInt32) (hposU : posU.toNat = pos)
    (hp : pos + 4 ≤ 2147483648) (ht : tgt.toNat < 2147483648) :
    Addr.add base (pos + 4) + (tgt - posU - 4).toBitVec.signExtend 64 = Addr.add base tgt.toNat := by
  have hw : (tgt - posU - 4).toBitVec.toInt = (tgt.toNat : Int) - ((pos + 4 : Nat) : Int) := by
    apply u32_word_toInt
    · omega
    · omega
    · rw [u32_sub_sub4_toNat]; omega
  have hsext : (tgt - posU - 4).toBitVec.signExtend 64 =
      BitVec.ofInt 64 ((tgt.toNat : Int) - ((pos + 4 : Nat) : Int)) := by
    rw [← hw]; rfl
  rw [hsext]
  simp only [Addr.add]
  have hsum : BitVec.ofNat 64 (pos + 4) + BitVec.ofInt 64 ((tgt.toNat : Int) - ((pos + 4 : Nat) : Int)) =
      BitVec.ofNat 64 tgt.toNat := by
    rw [← BitVec.ofInt_natCast (w := 64) (pos + 4), ← BitVec.ofInt_add]
    have : ((pos + 4 : Nat) : Int) + ((tgt.toNat : Int) - ((pos + 4 : Nat) : Int)) = (tgt.toNat : Int) := by
      omega
    rw [this, BitVec.ofInt_natCast]
  rw [BitVec.add_assoc, hsum]

/-- **Near-helper rel32.** With the fragment mapped at `dst` and the helper at absolute `addr`
    inside the `±0x70000000` window that `finish` tests, the word
    `(addr - dst).toUInt32 - pos - 4` lands exactly on `addr`, for any patch position in the
    first 256 MiB of the fragment. The window test itself excludes every `UInt64` wraparound. -/
theorem rel32_near_target (addr dst : UInt64) (pos : Nat) (posU : UInt32) (hposU : posU.toNat = pos)
    (h1 : addr + 0x70000000 ≥ dst) (h2 : addr < dst + 0x70000000)
    (hp : pos + 4 ≤ 268435456) :
    Addr.add dst.toBitVec (pos + 4) +
        ((addr - dst).toUInt32 - posU - 4).toBitVec.signExtend 64 = addr.toBitVec := by
  have ha := addr.toNat_lt
  have hd := dst.toNat_lt
  rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_add] at h1
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at h2
  have hc : (0x70000000 : UInt64).toNat = 1879048192 := rfl
  rw [hc] at h1 h2
  have hsub : (addr - dst).toUInt32.toNat =
      ((18446744073709551616 - dst.toNat + addr.toNat) % 18446744073709551616) % 4294967296 := by
    rw [UInt64.toNat_toUInt32, UInt64.toNat_sub]
  have hw : ((addr - dst).toUInt32 - posU - 4).toBitVec.toInt =
      (addr.toNat : Int) - (dst.toNat : Int) - ((pos + 4 : Nat) : Int) := by
    apply u32_word_toInt
    · omega
    · omega
    · rw [u32_sub_sub4_toNat, hsub]; omega
  have hsext : ((addr - dst).toUInt32 - posU - 4).toBitVec.signExtend 64 =
      BitVec.ofInt 64 ((addr.toNat : Int) - (dst.toNat : Int) - ((pos + 4 : Nat) : Int)) := by
    rw [← hw]; rfl
  rw [hsext]
  apply BitVec.eq_of_toNat_eq
  have hdn : dst.toBitVec.toNat = dst.toNat := rfl
  have han : addr.toBitVec.toNat = addr.toNat := rfl
  simp only [Addr.add, BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_ofNat, hdn, han]
  omega


/-! ## Linked transfers of a fragment -/

theorem jmpRel32_map_byteToU8 (w : UInt32) :
    (jmpRel32 (Int32.ofUInt32 w)).map byteToU8 = [0xE9] ++ CodeBuf.u32LEBytes w := by
  unfold jmpRel32 le32i
  rw [List.map_append, le32_map_byteToU8]
  rfl

theorem callRel32_map_byteToU8 (w : UInt32) :
    (callRel32 (Int32.ofUInt32 w)).map byteToU8 = [0xE8] ++ CodeBuf.u32LEBytes w := by
  unfold callRel32 le32i
  rw [List.map_append, le32_map_byteToU8]
  rfl

theorem jccRel32_map_byteToU8 (cc : X64Cond) (w : UInt32) :
    (jccRel32 cc (Int32.ofUInt32 w)).map byteToU8 =
      [0x0F, (0x80 + cc.code).toUInt8] ++ CodeBuf.u32LEBytes w := by
  unfold jccRel32 le32i
  rw [List.map_append, le32_map_byteToU8]
  rfl

theorem jmpResolved_of_slice {buf : ByteArray} {mbase : Addr} {feat : Features} {off : Nat}
    {w : UInt32} {tgt : Addr}
    (hs : CodeBuf.SliceAt buf off ([0xE9] ++ CodeBuf.u32LEBytes w))
    (htgt : Addr.add mbase (off + 5) + w.toBitVec.signExtend 64 = tgt)
    (hcan : Addr.canonical feat.la57 tgt = true) :
    X64JmpResolved buf mbase feat off tgt :=
  ⟨Int32.ofUInt32 w, by rw [jmpRel32_map_byteToU8]; exact hs, htgt, hcan⟩

theorem callResolved_of_slice {buf : ByteArray} {mbase : Addr} {feat : Features} {off : Nat}
    {w : UInt32} {tgt : Addr}
    (hs : CodeBuf.SliceAt buf off ([0xE8] ++ CodeBuf.u32LEBytes w))
    (htgt : Addr.add mbase (off + 5) + w.toBitVec.signExtend 64 = tgt)
    (hcan : Addr.canonical feat.la57 tgt = true) :
    X64CallResolved buf mbase feat off tgt :=
  ⟨Int32.ofUInt32 w, by rw [callRel32_map_byteToU8]; exact hs, htgt, hcan⟩

theorem jccResolved_of_slice {buf : ByteArray} {mbase : Addr} {feat : Features} {off : Nat}
    {cc : X64Cond} {w : UInt32} {missOff : Nat}
    (hs : CodeBuf.SliceAt buf off ([0x0F, (0x80 + cc.code).toUInt8] ++ CodeBuf.u32LEBytes w))
    (htgt : Addr.add mbase (off + 6) + w.toBitVec.signExtend 64 = Addr.add mbase missOff)
    (hcan : Addr.canonical feat.la57 (Addr.add mbase missOff) = true) :
    X64JccResolved buf mbase feat off 6 missOff cc :=
  Or.inl ⟨rfl, Int32.ofUInt32 w, by rw [jccRel32_map_byteToU8]; exact hs, htgt, hcan⟩

theorem emitU8_size (b : CodeBuf) (v : UInt8) : (b.emitU8 v).bytes.size = b.bytes.size + 1 := by
  rcases b with ⟨bytes, pcs, fx⟩; simp [CodeBuf.emitU8, ByteArray.size_push]

theorem emitU8_fixups (b : CodeBuf) (v : UInt8) : (b.emitU8 v).fixups = b.fixups := by
  rcases b with ⟨bytes, pcs, fx⟩; rfl

section FinishTransfers

variable {st : EmitState} {labels : Std.HashMap Nat UInt32} {base dst : UInt64}
  {helpers : Array UInt32} {s' : EmitState}

/-- A `JMP` emitted by `emitJmpFixup b id` is linked: it lands wherever its rel32 word says. -/
theorem finish_jmp_resolved (hl : FinishLinked st labels base dst helpers s')
    (hwf : CodeBufFixupsWf (faults st).cb) {b : CodeBuf} {id : UInt32}
    (hwfb : CodeBufFixupsWf b) (hsize : b.bytes.size + 1 < 2 ^ 32)
    (hext : CodeBufExtends (emitJmpFixup b id) (faults st).cb)
    {mbase : Addr} {feat : Features} {tgt : Addr}
    (hland : Addr.add mbase (b.bytes.size + 1 + 4) +
      (linkDestOf st.targets.numSlots labels s'.targetOffs id -
        (b.bytes.size + 1).toUInt32 - 4).toBitVec.signExtend 64 = tgt)
    (hcan : Addr.canonical feat.la57 tgt = true) :
    X64JmpResolved (finish st labels base dst helpers) mbase feat b.bytes.size tgt := by
  have h := finish_sliceAt_opcode_plus_rel32 hl hwf (b₀ := b) (b₁ := b.emitU8 0xE9) (tgtId := id)
    (kind := fixupKindRel32) (opcBytes := [0xE9]) hwfb (emitU8_fixups b _) (emitU8_size b _)
    (CodeBuf.sliceAt_emitU8 b _) (by rw [emitU8_size]; exact hsize) hext
  rw [emitU8_size] at h
  exact jmpResolved_of_slice h hland hcan

/-- A `CALL` emitted by `emitCallFixup b id` is linked. -/
theorem finish_call_resolved (hl : FinishLinked st labels base dst helpers s')
    (hwf : CodeBufFixupsWf (faults st).cb) {b : CodeBuf} {id : UInt32}
    (hwfb : CodeBufFixupsWf b) (hsize : b.bytes.size + 1 < 2 ^ 32)
    (hext : CodeBufExtends (emitCallFixup b id) (faults st).cb)
    {mbase : Addr} {feat : Features} {tgt : Addr}
    (hland : Addr.add mbase (b.bytes.size + 1 + 4) +
      (linkDestOf st.targets.numSlots labels s'.targetOffs id -
        (b.bytes.size + 1).toUInt32 - 4).toBitVec.signExtend 64 = tgt)
    (hcan : Addr.canonical feat.la57 tgt = true) :
    X64CallResolved (finish st labels base dst helpers) mbase feat b.bytes.size tgt := by
  have h := finish_sliceAt_opcode_plus_rel32 hl hwf (b₀ := b) (b₁ := b.emitU8 0xE8) (tgtId := id)
    (kind := fixupKindRel32) (opcBytes := [0xE8]) hwfb (emitU8_fixups b _) (emitU8_size b _)
    (CodeBuf.sliceAt_emitU8 b _) (by rw [emitU8_size]; exact hsize) hext
  rw [emitU8_size] at h
  exact callResolved_of_slice h hland hcan

/-- A `Jcc` emitted by `emitJccFixup b cc id` is linked. -/
theorem finish_jcc_resolved (hl : FinishLinked st labels base dst helpers s')
    (hwf : CodeBufFixupsWf (faults st).cb) {b : CodeBuf} {cc : X64Cond} {id : UInt32}
    (hwfb : CodeBufFixupsWf b) (hsize : b.bytes.size + 2 < 2 ^ 32)
    (hext : CodeBufExtends (emitJccFixup b cc id) (faults st).cb)
    {mbase : Addr} {feat : Features} {missOff : Nat}
    (hland : Addr.add mbase (b.bytes.size + 2 + 4) +
      (linkDestOf st.targets.numSlots labels s'.targetOffs id -
        (b.bytes.size + 2).toUInt32 - 4).toBitVec.signExtend 64 = Addr.add mbase missOff)
    (hcan : Addr.canonical feat.la57 (Addr.add mbase missOff) = true) :
    X64JccResolved (finish st labels base dst helpers) mbase feat b.bytes.size 6 missOff cc := by
  have hs2 : CodeBuf.SliceAt ((b.emitU8 0x0F).emitU8 (0x80 + cc.code).toUInt8).bytes b.bytes.size
      [0x0F, (0x80 + cc.code).toUInt8] := by
    have h1 := CodeBuf.sliceAt_mono (CodeBuf.isPrefix_emitU8 (b.emitU8 0x0F) (0x80 + cc.code).toUInt8)
      (CodeBuf.sliceAt_emitU8 b 0x0F)
    have h2 := CodeBuf.sliceAt_emitU8 (b.emitU8 0x0F) (0x80 + cc.code).toUInt8
    rw [emitU8_size] at h2
    exact sliceAt_append h1 h2
  have h := finish_sliceAt_opcode_plus_rel32 hl hwf (b₀ := b)
    (b₁ := (b.emitU8 0x0F).emitU8 (0x80 + cc.code).toUInt8) (tgtId := id)
    (kind := fixupKindRel32) (opcBytes := [0x0F, (0x80 + cc.code).toUInt8]) hwfb
    (by rw [emitU8_fixups, emitU8_fixups]) (by rw [emitU8_size, emitU8_size]; rfl) hs2
    (by rw [emitU8_size, emitU8_size]; exact hsize) hext
  rw [emitU8_size, emitU8_size] at h
  exact jccResolved_of_slice h hland hcan

/-- Where a rel32 word lands: a block label of the same fragment. Position independent. -/
theorem linkDestOf_label_lands {N : Nat} {offs : Array UInt32} {id lbl : UInt32}
    (hid : id.toNat < N) (hlbl : labels[id.toNat]? = some lbl) (pos : Nat)
    (hp : pos + 4 ≤ 2147483648) (ht : lbl.toNat < 2147483648) (mbase : Addr) :
    Addr.add mbase (pos + 4) +
      (linkDestOf N labels offs id - pos.toUInt32 - 4).toBitVec.signExtend 64 =
        Addr.add mbase lbl.toNat := by
  have hd : linkDestOf N labels offs id = lbl := by
    unfold linkDestOf
    rw [ite_eq_left hid, Std.HashMap.getElem!_eq_get!_getElem?, hlbl]
    rfl
  rw [hd]
  exact rel32_intra_target mbase pos pos.toUInt32 lbl (natToUInt32_toNat (by omega)) hp ht

/-- Where a rel32 word lands: a target bound inside the fragment (fault stub, dynamic label,
    or the local veneer of a far helper). Position independent. -/
theorem linkDestOf_bound_lands {N : Nat} {offs : Array UInt32} {id : UInt32}
    (hid : N ≤ id.toNat) (pos : Nat)
    (hp : pos + 4 ≤ 2147483648) (ht : offs[id.toNat - N]!.toNat < 2147483648) (mbase : Addr) :
    Addr.add mbase (pos + 4) +
      (linkDestOf N labels offs id - pos.toUInt32 - 4).toBitVec.signExtend 64 =
        Addr.add mbase offs[id.toNat - N]!.toNat := by
  have hd : linkDestOf N labels offs id = offs[id.toNat - N]! := by
    unfold linkDestOf
    rw [ite_eq_right (Nat.not_lt.mpr hid)]
  rw [hd]
  exact rel32_intra_target mbase pos pos.toUInt32 _ (natToUInt32_toNat (by omega)) hp ht

/-- Where a rel32 word lands: a near runtime helper, reached directly at its absolute address
    `base + helpers[k]` when the fragment is mapped at `dst`. -/
theorem linkDestOf_near_lands {N : Nat} {offs : Array UInt32} {id : UInt32}
    (hid : N ≤ id.toNat)
    (hnear : nearHelper base dst helpers[id.toNat - N]! = true)
    (hb : offs[id.toNat - N]! = (base + helpers[id.toNat - N]!.toUInt64 - dst).toUInt32)
    (pos : Nat) (hp : pos + 4 ≤ 268435456) :
    Addr.add dst.toBitVec (pos + 4) +
      (linkDestOf N labels offs id - pos.toUInt32 - 4).toBitVec.signExtend 64 =
        (base + helpers[id.toNat - N]!.toUInt64).toBitVec := by
  have hd : linkDestOf N labels offs id =
      (base + helpers[id.toNat - N]!.toUInt64 - dst).toUInt32 := by
    unfold linkDestOf
    rw [ite_eq_right (Nat.not_lt.mpr hid), hb]
  rw [hd]
  unfold nearHelper at hnear
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hnear
  exact rel32_near_target _ dst pos pos.toUInt32 (natToUInt32_toNat (by omega)) hnear.1.2 hnear.2 hp

/-- **Every runtime helper a fragment refers to is bound by `finish`**, near or through a veneer
    appended after the fragment's own code. -/
theorem finish_helper_bound (hl : FinishLinked st labels base dst helpers s')
    (hwf : CodeBufFixupsWf (faults st).cb)
    (htg : LazyTargets (faults st).targets)
    (hN : (faults st).targets.numSlots = st.targets.numSlots)
    (hfin : s'.cb.bytes.size < 2 ^ 32)
    {f : Fixup} (hmem : f ∈ (faults st).cb.fixups.toList)
    (hge : st.targets.numSlots ≤ f.2.1.toNat) (hk : f.2.1.toNat - st.targets.numSlots < 32)
    (hsz : f.2.1.toNat - st.targets.numSlots < (faults st).targetOffs.size)
    (hz : (faults st).targetOffs[f.2.1.toNat - st.targets.numSlots]! = 0) :
    HelperBound base dst helpers (faults st).cb.bytes.size
      (f.2.1.toNat - st.targets.numSlots) s' :=
  veneerPass_helperBound _ labels base dst helpers _ _ _ htg hN hl hfin
    (by have := hwf.inBounds f hmem; omega) (Nat.le_refl _) f hmem hge hk hsz (Or.inl hz)

/-- A target already bound in the fragment keeps its offset through `finish`. -/
theorem finish_bound_stable (hl : FinishLinked st labels base dst helpers s')
    (htg : LazyTargets (faults st).targets)
    (hN : (faults st).targets.numSlots = st.targets.numSlots) (j : Nat)
    (hj : 32 ≤ j ∨ (faults st).targetOffs[j]! ≠ 0) :
    s'.targetOffs[j]! = (faults st).targetOffs[j]! :=
  (veneerPass_targetOffs _ labels base dst helpers _ _ _ htg hN hl).2 j hj

/-- The veneer of a far helper is in the linked image verbatim. -/
theorem finish_veneer_slice (hl : FinishLinked st labels base dst helpers s')
    (hwf : CodeBufFixupsWf (faults st).cb) {k : Nat}
    (hb : HelperBound base dst helpers (faults st).cb.bytes.size k s')
    (hfar : nearHelper base dst helpers[k]! = false) :
    CodeBuf.SliceAt (finish st labels base dst helpers) s'.targetOffs[k]!.toNat
      (veneerBytes (base + helpers[k]!.toUInt64)) := by
  obtain ⟨_, hif⟩ := hb
  rw [ite_eq_right (by rw [hfar]; exact Bool.false_ne_true)] at hif
  exact finish_sliceAt_appended hl hwf hif.2.1 hif.2.2

/-- `finish` refuses exactly when the veneer pass does; it cannot refuse when every
    intra-function fixup has a label and every runtime helper is present. -/
theorem finish_linked_of_labels
    (hlab : ∀ f ∈ (faults st).cb.fixups.toList, f.2.1.toNat < st.targets.numSlots →
      labels.contains f.2.1.toNat = true)
    (hhelp : ∀ f ∈ (faults st).cb.fixups.toList, st.targets.numSlots ≤ f.2.1.toNat →
      f.2.1.toNat - st.targets.numSlots < 32 → helpers[f.2.1.toNat - st.targets.numSlots]! ≠ 0) :
    ∃ s', FinishLinked st labels base dst helpers s' :=
  veneerPass_isSome _ labels base dst helpers _ _ hlab hhelp

/-- Conversely a linked fragment had a label for every intra-function fixup. -/
theorem FinishLinked.hasLabel (hl : FinishLinked st labels base dst helpers s')
    {f : Fixup} (hmem : f ∈ (faults st).cb.fixups.toList) (hlt : f.2.1.toNat < st.targets.numSlots) :
    labels.contains f.2.1.toNat = true :=
  veneerPass_labels _ labels base dst helpers _ _ _ hl f hmem hlt

end FinishTransfers

#trjitt_verify_axioms rel32_intra_target
#trjitt_verify_axioms rel32_near_target
#trjitt_verify_axioms finish_jmp_resolved
#trjitt_verify_axioms finish_call_resolved
#trjitt_verify_axioms finish_jcc_resolved
#trjitt_verify_axioms linkDestOf_label_lands
#trjitt_verify_axioms linkDestOf_bound_lands
#trjitt_verify_axioms linkDestOf_near_lands
#trjitt_verify_axioms finish_helper_bound
#trjitt_verify_axioms finish_veneer_slice
#trjitt_verify_axioms finish_linked_of_labels


/-! ## The veneer on `ZellicX86` -/

section VeneerStep

open ZellicX86.Decode Trjitt.Emit.MemAndCallSim

/-- `JMP qword ptr [rip+0]`. -/
def jmpRipMem0 : List Byte := [0xFF#8, 0x25#8, 0#8, 0#8, 0#8, 0#8]

theorem decode_jmpRipMem0 (feat : Features) (fetch : Nat → Option Byte)
    (hf : FetchMatches fetch jmpRipMem0) :
    Decode.decode feat fetch =
      .ok ⟨.jmp, 64, [.mem ⟨none, none, none, 1, 0, true, false, 64⟩], 6, none, false, none,
        false, 0⟩ := by
  have hb0 := hf 0 (by decide)
  have hb1 := hf 1 (by decide)
  have hb2 := hf 2 (by decide)
  have hb3 := hf 3 (by decide)
  have hb4 := hf 4 (by decide)
  have hb5 := hf 5 (by decide)
  simp only [jmpRipMem0, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2 hb3 hb4 hb5
  have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
  have hrl : Decode.readLE 4 fetch 2 = .ok (0, 6) :=
    readLE4_nat fetch 2 (by decide) 0 (by decide) hb2 hb3 hb4 hb5
  trjitt_x86_decode

theorem x86_checkAccess_rip_rf_link (feat : Features) (s : State) (sp : HostSpan)
    (acc : Access) (stack : Bool) (off n : Nat) (rip' : Addr) (rf' : Bool)
    (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm feat s sp acc)
    (hin : off + n ≤ sp.len) :
    checkAccess feat
      { proc := s.proc,
        cpu := { gpr := s.cpu.gpr, rip := rip',
                 rflags := { cf := s.cpu.rflags.cf, pf := s.cpu.rflags.pf, af := s.cpu.rflags.af,
                             zf := s.cpu.rflags.zf, sf := s.cpu.rflags.sf, tf := s.cpu.rflags.tf,
                             if_ := s.cpu.rflags.if_, df := s.cpu.rflags.df, of := s.cpu.rflags.of,
                             iopl := s.cpu.rflags.iopl, nt := s.cpu.rflags.nt, rf := rf',
                             vm := s.cpu.rflags.vm, ac := s.cpu.rflags.ac, vif := s.cpu.rflags.vif,
                             vip := s.cpu.rflags.vip, id := s.cpu.rflags.id },
                 seg := s.cpu.seg, x87 := s.cpu.x87, vec := s.cpu.vec, pkru := s.cpu.pkru },
        thread := s.thread }
      ⟨Addr.add sp.base off, stack⟩ acc n = Pure.pure none :=
  x86_checkAccess_of_spanPerm feat _ sp acc stack off n hac hperm hin

/-- The veneer's `JMP qword ptr [rip+0]` reads the 8 bytes that follow it and jumps there. -/
theorem step_jmpRipMem0 (prof : Profile) (s : State) (sp : HostSpan) (off : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .read)
    (hin : off + 8 ≤ sp.len)
    (hlit : s.cpu.rip.add 6 = Addr.add sp.base off)
    (hcan : Addr.canonical prof.feat.la57
      (ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add sp.base off) 8)) = true)
    (hcode : BytesAt prof.feat s s.cpu.rip jmpRipMem0) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add sp.base off) 8))
        s.cpu.gpr (fun f' => f' = { s.cpu.rflags with rf := false })) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_jmpRipMem0 prof.feat f) ?_
  dsimp only [exec, Sem.jmp, readOp, memRef, effOffset, Prog.read, jumpTo]
  trjitt_x86_req
  have haddr : s.cpu.rip.add 6 + 0 * 1#64 + 0#64 = Addr.add sp.base off := by
    simpa using hlit
  rw [haddr, show (64 / 8 : Nat) = 8 by decide,
    x86_checkAccess_rip_rf_link prof.feat s sp .read _ off 8 _ false hac hperm hin]
  trjitt_x86_req
  simp only [hcan, ↓reduceIte]
  trjitt_x86_req
  exact ⟨_, rfl, ⟨⟨rfl, rfl, rfl, htf, rfl, rfl, rfl, rfl⟩, rfl⟩⟩


theorem veneerLiteral_eq (addr : UInt64) :
    (CodeBuf.u32LEBytes addr.toUInt32 ++ CodeBuf.u32LEBytes (addr >>> 32).toUInt32).map
      UInt8.toBitVec = ZellicX86.toBytesLE addr.toBitVec 8 := by
  have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  simp only [CodeBuf.u32LEBytes, ZellicX86.toBytesLE, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, hr, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp [hj]
  all_goals first
    | (intro _; omega)
    | (rw [decide_eq_true (by omega : _ < 32), Bool.true_and]; congr 1; omega)

/-- **The veneer lands on the helper.** From the first byte of a linked veneer for `addr`, one
    `ZellicX86` step reaches `addr` with every register and every flag but `RF` unchanged. The
    literal is read as data, so the 8 bytes after the instruction must be readable. -/
theorem veneer_lands (prof : Profile) (s : State) (buf : ByteArray) (mbase : Addr) (voff : Nat)
    (addr : UInt64) (sp : HostSpan) (spOff : Nat)
    (hload : CodeBuf.LoadedX64 prof.feat s mbase buf)
    (hs : CodeBuf.SliceAt buf voff (veneerBytes addr))
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .read) (hin : spOff + 8 ≤ sp.len)
    (hsp : Addr.add mbase (voff + 6) = Addr.add sp.base spOff)
    (hrip : s.cpu.rip = Addr.add mbase voff)
    (hcan : Addr.canonical prof.feat.la57 addr.toBitVec = true) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' addr.toBitVec s.cpu.gpr
        (fun f' => f' = { s.cpu.rflags with rf := false })) := by
  have hall := CodeBuf.sliceAt_to_bytesAt hload hs
  have hlen : (veneerBytes addr).length = 14 := rfl
  -- the instruction bytes
  have hcode : BytesAt prof.feat s s.cpu.rip jmpRipMem0 := by
    rw [hrip]
    intro i hi
    have hi6 : i < 6 := hi
    have h := hall i (by rw [List.length_map, hlen]; omega)
    have hbyte : ((veneerBytes addr).map UInt8.toBitVec)[i]'(by rw [List.length_map, hlen]; omega) =
        jmpRipMem0[i] := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hbyte] at h
    exact h
  -- the literal
  have hlit : ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add sp.base spOff) 8) =
      addr.toBitVec := by
    have hbytes : readBytes s.proc.mm.mem (Addr.add sp.base spOff) 8 =
        ZellicX86.toBytesLE addr.toBitVec 8 := by
      rw [← veneerLiteral_eq, ← hsp]
      apply List.ext_getElem
      · simp [readBytes, byteAddrs, CodeBuf.u32LEBytes]
      · intro k h1 h2
        have hk : k < 8 := by simpa [readBytes, byteAddrs] using h1
        have h := (hall (6 + k) (by rw [List.length_map, hlen]; omega)).2.2
        simp only [readBytes, byteAddrs, List.getElem_map, List.getElem_range]
        rw [addr_add_add] at h ⊢
        refine Eq.trans (b := (List.map UInt8.toBitVec (veneerBytes addr))[6 + k]'(by
          rw [List.length_map, hlen]; omega)) ?_ ?_
        · rw [show voff + 6 + k = voff + (6 + k) from Nat.add_assoc _ _ _]; exact h
        · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hbytes, zellicX86_ofBytesLE_toBytesLE_64]
  have hst := step_jmpRipMem0 prof s sp spOff htf hac hperm hin
    (by rw [hrip, addr_add_add]; exact hsp) (by rw [hlit]; exact hcan) hcode
  rw [hlit] at hst
  exact hst

end VeneerStep

#trjitt_verify_axioms step_jmpRipMem0
#trjitt_verify_axioms veneer_lands

end Trjitt.Backend.X64Lazy
