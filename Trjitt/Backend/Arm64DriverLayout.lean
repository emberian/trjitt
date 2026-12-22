import Trjitt.Backend.Arm64DriverStubs

/-!
# Where the ARM64 driver puts everything

For a `Plain` program whose code and target table stay below `2 ^ 32` (`Fits`), over the buffer and offsets
`compileArm64Body` returns:

- `block_at`: every planned block starts at the offset its id is bound to, its header and slots are in the
  final buffer, and so is the stub of every fault its slots queued and of its out-of-compute exit;
- `prologue_at`: the prologue is at offset 0;
- `helpers_at` and the table lemmas: every epilogue, helper and table is where its id is bound.
-/

namespace Trjitt.Backend.Arm64Driver

open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.TargetCfgSim

section Phases
variable (ir : PackedIrProg) (plan : MachPlan)

abbrev cur (t : ColdSt) : Cur := (t.buf, t.offs)

/-! ## One island -/

/-- In front of an island's footer. -/
def footer (t : ColdSt) (isl : Arm64Island) : ColdSt :=
  { t with buf := (hot ir plan isl t.buf t.offs).buf, offs := (hot ir plan isl t.buf t.offs).offs }

theorem islandNext_eq (t : ColdSt) (isl : Arm64Island) : islandNext ir plan t isl =
    (hot ir plan isl t.buf t.offs).ooc.toList.foldl (oocNext ir plan isl.islandId)
      ((hot ir plan isl t.buf t.offs).faults.toList.foldl (faultStep ir plan isl.islandId) (footer ir plan t isl)) := by
  unfold islandNext
  dsimp only
  rw [faultStep_fold, faultStubs_eq, ← Array.foldl_toList]
  rfl

theorem goes_hot {X : Nat} (t : ColdSt) (isl : Arm64Island) (h : isl.startBlk ≤ isl.endBlk) (hX : X < isl.startBlk ∨ isl.endBlk ≤ X) :
    Goes X t (footer ir plan t isl) := by
  have k := keeps_hot ir plan (X := X) isl.islandId isl.endBlk (isl.endBlk - isl.startBlk) isl.startBlk ⟨t.buf, t.offs, #[], #[]⟩ (by omega)
  exact ⟨k, .refl _, .refl _, .refl _, .refl _, fun hs g => ⟨k.buf.wf hs g.wf, k.buf.al g.al, g.table, g.pure, Nat.le_trans g.room k.buf.le, g.steps, g.dict⟩⟩

theorem hot_queued (t : ColdSt) (isl : Arm64Island) : Queued t.offs.size (hot ir plan isl t.buf t.offs) :=
  hot_queue ir plan _ _ _ _ _ ⟨Nat.le_refl _, fun _ => .nil _ _⟩

/-- The footer binds the ids the island queued. -/
theorem goes_footer {X : Nat} (t : ColdSt) (isl : Arm64Island)
    (h1 : ∀ x ∈ (hot ir plan isl t.buf t.offs).faults.toList, x.targetId.toNat ≠ X)
    (h2 : ∀ x ∈ (hot ir plan isl t.buf t.offs).ooc.toList, x.1.toNat ≠ X) : Goes X (footer ir plan t isl) (islandNext ir plan t isl) := by
  rw [islandNext_eq]
  exact (goes_fold (id := fun x : QueuedFaultStub => x.targetId.toNat) _ (fun s x _ h => goes_fault ir plan isl.islandId X s x h) h1 _).trans
    (goes_fold (id := fun x : UInt32 × ColdOocBlockDesc => x.1.toNat) _ (fun s x _ h => goes_ooc ir plan isl.islandId X s x h) h2 _)

theorem goes_footer_big {X : Nat} (t : ColdSt) (isl : Arm64Island) (h : 2 ^ 32 ≤ X) : Goes X (footer ir plan t isl) (islandNext ir plan t isl) :=
  goes_footer ir plan t isl (fun x _ e => by have := x.targetId.toNat_lt; omega) (fun x _ e => by have := x.1.toNat_lt; omega)

theorem goes_footer_old {X : Nat} (t : ColdSt) (isl : Arm64Island) (h : X < t.offs.size) (hs : (hot ir plan isl t.buf t.offs).offs.size < 2 ^ 32) :
    Goes X (footer ir plan t isl) (islandNext ir plan t isl) := by
  have q := (hot_queued ir plan t isl).2 hs
  exact goes_footer ir plan t isl
    (fun x hx h => by have := (q.range _ (List.mem_append_left _ (List.mem_map_of_mem hx))).1; omega)
    (fun x hx h => by have := (q.range _ (List.mem_append_right _ (List.mem_map_of_mem hx))).1; omega)

/-- An island binds its own blocks and fresh ids. -/
theorem goes_island {X : Nat} (t : ColdSt) (isl : Arm64Island) (h : isl.startBlk ≤ isl.endBlk) (hX : X < isl.startBlk ∨ isl.endBlk ≤ X)
    (hz : X < t.offs.size ∨ 2 ^ 32 ≤ X) : Goes X t (islandNext ir plan t isl) := by
  have g0 := goes_hot ir plan t isl h hX
  have k0 := goes_footer_big ir plan t isl (Nat.le_refl _)
  refine ⟨⟨g0.keeps.buf.trans k0.keeps.buf, Nat.le_trans g0.keeps.offs.size k0.keeps.offs.size, fun hs hx => ?_⟩, g0.table.trans k0.table,
    g0.pure.trans k0.pure, g0.step.trans k0.step, g0.pool.trans k0.pool, fun hs g => k0.good hs (g0.good (Nat.lt_of_le_of_lt k0.keeps.buf.le hs) g)⟩
  have k1 := goes_footer_old ir plan t isl hx (Nat.lt_of_le_of_lt k0.keeps.offs.size hs)
  exact (g0.keeps.offs.trans k1.keeps.offs).keep hs hx

theorem goes_islands {X : Nat} : ∀ {l : List Arm64Island} {a b : Nat}, Chain a l b → (X < a ∨ b ≤ X) → ∀ t : ColdSt,
    (X < t.offs.size ∨ 2 ^ 32 ≤ X) → Goes X t (l.foldl (islandNext ir plan) t) := by
  intro l a b h
  induction h with
  | nil => exact fun _ t _ => .refl _ _
  | @cons a b x l h1 h2 h3 ih =>
    intro hX t hz
    have := h3.le.1
    have g := goes_island ir plan t x (by omega) (by omega) hz
    refine g.trans (ih (by omega) _ ?_)
    have := g.keeps.offs.size
    rcases hz with h | h
    · exact .inl (Nat.lt_of_lt_of_le h this)
    · exact .inr h

/-- **The island of a block**, with what follows it. -/
theorem island_of {i : Nat} : ∀ {l : List Arm64Island} {a b : Nat}, Chain a l b → a ≤ i → i < b → b ≤ 2 ^ 32 → ∀ t : ColdSt,
    ∃ isl s, isl.startBlk ≤ i ∧ i < isl.endBlk ∧ isl.endBlk ≤ b ∧ Goes (2 ^ 32) t s ∧
      ∀ X, (X < isl.endBlk ∨ b ≤ X) → (X < (islandNext ir plan s isl).offs.size ∨ 2 ^ 32 ≤ X) →
        Goes X (islandNext ir plan s isl) (l.foldl (islandNext ir plan) t) := by
  intro l a b h
  induction h with
  | nil => intro h1 h2; omega
  | @cons a b x l h1 h2 h3 ih =>
    intro ha hb hb' t
    by_cases hi : i < x.endBlk
    · exact ⟨x, t, by omega, hi, h3.le.1, .refl _ _, fun X hX hz => goes_islands ir plan h3 hX _ hz⟩
    · obtain ⟨isl, s, a1, a2, a5, a3, a4⟩ := ih (by omega) hb hb' (islandNext ir plan t x)
      have := h3.le.1
      exact ⟨isl, s, a1, a2, a5, (goes_island ir plan t x (by omega) (.inr (by omega)) (.inr (Nat.le_refl _))).trans a3, a4⟩

/-! ## The tail -/

/-- `y` was reached from `x` by appending, without binding `X`. The pool is not made of whole words, so
    `Keeps` ends in front of it. -/
structure Ends (X : Nat) (x y : Cur) : Prop where
  le   : x.1.bytes.size ≤ y.1.bytes.size
  ext  : y.1.bytes.size < 2 ^ 32 → CodeBufExtends x.1 y.1
  offs : KeepsO X x.2 y.2

theorem Keeps.ends {X : Nat} {x y : Cur} (h : Keeps X x y) : Ends X x y := ⟨h.buf.le, h.buf.ext, h.offs⟩

theorem Ends.trans {X : Nat} {x y z : Cur} (h1 : Ends X x y) (h2 : Ends X y z) : Ends X x z :=
  ⟨Nat.le_trans h1.le h2.le, fun h => (h1.ext (Nat.lt_of_le_of_lt h2.le h)).trans (h2.ext h), h1.offs.trans h2.offs⟩

/-- **The final buffer and target table.** -/
abbrev fin : Cur := finish ir plan (cold ir plan)

/-- Both stay below 4 Gi. -/
structure Fits : Prop where
  code : (fin ir plan).1.bytes.size < 2 ^ 32
  ids  : (fin ir plan).2.size < 2 ^ 32

theorem fid_toNat {k : UInt32} (h : plan.blocks.size + k.toNat < 2 ^ 32) : (fid plan k).toNat = plan.blocks.size + k.toNat := by
  unfold fid
  rw [UInt32.toNat_add, small_id (by omega)]
  exact Nat.mod_eq_of_lt h

/-- The fixed ids lie between the blocks and the stubs. -/
theorem fid_ne {k : UInt32} {X : Nat} (hk : k.toNat < 29) (hB : plan.blocks.size + 29 < 2 ^ 32) (hX : X < plan.blocks.size ∨ plan.blocks.size + 29 ≤ X) :
    (fid plan k).toNat ≠ X := by rw [fid_toNat plan (by omega)]; omega

/-- None of the fixed ids `S` is `X`. -/
abbrev Free (X : Nat) (S : List UInt32) : Prop := ∀ k ∈ S, (fid plan k).toNat ≠ X

section Tail
variable {X : Nat}

theorem keeps_epilogues (hn : Free plan X [0, 1, 2, 3, 4, 5, 6, 7, 14]) (p : Cur) : Keeps X p (epilogues ir plan p) := by
  unfold epilogues
  dsimp only
  iterate 9 (refine keeps_put ?_ _ _ (hn _ (by decide)))
  exact .refl _ _

theorem keeps_load (hn : (fid plan 8).toNat ≠ X) (p : Cur) : Keeps X p (loadHelper plan p) := keeps_put (.refl _ _) _ _ hn

theorem keeps_store (hn : (fid plan 9).toNat ≠ X) (p : Cur) : Keeps X p (storeHelper plan p) := keeps_put (.refl _ _) _ _ hn

theorem keeps_syscall (hn : (fid plan 10).toNat ≠ X) (p : Cur) : Keeps X p (syscallHelper plan p) := by
  unfold syscallHelper
  split
  · exact keeps_put (.refl _ _) _ _ hn
  · exact .refl _ _

theorem keeps_return (hn : (fid plan 11).toNat ≠ X) (p : Cur) : Keeps X p (returnHelper plan p) := by
  unfold returnHelper
  split
  · exact keeps_put (.refl _ _) _ _ hn
  · exact .refl _ _

theorem keeps_helpers (hn : Free plan X [0, 1, 2, 3, 4, 5, 6, 7, 14, 8, 9, 10, 11]) (p : Cur) : Keeps X p (helpers ir plan p) := by
  unfold helpers
  exact ((((keeps_epilogues ir plan (fun k h => hn k (List.mem_append_left [8, 9, 10, 11] h)) p).trans (keeps_load plan (hn _ (by decide)) _)).trans
    (keeps_store plan (hn _ (by decide)) _)).trans (keeps_syscall plan (hn _ (by decide)) _)).trans (keeps_return plan (hn _ (by decide)) _)

theorem keeps_table {p : Cur} (k : UInt32) (hn : (fid plan k).toNat ≠ X) (t : ByteArray) (ht : t.size % 4 = 0) : Keeps X p (put (fid plan k) (·.emitByteArray t) p) :=
  ⟨Grew.byteArray ht, (KeepsO.refl _ _).set _ hn⟩

theorem keeps_faultTable (hn : Free plan X [17, 18]) (n : UInt32) (t : ByteArray) (ht : t.size % 4 = 0) (p : Cur) : Keeps X p (faultTable plan n t p) := by
  unfold faultTable
  split
  · exact (keeps_put (.refl _ _) _ (emitArm64FaultTableHelper · _ _) (hn _ (by decide))).trans (keeps_table plan 18 (hn _ (by decide)) t ht)
  · exact .refl _ _

theorem keeps_pureTable (hn : Free plan X [19, 20]) (n : UInt32) (t : ByteArray) (ht : t.size % 4 = 0) (p : Cur) : Keeps X p (pureTable plan n t p) := by
  unfold pureTable
  split
  · exact (keeps_put (.refl _ _) _ (emitArm64OocPureHelper · _ _) (hn _ (by decide))).trans (keeps_table plan 20 (hn _ (by decide)) t ht)
  · exact .refl _ _

theorem keeps_stepTable (hn : Free plan X [21, 22]) (n : UInt32) (t : ByteArray) (ht : t.size % 4 = 0) (p : Cur) : Keeps X p (stepTable plan n t p) := by
  unfold stepTable
  split
  · exact (keeps_put (.refl _ _) _ (emitArm64ColdOocEntry · _ _) (hn _ (by decide))).trans (keeps_table plan 22 (hn _ (by decide)) t ht)
  · exact .refl _ _

theorem ends_stepper (hn : Free plan X [25, 26]) (n : UInt32) (pool : ColdOp.ColdPool) (p : Cur) : Ends X p (stepper ir plan n pool p) := by
  have app : ∀ (b : CodeBuf) (t : ByteArray), CodeBufExtends b (b.emitByteArray t) := fun b t =>
    .of_appendBytes (isPrefix_byteArray_append _ _) rfl
  have key : ∀ (f : CodeBuf → CodeBuf), (∀ b, CodeBufExtends b (f b)) → ∀ q, Ends X q (put (fid plan 26) f q) := fun f hf q =>
    ⟨(hf _).bytesPrefix.1, fun _ => hf _, (KeepsO.refl _ _).set _ (hn _ (by decide))⟩
  unfold stepper
  split
  · have h1 : Keeps X p (p.1, p.2.set! (fid plan 25).toNat p.1.bytes.size.toUInt32) := ⟨.refl _, (KeepsO.refl _ _).set _ (hn _ (by decide))⟩
    dsimp only
    have h2 := (h1.trans (keeps_core_any X _ _ (fid plan 26) (fid plan 8) (fid plan 9) (fid plan 1) (fid plan 2) (fid plan 3) (midCfg ir plan) pool.words.size
      (fixedFrame4K ir.version plan.cfg))).ends
    split
    · exact h2.trans (key _ (fun b => ((app _ _).trans (app _ _)).trans (.of_appendBytes (CodeBuf.isPrefix_emitU16LE _ _) rfl)) _)
    · exact h2.trans (key _ (fun b => (app _ _).trans (app _ _)) _)
  · exact ⟨Nat.le_refl _, fun _ => .refl _, .refl _ _⟩

theorem grew_words (f : Nat → UInt32) (n : Nat) : ∀ (k : Nat) (b : CodeBuf), Grew b (loop (fun pc b => b.emitU32LE (f pc)) k n b) := by
  induction n with
  | zero => exact fun _ b => .refl b
  | succ n ih => exact fun k b => Grew.trans (inferInstanceAs (Grew b (b.emitU32LE (f k)))) (ih _ _)

theorem keeps_callxTail (hn : Free plan X [27, 12, 28, 13]) (e : UInt32) (m : Array UInt32) (p : Cur) : Keeps X p (callxTail ir plan e m p) := by
  unfold callxTail
  split
  · dsimp only
    refine Keeps.trans ?_ ⟨grew_words _ _ _ _, (KeepsO.refl _ _).set _ (hn 13 (by decide))⟩
    refine keeps_put (keeps_put (keeps_put (.refl _ _) _ (emitArm64ColdMidEntry · _) (hn 27 (by decide))) _ (emitCallxHelperToBuf · _ _ _ _ _) (hn 12 (by decide))) _
      (emitResolvePcHelperToBuf · _ _ _) (hn 28 (by decide))
  · exact .refl _ _

/-- **The tail binds only fixed ids.** -/
theorem ends_finish (hn : ∀ k : UInt32, k.toNat < 29 → (fid plan k).toNat ≠ X) (t : ColdSt) (h1 : t.table.size % 4 = 0)
    (h2 : t.pure.size % 4 = 0) (h3 : t.step.size % 4 = 0) : Ends X (cur t) (finish ir plan t) := by
  have sub : ∀ S : List UInt32, (S.all (·.toNat < 29)) = true → Free plan X S := fun S h k hk =>
    hn k (of_decide_eq_true (List.all_eq_true.mp h k hk))
  have h0 := keeps_helpers ir plan (sub [0, 1, 2, 3, 4, 5, 6, 7, 14, 8, 9, 10, 11] (by decide)) (t.buf, t.offs)
  have h1 := keeps_faultTable plan (sub [17, 18] (by decide)) t.count t.table h1 (helpers ir plan (t.buf, t.offs))
  have h2 := fun p => keeps_pureTable plan (sub [19, 20] (by decide)) t.pureN t.pure h2 p
  have h3 := fun p => keeps_stepTable plan (sub [21, 22] (by decide)) t.stepN t.step h3 p
  have h4 := fun p => (ends_stepper ir plan (sub [25, 26] (by decide)) t.stepN (midPool ir plan t.pool).1 p).trans
    (keeps_callxTail ir plan (sub [27, 12, 28, 13] (by decide)) (midPool ir plan t.pool).2.1 (midPool ir plan t.pool).2.2 _).ends
  unfold finish
  exact (((h0.trans h1).trans (h2 _)).trans (h3 _)).ends.trans (h4 _)

end Tail

/-! ## Stubs in the final image -/

theorem start_good (h : (start ir plan).buf.bytes.size < 2 ^ 32) : Good (start ir plan) := by
  have g : Grew (buf0 ir plan) (start ir plan).buf := by unfold start; infer_instance
  have w : CodeBufFixupsWf (buf0 ir plan) := CodeBufFixupsWf.emptyWithCapacity (ir.numSlots * 16 + 1024) 0 (plan.blocks.size * 3 + 64)
  exact ⟨g.wf h w, g.al rfl, rfl, rfl, Nat.zero_le _, rfl, fun _ => ColdOp.dict_init _⟩

theorem cold_goes (hB : plan.blocks.size ≤ 2 ^ 32) : Goes (2 ^ 32) (start ir plan) (cold ir plan) := by
  unfold cold
  rw [← Array.foldl_toList]
  exact goes_islands ir plan (parts_chain ir plan _) (.inr hB) _ (.inr (Nat.le_refl _))

/-- The tail only appends, whatever the tables hold. -/
theorem finish_le (t : ColdSt) : t.buf.bytes.size ≤ (finish ir plan t).1.bytes.size ∧ t.offs.size ≤ (finish ir plan t).2.size := by
  have hb : ∀ (k : UInt32) (b : ByteArray) (p : Cur), p.1.bytes.size ≤ (put (fid plan k) (·.emitByteArray b) p).1.bytes.size ∧
      p.2.size ≤ (put (fid plan k) (·.emitByteArray b) p).2.size := fun k b p =>
    ⟨(isPrefix_byteArray_append p.1.bytes b).1, by show _ ≤ (Array.set! _ _ _).size; rw [set_size]; exact Nat.le_refl _⟩
  have hp : ∀ (k : UInt32) (f : CodeBuf → CodeBuf), (∀ b, Grew b (f b)) → ∀ p : Cur, p.1.bytes.size ≤ (put (fid plan k) f p).1.bytes.size ∧
      p.2.size ≤ (put (fid plan k) f p).2.size := fun k f hf p =>
    ⟨(hf _).le, by show _ ≤ (Array.set! _ _ _).size; rw [set_size]; exact Nat.le_refl _⟩
  have tr : ∀ {p q r : Cur}, (p.1.bytes.size ≤ q.1.bytes.size ∧ p.2.size ≤ q.2.size) → (q.1.bytes.size ≤ r.1.bytes.size ∧ q.2.size ≤ r.2.size) →
      p.1.bytes.size ≤ r.1.bytes.size ∧ p.2.size ≤ r.2.size := fun h h' => ⟨Nat.le_trans h.1 h'.1, Nat.le_trans h.2 h'.2⟩
  have far : ∀ k : UInt32, (fid plan k).toNat ≠ 2 ^ 32 := fun k h => by have := (fid plan k).toNat_lt; omega
  have h0 := keeps_helpers ir plan (fun k _ => far k) (t.buf, t.offs)
  have h4 := fun p => (ends_stepper ir plan (fun k _ => far k) t.stepN (midPool ir plan t.pool).1 p).trans
    (keeps_callxTail ir plan (fun k _ => far k) (midPool ir plan t.pool).2.1 (midPool ir plan t.pool).2.2 _).ends
  have h1 : ∀ p : Cur, p.1.bytes.size ≤ (faultTable plan t.count t.table p).1.bytes.size ∧ p.2.size ≤ (faultTable plan t.count t.table p).2.size := fun p => by
    unfold faultTable
    split
    · exact tr (hp 17 (emitArm64FaultTableHelper · _ _) (fun _ => inferInstance) _) (hb 18 _ _)
    · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  have h2 : ∀ p : Cur, p.1.bytes.size ≤ (pureTable plan t.pureN t.pure p).1.bytes.size ∧ p.2.size ≤ (pureTable plan t.pureN t.pure p).2.size := fun p => by
    unfold pureTable
    split
    · exact tr (hp 19 (emitArm64OocPureHelper · _ _) (fun _ => inferInstance) _) (hb 20 _ _)
    · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  have h3 : ∀ p : Cur, p.1.bytes.size ≤ (stepTable plan t.stepN t.step p).1.bytes.size ∧ p.2.size ≤ (stepTable plan t.stepN t.step p).2.size := fun p => by
    unfold stepTable
    split
    · exact tr (hp 21 (emitArm64ColdOocEntry · _ _) (fun _ => inferInstance) _) (hb 22 _ _)
    · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  exact tr (tr (tr (tr ⟨h0.buf.le, h0.offs.size⟩ (h1 _)) (h2 _)) (h3 _)) ⟨(h4 _).le, (h4 _).offs.size⟩

/-- The run passes through a state at which `g` emits what `id` is bound to. -/
def Thru (g : ColdSt → ColdSt) (id : Nat) : Prop :=
  ∃ s, Good s ∧ (fin ir plan).2[id]! = s.buf.bytes.size.toUInt32 ∧ CodeBufExtends (g s).buf (fin ir plan).1 ∧
    CodeBuf.IsPrefix (g s).table (cold ir plan).table ∧ CodeBuf.IsPrefix (g s).pure (cold ir plan).pure ∧
    CodeBuf.IsPrefix (g s).step (cold ir plan).step ∧ ColdOp.PoolLe (g s).pool (cold ir plan).pool

/-- The stub of a queued fault is where its id is bound. -/
abbrev FaultAt (isl : UInt32) (x : QueuedFaultStub) : Prop := Thru ir plan (faultStep ir plan isl · x) x.targetId.toNat

/-- The out-of-compute stub of a block is where its id is bound. -/
abbrev OocAt (isl : UInt32) (x : UInt32 × ColdOocBlockDesc) : Prop := Thru ir plan (oocNext ir plan isl · x) x.1.toNat

theorem loop_split {τ : Type} (g : Nat → τ → τ) : ∀ (m n i : Nat) (t : τ), loop g i (m + n) t = loop g (i + m) n (loop g i m t)
  | 0, n, i, t => by rw [Nat.zero_add]; rfl
  | m + 1, n, i, t => by
    rw [show m + 1 + n = (m + n) + 1 by omega]
    show loop g (i + 1) (m + n) (g i t) = _
    rw [loop_split g m n, show i + 1 + m = i + (m + 1) by omega]; rfl

/-- Block `i`, as emitted from `t`. -/
structure BlockAt (isl : Arm64Island) (i : Nat) (t : HotSt) : Prop where
  inside : i < isl.endBlk
  stop : isl.endBlk ≤ plan.blocks.size
  wf   : CodeBufFixupsWf t.buf
  al   : t.buf.bytes.size % 4 = 0
  /-- Its id is bound to its first word. -/
  here : (fin ir plan).2[i]! = t.buf.bytes.size.toUInt32
  ext  : CodeBufExtends (blockNext ir plan isl.islandId isl.endBlk i t).buf (fin ir plan).1
  ids  : (blockNext ir plan isl.islandId isl.endBlk i t).offs.size < 2 ^ 32
  /-- The stubs of the faults its slots can take are in place. -/
  faults : ∀ x ∈ (blockSlots ir plan isl.islandId i t).faults.toList, FaultAt ir plan isl.islandId x
  /-- The next block of the island follows it. -/
  next : i + 1 < isl.endBlk → (fin ir plan).2[i + 1]! = (blockNext ir plan isl.islandId isl.endBlk i t).buf.bytes.size.toUInt32
  /-- So is its out-of-compute exit. -/
  ooc  : plan.blocks[i]!.blockMaxCu > 0 → OocAt ir plan isl.islandId (t.offs.size.toUInt32, descOf plan i)

/-- The stub's id is bound to where it starts. -/
theorem ooc_binds (isl : UInt32) (t : ColdSt) (x : UInt32 × ColdOocBlockDesc) (h : x.1.toNat < t.offs.size)
    (hs : (oocNext ir plan isl t x).offs.size < 2 ^ 32) : (oocNext ir plan isl t x).offs[x.1.toNat]! = t.buf.bytes.size.toUInt32 := by
  revert hs
  unfold oocNext
  dsimp only
  split
  · exact fun _ => set_get _ h
  split
  · exact fun _ => set_get _ h
  split
  · exact fun _ => set_get _ h
  · intro hs
    generalize hc : allocColdFaults ir (coldEnv ir plan isl) x.2.startPc.toNat x.2.endPc.toNat 0 (t.offs.set! x.1.toNat t.buf.bytes.size.toUInt32) = c at hs ⊢
    have hE : Extends (t.offs.set! x.1.toNat t.buf.bytes.size.toUInt32) #[] c.2 := by rw [← hc]; exact coldFaults_extends _ _ _ _ _ _ _ _ _ _
    obtain ⟨k, new, e1, e2⟩ := hE
    have e1 : c.2.2.toList = new := e1
    rw [faultStubs_eq, e1] at hs ⊢
    have key := fun Y hY => (keeps_faults (X := Y) (coldEnv ir plan isl) (fid plan 17) new hY
      (emitColdOocBlockToBuf t.buf ir ((coldEnv ir plan isl).withTraps x.2.startPc.toNat c.1) x.2, c.2.1, t.table, t.count)).offs
    have big := key (2 ^ 32) (fun y _ e => by have := y.targetId.toNat_lt; omega)
    have hz := (k x.1.toNat).size
    rw [set_size] at hz e2
    have := key x.1.toNat (fun y hy => by
      obtain ⟨n, a, b, h'⟩ := e2 y hy
      rw [h', small_id (Nat.lt_trans b (Nat.lt_of_le_of_lt big.size hs))]
      omega)
    exact ((this.keep hs (Nat.lt_of_lt_of_le h hz)).trans ((k x.1.toNat).keep (Nat.lt_of_le_of_lt big.size hs) (by rw [set_size]; exact h))).trans (set_get _ h)

/-- The queues only grow. -/
theorem hot_mono (isl : UInt32) (stop : Nat) : ∀ (n k : Nat) (t : HotSt),
    (∀ x ∈ t.faults.toList, x ∈ (loop (blockNext ir plan isl stop) k n t).faults.toList) ∧
    (∀ x ∈ t.ooc.toList, x ∈ (loop (blockNext ir plan isl stop) k n t).ooc.toList) := by
  intro n
  induction n with
  | zero => exact fun k t => ⟨fun _ h => h, fun _ h => h⟩
  | succ n ih =>
    intro k t
    obtain ⟨a, b⟩ := ih (k + 1) (blockNext ir plan isl stop k t)
    refine ⟨fun x hx => a x ?_, fun x hx => b x ?_⟩
    · obtain ⟨-, new, h, -⟩ := (slots_queue ir plan isl k (plan.blocks[k]!.endPc.toNat - plan.blocks[k]!.startPc.toNat - 0) 0 (blockHead plan k t)).1
      show x ∈ (blockSlots ir plan isl k t).faults.toList
      exact h ▸ List.mem_append_left _ hx
    · unfold blockNext
      dsimp only
      split
      · rw [Array.toList_push]; exact List.mem_append_left _ hx
      · exact hx

/-- An island on the way to the end. -/
structure Mid (s : ColdSt) (isl : Arm64Island) : Prop where
  good : Good s
  lo   : plan.blocks.size + 29 ≤ s.offs.size
  next : ∀ X, plan.blocks.size ≤ X → X < (islandNext ir plan s isl).offs.size → Goes X (islandNext ir plan s isl) (cold ir plan)
  foot : Good (footer ir plan s isl)
  small : (islandNext ir plan s isl).buf.bytes.size < 2 ^ 32
  ids  : (hot ir plan isl s.buf s.offs).offs.size < 2 ^ 32

section Final
variable {ir plan} (F : Fits ir plan)
include F

theorem Fits.blocks : plan.blocks.size + 29 < 2 ^ 32 := by
  have h1 := (finish_le ir plan (cold ir plan)).2
  have h2 : (start ir plan).offs.size ≤ (cold ir plan).offs.size := by
    unfold cold
    rw [← Array.foldl_toList]
    have : ∀ (l : List Arm64Island) (t : ColdSt), (∀ x ∈ l, x.startBlk ≤ x.endBlk) → t.offs.size ≤ (l.foldl (islandNext ir plan) t).offs.size := by
      intro l
      induction l with
      | nil => exact fun t _ => Nat.le_refl _
      | cons x l ih =>
        exact fun t h => Nat.le_trans (goes_island ir plan (X := x.endBlk + 2 ^ 32) t x (h x (List.mem_cons_self ..)) (.inr (by omega)) (.inr (by omega))).keeps.offs.size
          (ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy)))
    exact this _ _ (fun x hx => ((parts_chain ir plan _).le.2 x hx).2.1)
  have h3 : (start ir plan).offs.size = plan.blocks.size + 29 := Array.size_replicate
  have h4 : (finish ir plan (cold ir plan)).2.size < 2 ^ 32 := F.ids
  omega

theorem Fits.coldGood : Good (cold ir plan) := by
  have g := cold_goes ir plan (by have := F.blocks; omega)
  have h := Nat.lt_of_le_of_lt (finish_le ir plan (cold ir plan)).1 F.code
  exact g.good h (start_good ir plan (Nat.lt_of_le_of_lt g.keeps.buf.le h))

/-- **What is emitted before the tail stays.** -/
theorem Fits.ends {X : Nat} (hX : X < plan.blocks.size ∨ plan.blocks.size + 29 ≤ X) :
    Ends X (cur (cold ir plan)) (fin ir plan) := by
  have g := F.coldGood
  exact ends_finish ir plan (fun k hk => fid_ne plan hk F.blocks hX) _ (by rw [g.table]; omega) (by rw [g.pure]; omega) g.step

/-- From any state on the way to `cold`, by a step that binds `id` where it stands. -/
theorem Fits.thru {g : ColdSt → ColdSt} {id : Nat} (hid : id < plan.blocks.size ∨ plan.blocks.size + 29 ≤ id) {s : ColdSt} (hs : Good s)
    (hb : (g s).offs[id]! = s.buf.bytes.size.toUInt32) (hz : id < (g s).offs.size) (h : Goes id (g s) (cold ir plan)) : Thru ir plan g id := by
  have e := h.keeps.ends.trans (F.ends hid)
  exact ⟨s, hs, (e.offs.keep F.ids hz).trans hb, e.ext F.code, h.table, h.pure, h.step, h.pool⟩

theorem Fits.fault {s : ColdSt} {isl : Arm64Island} (M : Mid ir plan s isl) {x : QueuedFaultStub} (hx : x ∈ (hot ir plan isl s.buf s.offs).faults.toList) :
    FaultAt ir plan isl.islandId x := by
  have q := (hot_queued ir plan s isl).2 M.ids
  have hn := q.nodup
  rw [List.map_append, List.nodup_append] at hn
  obtain ⟨n1, -, n3⟩ := hn
  obtain ⟨p, p1, p2⟩ := fold_thru (id := fun x : QueuedFaultStub => x.targetId.toNat) (fun X s x h => goes_fault ir plan isl.islandId X s x h)
    (hot ir plan isl s.buf s.offs).faults.toList (footer ir plan s isl) (by rw [List.map_map] at n1; exact n1) x hx
  have p3 := goes_fold (id := fun x : UInt32 × ColdOocBlockDesc => x.1.toNat) (X := x.targetId.toNat) (hot ir plan isl s.buf s.offs).ooc.toList
    (fun s x _ h => goes_ooc ir plan isl.islandId _ s x h)
    (fun y hy h => n3 _ (List.mem_map_of_mem (List.mem_map_of_mem hx)) _ (List.mem_map_of_mem (List.mem_map_of_mem hy)) h.symm) 
    ((hot ir plan isl s.buf s.offs).faults.toList.foldl (faultStep ir plan isl.islandId) (footer ir plan s isl))
  have p4 := p2.trans p3
  rw [← islandNext_eq] at p4
  have hr := q.range _ (List.mem_append_left _ (List.mem_map_of_mem hx))
  have hlo := M.lo
  have z1 : x.targetId.toNat < p.offs.size := Nat.lt_of_lt_of_le hr.2 p1.keeps.offs.size
  have z2 : (faultStep ir plan isl.islandId p x).offs = p.offs.set! x.targetId.toNat p.buf.bytes.size.toUInt32 := by
    unfold faultStep faultNext; split <;> rfl
  have z3 : x.targetId.toNat < (faultStep ir plan isl.islandId p x).offs.size := by rw [z2, set_size]; exact z1
  have big := goes_fault ir plan isl.islandId (2 ^ 32) p x (fun h => by have := x.targetId.toNat_lt; omega)
  exact F.thru (.inr (by omega)) (p1.good (Nat.lt_of_le_of_lt (Nat.le_trans big.keeps.buf.le p4.keeps.buf.le) M.small) M.foot)
    (by rw [z2]; exact set_get _ z1) z3 (p4.trans (M.next _ (by omega) (Nat.lt_of_lt_of_le z3 p4.keeps.offs.size)))

theorem Fits.oocAt {s : ColdSt} {isl : Arm64Island} (M : Mid ir plan s isl) {x : UInt32 × ColdOocBlockDesc} (hx : x ∈ (hot ir plan isl s.buf s.offs).ooc.toList) :
    OocAt ir plan isl.islandId x := by
  have q := (hot_queued ir plan s isl).2 M.ids
  have hn := q.nodup
  rw [List.map_append, List.nodup_append] at hn
  obtain ⟨-, n2, n3⟩ := hn
  obtain ⟨p, p1, p2⟩ := fold_thru (id := fun x : UInt32 × ColdOocBlockDesc => x.1.toNat) (fun X s x h => goes_ooc ir plan isl.islandId X s x h)
    (hot ir plan isl s.buf s.offs).ooc.toList ((hot ir plan isl s.buf s.offs).faults.toList.foldl (faultStep ir plan isl.islandId) (footer ir plan s isl))
    (by rw [List.map_map] at n2; exact n2) x hx
  have p0 := goes_fold (id := fun x : QueuedFaultStub => x.targetId.toNat) (X := x.1.toNat) (hot ir plan isl s.buf s.offs).faults.toList
    (fun s x _ h => goes_fault ir plan isl.islandId _ s x h)
    (fun y hy h => n3 _ (List.mem_map_of_mem (List.mem_map_of_mem hy)) _ (List.mem_map_of_mem (List.mem_map_of_mem hx)) h)
    (footer ir plan s isl)
  have p1 := p0.trans p1
  have p4 := p2
  rw [← islandNext_eq] at p4
  have hr := q.range _ (List.mem_append_right _ (List.mem_map_of_mem hx))
  have hlo := M.lo
  have z1 : x.1.toNat < p.offs.size := Nat.lt_of_lt_of_le hr.2 p1.keeps.offs.size
  have hg := goes_ooc ir plan isl.islandId (2 ^ 32) p x (fun h => by have := x.1.toNat_lt; omega)
  have z3 : x.1.toNat < (oocNext ir plan isl.islandId p x).offs.size := Nat.lt_of_lt_of_le z1 hg.keeps.offs.size
  have p5 := p4.trans (M.next _ (by omega) (Nat.lt_of_lt_of_le z3 p4.keeps.offs.size))
  have hsz : (oocNext ir plan isl.islandId p x).offs.size < 2 ^ 32 :=
    Nat.lt_of_le_of_lt p5.keeps.offs.size (Nat.lt_of_le_of_lt (finish_le ir plan (cold ir plan)).2 F.ids)
  exact F.thru (.inr (by omega)) (p1.good (Nat.lt_of_le_of_lt (Nat.le_trans hg.keeps.buf.le p4.keeps.buf.le) M.small) M.foot)
    (ooc_binds ir plan isl.islandId p x z1 hsz) z3 p5

/-- In front of block `i` of an island entered at `s`. -/
def inIsland (s : ColdSt) (isl : Arm64Island) (i : Nat) : HotSt :=
  loop (blockNext ir plan isl.islandId isl.endBlk) isl.startBlk (i - isl.startBlk) ⟨s.buf, s.offs, #[], #[]⟩

theorem Fits.inIsland {s : ColdSt} {isl : Arm64Island} (M : Mid ir plan s isl) {i : Nat} (a1 : isl.startBlk ≤ i) (a2 : i < isl.endBlk)
    (a5 : isl.endBlk ≤ plan.blocks.size) (a4 : Goes i (islandNext ir plan s isl) (cold ir plan)) :
    let t := Arm64Driver.inIsland (ir := ir) (plan := plan) s isl i
    CodeBufFixupsWf t.buf ∧ t.buf.bytes.size % 4 = 0 ∧ (fin ir plan).2[i]! = t.buf.bytes.size.toUInt32 ∧
    CodeBufExtends (blockNext ir plan isl.islandId isl.endBlk i t).buf (fin ir plan).1 ∧
    (blockNext ir plan isl.islandId isl.endBlk i t).offs.size < 2 ^ 32 ∧
    (∀ x ∈ (blockSlots ir plan isl.islandId i t).faults.toList, FaultAt ir plan isl.islandId x) ∧
    (plan.blocks[i]!.blockMaxCu > 0 → OocAt ir plan isl.islandId (t.offs.size.toUInt32, descOf plan i)) := by
  intro t
  have hB := F.blocks
  have gs := M.good
  have lo := M.lo
  have hh : hot ir plan isl s.buf s.offs = loop (blockNext ir plan isl.islandId isl.endBlk) (i + 1) (isl.endBlk - (i + 1)) (blockNext ir plan isl.islandId isl.endBlk i t) := by
    unfold hot
    rw [show isl.endBlk - isl.startBlk = (i - isl.startBlk) + ((isl.endBlk - (i + 1)) + 1) by omega, loop_split,
      show isl.startBlk + (i - isl.startBlk) = i by omega]
    rfl
  have k1 := keeps_hot ir plan (X := 2 ^ 32) isl.islandId isl.endBlk (i - isl.startBlk) isl.startBlk ⟨s.buf, s.offs, #[], #[]⟩ (.inr (by omega))
  have k2 := keeps_hot ir plan (X := i) isl.islandId isl.endBlk (isl.endBlk - (i + 1)) (i + 1) (blockNext ir plan isl.islandId isl.endBlk i t) (.inl (by omega))
  have kb := keeps_block ir plan (X := 2 ^ 32) isl.islandId isl.endBlk i t (by omega)
  rw [← hh] at k2
  have k3 := goes_footer_old ir plan (X := i) s isl (by omega) M.ids
  have hsz1 : s.offs.size ≤ t.offs.size := k1.offs.size
  have z4 : t.offs.size ≤ (blockNext ir plan isl.islandId isl.endBlk i t).offs.size := kb.offs.size
  have z5 : (blockNext ir plan isl.islandId isl.endBlk i t).offs.size ≤ (hot ir plan isl s.buf s.offs).offs.size := k2.offs.size
  have z6 : (hot ir plan isl s.buf s.offs).offs.size ≤ (islandNext ir plan s isl).offs.size := k3.keeps.offs.size
  have k4 := a4
  have k5 := (k2.trans (k3.keeps.trans k4.keeps)).ends.trans (F.ends (.inl (by omega)))
  have c4 := Nat.lt_of_le_of_lt k5.le F.code
  have c5 := Nat.lt_of_le_of_lt kb.buf.le c4
  have mono := hot_mono ir plan isl.islandId isl.endBlk (isl.endBlk - (i + 1)) (i + 1) (blockNext ir plan isl.islandId isl.endBlk i t)
  rw [← hh] at mono
  have c6 : (blockNext ir plan isl.islandId isl.endBlk i t).offs.size < 2 ^ 32 := Nat.lt_of_le_of_lt k5.offs.size F.ids
  have hit : i < t.offs.size := by omega
  refine ⟨k1.buf.wf c5 gs.wf, k1.buf.al gs.al, ?_, k5.ext F.code, c6, fun x hx => F.fault M (mono.1 x hx), fun hcu => F.oocAt M (mono.2 _ ?_)⟩
  · refine (k5.offs.keep F.ids (Nat.lt_of_lt_of_le hit kb.offs.size)).trans ?_
    have ks := keeps_slots ir plan i isl.islandId i (plan.blocks[i]!.endPc.toNat - plan.blocks[i]!.startPc.toNat - 0) 0 (blockHead plan i t)
    have hz : (blockHead plan i t).offs.size = t.offs.size + 2 := by
      show (((t.offs.set! i _).push 0).push 0).size = _
      rw [Array.size_push, Array.size_push, set_size]
    have e : (blockNext ir plan isl.islandId isl.endBlk i t).offs.size = (blockSlots ir plan isl.islandId i t).offs.size := set_size _ _ _
    have h3 : (blockHead plan i t).offs.size ≤ (blockSlots ir plan isl.islandId i t).offs.size := ks.offs.size
    have e2 : ((t.offs.set! i t.buf.bytes.size.toUInt32).push 0).size = t.offs.size + 1 := by rw [Array.size_push, set_size]
    show ((blockSlots ir plan isl.islandId i t).offs.set! _ _)[i]! = _
    rw [set_get_ne _ (by rw [e2, small_id (by omega)]; omega)]
    have c7 : (blockSlots ir plan isl.islandId i t).offs.size < 2 ^ 32 := by rw [← e]; exact c6
    refine (ks.offs.keep c7 (show i < (blockHead plan i t).offs.size by omega)).trans ?_
    show (((t.offs.set! i t.buf.bytes.size.toUInt32).push 0).push 0)[i]! = _
    rw [push_get _ (by rw [Array.size_push, set_size]; omega), push_get _ (by rw [set_size]; exact hit)]
    exact set_get _ hit
  · unfold blockNext
    dsimp only
    rw [ite_eq_left hcu, Array.toList_push, set_size]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

/-- **Every planned block is in the final image**, with its header, its slots and its stubs. -/
theorem block_at {i : Nat} (hi : i < plan.blocks.size) : ∃ isl t, BlockAt ir plan isl i t := by
  have hB := F.blocks
  obtain ⟨isl, s, a1, a2, a5, a3, a4⟩ := island_of ir plan (parts_chain ir plan _) (Nat.zero_le i) hi (by omega) (start ir plan)
  rw [Array.foldl_toList] at a4
  have a4 : ∀ X, (X < isl.endBlk ∨ plan.blocks.size ≤ X) → (X < (islandNext ir plan s isl).offs.size ∨ 2 ^ 32 ≤ X) →
      Goes X (islandNext ir plan s isl) (cold ir plan) := a4
  have hc := Nat.lt_of_le_of_lt (finish_le ir plan (cold ir plan)).1 F.code
  have hids := Nat.lt_of_le_of_lt (finish_le ir plan (cold ir plan)).2 F.ids
  have b1 := a4 (2 ^ 32) (.inr (by omega)) (.inr (Nat.le_refl _))
  have b2 := goes_footer_big ir plan s isl (Nat.le_refl (2 ^ 32))
  have b3 := goes_hot ir plan (X := 2 ^ 32) s isl (by omega) (.inr (by omega))
  have c1 := Nat.lt_of_le_of_lt b1.keeps.buf.le hc
  have c2 := Nat.lt_of_le_of_lt b2.keeps.buf.le c1
  have c3 := Nat.lt_of_le_of_lt b3.keeps.buf.le c2
  have gs : Good s := a3.good c3 (start_good ir plan (Nat.lt_of_le_of_lt a3.keeps.buf.le c3))
  have lo : plan.blocks.size + 29 ≤ s.offs.size := by
    have := a3.keeps.offs.size
    rwa [show (cur (start ir plan)).2.size = plan.blocks.size + 29 from Array.size_replicate] at this
  have M : Mid ir plan s isl := ⟨gs, lo, fun X h1 h2 => a4 X (.inr h1) (.inl h2), b3.good c2 gs, c1,
    Nat.lt_of_le_of_lt b2.keeps.offs.size (Nat.lt_of_le_of_lt b1.keeps.offs.size hids)⟩
  have hsz : s.offs.size ≤ (islandNext ir plan s isl).offs.size := Nat.le_trans b3.keeps.offs.size b2.keeps.offs.size
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := F.inIsland M a1 a2 a5 (a4 i (.inl a2) (.inl (by omega)))
  refine ⟨isl, Arm64Driver.inIsland (ir := ir) (plan := plan) s isl i, a2, a5, h1, h2, h3, h4, h5, h6, fun hn => ?_, h7⟩
  obtain ⟨-, -, h8, -⟩ := F.inIsland M (show isl.startBlk ≤ i + 1 by omega) hn a5 (a4 (i + 1) (.inl hn) (.inl (by omega)))
  rw [h8]
  unfold Arm64Driver.inIsland
  rw [show i + 1 - isl.startBlk = (i - isl.startBlk) + 1 by omega, loop_split, show isl.startBlk + (i - isl.startBlk) = i by omega]
  rfl

end Final

end Phases
#trjitt_verify_axioms Fits.coldGood
#trjitt_verify_axioms block_at

end Trjitt.Backend.Arm64Driver
