import Trjitt.Backend.Arm64Grow

/-!
# Which ids each phase of the ARM64 driver binds

The driver binds every target id once: a block when it is emitted, a stub in the footer of its island, a
helper or table behind the last island. `Keeps X x y` says that `y` was reached from `x` by emission that does
not bind `X`, so the offset `X` has in `x` is its offset at the end. The islands are consecutive ranges that
cover the blocks (`parts_chain`).
-/

namespace Trjitt.Backend.Arm64Driver

open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.Arm64MemCall Trjitt.Backend.TargetCfgSim
open_private Trjitt.Backend.Arm64Emit.pushFaultTableEntry Trjitt.Backend.Arm64Emit.pushTableU32LE from Trjitt.Backend.Arm64Emit
open_private Trjitt.Backend.Arm64ColdStepper.emitArm64ColdCase Trjitt.Backend.Arm64ColdStepper.emitArm64ReloadGuestRegs
  Trjitt.Backend.Arm64ColdStepper.emitArm64ColdAlu64Cases Trjitt.Backend.Arm64ColdStepper.emitArm64ColdAlu32Cases
  Trjitt.Backend.Arm64ColdStepper.emitArm64ColdMemAndEndianCases Trjitt.Backend.Arm64ColdStepper.emitArm64RefreshFrameTop
  Trjitt.Backend.Arm64ColdStepper.emitArm64ColdJccDispatch Trjitt.Backend.Arm64ColdStepper.emitArm64ColdMidCases
  Trjitt.Backend.Arm64ColdStepper.emitArm64MidCallPush
  from Trjitt.Backend.Arm64ColdStepper

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 8192

/-! ## The target table -/

theorem set_get {o : Array UInt32} {i : Nat} (v : UInt32) (h : i < o.size) : (o.set! i v)[i]! = v := by
  simp [h]

theorem set_get_ne {o : Array UInt32} {i j : Nat} (v : UInt32) (h : i ≠ j) : (o.set! i v)[j]! = o[j]! := by
  simp only [Array.set!_eq_setIfInBounds, getElem!_def, Array.getElem?_setIfInBounds_ne h]

theorem push_get {o : Array UInt32} {j : Nat} (v : UInt32) (h : j < o.size) : (o.push v)[j]! = o[j]! := by
  simp only [getElem!_def, Array.getElem?_push_lt h, Array.getElem?_eq_getElem h]

theorem set_size (o : Array UInt32) (i : Nat) (v : UInt32) : (o.set! i v).size = o.size := by simp

theorem small_id {n : Nat} (h : n < 2 ^ 32) : n.toUInt32.toNat = n := UInt32.toNat_ofNat_of_lt h

/-- The table `o'` was reached from `o` by allocation and by binding ids other than `X`. -/
class KeepsO (X : Nat) (o o' : Array UInt32) : Prop where
  size : o.size ≤ o'.size
  keep : o'.size < 2 ^ 32 → X < o.size → o'[X]! = o[X]!

theorem KeepsO.trans {X : Nat} {o p q : Array UInt32} (h1 : KeepsO X o p) (h2 : KeepsO X p q) : KeepsO X o q where
  size := Nat.le_trans h1.size h2.size
  keep h hx := (h2.keep h (Nat.lt_of_lt_of_le hx h1.size)).trans (h1.keep (Nat.lt_of_le_of_lt h2.size h) hx)

instance (priority := high) KeepsO.refl (X : Nat) (o : Array UInt32) : KeepsO X o o := ⟨Nat.le_refl _, fun _ _ => rfl⟩

instance KeepsO.push {X : Nat} {o p : Array UInt32} [h : KeepsO X o p] (v : UInt32) : KeepsO X o (p.push v) :=
  h.trans ⟨by rw [Array.size_push]; omega, fun _ hx => push_get v hx⟩

theorem KeepsO.set {X : Nat} {o p : Array UInt32} (h : KeepsO X o p) {i : Nat} (v : UInt32) (hi : i ≠ X) : KeepsO X o (p.set! i v) :=
  h.trans ⟨by rw [set_size]; exact Nat.le_refl _, fun _ _ => set_get_ne v hi⟩

/-- A fresh id: binding it keeps every id of the table `o` it was allocated behind. -/
theorem KeepsO.fresh {X n : Nat} {o p : Array UInt32} (h : KeepsO X o p) (v : UInt32) (h1 : o.size ≤ n) (h2 : n ≤ p.size) :
    KeepsO X o (p.set! n.toUInt32.toNat v) where
  size := by rw [set_size]; exact h.size
  keep hs hx := by
    rw [set_size] at hs
    rw [small_id (by omega), set_get_ne v (by omega)]
    exact h.keep hs hx

/-- `y` was reached from `x` by emission that does not bind `X`. -/
structure Keeps (X : Nat) (x y : Cur) : Prop where
  buf  : Grew x.1 y.1
  offs : KeepsO X x.2 y.2

theorem Keeps.trans {X : Nat} {x y z : Cur} (h1 : Keeps X x y) (h2 : Keeps X y z) : Keeps X x z :=
  ⟨h1.buf.trans h2.buf, h1.offs.trans h2.offs⟩

theorem Keeps.refl (X : Nat) (x : Cur) : Keeps X x x := ⟨.refl _, .refl _ _⟩

theorem keeps_put {X : Nat} {x p : Cur} (h : Keeps X x p) (id : UInt32) (f : CodeBuf → CodeBuf) [hf : ∀ b, Grew b (f b)] (hi : id.toNat ≠ X) :
    Keeps X x (put id f p) := ⟨h.buf.trans (hf _), h.offs.set _ hi⟩

/-! ## Loops -/

theorem loop_inv {τ : Type} (P : Nat → τ → Prop) {g : Nat → τ → τ} (h : ∀ i t, P i t → P (i + 1) (g i t)) :
    ∀ n i t, P i t → P (i + n) (loop g i n t)
  | 0, _, _, ht => ht
  | n + 1, i, t, ht => by
    have := loop_inv P h n (i + 1) (g i t) (h i t ht)
    rw [show i + (n + 1) = i + 1 + n by omega]
    exact this

/-! ## Slots and blocks -/

theorem allocFaults_keeps (X : Nat) (l : List (TrapSite × ExitCode × UInt32 × UInt32)) (pc cu : Nat) :
    ∀ t o q, KeepsO X o (allocFaults l pc cu t o q).2.1 := by
  induction l with
  | nil => intro t o q; exact .refl _ _
  | cons x l ih => intro t o q; exact KeepsO.trans (KeepsO.push (h := .refl _ _) _) (ih _ _ _)

theorem allocMemCall_keeps (X : Nat) (k? : Option StubKey) (o : Array UInt32) (q : Array QueuedMemCall) :
    KeepsO X o (allocMemCall k? o q).2.1 := by
  unfold allocMemCall
  cases k? with
  | none => exact .refl _ _
  | some k =>
    dsimp only
    cases findMemCall q k with
    | none =>
      dsimp only
      split
      · exact .push (h := .refl _ _) _
      · exact .refl _ _
    | some _ => exact .refl _ _

section Phases
variable (ir : PackedIrProg) (plan : MachPlan)

theorem keeps_slot (X : Nat) (isl : UInt32) (bi stop k : Nat) (t : SlotSt) :
    Keeps X (t.buf, t.offs) ((slotNext ir plan isl bi stop k t).buf, (slotNext ir plan isl bi stop k t).offs) := by
  unfold slotNext
  split
  · dsimp only
    split <;> exact ⟨inferInstance, (allocFaults_keeps _ _ _ _ _ _ _).trans (allocMemCall_keeps _ _ _ _)⟩
  · exact .refl _ _

theorem keeps_slots (X : Nat) (isl : UInt32) (bi stop n k : Nat) (t : SlotSt) :
    Keeps X (t.buf, t.offs) ((loop (slotNext ir plan isl bi stop) k n t).buf, (loop (slotNext ir plan isl bi stop) k n t).offs) := by
  induction n generalizing k t with
  | zero => exact .refl _ _
  | succ n ih => exact (keeps_slot ir plan X isl bi stop k t).trans (ih _ _)

omit ir plan in
/-- A window check binds a fresh id. -/
theorem keeps_guard (X tbl : Nat) (d : UInt32) (t : SlotSt) (g : WindowGuardPlan) :
    Keeps X (t.buf, t.offs) ((guardAt tbl d t g).buf, (guardAt tbl d t g).offs) := by
  refine ⟨?_, KeepsO.fresh (n := (t.offs.push 0).size) (.push (h := .push (h := .refl X t.offs) _) _) _ (by rw [Array.size_push]; omega) (by rw [Array.size_push _ (xs := t.offs.push 0)]; omega)⟩
  show Grew t.buf (emitArm64IndexedWinGuard t.buf g tbl t.offs.size.toUInt32 true)
  unfold emitArm64IndexedWinGuard emitArm64SubSpanFlagsToBuf
  dsimp only
  infer_instance

omit ir plan in
theorem keeps_guards (X : Nat) (d : UInt32) (l : List WindowGuardPlan) : ∀ t : SlotSt, Keeps X (t.buf, t.offs) ((l.foldl (guardNext d) t).buf, (l.foldl (guardNext d) t).offs) := by
  induction l with
  | nil => exact fun t => .refl _ _
  | cons g l ih => exact fun t => (keeps_guard X _ d t g).trans (ih _)

theorem keeps_sliceHead (X bi k : Nat) (t : SlotSt) : Keeps X (t.buf, t.offs) ((sliceHead ir plan bi k t).buf, (sliceHead ir plan bi k t).offs) := by
  cases h : (guardsOf (sliceAt ir plan bi k).kind).isEmpty
  · rw [sliceHead_checks rfl h]
    exact Keeps.trans (y := (t.buf, (t.offs.push 0).push 0)) ⟨.refl _, .push (h := .push (h := .refl _ _) _) _⟩
      (keeps_guards X _ _ (checksFrom plan bi (sliceAt ir plan bi k) t))
  · unfold sliceHead
    dsimp only
    rw [ite_eq_left h]
    exact ⟨.refl _, .push (h := .refl _ _) _⟩

theorem keeps_sliceSlots (X : Nat) (isl : UInt32) (bi k : Nat) (t : SlotSt) :
    Keeps X (t.buf, t.offs) ((sliceSlots ir plan isl bi k t).buf, (sliceSlots ir plan isl bi k t).offs) :=
  (keeps_sliceHead ir plan X bi k t).trans (keeps_slots ir plan X isl bi _ _ _ _)

omit ir plan in
instance grew_edge {a b : CodeBuf} [g : Grew a b] (e : EmitEnv) (pc : Nat) (op : IrOpView) (cost child body : UInt32) : Grew a (emitSharedEdgeToBuf b e pc op cost child body) := by
  unfold emitSharedEdgeToBuf emitPayToBuf
  dsimp only
  split <;> dsimp only <;> infer_instance

/-- Behind the slots of a slice only code follows. -/
theorem edge_rest (isl : UInt32) (bi k : Nat) (t : SlotSt) : Grew t.buf (sliceEdge ir plan isl bi k t).buf ∧ (sliceEdge ir plan isl bi k t).offs = t.offs ∧
    (sliceEdge ir plan isl bi k t).faults = t.faults ∧ (sliceEdge ir plan isl bi k t).misses = t.misses ∧ (sliceEdge ir plan isl bi k t).deopts = t.deopts ∧
    (sliceEdge ir plan isl bi k t).ld = t.ld ∧ (sliceEdge ir plan isl bi k t).wr = t.wr := by
  unfold sliceEdge
  split
  · exact ⟨inferInstance, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨.refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem edge_memCalls (isl : UInt32) (bi k : Nat) (t : SlotSt) : (sliceEdge ir plan isl bi k t).memCalls = t.memCalls := by
  unfold sliceEdge
  split <;> rfl

omit ir in
theorem bindBody_size (bi k : Nat) (v : UInt32) (o : Array UInt32) : (bindBody plan bi k v o).size = o.size := by
  unfold bindBody; split
  · exact set_size _ _ _
  · rfl

omit ir in
theorem KeepsO.body {X bi k : Nat} {o p : Array UInt32} (h : KeepsO X o p) (hX : k = 0 → bodyAt plan bi ≠ X) (v : UInt32) : KeepsO X o (bindBody plan bi k v p) := by
  unfold bindBody; split
  · rename_i hk; exact h.set _ (hX (by simpa using hk))
  · exact h

theorem keeps_slice {X : Nat} (isl : UInt32) (bi k : Nat) (t : SlotSt) (hX : k = 0 → bodyAt plan bi ≠ X) :
    Keeps X (t.buf, t.offs) ((sliceNext ir plan isl bi k t).buf, (sliceNext ir plan isl bi k t).offs) := by
  have h := keeps_sliceSlots ir plan X isl bi k t
  exact ⟨h.buf.trans (edge_rest ir plan isl bi k _).1, (h.offs.fresh _ (Nat.le_refl _) h.offs.size).body plan hX _⟩

theorem keeps_slices {X : Nat} (isl : UInt32) (bi : Nat) (n k : Nat) (t : SlotSt) (hX : k = 0 → bodyAt plan bi ≠ X) :
    Keeps X (t.buf, t.offs) ((loop (sliceNext ir plan isl bi) k n t).buf, (loop (sliceNext ir plan isl bi) k n t).offs) := by
  induction n generalizing k t with
  | zero => exact .refl _ _
  | succ n ih => exact (keeps_slice ir plan isl bi k t hX).trans (ih _ _ (fun h => absurd h (Nat.succ_ne_zero _)))

/-- The word in front of the last operation lies behind `a`. -/
def LastIn (a : Nat) (t : SlotSt) : Prop := ∃ m, t.last = m.toUInt32 ∧ a ≤ m ∧ m ≤ t.buf.bytes.size ∧ (a % 4 = 0 → m % 4 = 0 ∧ t.buf.bytes.size % 4 = 0)

theorem LastIn.grow {a : Nat} {t u : SlotSt} (h : LastIn a t) (e : u.last = t.last) (g : Grew t.buf u.buf) : LastIn a u := by
  obtain ⟨m, h1, h2, h3, h4⟩ := h
  exact ⟨m, e.trans h1, h2, Nat.le_trans h3 g.le, fun ha => ⟨(h4 ha).1, g.al (h4 ha).2⟩⟩

theorem last_slot (isl : UInt32) (bi stop k : Nat) {a : Nat} (t : SlotSt) (h : LastIn a t) : LastIn a (slotNext ir plan isl bi stop k t) := by
  obtain ⟨m, h1, h2, h3, h4⟩ := h
  unfold slotNext
  split
  · dsimp only
    split
    · rename_i pair _
      have g : Grew t.buf (t.buf.emitArm64Word pair.word) := inferInstance
      exact ⟨_, rfl, Nat.le_trans h2 h3, g.le, fun ha => ⟨(h4 ha).2, g.al (h4 ha).2⟩⟩
    · have g : Grew t.buf (emitOpToBuf t.buf (slotEnv ir plan isl bi (slotTraps ir plan plan.blocks[bi]!.blockMaxCu.toNat t).1
          (slotMemCall ir plan bi (slotTraps ir plan plan.blocks[bi]!.blockMaxCu.toNat t).2.1 t).1) t.pc (ir.getSlot t.pc)) := inferInstance
      exact ⟨_, rfl, Nat.le_trans h2 h3, g.le, fun ha => ⟨(h4 ha).2, g.al (h4 ha).2⟩⟩
  · exact ⟨m, h1, h2, h3, h4⟩

theorem last_slots (isl : UInt32) (bi stop : Nat) {a : Nat} : ∀ (n k : Nat) (t : SlotSt), LastIn a t → LastIn a (loop (slotNext ir plan isl bi stop) k n t)
  | 0, _, _, h => h
  | n + 1, k, t, h => last_slots isl bi stop n (k + 1) _ (last_slot ir plan isl bi stop k t h)

omit ir plan in
theorem guards_last (d : UInt32) : ∀ (l : List WindowGuardPlan) (t : SlotSt), (l.foldl (guardNext d) t).last = t.last
  | [], _ => rfl
  | g :: l, t => guards_last d l (guardNext d t g)

theorem last_slice (isl : UInt32) (bi k : Nat) {a : Nat} (t : SlotSt) (h : LastIn a t) : LastIn a (sliceNext ir plan isl bi k t) := by
  have h0 : LastIn a (sliceHead ir plan bi k t) := h.grow (by
    unfold sliceHead; dsimp only; split
    · rfl
    · rw [guards_last]) (keeps_sliceHead ir plan 0 bi k t).buf
  have h1 : LastIn a (sliceSlots ir plan isl bi k t) := last_slots ir plan isl bi _ _ _ _ h0
  exact h1.grow (by show (sliceEdge ir plan isl bi k _).last = _; unfold sliceEdge; split <;> rfl) (edge_rest ir plan isl bi k _).1

/-- **The label of a block's last operation lies in the block.** -/
theorem last_block (isl : UInt32) (bi : Nat) (t : HotSt) : LastIn (blockHead plan bi t).buf.bytes.size (blockSlots ir plan isl bi t) := by
  have key : ∀ (n k : Nat) (u : SlotSt), LastIn (blockHead plan bi t).buf.bytes.size u → LastIn (blockHead plan bi t).buf.bytes.size (loop (sliceNext ir plan isl bi) k n u) := by
    intro n
    induction n with
    | zero => exact fun _ _ h => h
    | succ n ih => exact fun k u h => ih (k + 1) _ (last_slice ir plan isl bi k u h)
  exact key _ _ _ ⟨_, rfl, Nat.le_refl _, Nat.le_refl _, fun h => ⟨h, h⟩⟩

omit ir in
/-- `X` is none of the three ids of a block from `lo` to `hi`: its label, the word behind its checks, the word in front of its last operation. -/
def Apart (X lo hi : Nat) : Prop := ∀ i, lo ≤ i → i < hi → i ≠ X ∧ bodyAt plan i ≠ X ∧ lastAt plan i ≠ X

omit ir in
theorem apart_big {X lo hi : Nat} (h : plan.blocks.size + 29 + plan.blocks.size + plan.blocks.size ≤ X) (hh : hi ≤ plan.blocks.size) : Apart plan X lo hi := fun i h1 h2 => by
  unfold bodyAt lastAt; omega

omit ir in
theorem apart_id {X lo hi : Nat} (h : X < lo ∨ hi ≤ X) (hX : X < plan.blocks.size) : Apart plan X lo hi := fun i h1 h2 => by unfold bodyAt lastAt; omega

omit ir in
theorem apart_body {j lo hi : Nat} (h : j < lo ∨ hi ≤ j) (hh : hi ≤ plan.blocks.size) (hj : j < plan.blocks.size) : Apart plan (bodyAt plan j) lo hi := fun i h1 h2 => by unfold bodyAt lastAt; omega

omit ir in
theorem apart_last {j lo hi : Nat} (h : j < lo ∨ hi ≤ j) (hh : hi ≤ plan.blocks.size) : Apart plan (lastAt plan j) lo hi := fun i h1 h2 => by unfold bodyAt lastAt; omega

omit ir in
theorem apart_max {i : Nat} (h : plan.blocks.size + 29 + plan.blocks.size + plan.blocks.size < 2 ^ 32) (hi : i < plan.blocks.size) :
    i ≠ 2 ^ 32 ∧ bodyAt plan i ≠ 2 ^ 32 ∧ lastAt plan i ≠ 2 ^ 32 := by
  unfold bodyAt lastAt; omega

/-- Block `bi` binds its own three ids and fresh ones. -/
theorem keeps_block {X : Nat} (isl : UInt32) (stop bi : Nat) (t : HotSt) (hX : bi ≠ X ∧ bodyAt plan bi ≠ X ∧ lastAt plan bi ≠ X) :
    Keeps X (t.buf, t.offs) ((blockNext ir plan isl stop bi t).buf, (blockNext ir plan isl stop bi t).offs) := by
  have hs := keeps_slices ir plan isl bi (plan.blocks[bi]!.slices.size - 0) 0 (blockHead plan bi t) (fun _ => hX.2.1)
  have h0 : KeepsO X t.offs (blockHead plan bi t).offs := .push (h := (KeepsO.refl X t.offs).set _ hX.1) _
  have h1 : Grew t.buf (blockHead plan bi t).buf := by unfold blockHead; infer_instance
  refine ⟨h1.trans (hs.buf.trans ?_), (h0.trans hs.offs).set _ hX.2.2⟩
  show Grew (blockSlots ir plan isl bi t).buf (islandJump _ _ _ _ _)
  unfold islandJump; infer_instance

theorem keeps_hot {X : Nat} (isl : UInt32) (stop : Nat) (n lo : Nat) (t : HotSt) (hX : Apart plan X lo (lo + n)) :
    Keeps X (t.buf, t.offs) ((loop (blockNext ir plan isl stop) lo n t).buf, (loop (blockNext ir plan isl stop) lo n t).offs) := by
  induction n generalizing lo t with
  | zero => exact .refl _ _
  | succ n ih => exact (keeps_block ir plan isl stop lo t (hX lo (Nat.le_refl _) (by omega))).trans (ih _ _ (fun i h1 h2 => hX i (by omega) (by omega)))

/-! ## Stubs -/

/-- The fault table with one more entry. -/
def entryOf (t : ByteArray) (pc refund : Nat) (code : ExitCode) (kind len : UInt32) : ByteArray :=
  pushFaultTableEntry t pc refund code kind len

/-- One fault stub. -/
def faultNext (e : EmitEnv) (h : UInt32) (q : CodeBuf × Array UInt32 × ByteArray × UInt32) (x : QueuedFaultStub) :
    CodeBuf × Array UInt32 × ByteArray × UInt32 :=
  if x.cuRefund < 65536 then
    (emitArm64CompactIdxJump q.1 q.2.2.2 h, q.2.1.set! x.targetId.toNat q.1.bytes.size.toUInt32,
      entryOf q.2.2.1 x.haltPc x.cuRefund x.exitCode x.faultKind x.faultLen, q.2.2.2 + 1)
  else (emitFaultStubToBuf q.1 e x.haltPc x.cuRefund x.exitCode x.faultKind x.faultLen,
      q.2.1.set! x.targetId.toNat q.1.bytes.size.toUInt32, q.2.2.1, q.2.2.2)

theorem faultStubs_eq (e : EmitEnv) (h : UInt32) (xs : Array QueuedFaultStub) (b : CodeBuf) (o : Array UInt32) (t : ByteArray) (c : UInt32) :
    emitFaultStubs e h xs b o t c = xs.toList.foldl (faultNext e h) (b, o, t, c) := by
  unfold emitFaultStubs
  rw [← Array.foldl_toList]
  rfl

theorem keeps_fault {X : Nat} (e : EmitEnv) (h : UInt32) (q : CodeBuf × Array UInt32 × ByteArray × UInt32) (x : QueuedFaultStub)
    (hX : x.targetId.toNat ≠ X) : Keeps X (q.1, q.2.1) ((faultNext e h q x).1, (faultNext e h q x).2.1) := by
  unfold faultNext
  split <;> exact ⟨inferInstance, (KeepsO.refl _ _).set _ hX⟩

theorem keeps_faults {X : Nat} (e : EmitEnv) (h : UInt32) (xs : List QueuedFaultStub) (hX : ∀ x ∈ xs, x.targetId.toNat ≠ X) :
    ∀ q, Keeps X (q.1, q.2.1) ((xs.foldl (faultNext e h) q).1, (xs.foldl (faultNext e h) q).2.1) := by
  induction xs with
  | nil => exact fun _ => .refl _ _
  | cons x l ih =>
    exact fun q => (keeps_fault e h q x (hX x (List.mem_cons_self ..))).trans (ih (fun y hy => hX y (List.mem_cons_of_mem _ hy)) _)

end Phases

/-! ## The cold stepper -/

theorem grew_b (b : CodeBuf) (t : UInt32) : Grew b (emitBToTarget b t) := inferInstance
theorem grew_bcond (b : CodeBuf) (w : BitVec 32) (c : BitVec 4) (t : UInt32) (n : Bool) :
    Grew b (emitBcondToTarget (b.emitArm64Word w) c t n) := inferInstance

theorem keeps_case {X : Nat} {x p : Cur} (h : Keeps X x p) (tag : UInt8) (f : CodeBuf → CodeBuf) (l : UInt32) [hf : ∀ b, Grew b (f b)] :
    Keeps X x (emitArm64ColdCase p tag f l) := by
  obtain ⟨b, o⟩ := p
  unfold emitArm64ColdCase
  dsimp only at h ⊢
  refine ⟨h.buf.trans ?_, KeepsO.fresh (.push (h := h.offs) _) _ h.offs.size (by rw [Array.size_push]; exact Nat.le_succ _)⟩
  refine Grew.trans ?_ (grew_b _ l)
  exact Grew.trans (b := emitBcondToTarget (b.emitArm64Word _) _ _ _) (grew_bcond _ _ _ _ _) (hf _)

theorem keeps_alu64 {X : Nat} {x p : Cur} (h : Keeps X x p) (a b c : UInt32) : Keeps X x (emitArm64ColdAlu64Cases p a b c) := by
  unfold emitArm64ColdAlu64Cases
  dsimp only
  repeat (refine keeps_case ?_ _ _ _)
  exact h

theorem keeps_alu32 {X : Nat} {x p : Cur} (h : Keeps X x p) (a b c : UInt32) : Keeps X x (emitArm64ColdAlu32Cases p a b c) := by
  unfold emitArm64ColdAlu32Cases
  dsimp only
  repeat (refine keeps_case ?_ _ _ _)
  exact h

theorem keeps_mem {X : Nat} {x p : Cur} (h : Keeps X x p) (a b c d e f : UInt32) : Keeps X x (emitArm64ColdMemAndEndianCases p a b c d e f) := by
  unfold emitArm64ColdMemAndEndianCases
  dsimp only
  repeat (refine keeps_case ?_ _ _ _)
  exact h

section
variable {a : CodeBuf} {p : Cur} [g : Grew a p.1] (x y z u v w : UInt32)
include g
instance : Grew a (emitArm64ColdAlu64Cases p x y z).1 := g.trans (keeps_alu64 (X := 0) (.refl _ _) x y z).buf
instance : Grew a (emitArm64ColdAlu32Cases p x y z).1 := g.trans (keeps_alu32 (X := 0) (.refl _ _) x y z).buf
instance : Grew a (emitArm64ColdMemAndEndianCases p x y z u v w).1 := g.trans (keeps_mem (X := 0) (.refl _ _) x y z u v w).buf
instance (f : Bool) {b : CodeBuf} [Grew a b] : Grew a (emitArm64RefreshFrameTop f b) := by unfold emitArm64RefreshFrameTop; grow
end

/-- `KeepsO` with room for `m` fresh ids. -/
structure Fresh (X m : Nat) (o p : Array UInt32) : Prop extends KeepsO X o p where
  room : o.size + m ≤ p.size

theorem Fresh.set {X m n : Nat} {o p : Array UInt32} (h : Fresh X m o p) (v : UInt32) (h1 : o.size ≤ n) (h2 : n ≤ o.size + m) :
    Fresh X m o (p.set! n.toUInt32.toNat v) :=
  ⟨h.toKeepsO.fresh v h1 (Nat.le_trans h2 h.room), by rw [set_size]; exact h.room⟩

theorem Fresh.keeps {X m : Nat} {o : Array UInt32} {p q : Cur} (h : Fresh X m o p.2) (hq : ∀ p', Keeps X p' p → Keeps X p' q) :
    Fresh X m o q.2 :=
  have := (hq p (.refl _ _)).offs
  ⟨h.toKeepsO.trans this, Nat.le_trans h.room this.size⟩

/-- **The cold stepper binds only its own labels.** -/
theorem keeps_core (X : Nat) (b : CodeBuf) (o : Array UInt32) (t1 t2 t3 t4 t5 t6 : UInt32) (n : Nat) (f : Bool) :
    Keeps X (b, o) (emitArm64ColdStepperCore b o t1 t2 t3 t4 t5 t6 none n f) := by
  unfold emitArm64ColdStepperCore
  dsimp only
  simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
  constructor
  · dsimp only
    infer_instance
  refine Fresh.toKeepsO (m := 28) ?_
  simp only [Array.size_push]
  iterate 10 (refine Fresh.set ?_ _ (by omega) (by omega))
  refine Fresh.keeps ?_ (fun _ h => keeps_mem h _ _ _ _ _ _)
  refine Fresh.keeps ?_ (fun _ h => keeps_alu32 h _ _ _)
  refine Fresh.keeps ?_ (fun _ h => keeps_alu64 h _ _ _)
  dsimp only
  iterate 8 (refine Fresh.set ?_ _ (by omega) (by omega))
  refine ⟨?_, by simp only [Array.size_push]; omega⟩
  iterate 28 (refine KeepsO.push (h := ?_) _)
  exact .refl _ _

/-! ## The mid-block stepper -/

/-- Binding an id that was allocated in front of `q`'s own ids. -/
theorem KeepsO.label {X : Nat} {o q : Array UInt32} (h : KeepsO X o q) (v : UInt32) : KeepsO X o ((q.push 0).set! q.size.toUInt32.toNat v) :=
  .fresh (.push (h := h) _) _ h.size (by rw [Array.size_push]; omega)

theorem keeps_foldl_b {X : Nat} {α : Type} (f : Cur → α → Cur) (hf : ∀ q x, Keeps X q (f q x)) (l : List α) (p : Cur) (t : UInt32) :
    Keeps X p (emitBToTarget (l.foldl f p).1 t, (l.foldl f p).2) := by
  have key : ∀ (l : List α) (p : Cur), Keeps X p (l.foldl f p) := fun l => by
    induction l with
    | nil => exact fun _ => .refl _ _
    | cons x l ih => exact fun p => (hf p x).trans (ih _)
  exact ⟨(key l p).buf.trans (grew_b _ _), (key l p).offs⟩

theorem keeps_jcc {X : Nat} {x p : Cur} (h : Keeps X x p) (w : Bool) (a b : UInt32) : Keeps X x (emitArm64ColdJccDispatch p w a b) := by
  obtain ⟨c, o⟩ := p
  unfold emitArm64ColdJccDispatch
  dsimp only
  refine Keeps.trans ?_ (keeps_foldl_b _ (fun q y => ?_) _ _ _)
  · refine ⟨h.buf.trans ?_, KeepsO.label h.offs _⟩
    infer_instance
  · obtain ⟨q1, q2⟩ := q
    obtain ⟨y1, y2⟩ := y
    refine ⟨?_, KeepsO.label (.refl _ _) _⟩
    dsimp only
    infer_instance

/-- A label allocated in front of what `J` emits, and bound behind it. -/
theorem keeps_label {X : Nat} {x p : Cur} (h : Keeps X x p) {J : Cur → Cur} (hJ : ∀ p, Keeps X p (J p)) {b' : CodeBuf} (hb : Grew p.1 b') (v : UInt32) :
    Keeps X x ((J (b', p.2.push 0)).1, (J (b', p.2.push 0)).2.set! p.2.size.toUInt32.toNat v) := by
  have k := hJ (b', p.2.push 0)
  have hs : (p.2.push 0).size ≤ (J (b', p.2.push 0)).2.size := k.offs.size
  rw [Array.size_push] at hs
  exact ⟨h.buf.trans (hb.trans k.buf), KeepsO.fresh ((KeepsO.push (h := h.offs) _).trans k.offs) _ h.offs.size (by omega)⟩

section
variable {a b : CodeBuf} [g : Grew a b]
include g
instance (v : Version) (c : AgaveConfig) : Grew a (emitArm64MidCallPush b v c) := by unfold emitArm64MidCallPush; grow
end

set_option linter.tactic.unusedName false in
attribute [local irreducible] emitArm64ColdJccDispatch emitArm64ColdCase in
theorem keeps_mid {X : Nat} {x p : Cur} (h : Keeps X x p) (mc : Arm64ColdMidConfig) (l1 l2 l3 l4 l5 l6 l7 l8 l9 : UInt32) :
    Keeps X x (emitArm64ColdMidCases p mc l1 l2 l3 l4 l5 l6 l7 l8 l9) := by
  unfold emitArm64ColdMidCases
  dsimp (config := {zeta := false}) only
  extract_lets md dc s1 s2 q1 n1 o1 b1 b2 s3 b3 o3 o4 n2 o5 b5 b6 s4 b7 o7 o8 s5 s6 s7 s8 b9 _ _ _
  haveI hdc : ∀ (a b : CodeBuf) [Grew a b], Grew a (dc b) := fun a b _ => by dsimp only [dc]; infer_instance
  have k2 : Keeps X x s2 := keeps_case (keeps_case h _ _ _) _ _ _
  clear_value dc
  have k3 : Keeps X x ((emitArm64ColdJccDispatch (b1, n1) false l1 l2).1, b2) :=
    keeps_label k2 (J := fun p => emitArm64ColdJccDispatch p false l1 l2) (fun p => keeps_jcc (.refl _ _) _ _ _) (grew_bcond _ _ _ _ _) _
  have k5 : Keeps X x o5 :=
    keeps_label k3 (J := fun p => emitArm64ColdJccDispatch p true l1 l2) (fun p => keeps_jcc (.refl _ _) _ _ _) (grew_bcond _ _ _ _ _) _
  have k6 : Keeps X x b5 := keeps_case (hf := fun b => by (try dsimp only); infer_instance) k5 _ _ _
  have k7 : Keeps X x b6 := by
    dsimp only [b6]
    split
    · exact keeps_case (hf := fun b => by (try dsimp only); infer_instance) k6 _ _ _
    · exact k6
  have k8 : Keeps X x s4 := keeps_case (hf := fun b => by (try dsimp only); infer_instance) k7 _ _ _
  refine ⟨k8.buf.trans ?_, KeepsO.label k8.offs _⟩
  dsimp only [b9, s8, s7, s6, s5, o8]
  infer_instance

set_option maxHeartbeats 3000000 in
attribute [local irreducible] emitArm64ColdMidCases emitArm64ColdMemAndEndianCases emitArm64ColdAlu32Cases emitArm64ColdAlu64Cases Array.set! Array.push in
/-- **The cold stepper with its mid-block half binds only its own labels.** -/
theorem keeps_core_mid (X : Nat) (b : CodeBuf) (o : Array UInt32) (t1 t2 t3 t4 t5 t6 : UInt32) (mc : Arm64ColdMidConfig) (n : Nat) (f : Bool) :
    Keeps X (b, o) (emitArm64ColdStepperCore b o t1 t2 t3 t4 t5 t6 (some mc) n f) := by
  unfold emitArm64ColdStepperCore
  dsimp only
  simp only [Option.isSome_some, ite_true]
  haveI gm : ∀ (a : CodeBuf) (p : Cur) (l1 l2 l3 l4 l5 l6 l7 l8 l9 : UInt32) [Grew a p.1], Grew a (emitArm64ColdMidCases p mc l1 l2 l3 l4 l5 l6 l7 l8 l9).1 :=
    fun a p l1 l2 l3 l4 l5 l6 l7 l8 l9 g => g.trans (keeps_mid (X := 0) (.refl _ _) mc l1 l2 l3 l4 l5 l6 l7 l8 l9).buf
  constructor
  · dsimp only
    infer_instance
  have hM : ∀ (p : Cur) (l1 l2 l3 l4 l5 l6 l7 l8 l9 : UInt32), Fresh X 28 o p.2 → Fresh X 28 o (emitArm64ColdMidCases p mc l1 l2 l3 l4 l5 l6 l7 l8 l9).2 :=
    fun p l1 l2 l3 l4 l5 l6 l7 l8 l9 h => h.keeps (fun _ h => keeps_mid h mc l1 l2 l3 l4 l5 l6 l7 l8 l9)
  dsimp only
  generalize hA : emitArm64ColdMidCases _ mc _ _ _ _ _ _ _ _ _ = M
  have hF : Fresh X 28 o M.2 := by
    rw [← hA]
    refine hM _ _ _ _ _ _ _ _ _ _ ?_
    simp only [Array.size_push]
    refine Fresh.keeps ?_ (fun _ h => keeps_mem h _ _ _ _ _ _)
    refine Fresh.keeps ?_ (fun _ h => keeps_alu32 h _ _ _)
    refine Fresh.keeps ?_ (fun _ h => keeps_alu64 h _ _ _)
    dsimp only
    iterate 8 (refine Fresh.set ?_ _ (by omega) (by omega))
    refine ⟨?_, by simp only [Array.size_push]; omega⟩
    iterate 28 (refine KeepsO.push (h := ?_) _)
    exact .refl _ _
  clear hA hM
  have hr := hF.room
  replace hF := hF.toKeepsO
  generalize M.2 = oM at *
  simp only [Array.size_push, set_size]
  repeat first
    | exact hF
    | (refine KeepsO.fresh ?_ _ (by omega) (by (try simp only [Array.size_push, set_size]); omega))
    | (refine KeepsO.push (h := ?_) _)

theorem keeps_core_any (X : Nat) (b : CodeBuf) (o : Array UInt32) (t1 t2 t3 t4 t5 t6 : UInt32) (mc : Option Arm64ColdMidConfig) (n : Nat) (f : Bool) :
    Keeps X (b, o) (emitArm64ColdStepperCore b o t1 t2 t3 t4 t5 t6 mc n f) := by
  cases mc with
  | none => exact keeps_core X b o t1 t2 t3 t4 t5 t6 n f
  | some mc => exact keeps_core_mid X b o t1 t2 t3 t4 t5 t6 mc n f

#trjitt_verify_axioms keeps_block
#trjitt_verify_axioms keeps_core_any

end Trjitt.Backend.Arm64Driver
