import Trjitt.Backend.X64Fixups
import Trjitt.Backend.X64LazyAppends

/-!
# Layout of the lazily emitted images

`X64Lazy.faults`, the tail of `X64Lazy.compileFunction` (entry table, publisher links and the
dispatch stubs of uncached edges) and `X64Lazy.runtime` as explicit folds over the production
emitters, with the facts the link proofs of `X64LazyLinkProofs` need about them.
-/

namespace Trjitt.Backend.X64Lazy
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Emit.X64Encoder
open X64IsaLemmas X64Emit X64CodeBuf X64EmitOps
open Trjitt.Backend.TargetCfgSim

/-! ## `faults` -/

/-- The out-of-line fault stubs of a fragment: `mov eax, faultIdx; jmp faultShared` each. -/
def faultStubsOf (st : EmitState) : EmitState :=
  st.faultStubs.foldl (fun s f =>
    (s.markTargetHere f.targetId).withCb fun b =>
      emitJmpFixup (emitMov32ri b rax f.faultIdx) st.targets.faultShared) st

theorem faults_eq (st : EmitState) :
    faults st =
      if (!st.faultStubs.isEmpty) = true then
        (((faultStubsOf st).markTargetHere st.targets.faultShared).withCb fun b =>
            emitX64FaultShared b st.targets st.targets.epilogueCommon).markTargetHere st.targets.faultTable |>.withCb fun b =>
          st.faultDescs.foldl (fun b d =>
            (((b.emitU32LE d.haltPc).emitU16LE d.cuRefund).emitU8 d.exitCode).emitU8 d.auxInfo) b
      else faultStubsOf st := by
  unfold faults faultStubsOf
  simp only [Id.run]
  rw [Array.forIn_pure_yield_eq_foldl]
  simp only [pure_bind]
  split <;> rfl

theorem faultStubsOf_targets (st : EmitState) : (faultStubsOf st).targets = st.targets := by
  unfold faultStubsOf
  rw [← Array.foldl_toList]
  generalize st.targets.faultShared = fs
  generalize st.faultStubs.toList = l
  induction l generalizing st with
  | nil => rfl
  | cons f l ih =>
    rw [List.foldl_cons, ih]
    simp

theorem faults_targets (st : EmitState) : (faults st).targets = st.targets := by
  rw [faults_eq]
  split
  · simp [faultStubsOf_targets]
  · exact faultStubsOf_targets st

/-- A fragment that recorded no fault stub is left alone. -/
theorem faults_of_noStubs (st : EmitState) (h : st.faultStubs = #[]) : faults st = st := by
  rw [faults_eq, h]
  simp [faultStubsOf, h]

theorem lazyTargets_faults {st : EmitState} (h : LazyTargets st.targets) :
    LazyTargets (faults st).targets := by
  rw [faults_targets]; exact h

/-! ## `compileFunction`: worklist, entry table, links and dispatch stubs -/

/-- The worklist loop of `compileFunction`: the emitted blocks, their labels and the pending
    list, before the entry table is written and the uncached edges get their stubs. -/
def compileBlocks (ir : PackedIrProg) (entry : UInt32) (slow : UInt8) (published : ByteArray) :
    EmitState × Std.HashMap Nat UInt32 × List Nat := Id.run do
  let n := ir.numSlots
  let done : BitSet := ⟨n, published⟩
  let plan : MachPlan := {
    version := ir.version, cfg := ir.cfg, numSlots := n.toUInt32,
    hasInternalCalls := true, hasSyscalls := true, hasCallReg := true, entryPc := entry,
    entryBlockId := 0, blocks := #[], coldOocDescs := #[], faultDescs := #[], callxTable := #[] }
  let mut s := initial n
  let t := s.targets
  let mut labels : Std.HashMap Nat UInt32 := {}
  -- Bound cold work in functions with large instruction dispatch trees.
  let limit := 24
  let mut todo := [entry.toNat]
  for _ in [:2*n+1] do
    let pc :: rest := todo | break
    todo := rest
    if labels.contains pc || pc >= n then continue
    if (done.test pc && slow == 0) || labels.size >= limit then continue
    labels := labels.insert pc s.cb.bytes.size.toUInt32
    let block := nextBlock ir pc
    let cost := block.insnCount
    let cur := block.endPc
    let mut last := IrOpView.empty
    if slow == 0 then
      let (st, op) := emitCompactInsnLoop ir plan cost pc (debitBlock s pc cost) (some done)
      s := st
      last := op
    else
      let mut pos := pc
      for _ in [:cost] do
        s := s.withCb fun b =>
          let b := emitMov32ri b rcx pos.toUInt32
          let b := emitJccFixup (emitTest64rr b x64Cu x64Cu) .le t.oocPureShared
          emitAlu64ri32 b .sub x64Cu 1
        last := decoded ir pos
        s := emitOp ir plan s pos 0 last
        pos := pos + opSlotAdvance last
    let succ := successors last cur
    -- Keep the linear trace and loop headers ahead of distant forward
    -- error paths. A displaced fallthrough always gets an explicit edge.
    let pending := match succ with
      | [fall, target] =>
        if target < cur && !labels.contains target && !done.test target then [target, fall]
        else if target > cur + 32 then [fall]
        else [fall, target]
      | _ => succ
    let needsJump := slow != 0 || cur >= n || labels.contains cur || done.test cur ||
      labels.size >= limit || pending.head? != some cur
    if succ.head? == some cur && needsJump && !(last matches .ja _) then
      s := s.withCb fun b => emitJmpFixup b (resolveJumpTarget t cur)
    if slow != 0 then break
    todo := pending ++ todo
  return (s, labels, todo)

/-- The entry table: `(pc, offset)` as two little-endian `u32` per label. -/
def entriesOf (labels : Std.HashMap Nat UInt32) : ByteArray :=
  (labels.toList.foldl (fun cb x => (cb.emitU32LE x.1.toUInt32).emitU32LE x.2)
    (CodeBuf.emptyWithCapacity (8 * labels.size))).bytes

/-- One fixup of the last loop of `compileFunction`: record a publisher link when the target is
    an already published leader, and give an unlabelled intra-function target a dispatch stub
    `mov edx, id; jmp pcTable` whose offset becomes the target's label. -/
def stubStep (n : Nat) (done : BitSet) (slow : UInt8) (pcTable : UInt32)
    (acc : EmitState × Std.HashMap Nat UInt32 × CodeBuf) (f : Fixup) :
    EmitState × Std.HashMap Nat UInt32 × CodeBuf :=
  if (decide (f.2.1.toNat < n) && done.test f.2.1.toNat && slow == 0) = true then
    if (decide (f.2.1.toNat < n) && !acc.2.1.contains f.2.1.toNat) = true then
      (acc.1.withCb fun b => emitJmpFixup (emitMov32ri b rdx f.2.1) pcTable,
        acc.2.1.insert f.2.1.toNat acc.1.cb.bytes.size.toUInt32,
        (acc.2.2.emitU32LE f.2.1).emitU32LE f.1)
    else (acc.1, acc.2.1, (acc.2.2.emitU32LE f.2.1).emitU32LE f.1)
  else
    if (decide (f.2.1.toNat < n) && !acc.2.1.contains f.2.1.toNat) = true then
      (acc.1.withCb fun b => emitJmpFixup (emitMov32ri b rdx f.2.1) pcTable,
        acc.2.1.insert f.2.1.toNat acc.1.cb.bytes.size.toUInt32, acc.2.2)
    else acc

def stubPass (n : Nat) (done : BitSet) (slow : UInt8) (pcTable : UInt32) (fs : List Fixup)
    (init : EmitState × Std.HashMap Nat UInt32 × CodeBuf) :
    EmitState × Std.HashMap Nat UInt32 × CodeBuf :=
  fs.foldl (stubStep n done slow pcTable) init

theorem forIn_eq_foldl_of_yield {α σ : Type} (l : List α) (B : α → σ → Id (ForInStep σ))
    (F : α → σ → σ) (hB : ∀ a s, B a s = pure (ForInStep.yield (F a s))) (init : σ) :
    forIn (m := Id) l init B = pure (l.foldl (fun s a => F a s) init) := by
  have : B = fun a s => pure (ForInStep.yield (F a s)) := funext fun a => funext fun s => hB a s
  subst this
  exact List.forIn_pure_yield_eq_foldl ..

set_option maxRecDepth 4000 in
/-- **`compileFunction` = worklist, then entry table, then stub/link pass, then `finish`.** -/
theorem compileFunction_eq (ir : PackedIrProg) (entry : UInt32) (slow : UInt8)
    (base dst : UInt64) (helpers : Array UInt32) (published : ByteArray) :
    compileFunction ir entry slow base dst helpers published =
      let r := compileBlocks ir entry slow published
      let r2 := stubPass ir.numSlots ⟨ir.numSlots, published⟩ slow
        (initial ir.numSlots).targets.pcTable r.1.cb.fixups.toList
        (r.1, r.2.1, CodeBuf.emptyWithCapacity 0)
      ⟨finish r2.1 r2.2.1 base dst helpers, entriesOf r.2.1, r2.2.2.bytes⟩ := by
  unfold compileFunction compileBlocks
  simp only [Id.run]
  generalize hr : forIn (m := Id) [:2 * ir.numSlots + 1] _ _ = r
  clear hr
  obtain ⟨⟨s, labels, todo⟩, rfl⟩ :
      ∃ v : EmitState × Std.HashMap Nat UInt32 × List Nat, r = pure v := ⟨r, rfl⟩
  simp only [pure_bind]
  rw [Std.HashMap.forIn_eq_forIn_toList, List.forIn_pure_yield_eq_foldl]
  simp only [pure_bind]
  have hstart : ([:s.cb.fixupData.size] : Std.Legacy.Range).start = 0 := rfl
  have hsize : ([:s.cb.fixupData.size] : Std.Legacy.Range).size = s.cb.fixupData.size := by
    simp [Std.Legacy.Range.size]
  have hstep : ([:s.cb.fixupData.size] : Std.Legacy.Range).step = 1 := rfl
  rw [Std.Legacy.Range.forIn_eq_forIn_range', hstart, hsize, hstep,
    forIn_eq_foldl_of_yield _ _
      (fun i acc => stubStep ir.numSlots ⟨ir.numSlots, published⟩ slow
        (initial ir.numSlots).targets.pcTable acc (s.cb.fixupData.read i))
      (by
        intro i acc
        unfold stubStep
        split <;> split <;> rfl)]
  simp only [pure_bind]
  have hmap : (List.range' 0 s.cb.fixupData.size 1).foldl
      (fun acc i => stubStep ir.numSlots ⟨ir.numSlots, published⟩ slow
        (initial ir.numSlots).targets.pcTable acc (s.cb.fixupData.read i))
      (s, labels, CodeBuf.emptyWithCapacity) =
      stubPass ir.numSlots ⟨ir.numSlots, published⟩ slow (initial ir.numSlots).targets.pcTable
        s.cb.fixups.toList (s, labels, CodeBuf.emptyWithCapacity 0) := by
    unfold stubPass
    have hfx : s.cb.fixups = s.cb.fixupData.toArray := rfl
    rw [hfx, ← range'_map_read, List.foldl_map]
  rw [hmap]
  rfl

#trjitt_verify_axioms faults_eq
#trjitt_verify_axioms compileFunction_eq


/-! ### `faults` only appends -/

theorem appends_faultStubs_foldl {P : UInt32 → Prop} (fsId : UInt32) [IdOk P fsId] :
    ∀ (l : List FaultStubTask) (s : EmitState),
      Appends P s.cb (l.foldl (fun s f =>
        (s.markTargetHere f.targetId).withCb fun b =>
          emitJmpFixup (emitMov32ri b rax f.faultIdx) fsId) s).cb
  | [], _ => Appends.refl _ _
  | f :: l, s => by
    rw [List.foldl_cons]
    refine Appends.trans ?_ (appends_faultStubs_foldl fsId l _)
    simp only [withCb_cb, markTargetHere_cb]
    infer_instance

theorem appends_faultDescs_foldl {P : UInt32 → Prop} :
    ∀ (l : List FaultDesc) (b : CodeBuf),
      Appends P b (l.foldl (fun b d =>
        (((b.emitU32LE d.haltPc).emitU16LE d.cuRefund).emitU8 d.exitCode).emitU8 d.auxInfo) b)
  | [], _ => Appends.refl _ _
  | d :: l, b => by
    rw [List.foldl_cons]
    exact Appends.trans inferInstance (appends_faultDescs_foldl l _)

/-- `faults` appends code whose fixups name only the three fault targets. -/
theorem appends_faults {P : UInt32 → Prop} (st : EmitState) [IdOk P st.targets.faultShared]
    [IdOk P st.targets.faultTable] [IdOk P st.targets.epilogueCommon] :
    Appends P st.cb (faults st).cb := by
  have h1 : Appends P st.cb (faultStubsOf st).cb := by
    unfold faultStubsOf
    rw [← Array.foldl_toList]
    exact appends_faultStubs_foldl _ _ _
  rw [faults_eq]
  split
  · simp only [withCb_cb, markTargetHere_cb]
    rw [← Array.foldl_toList]
    refine Appends.trans (Appends.trans h1 ?_) (appends_faultDescs_foldl _ _)
    infer_instance
  · exact h1

/-! ### The entry table -/

theorem entries_foldl_bytes : ∀ (l : List (Nat × UInt32)) (cb : CodeBuf),
    (l.foldl (fun cb x => (cb.emitU32LE x.1.toUInt32).emitU32LE x.2) cb).bytes =
      CodeBuf.pushBytes cb.bytes
        (l.flatMap fun x => CodeBuf.u32LEBytes x.1.toUInt32 ++ CodeBuf.u32LEBytes x.2)
  | [], _ => rfl
  | x :: l, cb => by
    rw [List.foldl_cons, entries_foldl_bytes l]
    simp only [List.flatMap_cons, emitU32LE_bytes, CodeBuf.pushBytes_append]

/-- **The entry table is exactly the label map**, 8 bytes per `(pc, offset)` pair, in the map's
    enumeration order. -/
theorem entriesOf_eq (labels : Std.HashMap Nat UInt32) :
    entriesOf labels = CodeBuf.pushBytes ByteArray.empty
      (labels.toList.flatMap fun x => CodeBuf.u32LEBytes x.1.toUInt32 ++ CodeBuf.u32LEBytes x.2) := by
  unfold entriesOf
  rw [entries_foldl_bytes]
  rfl

theorem flatMap8_length {α : Type} (g : α → List UInt8) (hg : ∀ x, (g x).length = 8) :
    ∀ l : List α, (l.flatMap g).length = 8 * l.length
  | [] => rfl
  | x :: l => by
    rw [List.flatMap_cons, List.length_append, hg, flatMap8_length g hg l, List.length_cons]
    omega

theorem entriesOf_size (labels : Std.HashMap Nat UInt32) :
    (entriesOf labels).size = 8 * labels.size := by
  rw [entriesOf_eq, CodeBuf.pushBytes_size, flatMap8_length _ (fun _ => rfl),
    Std.HashMap.length_toList]
  simp

theorem sliceAt_pushBytes_flatMap8 {α : Type} (g : α → List UInt8) (hg : ∀ x, (g x).length = 8) :
    ∀ (l : List α) (buf : ByteArray) (i : Nat) (hi : i < l.length),
      CodeBuf.SliceAt (CodeBuf.pushBytes buf (l.flatMap g)) (buf.size + 8 * i) (g l[i])
  | [], _, _, hi => by cases hi
  | x :: l, buf, i, hi => by
    rw [List.flatMap_cons, CodeBuf.pushBytes_append]
    cases i with
    | zero =>
      exact CodeBuf.sliceAt_mono (CodeBuf.isPrefix_pushBytes _ _)
        (CodeBuf.sliceAt_pushBytes buf (g x))
    | succ k =>
      have h := sliceAt_pushBytes_flatMap8 g hg l (CodeBuf.pushBytes buf (g x)) k
        (Nat.lt_of_succ_lt_succ hi)
      rw [CodeBuf.pushBytes_size, hg] at h
      have he : buf.size + 8 * (k + 1) = buf.size + 8 + 8 * k := by omega
      rw [he]
      exact h

/-- Record `i` of the entry table is the `i`-th `(pc, offset)` pair of the label map. -/
theorem entriesOf_record (labels : Std.HashMap Nat UInt32) (i : Nat) (hi : i < labels.toList.length) :
    CodeBuf.SliceAt (entriesOf labels) (8 * i)
      (CodeBuf.u32LEBytes labels.toList[i].1.toUInt32 ++ CodeBuf.u32LEBytes labels.toList[i].2) := by
  rw [entriesOf_eq]
  have h := sliceAt_pushBytes_flatMap8
    (fun x : Nat × UInt32 => CodeBuf.u32LEBytes x.1.toUInt32 ++ CodeBuf.u32LEBytes x.2)
    (fun _ => rfl) labels.toList ByteArray.empty i hi
  simpa using h

/-- A `(pc, offset)` pair is listed iff the label map binds `pc` to `offset`. -/
theorem mem_entries_iff (labels : Std.HashMap Nat UInt32) (pc : Nat) (off : UInt32) :
    (pc, off) ∈ labels.toList ↔ labels[pc]? = some off :=
  Std.HashMap.mem_toList_iff_getElem?_eq_some

/-! ### The stub / link pass -/

section StubPass

variable (n : Nat) (done : BitSet) (slow : UInt8) (pcTable : UInt32)

/-- What one fixup does to the state: nothing, or one dispatch stub with its label. -/
theorem stubStep_state (acc : EmitState × Std.HashMap Nat UInt32 × CodeBuf) (f : Fixup) :
    ((stubStep n done slow pcTable acc f).1 = acc.1 ∧
      (stubStep n done slow pcTable acc f).2.1 = acc.2.1 ∧
      (f.2.1.toNat < n → acc.2.1.contains f.2.1.toNat = true)) ∨
    (f.2.1.toNat < n ∧ acc.2.1.contains f.2.1.toNat = false ∧
      (stubStep n done slow pcTable acc f).1 =
        (acc.1.withCb fun b => emitJmpFixup (emitMov32ri b rdx f.2.1) pcTable) ∧
      (stubStep n done slow pcTable acc f).2.1 =
        acc.2.1.insert f.2.1.toNat acc.1.cb.bytes.size.toUInt32) := by
  unfold stubStep
  by_cases hc : (decide (f.2.1.toNat < n) && !acc.2.1.contains f.2.1.toNat) = true
  · have hc' := hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc'
    right
    split <;> exact ⟨hc'.1, hc'.2, rfl, rfl⟩
  · left
    have hcov : f.2.1.toNat < n → acc.2.1.contains f.2.1.toNat = true := by
      intro hlt
      cases hcon : acc.2.1.contains f.2.1.toNat with
      | true => rfl
      | false => exact absurd (by simp [hlt, hcon]) hc
    split <;> exact ⟨rfl, rfl, hcov⟩

theorem stubStep_links (acc : EmitState × Std.HashMap Nat UInt32 × CodeBuf) (f : Fixup) :
    (stubStep n done slow pcTable acc f).2.2 =
      if (decide (f.2.1.toNat < n) && done.test f.2.1.toNat && slow == 0) = true then
        (acc.2.2.emitU32LE f.2.1).emitU32LE f.1
      else acc.2.2 := by
  unfold stubStep
  split <;> split <;> rfl

theorem stubStep_contains_mono (acc : EmitState × Std.HashMap Nat UInt32 × CodeBuf) (f : Fixup)
    (k : Nat) (h : acc.2.1.contains k = true) :
    (stubStep n done slow pcTable acc f).2.1.contains k = true := by
  rcases stubStep_state n done slow pcTable acc f with ⟨_, h2, _⟩ | ⟨_, _, _, h2⟩
  · rw [h2]; exact h
  · rw [h2, Std.HashMap.contains_insert, h, Bool.or_true]

theorem stubStep_covers (acc : EmitState × Std.HashMap Nat UInt32 × CodeBuf) (f : Fixup)
    (hlt : f.2.1.toNat < n) :
    (stubStep n done slow pcTable acc f).2.1.contains f.2.1.toNat = true := by
  rcases stubStep_state n done slow pcTable acc f with ⟨_, h2, hc⟩ | ⟨_, _, _, h2⟩
  · rw [h2]; exact hc hlt
  · rw [h2, Std.HashMap.contains_insert]; simp

theorem stubStep_getElem?_stable (acc : EmitState × Std.HashMap Nat UInt32 × CodeBuf) (f : Fixup)
    (k : Nat) (v : UInt32) (h : acc.2.1[k]? = some v) :
    (stubStep n done slow pcTable acc f).2.1[k]? = some v := by
  rcases stubStep_state n done slow pcTable acc f with ⟨_, h2, _⟩ | ⟨_, hnc, _, h2⟩
  · rw [h2]; exact h
  · rw [h2, Std.HashMap.getElem?_insert]
    have hne : (f.2.1.toNat == k) = false := by
      cases hb : f.2.1.toNat == k with
      | false => rfl
      | true =>
        have hk : f.2.1.toNat = k := by simpa using hb
        rw [hk, Std.HashMap.contains_eq_isSome_getElem?, h] at hnc
        cases hnc
    rw [hne]
    exact h

theorem stubStep_appends (acc : EmitState × Std.HashMap Nat UInt32 × CodeBuf) (f : Fixup) :
    Appends (fun i => i = pcTable) acc.1.cb (stubStep n done slow pcTable acc f).1.cb := by
  rcases stubStep_state n done slow pcTable acc f with ⟨h1, _, _⟩ | ⟨_, _, h1, _⟩
  · rw [h1]; infer_instance
  · rw [h1, withCb_cb]; infer_instance

theorem stubStep_tasks (acc : EmitState × Std.HashMap Nat UInt32 × CodeBuf) (f : Fixup) :
    (stubStep n done slow pcTable acc f).1.toEmitTasks = acc.1.toEmitTasks := by
  rcases stubStep_state n done slow pcTable acc f with ⟨h1, _, _⟩ | ⟨_, _, h1, _⟩
  · rw [h1]
  · rw [h1]; rcases acc.1 with ⟨_, _⟩; rfl

/-- **After the pass every intra-function fixup of the fragment has a label**, so `finish`
    cannot refuse on account of the worklist's 24-label limit or its fuel. -/
theorem stubPass_covers : ∀ (fs : List Fixup) (acc : EmitState × Std.HashMap Nat UInt32 × CodeBuf),
    ∀ f ∈ fs, f.2.1.toNat < n →
      (stubPass n done slow pcTable fs acc).2.1.contains f.2.1.toNat = true
  | [], _, f, hf, _ => by cases hf
  | g :: fs, acc, f, hf, hlt => by
    unfold stubPass
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hf with rfl | hf'
    · have h1 := stubStep_covers n done slow pcTable acc f hlt
      suffices ∀ (l : List Fixup) (a : EmitState × Std.HashMap Nat UInt32 × CodeBuf),
          a.2.1.contains f.2.1.toNat = true →
          (l.foldl (stubStep n done slow pcTable) a).2.1.contains f.2.1.toNat = true from
        this fs _ h1
      intro l
      induction l with
      | nil => intro a h; exact h
      | cons x l ih =>
        intro a h
        rw [List.foldl_cons]
        exact ih _ (stubStep_contains_mono n done slow pcTable a x _ h)
    · exact stubPass_covers fs _ f hf' hlt

theorem stubPass_getElem?_stable : ∀ (fs : List Fixup)
    (acc : EmitState × Std.HashMap Nat UInt32 × CodeBuf) (k : Nat) (v : UInt32),
    acc.2.1[k]? = some v → (stubPass n done slow pcTable fs acc).2.1[k]? = some v
  | [], _, _, _, h => h
  | f :: fs, acc, k, v, h => by
    unfold stubPass
    rw [List.foldl_cons]
    exact stubPass_getElem?_stable fs _ k v (stubStep_getElem?_stable n done slow pcTable acc f k v h)

/-- The pass only appends dispatch stubs, and their fixups all target `pcTable`. -/
theorem stubPass_appends : ∀ (fs : List Fixup) (acc : EmitState × Std.HashMap Nat UInt32 × CodeBuf),
    Appends (fun i => i = pcTable) acc.1.cb (stubPass n done slow pcTable fs acc).1.cb
  | [], _ => Appends.refl _ _
  | f :: fs, acc => by
    unfold stubPass
    rw [List.foldl_cons]
    exact (stubStep_appends n done slow pcTable acc f).trans (stubPass_appends fs _)

theorem stubPass_tasks : ∀ (fs : List Fixup) (acc : EmitState × Std.HashMap Nat UInt32 × CodeBuf),
    (stubPass n done slow pcTable fs acc).1.toEmitTasks = acc.1.toEmitTasks
  | [], _ => rfl
  | f :: fs, acc => by
    unfold stubPass
    rw [List.foldl_cons]
    exact (stubPass_tasks fs _).trans (stubStep_tasks n done slow pcTable acc f)

/-- **The publisher links are exactly the fixups whose target is an already published leader**
    (and none in slow mode): `(id, pos)` as two little-endian `u32`, in fixup order. -/
theorem stubPass_links : ∀ (fs : List Fixup) (acc : EmitState × Std.HashMap Nat UInt32 × CodeBuf),
    (stubPass n done slow pcTable fs acc).2.2.bytes =
      CodeBuf.pushBytes acc.2.2.bytes
        ((fs.filter fun f => decide (f.2.1.toNat < n) && done.test f.2.1.toNat && slow == 0).flatMap
          fun f => CodeBuf.u32LEBytes f.2.1 ++ CodeBuf.u32LEBytes f.1)
  | [], _ => rfl
  | f :: fs, acc => by
    unfold stubPass
    rw [List.foldl_cons]
    have ih := stubPass_links fs (stubStep n done slow pcTable acc f)
    unfold stubPass at ih
    rw [ih, stubStep_links, List.filter_cons]
    split
    · simp only [List.flatMap_cons, emitU32LE_bytes, CodeBuf.pushBytes_append]
    · rfl

/-- **A label the pass adds is the offset of a dispatch stub** `mov edx, id; jmp pcTable`
    for that very id. -/
theorem stubPass_new_label : ∀ (fs : List Fixup)
    (acc : EmitState × Std.HashMap Nat UInt32 × CodeBuf) (k : Nat) (off : UInt32),
    acc.2.1.contains k = false → (stubPass n done slow pcTable fs acc).2.1[k]? = some off →
    ∃ (b : CodeBuf) (id : UInt32), id.toNat = k ∧ k < n ∧ off = b.bytes.size.toUInt32 ∧
      Appends (fun i => i = pcTable) acc.1.cb b ∧
      Appends (fun i => i = pcTable) (emitJmpFixup (emitMov32ri b rdx id) pcTable)
        (stubPass n done slow pcTable fs acc).1.cb
  | [], acc, k, off, hnc, h => by
    rw [Std.HashMap.contains_eq_isSome_getElem?] at hnc
    have h' : acc.2.1[k]? = some off := h
    rw [h'] at hnc
    cases hnc
  | f :: fs, acc, k, off, hnc, h => by
    have hfold : stubPass n done slow pcTable (f :: fs) acc =
        stubPass n done slow pcTable fs (stubStep n done slow pcTable acc f) := rfl
    rw [hfold] at h ⊢
    cases hc1 : (stubStep n done slow pcTable acc f).2.1.contains k with
    | false =>
      obtain ⟨b, id, h1, h2, h3, h4, h5⟩ := stubPass_new_label fs _ k off hc1 h
      exact ⟨b, id, h1, h2, h3, (stubStep_appends n done slow pcTable acc f).trans h4, h5⟩
    | true =>
      rcases stubStep_state n done slow pcTable acc f with ⟨_, h2, _⟩ | ⟨hlt, _, hs, hl⟩
      · rw [h2, hnc] at hc1; cases hc1
      · have hk : f.2.1.toNat = k := by
          rw [hl, Std.HashMap.contains_insert, hnc, Bool.or_false] at hc1
          simpa using hc1
        have hget : (stubStep n done slow pcTable acc f).2.1[k]? =
            some acc.1.cb.bytes.size.toUInt32 := by
          rw [hl, ← hk]; exact Std.HashMap.getElem?_insert_self
        have hfin := stubPass_getElem?_stable n done slow pcTable fs _ k _ hget
        rw [hfin] at h
        refine ⟨acc.1.cb, f.2.1, hk, hk ▸ hlt, (Option.some.inj h).symm, inferInstance, ?_⟩
        have := stubPass_appends n done slow pcTable fs (stubStep n done slow pcTable acc f)
        rw [hs, withCb_cb] at this
        exact this

end StubPass

/-! ### `compileFunction`, field by field -/

section CompileFunction

variable (ir : PackedIrProg) (entry : UInt32) (slow : UInt8) (base dst : UInt64)
  (helpers : Array UInt32) (published : ByteArray)

/-- The state and labels handed to `finish`, and the link buffer. -/
def compileTail : EmitState × Std.HashMap Nat UInt32 × CodeBuf :=
  stubPass ir.numSlots ⟨ir.numSlots, published⟩ slow (initial ir.numSlots).targets.pcTable
    (compileBlocks ir entry slow published).1.cb.fixups.toList
    ((compileBlocks ir entry slow published).1, (compileBlocks ir entry slow published).2.1,
      CodeBuf.emptyWithCapacity 0)

theorem compileFunction_code :
    (compileFunction ir entry slow base dst helpers published).code =
      finish (compileTail ir entry slow published).1 (compileTail ir entry slow published).2.1
        base dst helpers := by
  rw [compileFunction_eq]; rfl

theorem compileFunction_entries :
    (compileFunction ir entry slow base dst helpers published).entries =
      entriesOf (compileBlocks ir entry slow published).2.1 := by
  rw [compileFunction_eq]

theorem compileFunction_links :
    (compileFunction ir entry slow base dst helpers published).links =
      CodeBuf.pushBytes ByteArray.empty
        (((compileBlocks ir entry slow published).1.cb.fixups.toList.filter fun f =>
            decide (f.2.1.toNat < ir.numSlots) &&
              (⟨ir.numSlots, published⟩ : BitSet).test f.2.1.toNat && slow == 0).flatMap
          fun f => CodeBuf.u32LEBytes f.2.1 ++ CodeBuf.u32LEBytes f.1) := by
  rw [compileFunction_eq]
  exact stubPass_links _ _ _ _ _ _

/-- No links are published from the slow single-step variant. -/
theorem compileFunction_links_slow (hslow : slow ≠ 0) :
    (compileFunction ir entry slow base dst helpers published).links.size = 0 := by
  rw [compileFunction_links]
  have hs : (slow == 0) = false := by simpa using hslow
  have hf : ((compileBlocks ir entry slow published).1.cb.fixups.toList.filter fun f =>
      decide (f.2.1.toNat < ir.numSlots) &&
        (⟨ir.numSlots, published⟩ : BitSet).test f.2.1.toNat && slow == 0) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a _
    simp [hs]
  rw [hf]
  rfl

/-- Every intra-function fixup of the worklist's code is labelled when `finish` runs: either
    the worklist emitted its block, or the stub pass gave it a dispatch stub. -/
theorem compileFunction_labels_cover :
    ∀ f ∈ (compileBlocks ir entry slow published).1.cb.fixups.toList, f.2.1.toNat < ir.numSlots →
      (compileTail ir entry slow published).2.1.contains f.2.1.toNat = true :=
  stubPass_covers _ _ _ _ _ _

/-- A block the worklist labelled keeps its label. -/
theorem compileFunction_labels_stable (k : Nat) (v : UInt32)
    (h : (compileBlocks ir entry slow published).2.1[k]? = some v) :
    (compileTail ir entry slow published).2.1[k]? = some v :=
  stubPass_getElem?_stable _ _ _ _ _ _ k v h

/-- **`finish` cannot refuse a fragment for a missing label.** The fixups it walks are those of
    the worklist (covered above), of the dispatch stubs (they target `pcTable`) and of the
    fault tail (they target the three fault ids), so once those four ids are not block ids
    every intra-function fixup has a label. -/
theorem compileFunction_finish_labels
    (hpc : ir.numSlots ≤ (initial ir.numSlots).targets.pcTable.toNat)
    (hfs : ir.numSlots ≤ (compileBlocks ir entry slow published).1.targets.faultShared.toNat)
    (hft : ir.numSlots ≤ (compileBlocks ir entry slow published).1.targets.faultTable.toNat)
    (hep : ir.numSlots ≤ (compileBlocks ir entry slow published).1.targets.epilogueCommon.toNat) :
    ∀ f ∈ (faults (compileTail ir entry slow published).1).cb.fixups.toList,
      f.2.1.toNat < ir.numSlots →
        (compileTail ir entry slow published).2.1.contains f.2.1.toNat = true := by
  intro f hf hlt
  have htasks : (compileTail ir entry slow published).1.targets =
      (compileBlocks ir entry slow published).1.targets :=
    congrArg EmitTasks.targets (stubPass_tasks _ _ _ _ _ _)
  haveI : IdOk (fun i : UInt32 => ir.numSlots ≤ i.toNat)
      (compileTail ir entry slow published).1.targets.faultShared := ⟨by rw [htasks]; exact hfs⟩
  haveI : IdOk (fun i : UInt32 => ir.numSlots ≤ i.toNat)
      (compileTail ir entry slow published).1.targets.faultTable := ⟨by rw [htasks]; exact hft⟩
  haveI : IdOk (fun i : UInt32 => ir.numSlots ≤ i.toNat)
      (compileTail ir entry slow published).1.targets.epilogueCommon := ⟨by rw [htasks]; exact hep⟩
  rcases (appends_faults (P := fun i : UInt32 => ir.numSlots ≤ i.toNat)
      (compileTail ir entry slow published).1).ids f hf with h1 | h1
  · rcases (stubPass_appends ir.numSlots ⟨ir.numSlots, published⟩ slow
        (initial ir.numSlots).targets.pcTable _ _).ids f h1 with h2 | h2
    · exact compileFunction_labels_cover ir entry slow published f h2 hlt
    · rw [h2] at hlt; omega
  · omega

end CompileFunction

#trjitt_verify_axioms entriesOf_eq
#trjitt_verify_axioms entriesOf_record
#trjitt_verify_axioms stubPass_covers
#trjitt_verify_axioms stubPass_links
#trjitt_verify_axioms stubPass_new_label
#trjitt_verify_axioms compileFunction_links
#trjitt_verify_axioms compileFunction_finish_labels
#trjitt_verify_axioms appends_faults


/-! ## `runtime`: the shared image, stage by stage -/

section Runtime

variable (ir : PackedIrProg) (owner callback table : UInt64)

/-- The fixed target ids of the runtime image (`numSlots = 0`, so id `k` is entry `k`). -/
abbrev rtT : FixedTargets := (initial 0).targets

/-- Entry: prologue, then `mov edx, entryPc` falling into the dispatcher. -/
def rtEntry : EmitState :=
  (initial 0).withCb fun b =>
    emitMov32ri (emitX64Prologue b 0 rtT.refreshWinTables true 0) rdx ir.entryPc.toUInt32

/-- `pcTable`: the two-level dispatcher (fast lookup, then the resolver callback). -/
def rtDispatch : EmitState :=
  resolver ((rtEntry ir).markTargetHere rtT.pcTable) owner callback table false

/-- `oocStepWide`: the block-entry debit helper, falling into the slow dispatcher on a miss. -/
def rtDebit : EmitState :=
  ((rtDispatch ir owner callback table).markTargetHere rtT.oocStepWide).withCb fun b =>
    let b := emitMov32rr b rcx rdx
    let b := emitShift32imm b .shr rcx 22
    let b := emitAlu64rr b .sub x64Cu rcx
    let b := emitJccRel8 b .l 1
    let b := emitRet b
    let b := emitAlu64rr b .add x64Cu rcx
    let b := emitAlu32ri32 b .and rdx 0x3fffff
    emitAlu64ri32 b .add rsp 8

/-- `coldStepCore`: the dispatcher of the precise single-step fragments. -/
def rtSlowDispatch : EmitState :=
  resolver ((rtDebit ir owner callback table).markTargetHere rtT.coldStepCore) owner callback
    table true

/-- `winExtLoad`, `winExtStore`, `coldMidShared`: the three call thunks. -/
def rtCalls : EmitState :=
  let st := callThunk ((rtSlowDispatch ir owner callback table).markTargetHere rtT.winExtLoad) ir
    false rtT.pcTable
  let st := callThunk (st.markTargetHere rtT.winExtStore) ir true rtT.pcTable
  callThunk (st.markTargetHere rtT.coldMidShared) ir false 28

/-- Target 28 (`jmp rdx`), `oocPureWide` (guest `exit`), `directDepthFault`, `epilogueCommon`. -/
def rtExits : EmitState :=
  let st := ((rtCalls ir owner callback table).markTargetHere 28).withCb fun b => emitJmpReg b rdx
  let st := (st.markTargetHere rtT.oocPureWide).withCb fun b =>
    let b := emitMov64rm b rax rsp frameOffCallDepth
    let b := emitJccFixup (emitTest64rr b rax rax) .e rtT.epilogueCommon
    emitX64ExitPopRet 5 0 b
  let st := (st.markTargetHere rtT.directDepthFault).withCb fun b =>
    let b := emitAlu64ri32 b .add rsp 8
    emitJmpFixup (emitMov32ri b rax ExitCode.callDepthExceeded.toUInt32) rtT.epilogueCommon
  (st.markTargetHere rtT.epilogueCommon).withCb emitX64EpilogueCommon

/-- `refreshWinTables`, `translateLoad`, `translateStore`, `syscallTramp`. -/
def rtMemHelpers : EmitState :=
  let st := ((rtExits ir owner callback table).markTargetHere rtT.refreshWinTables).withCb fun b =>
    emitRet (emitX64InitRegionTables ir.version ir.cfg b rdi frameOffRoWinTbl frameOffWrWinTbl rsi)
  let st := (st.markTargetHere rtT.translateLoad).withCb fun b =>
    emitX64TranslateHelper ir.version ir.cfg false (emitX64ExtFast false b (frameOffCtx + 16))
      (some rtT.refreshWinTables)
  let st := (st.markTargetHere rtT.translateStore).withCb fun b =>
    emitX64TranslateHelper ir.version ir.cfg true (emitX64ExtFast true b (frameOffCtx + 16))
      (some rtT.refreshWinTables)
  (st.markTargetHere rtT.syscallTramp).withCb fun b => emitX64SyscallTramp b rtT

/-- One exact single-access probe. -/
def rtSingleton (st : EmitState) (wr : Bool) (w : MemWidth) : EmitState :=
  emitSingleton (st.markTargetHere (probeId 0 wr w)) wr w.bytes.toUInt32 rtT.epilogueCommon 0

/-- The eight exact probes, the two external-window resolvers, the three run probes. -/
def rtProbes : EmitState :=
  let st := rtMemHelpers ir owner callback table
  let st := rtSingleton st false .b1
  let st := rtSingleton st false .b2
  let st := rtSingleton st false .b4
  let st := rtSingleton st false .b8
  let st := rtSingleton st true .b1
  let st := rtSingleton st true .b2
  let st := rtSingleton st true .b4
  let st := rtSingleton st true .b8
  let st := (st.markTargetHere rtT.coldOocStepShared).withCb fun b =>
    X64ColdStepper.emitX64ResolveWindowExtHelper false (emitX64ExtFast false b (frameOffCtx + 24))
  let st := (st.markTargetHere rtT.coldDeoptStepShared).withCb fun b =>
    X64ColdStepper.emitX64ResolveWindowExtHelper true (emitX64ExtFast true b (frameOffCtx + 24))
  let st := emitRunProbe (st.markTargetHere (runProbe 0 1)) 1
  let st := emitRunProbe (st.markTargetHere (runProbe 0 2)) 2
  emitRunProbe (st.markTargetHere (runProbe 0 3)) 3

/-- The whole runtime before linking: `overrunStub` and `oocPureShared` close it. -/
def runtimeState : EmitState :=
  let st := ((rtProbes ir owner callback table).markTargetHere rtT.overrunStub).withCb fun b =>
    let b := emitMov32ri b rcx ir.numSlots.toUInt32
    let b := emitJccFixup (emitTest64rr b x64Cu x64Cu) .le rtT.oocPureShared
    let b := emitAlu64ri32 b .sub x64Cu 1
    emitJmpFixup (emitMov32ri b rax ExitCode.executionOverrun.toUInt32) rtT.epilogueCommon
  (st.markTargetHere rtT.oocPureShared).withCb fun b =>
    emitJmpFixup (emitMov32ri b rax ExitCode.outOfCompute.toUInt32) rtT.epilogueCommon

/-- **`runtime` is its emission trace linked by `applyX64Rel32Fixups`**, and the helper table it
    returns is the trace's target-offset table. -/
theorem runtime_eq :
    runtime ir owner callback table =
      (applyX64Rel32Fixups (runtimeState ir owner callback table).cb
          (runtimeState ir owner callback table).targetOffs,
        (runtimeState ir owner callback table).targetOffs) := by
  unfold runtime
  simp only [Id.run, List.forIn_cons, List.forIn_nil, pure_bind, bind_pure]
  delta runtimeState rtProbes rtSingleton rtMemHelpers rtExits rtCalls rtSlowDispatch rtDebit
    rtDispatch rtEntry
  dsimp only [pure]

/-- The helper table `runtime` returns is the trace's target-offset table. -/
theorem runtime_helpers :
    (runtime ir owner callback table).2 = (runtimeState ir owner callback table).targetOffs := by
  rw [runtime_eq]

/-- `E (st.markTargetHere tid)` appends when `E` does. -/
theorem appends_mark {st : EmitState} {tid : UInt32} {b : CodeBuf}
    (h : Appends AnyId (st.markTargetHere tid).cb b) : Appends AnyId st.cb b := by
  rwa [markTargetHere_cb] at h

theorem appends_mark_withCb (st : EmitState) (tid : UInt32) (f : CodeBuf → CodeBuf)
    (hf : ∀ b, Appends AnyId b (f b)) :
    Appends AnyId st.cb ((st.markTargetHere tid).withCb f).cb := by
  rw [withCb_cb, markTargetHere_cb]; exact hf _

/-- Discharge `Appends` for one `withCb` body. -/
macro "apc" : tactic => `(tactic| (intro b; first | infer_instance | (dsimp only; infer_instance)))

theorem appends_rtEntry : Appends AnyId (initial 0).cb (rtEntry ir).cb := by
  unfold rtEntry
  rw [withCb_cb]
  infer_instance

theorem appends_rtDispatch :
    Appends AnyId (rtEntry ir).cb (rtDispatch ir owner callback table).cb :=
  appends_mark (appends_resolver _ _ _ _ _)

theorem appends_rtDebit :
    Appends AnyId (rtDispatch ir owner callback table).cb (rtDebit ir owner callback table).cb :=
  appends_mark_withCb _ _ _ (by apc)

theorem appends_rtSlowDispatch :
    Appends AnyId (rtDebit ir owner callback table).cb
      (rtSlowDispatch ir owner callback table).cb :=
  appends_mark (appends_resolver _ _ _ _ _)

theorem appends_rtCalls :
    Appends AnyId (rtSlowDispatch ir owner callback table).cb (rtCalls ir owner callback table).cb := by
  unfold rtCalls
  dsimp only
  refine Appends.trans ?_ (appends_mark (appends_callThunk _ _ _ _))
  refine Appends.trans ?_ (appends_mark (appends_callThunk _ _ _ _))
  exact appends_mark (appends_callThunk _ _ _ _)

theorem appends_rtExits :
    Appends AnyId (rtCalls ir owner callback table).cb (rtExits ir owner callback table).cb := by
  unfold rtExits
  dsimp only
  refine Appends.trans ?_ (appends_mark_withCb _ _ _ (by apc))
  refine Appends.trans ?_ (appends_mark_withCb _ _ _ (by apc))
  refine Appends.trans ?_ (appends_mark_withCb _ _ _ (by apc))
  exact appends_mark_withCb _ _ _ (by apc)

theorem appends_rtMemHelpers (hp : PatchingHelpersAppend) :
    Appends AnyId (rtExits ir owner callback table).cb (rtMemHelpers ir owner callback table).cb := by
  unfold rtMemHelpers
  dsimp only
  refine Appends.trans ?_ (appends_mark_withCb _ _ _ (fun b => hp.syscallTramp b _))
  refine Appends.trans ?_ (appends_mark_withCb _ _ _ (fun b =>
    (hp.extFast _ b _).trans (hp.translate _ _ _ _ _)))
  refine Appends.trans ?_ (appends_mark_withCb _ _ _ (fun b =>
    (hp.extFast _ b _).trans (hp.translate _ _ _ _ _)))
  exact appends_mark_withCb _ _ _ (by apc)

theorem appends_rtSingleton (st : EmitState) (wr : Bool) (w : MemWidth) :
    Appends AnyId st.cb (rtSingleton st wr w).cb :=
  appends_mark (appends_emitSingleton _ _ _ _ _)

theorem appends_rtProbes (hp : PatchingHelpersAppend) :
    Appends AnyId (rtMemHelpers ir owner callback table).cb
      (rtProbes ir owner callback table).cb :=
  by
  unfold rtProbes
  dsimp only
  refine Appends.trans ?_ (appends_mark (appends_emitRunProbe _ _))
  refine Appends.trans ?_ (appends_mark (appends_emitRunProbe _ _))
  refine Appends.trans ?_ (appends_mark (appends_emitRunProbe _ _))
  refine Appends.trans ?_ (appends_mark_withCb _ _ _ (fun b =>
    (hp.extFast _ b _).trans (hp.resolveExt _ _)))
  refine Appends.trans ?_ (appends_mark_withCb _ _ _ (fun b =>
    (hp.extFast _ b _).trans (hp.resolveExt _ _)))
  refine Appends.trans ?_ (appends_rtSingleton _ _ _)
  refine Appends.trans ?_ (appends_rtSingleton _ _ _)
  refine Appends.trans ?_ (appends_rtSingleton _ _ _)
  refine Appends.trans ?_ (appends_rtSingleton _ _ _)
  refine Appends.trans ?_ (appends_rtSingleton _ _ _)
  refine Appends.trans ?_ (appends_rtSingleton _ _ _)
  refine Appends.trans ?_ (appends_rtSingleton _ _ _)
  exact appends_rtSingleton _ _ _

theorem appends_runtimeTail :
    Appends AnyId (rtProbes ir owner callback table).cb
      (runtimeState ir owner callback table).cb := by
  unfold runtimeState
  dsimp only
  refine Appends.trans ?_ (appends_mark_withCb _ _ _ (by apc))
  exact appends_mark_withCb _ _ _ (by apc)

/-- The whole runtime trace only appends. The three back-patching shared helpers are taken
    from `hp`; every other piece is proved. -/
theorem appends_runtimeState (hp : PatchingHelpersAppend) :
    Appends AnyId (initial 0).cb (runtimeState ir owner callback table).cb :=
  ((((((((appends_rtEntry ir).trans (appends_rtDispatch ir owner callback table)).trans
    (appends_rtDebit ir owner callback table)).trans
    (appends_rtSlowDispatch ir owner callback table)).trans
    (appends_rtCalls ir owner callback table)).trans
    (appends_rtExits ir owner callback table)).trans
    (appends_rtMemHelpers ir owner callback table hp)).trans
    (appends_rtProbes ir owner callback table hp)).trans
    (appends_runtimeTail ir owner callback table)

/-- Any checkpoint that the final buffer extends puts its fixup-free spans in the linked
    runtime verbatim. -/
theorem runtime_sliceAt_of_pure_span {b₀ b₁ : CodeBuf} (hwf0 : CodeBufFixupsWf b₀)
    (hfix : b₁.fixups = b₀.fixups)
    (hext : CodeBufExtends b₁ (runtimeState ir owner callback table).cb)
    {off : Nat} {slice : List UInt8} (hlo : b₀.bytes.size ≤ off)
    (hs : CodeBuf.SliceAt b₁.bytes off slice) :
    CodeBuf.SliceAt (runtime ir owner callback table).1 off slice := by
  rw [runtime_eq]
  exact applyX64Rel32Fixups_sliceAt_of_pure_span _ _ hwf0 hfix hext hlo hs

end Runtime


/-! ## Linked transfers of the runtime image -/

section RuntimeTransfers

open ZellicX86 Trjitt.Tactics.ZellicX86Sim Trjitt.Backend.IndexedWinGuard

/-- `Int32.ofInt (tgt - end)` as a rel32 lands on `tgt` when both offsets are below 2 GiB. -/
theorem rel32_ofInt_target (mbase : Addr) (fromEnd tgt : Nat) (hp : fromEnd ≤ 2147483648)
    (ht : tgt < 2147483648) :
    Addr.add mbase fromEnd +
        (Int32.ofInt ((tgt : Int) - (fromEnd : Int))).toUInt32.toBitVec.signExtend 64 =
      Addr.add mbase tgt := by
  have hw : (Int32.ofInt ((tgt : Int) - (fromEnd : Int))).toUInt32.toBitVec.toInt =
      (tgt : Int) - (fromEnd : Int) := by
    change (BitVec.ofInt 32 ((tgt : Int) - (fromEnd : Int))).toInt = _
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hsext : (Int32.ofInt ((tgt : Int) - (fromEnd : Int))).toUInt32.toBitVec.signExtend 64 =
      BitVec.ofInt 64 (Int32.ofInt ((tgt : Int) - (fromEnd : Int))).toUInt32.toBitVec.toInt := rfl
  rw [hsext, hw]
  simp only [Addr.add]
  have hsum : BitVec.ofNat 64 fromEnd + BitVec.ofInt 64 ((tgt : Int) - (fromEnd : Int)) =
      BitVec.ofNat 64 tgt := by
    rw [← BitVec.ofInt_natCast (w := 64) fromEnd, ← BitVec.ofInt_add]
    have : (fromEnd : Int) + ((tgt : Int) - (fromEnd : Int)) = (tgt : Int) := by omega
    rw [this, BitVec.ofInt_natCast]
  rw [BitVec.add_assoc, hsum]

variable (ir : PackedIrProg) (owner callback table : UInt64)

/-- A `JMP` of the runtime trace lands on the bound offset of its target id. -/
theorem runtime_jmp_resolved {b : CodeBuf} {id : UInt32} (hwfb : CodeBufFixupsWf b)
    (hwf : CodeBufFixupsWf (runtimeState ir owner callback table).cb)
    (hext : CodeBufExtends (emitJmpFixup b id) (runtimeState ir owner callback table).cb)
    (hid : id.toNat < (runtimeState ir owner callback table).targetOffs.size)
    (hsz : b.bytes.size + 5 ≤ 2147483648)
    (ht : (runtimeState ir owner callback table).targetOffs[id.toNat]!.toNat < 2147483648)
    (mbase : Addr) (feat : Features)
    (hcan : Addr.canonical feat.la57
      (Addr.add mbase (runtimeState ir owner callback table).targetOffs[id.toNat]!.toNat) = true) :
    X64JmpResolved (runtime ir owner callback table).1 mbase feat b.bytes.size
      (Addr.add mbase (runtimeState ir owner callback table).targetOffs[id.toNat]!.toNat) := by
  rw [runtime_eq]
  have h := applyX64Rel32Fixups_sliceAt_opcode_plus_rel32 (b₀ := b) (b₁ := b.emitU8 0xE9)
    (cb := (runtimeState ir owner callback table).cb)
    (targetOffs := (runtimeState ir owner callback table).targetOffs) (pcTableTargetId := 0)
    (tgtId := id) (kind := fixupKindRel32) (opcBytes := [0xE9]) hwfb (emitU8_fixups b _)
    (emitU8_size b _) (CodeBuf.sliceAt_emitU8 b _) (by rw [emitU8_size]; omega) hext hwf
    (by decide) hid
  rw [emitU8_size] at h
  exact jmpResolved_of_slice h (rel32_ofInt_target mbase (b.bytes.size + 1 + 4) _ (by omega) ht) hcan

/-- A `CALL` of the runtime trace enters the bound offset of its target id. -/
theorem runtime_call_resolved {b : CodeBuf} {id : UInt32} (hwfb : CodeBufFixupsWf b)
    (hwf : CodeBufFixupsWf (runtimeState ir owner callback table).cb)
    (hext : CodeBufExtends (emitCallFixup b id) (runtimeState ir owner callback table).cb)
    (hid : id.toNat < (runtimeState ir owner callback table).targetOffs.size)
    (hsz : b.bytes.size + 5 ≤ 2147483648)
    (ht : (runtimeState ir owner callback table).targetOffs[id.toNat]!.toNat < 2147483648)
    (mbase : Addr) (feat : Features)
    (hcan : Addr.canonical feat.la57
      (Addr.add mbase (runtimeState ir owner callback table).targetOffs[id.toNat]!.toNat) = true) :
    X64CallResolved (runtime ir owner callback table).1 mbase feat b.bytes.size
      (Addr.add mbase (runtimeState ir owner callback table).targetOffs[id.toNat]!.toNat) := by
  rw [runtime_eq]
  have h := applyX64Rel32Fixups_sliceAt_opcode_plus_rel32 (b₀ := b) (b₁ := b.emitU8 0xE8)
    (cb := (runtimeState ir owner callback table).cb)
    (targetOffs := (runtimeState ir owner callback table).targetOffs) (pcTableTargetId := 0)
    (tgtId := id) (kind := fixupKindRel32) (opcBytes := [0xE8]) hwfb (emitU8_fixups b _)
    (emitU8_size b _) (CodeBuf.sliceAt_emitU8 b _) (by rw [emitU8_size]; omega) hext hwf
    (by decide) hid
  rw [emitU8_size] at h
  exact callResolved_of_slice h (rel32_ofInt_target mbase (b.bytes.size + 1 + 4) _ (by omega) ht) hcan

/-- A `Jcc` of the runtime trace, when taken, lands on the bound offset of its target id. -/
theorem runtime_jcc_resolved {b : CodeBuf} {cc : X64Cond} {id : UInt32} (hwfb : CodeBufFixupsWf b)
    (hwf : CodeBufFixupsWf (runtimeState ir owner callback table).cb)
    (hext : CodeBufExtends (emitJccFixup b cc id) (runtimeState ir owner callback table).cb)
    (hid : id.toNat < (runtimeState ir owner callback table).targetOffs.size)
    (hsz : b.bytes.size + 6 ≤ 2147483648)
    (ht : (runtimeState ir owner callback table).targetOffs[id.toNat]!.toNat < 2147483648)
    (mbase : Addr) (feat : Features)
    (hcan : Addr.canonical feat.la57
      (Addr.add mbase (runtimeState ir owner callback table).targetOffs[id.toNat]!.toNat) = true) :
    X64JccResolved (runtime ir owner callback table).1 mbase feat b.bytes.size 6
      (runtimeState ir owner callback table).targetOffs[id.toNat]!.toNat cc := by
  rw [runtime_eq]
  have hs2 : CodeBuf.SliceAt ((b.emitU8 0x0F).emitU8 (0x80 + cc.code).toUInt8).bytes b.bytes.size
      [0x0F, (0x80 + cc.code).toUInt8] := by
    have h1 := CodeBuf.sliceAt_mono (CodeBuf.isPrefix_emitU8 (b.emitU8 0x0F) (0x80 + cc.code).toUInt8)
      (CodeBuf.sliceAt_emitU8 b 0x0F)
    have h2 := CodeBuf.sliceAt_emitU8 (b.emitU8 0x0F) (0x80 + cc.code).toUInt8
    rw [emitU8_size] at h2
    exact sliceAt_append h1 h2
  have h := applyX64Rel32Fixups_sliceAt_opcode_plus_rel32 (b₀ := b)
    (b₁ := (b.emitU8 0x0F).emitU8 (0x80 + cc.code).toUInt8)
    (cb := (runtimeState ir owner callback table).cb)
    (targetOffs := (runtimeState ir owner callback table).targetOffs) (pcTableTargetId := 0)
    (tgtId := id) (kind := fixupKindRel32) (opcBytes := [0x0F, (0x80 + cc.code).toUInt8]) hwfb
    (by rw [emitU8_fixups, emitU8_fixups]) (by rw [emitU8_size, emitU8_size]; rfl) hs2
    (by rw [emitU8_size, emitU8_size]; omega) hext hwf (by decide) hid
  rw [emitU8_size, emitU8_size] at h
  exact jccResolved_of_slice h (rel32_ofInt_target mbase (b.bytes.size + 1 + 1 + 4) _ (by omega) ht)
    hcan

/-- The runtime trace is a well-formed fixup buffer (given the three back-patching helpers). -/
theorem runtimeState_wf (hp : PatchingHelpersAppend)
    (hsize : (runtimeState ir owner callback table).cb.bytes.size < 2 ^ 32) :
    CodeBufFixupsWf (runtimeState ir owner callback table).cb :=
  (appends_runtimeState ir owner callback table hp).wf hsize
    (codeBufFixupsWf_initial 0)

end RuntimeTransfers

/-! ## A concrete fragment: the hypotheses above are jointly satisfiable -/

section Witness

open ZellicX86 Trjitt.Tactics.ZellicX86Sim Trjitt.Backend.IndexedWinGuard

/-- `jmp L3` as the whole body of a 4-slot function fragment. -/
def witnessState : EmitState := (initial 4).withCb fun b => emitJmpFixup b 3

/-- Block 3 is labelled at byte 5, right after the jump. -/
def witnessLabels : Std.HashMap Nat UInt32 := (∅ : Std.HashMap Nat UInt32).insert 3 5

theorem witness_faults : faults witnessState = witnessState := faults_of_noStubs _ rfl

theorem witness_fixups : ∀ f ∈ (faults witnessState).cb.fixups.toList, f.2.1 = 3 := by
  intro f hf
  rw [witness_faults] at hf
  have ha : Appends (fun i : UInt32 => i = 3) (initial 4).cb witnessState.cb := by
    unfold witnessState; rw [withCb_cb]; infer_instance
  rcases ha.ids f hf with h | h
  · have : (initial 4).cb.fixups.toList = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [Array.length_toList]
      change (initial 4).cb.fixupCount = 0
      rw [CodeBuf.fixupCount_eq]
      rfl
    rw [this] at h; cases h
  · exact h

/-- `finish` links the witness fragment for every `base`, `dst` and helper table. -/
theorem witness_linked (base dst : UInt64) (helpers : Array UInt32) :
    ∃ s', FinishLinked witnessState witnessLabels base dst helpers s' := by
  apply finish_linked_of_labels
  · intro f hf _
    rw [witness_fixups f hf]
    exact Std.HashMap.contains_insert_self
  · intro f hf hge
    rw [witness_fixups f hf] at hge
    exact absurd hge (by decide)

/-- **The linked witness jumps to its label**, wherever it is mapped: every hypothesis of
    `finish_jmp_resolved` and `linkDestOf_label_lands` is met by a real `finish` call. -/
theorem witness_jmp (base dst : UInt64) (helpers : Array UInt32) (mbase : Addr) (feat : Features)
    (hcan : Addr.canonical feat.la57 (Addr.add mbase 5) = true) :
    X64JmpResolved (finish witnessState witnessLabels base dst helpers) mbase feat 0
      (Addr.add mbase 5) := by
  obtain ⟨s', hl⟩ := witness_linked base dst helpers
  have hcb : (faults witnessState).cb = emitJmpFixup (initial 4).cb 3 := by
    rw [witness_faults]; unfold witnessState; rw [withCb_cb]
  have hwf : CodeBufFixupsWf (faults witnessState).cb := by
    rw [hcb]
    exact (inferInstance : Appends AnyId (initial 4).cb (emitJmpFixup (initial 4).cb 3)).wf
      (by decide) (codeBufFixupsWf_initial 4)
  have hlbl : witnessLabels[3]? = some 5 := Std.HashMap.getElem?_insert_self
  have h := finish_jmp_resolved hl hwf (b := (initial 4).cb) (id := 3) (codeBufFixupsWf_initial 4)
    (by decide) (by rw [hcb]; exact CodeBufExtends.refl _) (mbase := mbase) (feat := feat)
    (linkDestOf_label_lands (N := 4) (id := 3) (lbl := 5) (by decide) hlbl 1 (by decide)
      (by decide) mbase) hcan
  exact h

end Witness

#trjitt_verify_axioms runtime_eq
#trjitt_verify_axioms appends_runtimeState
#trjitt_verify_axioms runtime_sliceAt_of_pure_span
#trjitt_verify_axioms runtime_jmp_resolved
#trjitt_verify_axioms runtime_call_resolved
#trjitt_verify_axioms runtime_jcc_resolved
#trjitt_verify_axioms runtimeState_wf
#trjitt_verify_axioms witness_linked
#trjitt_verify_axioms witness_jmp

end Trjitt.Backend.X64Lazy
