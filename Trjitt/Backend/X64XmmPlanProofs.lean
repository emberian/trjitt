import Trjitt.Backend.X64XmmProofs
import Trjitt.Backend.LoopSuperblockProofs
import Trjitt.Backend.MachPlanSliceProofs

/-!
# Planner invariants of the XMM window cache and frame mirrors

`X64Xmm.plan` decides which window pointers are kept in `XMM7`..`XMM12` and which 8-byte
frame slots are mirrored in `XMM13`..`XMM15`. This file first rewrites the planner's loops
as folds (`forward_eq`, `request_eq`, `block_eq`, `plan_eq`), then proves what every hint of
`X64Xmm.plan` guarantees to the emitter and to the guest semantics.
-/

namespace Trjitt.Backend.X64XmmPlanProofs

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Backend.X64Xmm Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.MachPlanSliceProofs

/-! ## 1. The planner's loops as folds -/

theorem forIn_yield_foldl {α β : Type} (l : List α) (f : α → β → Id (ForInStep β)) (g : β → α → β)
    (init : β) (h : ∀ a b, f a b = pure (ForInStep.yield (g b a))) :
    (forIn l init f : Id β) = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, h]
    exact ih _

def scanFuel {β : Type} (stop : β → Bool) (step : β → β) : Nat → β → β
  | 0, b => b
  | n + 1, b => if stop b then b else scanFuel stop step n (step b)

theorem forIn_scanFuel {α β : Type} (l : List α) (f : α → β → Id (ForInStep β)) (stop : β → Bool)
    (step : β → β) (init : β)
    (h : ∀ a b, f a b = pure (if stop b then ForInStep.done b else ForInStep.yield (step b))) :
    (forIn l init f : Id β) = scanFuel stop step l.length init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, h]
    simp only [List.length_cons, scanFuel]
    by_cases hs : stop init = true
    · simp only [hs, ↓reduceIte]; rfl
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact ih _

theorem forIn_scanFuel_pure {α β : Type} (l : List α) (f : α → β → Id (ForInStep β)) (stop : β → Bool)
    (step : β → β) (init : β)
    (h : ∀ a b, f a b = pure (if stop b then ForInStep.done b else ForInStep.yield (step b))) :
    (forIn l init f : Id β) = pure (scanFuel stop step l.length init) :=
  forIn_scanFuel l f stop step init h

theorem range_forIn {β : Type} (a b : Nat) (init : β) (f : Nat → β → Id (ForInStep β)) :
    (forIn [a:b] init f : Id β) = forIn (List.range' a (b - a)) init f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp [Std.Legacy.Range.size]

def setFrame (p : Plan) (k : Nat) (x : UInt8) : Plan := p.set! k { p[k]! with frame := x }

def repairStep (blk : MachBlock) (f : Frame) (p : Plan) (j : Nat) : Plan :=
  if blk.slices[j]!.kind != .plain then
    if !(p[blk.slices[j]!.startPc.toNat]!).repair.any (·.xmm == f.xmm) then
      p.set! blk.slices[j]!.startPc.toNat
        { p[blk.slices[j]!.startPc.toNat]! with repair := f :: (p[blk.slices[j]!.startPc.toNat]!).repair }
    else p
  else p

theorem forward_eq (p : Plan) (blk : MachBlock) (si pc : Nat) (f : Frame) :
    forward p blk si pc f =
      (List.range' f.slice (si - f.slice)).foldl (repairStep blk f)
        (setFrame (setFrame p f.pc f.xmm) pc f.xmm) := by
  unfold forward
  show (forIn [f.slice:si] _ _ : Id Plan) = _
  rw [range_forIn, forIn_yield_foldl _ _ (repairStep blk f)]
  · rfl
  · intro j p
    unfold repairStep
    dsimp only
    split
    · split <;> rfl
    · rfl


def markStep (events : Array Event) (mask : UInt16) (p : Plan) (i : Nat) : Plan :=
  p.set! events[i]!.pc
    (if events[i]!.publicEntry then
      { p[events[i]!.pc]! with incoming := (p[events[i]!.pc]!).incoming ||| mask }
     else { p[events[i]!.pc]! with invalidate := (p[events[i]!.pc]!).invalidate ||| mask })

def findWin (s : State) (pc : Nat) (g : WindowGuardPlan) : Option Window :=
  s.wins.find? (fun w => w.pc != pc && s.events.size - w.event ≤ 32 && covers w.g g)

def saveHint (p : Plan) (w : Window) : Plan :=
  p.set! w.pc (if w.g.winSlot == 0 then { p[w.pc]! with save0 := w.xmm }
               else { p[w.pc]! with save1 := w.xmm })

def useOf (s : State) (g : WindowGuardPlan) (w : Window) : Use :=
  ⟨w.xmm, g.minOff - w.g.minOff, w.event != s.events.size⟩

def setUse (p : Plan) (pc : Nat) (second : Bool) (u : Use) : Plan :=
  p.set! pc (if second then { p[pc]! with second := u } else { p[pc]! with first := u })

def markAll (s : State) (w : Window) (p : Plan) : Plan :=
  (List.range' w.event (s.events.size - w.event)).foldl
    (markStep s.events (1 <<< w.xmm.toUInt16)) p

def requestHit (s : State) (pc : Nat) (g : WindowGuardPlan) (second : Bool) (w : Window) : State :=
  { s with hints := setUse (markAll s w (saveHint s.hints w)) pc second (useOf s g w) }

def requestMiss (s : State) (pc : Nat) (g : WindowGuardPlan) : State :=
  { s with wins := ⟨g, pc, s.cursor, s.events.size⟩ :: s.wins.filter (·.xmm != s.cursor),
           cursor := if s.cursor == 12 then 7 else s.cursor + 1 }

theorem request_eq (s : State) (pc : Nat) (g : WindowGuardPlan) (second : Bool) :
    request s pc g second =
      if g.winSlot > 1 || g.baseReg > 10 then s else
        match findWin s pc g with
        | some w => requestHit s pc g second w
        | none => requestMiss s pc g := by
  obtain ⟨hints, wins, events, cursor⟩ := s
  unfold request findWin
  by_cases hg : (decide (g.winSlot > 1) || decide (g.baseReg > 10)) = true
  · simp only [hg, ↓reduceIte]; rfl
  · simp only [hg, Bool.false_eq_true, ↓reduceIte]
    generalize List.find? _ wins = r
    cases r with
    | none => rfl
    | some w =>
      show (do let __s ← (forIn [w.event:events.size] _ _ : Id Plan); _ : Id State) = _
      rw [range_forIn, forIn_yield_foldl _ _ (markStep events (1 <<< w.xmm.toUInt16))]
      · rfl
      · intro i p; rfl

abbrev Scan := State × List Frame × UInt8 × UInt16 × Nat

def pushReplay (s : State) (start : Nat) : State :=
  { s with events := s.events.push ⟨start, false⟩ }

def sliceHead (ir : PackedIrProg) (blk : MachBlock) (sl : MachSlice) (s : State) : State :=
  match sl.kind with
  | .plain => s
  | .guarded1 g =>
    let s1 := request s sl.startPc.toNat g false
    let s2 := if g.writable && s1.hints[sl.startPc.toNat]!.first.xmm == 0 then
        { s1 with wins := s1.wins.filter (·.pc == sl.startPc.toNat) } else s1
    if (if s2.hints[sl.startPc.toNat]!.first.xmm != 0 then s2.hints[sl.startPc.toNat]!.first.nullable
        else sl.endPc != sl.startPc + 1 || !singletonHeadFits ir blk sl g) then
      pushReplay s2 sl.startPc.toNat
    else s2
  | .guarded2 a b =>
    pushReplay (request (request s sl.startPc.toNat a false) sl.startPc.toNat b true) sl.startPc.toNat

def forwardAll (blk : MachBlock) (si pc : Nat) (off : Int16) (frames : List Frame) (s : State) : State :=
  frames.foldl (fun s f =>
    if f.off == off && si - f.slice ≤ 32 then { s with hints := forward s.hints blk si pc f } else s) s

def scanStep (ir : PackedIrProg) (blk : MachBlock) (si : Nat) (x : Scan) : Scan :=
  let op := ir.getSlot x.2.2.2.2
  let defs := x.2.2.2.1 ||| LoopSuperblock.written op
  let frames := if LoopSuperblock.written op &&& IrOpView.regBit 10 != 0 then [] else x.2.1
  let pc' := x.2.2.2.2 + op.slotStride
  match op with
  | .stx .. | .stImm .. | .callImm .. | .callReg .. | .callSyscall .. | .exit | .ja .. =>
    (x.1, [], x.2.2.1, 0xffff, pc')
  | .fastWinStoreReg .. | .fastWinStoreImm .. | .macroOp .winStorePair64 .. =>
    (x.1, [], x.2.2.1, defs, pc')
  | .fastFrameStoreImm w off _ => (x.1, frames.filter (disjoint off w), x.2.2.1, defs, pc')
  | .fastFrameStoreReg w src off =>
    if w == .b8 && src < 10 then
      (x.1, ⟨off, x.2.2.1, x.2.2.2.2, si⟩ :: (frames.filter (disjoint off w)).filter (·.xmm != x.2.2.1),
        if x.2.2.1 == 15 then 13 else x.2.2.1 + 1, defs, pc')
    else (x.1, frames.filter (disjoint off w), x.2.2.1, defs, pc')
  | .fastFrameLoad .b8 dst off =>
    if dst < 10 then (forwardAll blk si x.2.2.2.2 off frames x.1, frames, x.2.2.1, defs, pc')
    else (x.1, frames, x.2.2.1, defs, pc')
  | _ => (x.1, frames, x.2.2.1, defs, pc')

def scanStop (endPc : Nat) (x : Scan) : Bool := decide (x.2.2.2.2 ≥ endPc)

def sliceStep (ir : PackedIrProg) (blk : MachBlock) (x : State × List Frame × UInt8) (si : Nat) :
    State × List Frame × UInt8 :=
  let sl := sliceOf blk si
  let r := scanFuel (scanStop sl.endPc.toNat) (scanStep ir blk si) (sl.endPc.toNat - sl.startPc.toNat)
    (sliceHead ir blk sl x.1, x.2.1, x.2.2, 0, sl.startPc.toNat)
  if r.2.2.2.1 != 0 then
    ({ r.1 with wins := r.1.wins.filter fun w => r.2.2.2.1 &&& IrOpView.regBit w.g.baseReg == 0 },
      r.2.1, r.2.2.1)
  else (r.1, r.2.1, r.2.2.1)

theorem block_eq (ir : PackedIrProg) (blk : MachBlock) (s : State) :
    block ir blk s =
      ((List.range' 0 (max 1 blk.slices.size)).foldl (sliceStep ir blk) (s, [], 13)).1 := by
  unfold block
  show (forIn [:max 1 blk.slices.size] (s, ([] : List Frame), (13 : UInt8)) _ : Id _).1 = _
  rw [range_forIn, forIn_yield_foldl _ _ (sliceStep ir blk)]
  · rfl
  · intro si st
    obtain ⟨s, frames, fx⟩ := st
    dsimp only
    simp only [range_forIn]
    rw [show (if blk.slices.isEmpty = true then
        ({ startPc := blk.startPc, endPc := blk.endPc, cuConsumedBefore := 0,
           sliceCu := blk.blockMaxCu, kind := SliceKind.plain } : MachSlice)
      else blk.slices[si]!) = sliceOf blk si from rfl]
    generalize hB : (fun (x : Nat) (st : Scan) => (_ : Id (ForInStep Scan))) = B
    have hin : ∀ (a : Nat) (b : Scan), B a b = pure (if scanStop (sliceOf blk si).endPc.toNat b
        then ForInStep.done b else ForInStep.yield (scanStep ir blk si b)) := by
      intro a b
      subst hB
      obtain ⟨s, frames, fx, defs, pc⟩ := b
      unfold scanStop scanStep
      dsimp only
      by_cases hpc : pc ≥ (sliceOf blk si).endPc.toNat
      · simp only [hpc, ↓reduceIte, decide_true]
      · simp only [hpc, ↓reduceIte, decide_false, Bool.false_eq_true]
        generalize ir.getSlot pc = op
        by_cases hw : (LoopSuperblock.written op &&& IrOpView.regBit 10 != 0) = true
        · simp only [hw, ↓reduceIte]
          cases op <;> try rfl
          case macroOp kind sp ct ca r0 r1 r2 r3 a0 a1 => cases kind <;> rfl
          case fastFrameStoreReg w src off => dsimp only; split <;> rfl
          case fastFrameLoad w dst off =>
            cases w <;> try rfl
            by_cases hd : dst < 10
            · simp only [hd, ↓reduceIte]; rfl
            · simp only [hd, ↓reduceIte]
        · simp only [hw, Bool.false_eq_true, ↓reduceIte]
          cases op <;> try rfl
          case macroOp kind sp ct ca r0 r1 r2 r3 a0 a1 => cases kind <;> rfl
          case fastFrameStoreReg w src off => dsimp only; split <;> rfl
          case fastFrameLoad w dst off =>
            cases w <;> try rfl
            by_cases hd : dst < 10
            · simp only [hd, ↓reduceIte]
              rw [forIn_yield_foldl _ _ (fun (s : State) (f : Frame) =>
                if f.off == off && si - f.slice ≤ 32 then
                  { s with hints := forward s.hints blk si pc f } else s)]
              · rfl
              · intro f s; split <;> rfl
            · simp only [hd, ↓reduceIte]
    simp only [forIn_scanFuel_pure _ B _ _ _ hin, List.length_range', pure_bind]
    clear hin hB
    unfold sliceStep sliceHead pushReplay
    dsimp only
    generalize sliceOf blk si = sl
    rcases hk : sl.kind with _ | g | ⟨a, b⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split <;> rfl
    · dsimp only
      by_cases h1 : (g.writable &&
          (request s sl.startPc.toNat g false).hints[sl.startPc.toNat]!.first.xmm == 0) = true
      · simp only [h1, ↓reduceIte]
        split <;> split <;> split <;> rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        split <;> split <;> split <;> rfl
    · simp only [↓reduceIte]
      split <;> rfl

def enterBlock (s : State) (b : MachBlock) : State :=
  if !s.wins.isEmpty then { s with events := s.events.push ⟨b.startPc.toNat, true⟩ } else s

def planSkips (ir : PackedIrProg) (n : Nat) (getBlock : Nat → MachBlock)
    (edges : Array WindowEdges.Entry) (i : Nat) (b : MachBlock) : Bool :=
  decide (b.startPc ≥ b.endPc) || edges[i]!.reuseNext || decide (i > 0) && edges[i-1]!.reuseNext ||
    (LoopSuperblock.select? ir b edges[i]!.kind
      (if i + 1 < n then some (getBlock (i+1)) else none)).isSome

def planStep (ir : PackedIrProg) (n : Nat) (getBlock : Nat → MachBlock)
    (edges : Array WindowEdges.Entry) (x : State × UInt32 × Option MachBlock) (i : Nat) :
    State × UInt32 × Option MachBlock :=
  (if planSkips ir n getBlock edges i (x.2.2.getD default) then { x.1 with wins := [] }
   else block ir (x.2.2.getD default)
     (enterBlock (if x.2.1 != (x.2.2.getD default).startPc then { x.1 with wins := [] } else x.1)
       (x.2.2.getD default)),
   (x.2.2.getD default).endPc, if i + 1 < n then some (getBlock (i+1)) else none)

def planInit (ir : PackedIrProg) (n : Nat) (getBlock : Nat → MachBlock) :
    State × UInt32 × Option MachBlock :=
  ({ hints := Array.replicate ir.numSlots {} }, 0xffffffff, if n > 0 then some (getBlock 0) else none)

theorem plan_eq (ir : PackedIrProg) (n : Nat) (getBlock : Nat → MachBlock)
    (edges : Array WindowEdges.Entry) :
    plan ir n getBlock edges =
      ((List.range' 0 n).foldl (planStep ir n getBlock edges) (planInit ir n getBlock)).1.hints := by
  unfold plan
  show (forIn [:n] (planInit ir n getBlock) _ : Id _).1.hints = _
  rw [range_forIn, forIn_yield_foldl _ _ (planStep ir n getBlock edges)]
  · rfl
  · intro i st
    obtain ⟨s, prevEnd, current⟩ := st
    unfold planStep planSkips enterBlock
    dsimp only
    repeat' split
    all_goals rfl

#trjitt_verify_axioms forward_eq
#trjitt_verify_axioms request_eq
#trjitt_verify_axioms block_eq
#trjitt_verify_axioms plan_eq

/-! ## 2. Hints as a total map, and generic fold invariants -/

theorem ite_pos' {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem ite_neg' {α : Type} {c : Prop} [Decidable c] (h : ¬c) (a b : α) :
    (if c then a else b) = b := by simp [h]

theorem getElem!_eq_hint (p : Plan) (k : Nat) : p[k]! = hint p k := by
  unfold hint
  by_cases h : k < p.size
  · rw [getElem!_pos p k h]; simp only [h, ↓reduceDIte]
  · rw [getElem!_neg p k h]; simp only [h, ↓reduceDIte]; rfl

theorem hint_set! (p : Plan) (k j : Nat) (h : Hint) :
    hint (p.set! k h) j = if k = j ∧ k < p.size then h else hint p j := by
  rw [← getElem!_eq_hint, ← getElem!_eq_hint]
  by_cases hkj : k = j
  · subst hkj
    by_cases hk : k < p.size
    · rw [getElem_bang_set_bang_self _ _ _ hk]; simp [hk]
    · have : p.set! k h = p := by simp [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hk]
      rw [this]; simp [hk]
  · rw [getElem_bang_set_bang_ne _ _ _ _ hkj]; simp [hkj]

theorem hint_replicate (n k : Nat) : hint (Array.replicate n ({} : Hint)) k = {} := by
  unfold hint
  split
  · simp
  · rfl

theorem foldl_preserve {α β : Type} (g : β → α → β) (P : β → Prop) (l : List α)
    (h : ∀ b a, a ∈ l → P b → P (g b a)) (b : β) (hb : P b) : P (l.foldl g b) := by
  induction l generalizing b with
  | nil => exact hb
  | cons a l ih =>
    exact ih (fun b a' ha' => h b a' (List.mem_cons_of_mem _ ha')) _ (h b a List.mem_cons_self hb)

theorem scanFuel_inv {β : Type} (stop : β → Bool) (step : β → β) (P : β → Prop)
    (hstep : ∀ b, P b → stop b = false → P (step b)) : ∀ (n : Nat) (b : β), P b →
    P (scanFuel stop step n b)
  | 0, _, hb => hb
  | n + 1, b, hb => by
    unfold scanFuel
    by_cases hs : stop b = true
    · simp only [hs, ↓reduceIte]; exact hb
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      exact scanFuel_inv stop step P hstep n _ (hstep b hb (by simpa using hs))

theorem foldl_range_inv {β : Type} (g : β → Nat → β) (P : Nat → β → Prop) :
    ∀ (n a : Nat) (init : β), P a init →
      (∀ i b, a ≤ i → i < a + n → P i b → P (i + 1) (g b i)) →
      P (a + n) ((List.range' a n).foldl g init)
  | 0, a, init, h0, _ => h0
  | n + 1, a, init, h0, hstep => by
    rw [List.range'_succ, List.foldl_cons, show a + (n + 1) = (a + 1) + n by omega]
    exact foldl_range_inv g P n (a + 1) _ (hstep a init (Nat.le_refl _) (by omega) h0)
      (fun i b hi hlt => hstep i b (by omega) (by omega))

/-! ## 3. The `frame` field of every planner step -/

theorem setFrame_frame (p : Plan) (k : Nat) (x : UInt8) (j : Nat) :
    (hint (setFrame p k x) j).frame = if k = j ∧ k < p.size then x else (hint p j).frame := by
  unfold setFrame
  rw [hint_set!]
  split <;> rfl

theorem repairStep_frame (blk : MachBlock) (f : Frame) (p : Plan) (j k : Nat) :
    (hint (repairStep blk f p j) k).frame = (hint p k).frame := by
  unfold repairStep
  split
  · split
    · rw [hint_set!]
      split
      · rename_i h; rw [getElem!_eq_hint, h.1]
      · rfl
    · rfl
  · rfl

theorem repairStep_size (blk : MachBlock) (f : Frame) (p : Plan) (j : Nat) :
    (repairStep blk f p j).size = p.size := by
  unfold repairStep
  split
  · split
    · exact array_set_bang_size _ _ _
    · rfl
  · rfl

theorem forward_frame (p : Plan) (blk : MachBlock) (si pc : Nat) (f : Frame) (k : Nat) :
    (hint (forward p blk si pc f) k).frame =
      if (k = f.pc ∨ k = pc) ∧ k < p.size then f.xmm else (hint p k).frame := by
  rw [forward_eq]
  have h := foldl_preserve (repairStep blk f)
    (fun q => (hint q k).frame = (hint (setFrame (setFrame p f.pc f.xmm) pc f.xmm) k).frame)
    (List.range' f.slice (si - f.slice)) (fun b a _ hb => by rw [repairStep_frame]; exact hb) _ rfl
  rw [h, setFrame_frame, setFrame_frame]
  have hsz : (setFrame p f.pc f.xmm).size = p.size := array_set_bang_size _ _ _
  rw [hsz]
  by_cases h1 : pc = k ∧ pc < p.size
  · rw [ite_pos' h1, ite_pos' ⟨Or.inr h1.1.symm, h1.1 ▸ h1.2⟩]
  · rw [ite_neg' h1]
    by_cases h2 : f.pc = k ∧ f.pc < p.size
    · rw [ite_pos' h2, ite_pos' ⟨Or.inl h2.1.symm, h2.1 ▸ h2.2⟩]
    · rw [ite_neg' h2, ite_neg']
      rintro ⟨h3 | h3, h4⟩
      · exact h2 ⟨h3.symm, h3 ▸ h4⟩
      · exact h1 ⟨h3.symm, h3 ▸ h4⟩

theorem markStep_frame (events : Array Event) (mask : UInt16) (p : Plan) (i k : Nat) :
    (hint (markStep events mask p i) k).frame = (hint p k).frame := by
  unfold markStep
  rw [hint_set!]
  split
  · rename_i h; rw [getElem!_eq_hint, h.1]; split <;> rfl
  · rfl

theorem saveHint_frame (p : Plan) (w : Window) (k : Nat) :
    (hint (saveHint p w) k).frame = (hint p k).frame := by
  unfold saveHint
  rw [hint_set!]
  split
  · rename_i h; rw [getElem!_eq_hint, h.1]; split <;> rfl
  · rfl

theorem setUse_frame (p : Plan) (pc : Nat) (second : Bool) (u : Use) (k : Nat) :
    (hint (setUse p pc second u) k).frame = (hint p k).frame := by
  unfold setUse
  rw [hint_set!]
  split
  · rename_i h; rw [getElem!_eq_hint, h.1]; split <;> rfl
  · rfl

theorem markAll_frame (s : State) (w : Window) (p : Plan) (k : Nat) :
    (hint (markAll s w p) k).frame = (hint p k).frame :=
  foldl_preserve (markStep s.events (1 <<< w.xmm.toUInt16))
    (fun q => (hint q k).frame = (hint p k).frame) _
    (fun b a _ hb => by rw [markStep_frame]; exact hb) _ rfl

theorem request_frame (s : State) (pc : Nat) (g : WindowGuardPlan) (second : Bool) (k : Nat) :
    (hint (request s pc g second).hints k).frame = (hint s.hints k).frame := by
  rw [request_eq]
  split
  · rfl
  · split
    · unfold requestHit
      dsimp only
      rw [setUse_frame, markAll_frame, saveHint_frame]
    · rfl

/-! ## 4. Frame mirrors: what the planner scans between a store and a forwarded load -/

/-- The operations a mirror of the 8-byte slot `r10 + off` survives in `X64Xmm.block`. -/
def keptOp (off : Int16) (op : IrOpView) : Bool :=
  LoopSuperblock.written op &&& IrOpView.regBit 10 == 0 &&
  match op with
  | .stx .. | .stImm .. | .callImm .. | .callReg .. | .callSyscall .. | .exit | .ja .. => false
  | .fastWinStoreReg .. | .fastWinStoreImm .. | .macroOp .winStorePair64 .. => false
  | .fastFrameStoreImm w off' _ => disjoint off' w ⟨off, 0, 0, 0⟩
  | .fastFrameStoreReg w _ off' => disjoint off' w ⟨off, 0, 0, 0⟩
  | _ => true

/-- Whole operations from slot `a` to slot `b`, each one kept by a mirror of `r10 + off`. -/
inductive KeptPath (ir : PackedIrProg) (off : Int16) : Nat → Nat → Prop
  | refl (a : Nat) : KeptPath ir off a a
  | snoc {a b : Nat} : KeptPath ir off a b → keptOp off (ir.getSlot b) = true →
      KeptPath ir off a (b + (ir.getSlot b).slotStride)

theorem KeptPath.le {ir : PackedIrProg} {off : Int16} {a b : Nat} (h : KeptPath ir off a b) :
    a ≤ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | snoc _ _ ih => omega

theorem KeptPath.uncons {ir : PackedIrProg} {off : Int16} {a b : Nat} (h : KeptPath ir off a b)
    (hne : a ≠ b) :
    keptOp off (ir.getSlot a) = true ∧ KeptPath ir off (a + (ir.getSlot a).slotStride) b := by
  induction h with
  | refl => exact absurd rfl hne
  | @snoc b' hp hk ih =>
    by_cases hab : a = b'
    · subst hab
      exact ⟨hk, .refl _⟩
    · obtain ⟨h1, h2⟩ := ih hab
      exact ⟨h1, h2.snoc hk⟩

/-- What the planner knows about each live mirror when its scan stands at `pc`. -/
def FramesInv (ir : PackedIrProg) (frames : List Frame) (pc : Nat) : Prop :=
  ∀ f ∈ frames, (∃ src, ir.getSlot f.pc = .fastFrameStoreReg .b8 src f.off ∧ src < 10) ∧
    KeptPath ir f.off (f.pc + 1) pc

theorem scanStep_pc (ir : PackedIrProg) (blk : MachBlock) (si : Nat) (x : Scan) :
    (scanStep ir blk si x).2.2.2.2 = x.2.2.2.2 + (ir.getSlot x.2.2.2.2).slotStride := by
  obtain ⟨s, frames, fx, defs, pc⟩ := x
  unfold scanStep
  dsimp only
  generalize ir.getSlot pc = op
  cases op <;> try rfl
  case macroOp kind sp ct ca r0 r1 r2 r3 a0 a1 => cases kind <;> rfl
  case fastFrameStoreReg w src off => dsimp only; split <;> rfl
  case fastFrameLoad w dst off => cases w <;> first | rfl | (dsimp only; split <;> rfl)

theorem scanStep_frames_mem (ir : PackedIrProg) (blk : MachBlock) (si : Nat) (x : Scan) (f : Frame)
    (hf : f ∈ (scanStep ir blk si x).2.1) :
    (f ∈ x.2.1 ∧ keptOp f.off (ir.getSlot x.2.2.2.2) = true) ∨
    (∃ src, ir.getSlot x.2.2.2.2 = .fastFrameStoreReg .b8 src f.off ∧ src < 10 ∧
      f.pc = x.2.2.2.2 ∧ f.xmm = x.2.2.1 ∧ f.slice = si) := by
  obtain ⟨s, frames, fx, defs, pc⟩ := x
  unfold scanStep at hf
  dsimp only at hf ⊢
  generalize hop : ir.getSlot pc = op at hf ⊢
  unfold keptOp
  by_cases hw : (LoopSuperblock.written op &&& IrOpView.regBit 10 != 0) = true
  · simp only [hw, ↓reduceIte] at hf
    cases op <;> first
      | (simp at hf; done)
      | (simp [LoopSuperblock.written, IrOpView.defRegMask] at hw; done)
      | (rename_i kind _ _ _ _ _ _ _ _ _; cases kind <;> simp at hf; done)
      | (rename_i w _ _; cases w <;> simp at hf <;> split at hf <;> simp at hf; done)
  · have hw' : (LoopSuperblock.written op &&& IrOpView.regBit 10 == 0) = true := by
      simpa using hw
    simp only [hw, Bool.false_eq_true, ↓reduceIte] at hf
    cases op
    case macroOp kind sp ct ca r0 r1 r2 r3 a0 a1 =>
      cases kind <;> first
        | (simp at hf; done)
        | exact .inl ⟨hf, Bool.and_eq_true_iff.mpr ⟨hw', rfl⟩⟩
    case fastFrameLoad w dst off =>
      cases w
      case b8 =>
        dsimp only at hf
        split at hf <;> exact .inl ⟨hf, Bool.and_eq_true_iff.mpr ⟨hw', rfl⟩⟩
      all_goals exact .inl ⟨hf, Bool.and_eq_true_iff.mpr ⟨hw', rfl⟩⟩
    case fastFrameStoreImm w off imm =>
      dsimp only at hf
      obtain ⟨hm, hd⟩ := List.mem_filter.mp hf
      exact .inl ⟨hm, Bool.and_eq_true_iff.mpr ⟨hw', hd⟩⟩
    case fastFrameStoreReg w src off =>
      dsimp only at hf
      split at hf
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have hw8 : w = .b8 := by cases w <;> first | rfl | exact absurd hc.1 (by decide)
        subst hw8
        rcases List.mem_cons.mp hf with rfl | hf
        · exact .inr ⟨src, rfl, hc.2, rfl, rfl, rfl⟩
        · obtain ⟨hm, hd⟩ := List.mem_filter.mp (List.mem_filter.mp hf).1
          exact .inl ⟨hm, Bool.and_eq_true_iff.mpr ⟨hw', hd⟩⟩
      · obtain ⟨hm, hd⟩ := List.mem_filter.mp hf
        exact .inl ⟨hm, Bool.and_eq_true_iff.mpr ⟨hw', hd⟩⟩
    all_goals first
      | (simp at hf; done)
      | exact .inl ⟨hf, Bool.and_eq_true_iff.mpr ⟨hw', rfl⟩⟩

theorem scanStep_state (ir : PackedIrProg) (blk : MachBlock) (si : Nat) (x : Scan) :
    (scanStep ir blk si x).1 = x.1 ∨
    ∃ dst off frames', ir.getSlot x.2.2.2.2 = .fastFrameLoad .b8 dst off ∧ dst < 10 ∧
      (∀ f ∈ frames', f ∈ x.2.1) ∧
      (scanStep ir blk si x).1 = forwardAll blk si x.2.2.2.2 off frames' x.1 := by
  obtain ⟨s, frames, fx, defs, pc⟩ := x
  unfold scanStep
  dsimp only
  generalize hop : ir.getSlot pc = op
  cases op <;> try (exact .inl rfl)
  case macroOp kind sp ct ca r0 r1 r2 r3 a0 a1 => cases kind <;> exact .inl rfl
  case fastFrameStoreReg w src off => dsimp only; split <;> exact .inl rfl
  case fastFrameLoad w dst off =>
    cases w <;> try (exact .inl rfl)
    dsimp only
    split
    · rename_i hd
      refine .inr ⟨dst, off, _, rfl, hd, ?_, rfl⟩
      intro f hf
      split at hf
      · cases hf
      · exact hf
    · exact .inl rfl

/-- Every nonzero `frame` hint sits on an 8-byte frame store of a register below `r10`, or on
    an 8-byte frame load whose slot was written by such a store with only kept operations
    scanned in between. -/
def FrameJustified (ir : PackedIrProg) (p : Plan) : Prop :=
  ∀ pc', (hint p pc').frame ≠ 0 →
    (∃ src off, ir.getSlot pc' = .fastFrameStoreReg .b8 src off ∧ src < 10) ∨
    (∃ dst off pc0 src, ir.getSlot pc' = .fastFrameLoad .b8 dst off ∧ dst < 10 ∧
      ir.getSlot pc0 = .fastFrameStoreReg .b8 src off ∧ src < 10 ∧ KeptPath ir off (pc0 + 1) pc')

theorem forward_justified {ir : PackedIrProg} {p : Plan} {blk : MachBlock} {si pc : Nat} {f : Frame}
    {dst : Reg} {off : Int16} (hJ : FrameJustified ir p)
    (hf : (∃ src, ir.getSlot f.pc = .fastFrameStoreReg .b8 src f.off ∧ src < 10) ∧
      KeptPath ir f.off (f.pc + 1) pc)
    (hload : ir.getSlot pc = .fastFrameLoad .b8 dst off) (hd : dst < 10) (hoff : f.off = off) :
    FrameJustified ir (forward p blk si pc f) := by
  intro k hk
  rw [forward_frame] at hk
  split at hk
  · rename_i hc
    obtain ⟨src, hs, hlt⟩ := hf.1
    rcases hc.1 with rfl | rfl
    · exact .inl ⟨src, f.off, hs, hlt⟩
    · exact .inr ⟨dst, off, f.pc, src, hload, hd, hoff ▸ hs, hlt, hoff ▸ hf.2⟩
  · exact hJ k hk

theorem scanStep_justified (ir : PackedIrProg) (blk : MachBlock) (si : Nat) (x : Scan)
    (hJ : FrameJustified ir x.1.hints) (hF : FramesInv ir x.2.1 x.2.2.2.2) :
    FrameJustified ir (scanStep ir blk si x).1.hints ∧
    FramesInv ir (scanStep ir blk si x).2.1 (scanStep ir blk si x).2.2.2.2 := by
  refine ⟨?_, ?_⟩
  · rcases scanStep_state ir blk si x with h | ⟨dst, off, frames', hload, hd, hsub, h⟩
    · rw [h]; exact hJ
    · rw [h]
      unfold forwardAll
      refine foldl_preserve _ (fun (s : State) => FrameJustified ir s.hints) frames' ?_ _ hJ
      intro s f hf hs
      split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        exact forward_justified hs (hF f (hsub f hf)) hload hd hc.1
      · exact hs
  · intro f hf
    rw [scanStep_pc]
    rcases scanStep_frames_mem ir blk si x f hf with ⟨hm, hk⟩ | ⟨src, hs, hlt, hpc, _, _⟩
    · exact ⟨(hF f hm).1, (hF f hm).2.snoc hk⟩
    · refine ⟨⟨src, by rw [hpc]; exact hs, hlt⟩, ?_⟩
      rw [hs, hpc]
      exact .refl _

theorem scanFuel_pc (ir : PackedIrProg) (blk : MachBlock) (si : Nat) (E : Nat) :
    ∀ (n : Nat) (x : Scan), Strides ir x.2.2.2.2 E → E - x.2.2.2.2 ≤ n →
      (scanFuel (scanStop E) (scanStep ir blk si) n x).2.2.2.2 = E
  | 0, x, hs, hn => by
    have := hs.le
    unfold scanFuel
    omega
  | n + 1, x, hs, hn => by
    unfold scanFuel
    by_cases hstop : scanStop E x = true
    · simp only [hstop, ↓reduceIte]
      have h1 := hs.le
      have h2 : E ≤ x.2.2.2.2 := by simpa [scanStop] using hstop
      omega
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
      have hlt : x.2.2.2.2 < E := by simpa [scanStop] using hstop
      have hpos := (ir.getSlot x.2.2.2.2).slotStride_pos
      have hnext : Strides ir (x.2.2.2.2 + (ir.getSlot x.2.2.2.2).slotStride) E := by
        generalize x.2.2.2.2 = pc at hs hlt
        cases hs with
        | refl => omega
        | step h => exact h
      exact scanFuel_pc ir blk si E n _ (by rw [scanStep_pc]; exact hnext)
        (by rw [scanStep_pc]; omega)

theorem sliceHead_frame (ir : PackedIrProg) (blk : MachBlock) (sl : MachSlice) (s : State) (k : Nat) :
    (hint (sliceHead ir blk sl s).hints k).frame = (hint s.hints k).frame := by
  unfold sliceHead pushReplay
  split <;> (try dsimp only) <;> (repeat' split) <;> first | rfl | simp only [request_frame]

theorem sliceStep_justified (ir : PackedIrProg) (blk : MachBlock) (hc : SlicesChained ir blk)
    (si : Nat) (hsi : si < max 1 blk.slices.size) (x : State × List Frame × UInt8)
    (hJ : FrameJustified ir x.1.hints)
    (hF : FramesInv ir x.2.1 (sliceOf blk si).startPc.toNat) :
    FrameJustified ir (sliceStep ir blk x si).1.hints ∧
    FramesInv ir (sliceStep ir blk x si).2.1 (sliceOf blk si).endPc.toNat := by
  unfold sliceStep
  dsimp only
  generalize hr : scanFuel _ _ _ _ = r
  have hinv : FrameJustified ir r.1.hints ∧ FramesInv ir r.2.1 r.2.2.2.2 := by
    rw [← hr]
    refine scanFuel_inv _ _
      (fun (y : Scan) => FrameJustified ir y.1.hints ∧ FramesInv ir y.2.1 y.2.2.2.2)
      (fun y hy _ => scanStep_justified ir blk si y hy.1 hy.2) _
      (sliceHead ir blk (sliceOf blk si) x.1, x.2.1, x.2.2, 0, (sliceOf blk si).startPc.toNat)
      ⟨?_, hF⟩
    intro k hk
    rw [sliceHead_frame] at hk
    exact hJ k hk
  have hpc : r.2.2.2.2 = (sliceOf blk si).endPc.toNat := by
    rw [← hr]
    exact scanFuel_pc ir blk si _ _ _ (hc.aligned si hsi) (Nat.le_refl _)
  rw [← hpc]
  split <;> exact hinv

theorem block_justified (ir : PackedIrProg) (blk : MachBlock) (hc : SlicesChained ir blk)
    (s : State) (hJ : FrameJustified ir s.hints) : FrameJustified ir (block ir blk s).hints := by
  rw [block_eq]
  have h := foldl_range_inv (sliceStep ir blk)
    (fun i (x : State × List Frame × UInt8) => FrameJustified ir x.1.hints ∧
      (i < max 1 blk.slices.size → FramesInv ir x.2.1 (sliceOf blk i).startPc.toNat))
    (max 1 blk.slices.size) 0 (s, [], 13) ⟨hJ, fun _ f hf => by cases hf⟩ ?_
  · exact h.1
  · intro i x _ hi ⟨hJ', hF'⟩
    have hi' : i < max 1 blk.slices.size := by omega
    obtain ⟨h1, h2⟩ := sliceStep_justified ir blk hc i hi' x hJ' (hF' hi')
    refine ⟨h1, fun hlt => ?_⟩
    have hne : i + 1 < blk.slices.size := by omega
    rw [← show (sliceOf blk i).endPc = (sliceOf blk (i + 1)).startPc from hc.chained i hne]
    exact h2

/-- **Frame-mirror hints of `plan` are justified.** -/
theorem plan_frameJustified (ir : PackedIrProg) (n : Nat) (getBlock : Nat → MachBlock)
    (edges : Array WindowEdges.Entry)
    (hchain : ∀ i, i < n → (getBlock i).startPc < (getBlock i).endPc →
      SlicesChained ir (getBlock i)) :
    FrameJustified ir (plan ir n getBlock edges) := by
  rw [plan_eq]
  have h := foldl_range_inv (planStep ir n getBlock edges)
    (fun i (x : State × UInt32 × Option MachBlock) => FrameJustified ir x.1.hints ∧
      (i < n → x.2.2 = some (getBlock i)))
    n 0 (planInit ir n getBlock) ⟨?_, ?_⟩ ?_
  · exact h.1
  · intro k hk
    unfold planInit at hk
    dsimp only at hk
    rw [hint_replicate] at hk
    exact absurd rfl hk
  · intro h0
    unfold planInit
    simp [h0]
  · intro i x _ hi ⟨hJ, hcur⟩
    have hi' : i < n := by omega
    refine ⟨?_, fun hlt => ?_⟩
    · unfold planStep
      dsimp only
      rw [hcur hi']
      dsimp only [Option.getD]
      split
      · exact hJ
      · rename_i hskip
        apply block_justified ir _ (hchain i hi' ?_)
        · unfold enterBlock
          repeat' split
          all_goals exact hJ
        · simp only [planSkips, Bool.or_eq_true, decide_eq_true_eq, not_or] at hskip
          exact UInt32.not_le.mp hskip.1.1.1
    · unfold planStep
      simp [hlt]

/-- **A forwarded load has a producing store.** If `plan` marks the 8-byte frame load at `pc'`
    to be read from an XMM register, an 8-byte frame store of a register below `r10` to the
    same offset precedes it and only kept operations lie between the two. -/
theorem plan_frame_load (ir : PackedIrProg) (n : Nat) (getBlock : Nat → MachBlock)
    (edges : Array WindowEdges.Entry)
    (hchain : ∀ i, i < n → (getBlock i).startPc < (getBlock i).endPc →
      SlicesChained ir (getBlock i))
    (pc' : Nat) (dst : Reg) (off : Int16)
    (hload : ir.getSlot pc' = .fastFrameLoad .b8 dst off)
    (hhint : (hint (plan ir n getBlock edges) pc').frame ≠ 0) :
    dst < 10 ∧ ∃ pc0 src, ir.getSlot pc0 = .fastFrameStoreReg .b8 src off ∧ src < 10 ∧
      KeptPath ir off (pc0 + 1) pc' := by
  rcases plan_frameJustified ir n getBlock edges hchain pc' hhint with
    ⟨src, off', hs, _⟩ | ⟨dst', off', pc0, src, hl, hd, hs, hlt, hp⟩
  · rw [hload] at hs; cases hs
  · rw [hload] at hl
    cases hl
    exact ⟨hd, pc0, src, hs, hlt, hp⟩

#trjitt_verify_axioms forward_frame
#trjitt_verify_axioms request_frame
#trjitt_verify_axioms scanStep_frames_mem
#trjitt_verify_axioms plan_frameJustified
#trjitt_verify_axioms plan_frame_load

/-! ## 5. Kept operations keep the slot in the guest semantics -/

/-- A continuing outcome keeps `r10` and the 8-byte slot `r10 + off`, and stays on the hot path. -/
def OutKeeps (cfg : AgaveConfig) (off : Int16) (vm : VmState) : PackedStepOutcome → Prop
  | .cont t => FrameSlotKept cfg off vm t.vm ∧ t.coldMidBlock = false
  | .contSpan _ t _ => FrameSlotKept cfg off vm t.vm ∧ t.coldMidBlock = false
  | _ => True

theorem outKeeps_macroCond {cfg : AgaveConfig} {off : Int16} {st nextSt : PackedIrState}
    {cost : Nat} {oocPc : Nat → Nat}
    (h : FrameSlotKept cfg off st.vm nextSt.vm ∧ nextSt.coldMidBlock = false) :
    OutKeeps cfg off st.vm (stepMacroCond st cost oocPc nextSt) := by
  unfold stepMacroCond
  dsimp only
  split
  · split <;> exact True.intro
  · split <;> exact h

theorem outKeeps_faultAt {cfg : AgaveConfig} {off : Int16} {vm : VmState} {st : PackedIrState}
    {idx : Nat} {code : ExitCode} {fvm : VmState} {memAt : Nat → GuestMem} :
    OutKeeps cfg off vm (stepMacroFaultAt st idx code fvm memAt) := by
  unfold stepMacroFaultAt
  dsimp only
  repeat' split
  all_goals exact True.intro

theorem outKeeps_faultAt_eq {cfg : AgaveConfig} {off : Int16} {vm : VmState} {st : PackedIrState}
    {idx : Nat} {code : ExitCode} {fvm : VmState} {memAt : Nat → GuestMem} :
    OutKeeps cfg off vm (stepMacroFaultAt st idx code fvm memAt) = True :=
  eq_true outKeeps_faultAt

theorem keeps_setReg {cfg : AgaveConfig} {off : Int16} {vm : VmState} (st1 : PackedIrState)
    (dst : Reg) (v : UInt64) (pc : Nat) (hdst : dst ≠ 10)
    (hr : st1.vm.getReg 10 = vm.getReg 10) (hm : st1.vm.mem = vm.mem)
    (hc : st1.coldMidBlock = false) :
    FrameSlotKept cfg off vm (st1.setReg dst v pc).vm ∧ (st1.setReg dst v pc).coldMidBlock = false := by
  refine ⟨⟨?_, fun val h => ?_⟩, hc⟩
  · exact (vmState_getReg_setReg_ne st1.vm dst 10 v (Ne.symm hdst)).trans hr
  · show st1.vm.mem.loadWithCfg _ _ _ = _
    rw [hm]; exact h

theorem keeps_setReg2 {cfg : AgaveConfig} {off : Int16} {vm : VmState} (st1 : PackedIrState)
    (d1 : Reg) (v1 : UInt64) (d2 : Reg) (v2 : UInt64) (pc : Nat) (h1 : d1 ≠ 10) (h2 : d2 ≠ 10)
    (hr : st1.vm.getReg 10 = vm.getReg 10) (hm : st1.vm.mem = vm.mem)
    (hc : st1.coldMidBlock = false) :
    FrameSlotKept cfg off vm (st1.setReg2 d1 v1 d2 v2 pc).vm ∧
      (st1.setReg2 d1 v1 d2 v2 pc).coldMidBlock = false := by
  refine ⟨⟨?_, fun val h => ?_⟩, hc⟩
  · exact (vmState_getReg_setReg_ne _ d2 10 v2 (Ne.symm h2)).trans
      ((vmState_getReg_setReg_ne st1.vm d1 10 v1 (Ne.symm h1)).trans hr)
  · show st1.vm.mem.loadWithCfg _ _ _ = _
    rw [hm]; exact h

theorem ne10_of_mask {dst : Reg}
    (h : (IrOpView.regBit dst &&& IrOpView.regBit 10 == 0) = true) : dst ≠ 10 := by
  rintro rfl
  exact absurd h (by decide)

theorem regBit_of_ge {b : Reg} (hb : ¬b.toNat < 11) : IrOpView.regBit b = 0 := by
  unfold IrOpView.regBit
  simp [hb]

theorem ne10_of_mask2 {a b : Reg}
    (h : ((IrOpView.regBit a ||| IrOpView.regBit b) &&& IrOpView.regBit 10 == 0) = true) :
    a ≠ 10 ∧ b ≠ 10 := by
  have all : ∀ n : Fin 11,
      ((IrOpView.regBit 10 ||| IrOpView.regBit (UInt8.ofNat n.val)) &&& IrOpView.regBit 10 == 0) = false ∧
      ((IrOpView.regBit (UInt8.ofNat n.val) ||| IrOpView.regBit 10) &&& IrOpView.regBit 10 == 0) = false := by
    decide
  refine ⟨?_, ?_⟩
  · rintro rfl
    by_cases hb : b.toNat < 11
    · have := (all ⟨b.toNat, hb⟩).1
      rw [UInt8.ofNat_toNat] at this
      rw [this] at h; cases h
    · rw [regBit_of_ge hb] at h; exact absurd h (by decide)
  · rintro rfl
    by_cases ha : a.toNat < 11
    · have := (all ⟨a.toNat, ha⟩).2
      rw [UInt8.ofNat_toNat] at this
      rw [this] at h; cases h
    · rw [regBit_of_ge ha] at h; exact absurd h (by decide)

set_option maxHeartbeats 1000000 in
theorem keptOp_macro (ir : PackedIrProg) (off : Int16) (st : PackedIrState)
    (hst : st.coldMidBlock = false) (kind : MacroKind) (sp ct ca r0 r1 r2 r3 : UInt8)
    (a0 a1 : UInt32)
    (hw : (LoopSuperblock.written (.macroOp kind sp ct ca r0 r1 r2 r3 a0 a1) &&&
      IrOpView.regBit 10 == 0) = true)
    (hne : kind ≠ .winStorePair64) :
    OutKeeps ir.cfg off st.vm (stepMacroOp ir st kind sp ct ca r0 r1 r2 r3 a0 a1) := by
  cases kind
  case winStorePair64 => exact absurd rfl hne
  case u128Add =>
    unfold stepMacroOp; dsimp only
    exact outKeeps_macroCond (keeps_setReg2 _ _ _ _ _ _ (ne10_of_mask2 hw).1 (ne10_of_mask2 hw).2
      rfl rfl hst)
  case u128Sub =>
    unfold stepMacroOp; dsimp only
    exact outKeeps_macroCond (keeps_setReg2 _ _ _ _ _ _ (ne10_of_mask2 hw).1 (ne10_of_mask2 hw).2
      rfl rfl hst)
  case constUdiv64 =>
    unfold stepMacroOp; dsimp only
    repeat' split
    all_goals first
      | (simp only [OutKeeps]; done)
      | exact outKeeps_macroCond (keeps_setReg _ _ _ _ (ne10_of_mask hw) rfl rfl hst)
  case constUdiv32 =>
    unfold stepMacroOp; dsimp only
    repeat' split
    all_goals first
      | (simp only [OutKeeps]; done)
      | exact outKeeps_macroCond (keeps_setReg _ _ _ _ (ne10_of_mask hw) rfl rfl hst)
  case pubkeyEqBranch =>
    unfold stepMacroOp; dsimp only
    repeat' split
    all_goals first
      | (simp only [OutKeeps]; done)
      | (rw [outKeeps_faultAt_eq]; exact True.intro)
      | (refine outKeeps_macroCond ?_; exact ⟨⟨rfl, fun _ h => h⟩, rfl⟩)
  case winLoadPair64 =>
    unfold stepMacroOp; dsimp only
    repeat' split
    all_goals first
      | (simp only [OutKeeps]; done)
      | (rw [outKeeps_faultAt_eq]; exact True.intro)
      | exact keeps_setReg2 _ _ _ _ _ _ (ne10_of_mask2 hw).1 (ne10_of_mask2 hw).2 rfl rfl hst
  all_goals (unfold stepMacroOp; dsimp only; exact outKeeps_macroCond (keeps_setReg _ _ _ _ (ne10_of_mask hw) rfl rfl hst))

/-- **Every kept operation keeps the slot.** One hot guest step of an operation the planner
    lets a mirror of `r10 + off` survive either halts or continues with `r10` and the 8 bytes
    at `r10 + off` unchanged, still on the hot path. -/
theorem keptOp_step (ir : PackedIrProg) (sys : SyscallHandler) (off : Int16) (op : IrOpView)
    (st : PackedIrState) (hst : st.coldMidBlock = false) (hk : keptOp off op = true) :
    OutKeeps ir.cfg off st.vm (stepOpView ir sys op st false) := by
  unfold keptOp at hk
  obtain ⟨hw, hm⟩ := Bool.and_eq_true_iff.mp hk
  cases op
  case macroOp kind sp ct ca r0 r1 r2 r3 a0 a1 =>
    exact keptOp_macro ir off st hst kind sp ct ca r0 r1 r2 r3 a0 a1 hw
      (by rintro rfl; exact absurd hm Bool.false_ne_true)
  case frameBump delta =>
    exact absurd (show ((1 : UInt16) <<< 10 &&& IrOpView.regBit 10 == 0) = true from hw) (by decide)
  case nop c => exact outKeeps_macroCond ⟨⟨rfl, fun _ h => h⟩, rfl⟩
  case empty => exact True.intro
  case alu64Imm a dst imm =>
    simp only [stepOpView]; split
    · exact True.intro
    · exact keeps_setReg _ _ _ _ (ne10_of_mask hw) rfl rfl rfl
  case alu64Reg a dst src =>
    simp only [stepOpView]; split
    · exact True.intro
    · exact keeps_setReg _ _ _ _ (ne10_of_mask hw) rfl rfl rfl
  case alu32Imm a dst imm =>
    simp only [stepOpView]; split
    · exact True.intro
    · exact keeps_setReg _ _ _ _ (ne10_of_mask hw) rfl rfl rfl
  case alu32Reg a dst src =>
    simp only [stepOpView]; split
    · exact True.intro
    · exact keeps_setReg _ _ _ _ (ne10_of_mask hw) rfl rfl rfl
  case ldx w dst src o =>
    simp only [stepOpView]; split
    · exact True.intro
    · exact keeps_setReg _ _ _ _ (ne10_of_mask hw) rfl rfl rfl
  case fastFrameLoad w dst o =>
    simp only [stepOpView]; split
    · exact True.intro
    · exact keeps_setReg _ _ _ _ (ne10_of_mask hw) rfl rfl rfl
  case fastWinLoad ws w dst base o d =>
    simp only [stepOpView]; split
    · exact True.intro
    · exact keeps_setReg _ _ _ _ (ne10_of_mask hw) rfl rfl rfl
  case endian k dst => exact keeps_setReg _ _ _ _ (ne10_of_mask hw) rfl rfl rfl
  case lddw dst imm => exact keeps_setReg _ _ _ _ (ne10_of_mask hw) rfl rfl rfl
  case jcc64Imm c dst o imm => exact ⟨⟨rfl, fun _ h => h⟩, rfl⟩
  case jcc64Reg c dst src o => exact ⟨⟨rfl, fun _ h => h⟩, rfl⟩
  case jcc32Imm c dst o imm => exact ⟨⟨rfl, fun _ h => h⟩, rfl⟩
  case jcc32Reg c dst src o => exact ⟨⟨rfl, fun _ h => h⟩, rfl⟩
  case checkedWindow ws wr base mo sp =>
    simp only [stepOpView, PackedIrState.setWin]
    split <;> exact ⟨⟨rfl, fun _ h => h⟩, rfl⟩
  case fusedCmpBranch is32 isImm a c dst src bo ai ci =>
    simp only [stepOpView]; split
    · exact True.intro
    · split
      · exact True.intro
      · refine ⟨⟨?_, fun _ h => h⟩, rfl⟩
        cases hf : fusedWritesDst a
        · rfl
        · have hne : dst ≠ 10 :=
            ne10_of_mask (by simpa [LoopSuperblock.written, IrOpView.defRegMask, hf] using hw)
          exact vmState_getReg_setReg_ne _ dst 10 _ (Ne.symm hne)
  case fastFrameStoreReg w src o =>
    simp only [stepOpView]; split
    · exact True.intro
    · rename_i mem' hmem
      exact ⟨⟨rfl, fun v hv => guestMem_loadWithCfg_storeWithCfg_b8_disjoint_r10 ir.cfg _ mem' _ off o
        w _ v hv hmem (disjoint_spec hm)⟩, rfl⟩
  case fastFrameStoreImm w o imm =>
    simp only [stepOpView]; split
    · exact True.intro
    · rename_i mem' hmem
      exact ⟨⟨rfl, fun v hv => guestMem_loadWithCfg_storeWithCfg_b8_disjoint_r10 ir.cfg _ mem' _ off o
        w _ v hv hmem (disjoint_spec hm)⟩, rfl⟩
  all_goals exact absurd hm Bool.false_ne_true

#trjitt_verify_axioms keptOp_step

/-! ## 6. The forwarded load reads the stored register -/

/-- Continuing steps of the production semantics, each landing on the slot after its
    operation. -/
inductive HotRun (ir : PackedIrProg) (sys : SyscallHandler) : PackedIrState → PackedIrState → Prop
  | nil (s : PackedIrState) : HotRun ir sys s s
  | cons {s t u : PackedIrState} :
      (stepPackedIr ir sys s = .cont t ∨ ∃ n short, stepPackedIr ir sys s = .contSpan n t short) →
      t.vm.pc = s.vm.pc + (ir.getSlot s.vm.pc).slotStride → HotRun ir sys t u → HotRun ir sys s u

theorem HotRun.pc_le {ir : PackedIrProg} {sys : SyscallHandler} {s u : PackedIrState}
    (run : HotRun ir sys s u) : s.vm.pc ≤ u.vm.pc := by
  induction run with
  | nil => exact Nat.le_refl _
  | cons _ hpc _ ih => omega

theorem stepPackedIr_hot_cases (ir : PackedIrProg) (sys : SyscallHandler) (s : PackedIrState)
    (hot : s.coldMidBlock = false) :
    stepPackedIr ir sys s =
        stepOpView ir sys (ir.getSlot s.vm.pc) { s with coldMidBlock := false } false ∨
      ∃ c vm, stepPackedIr ir sys s = .halt c vm := by
  unfold stepPackedIr
  split
  · exact .inr ⟨_, _, rfl⟩
  · split
    · exact .inr ⟨_, _, rfl⟩
    · rw [hot]
      exact .inl rfl

/-- Along hot steps that follow a kept path, `r10` and the slot are unchanged. -/
theorem HotRun.keeps {ir : PackedIrProg} {sys : SyscallHandler} {off : Int16}
    {s u : PackedIrState} (run : HotRun ir sys s u) (hot : s.coldMidBlock = false)
    (path : KeptPath ir off s.vm.pc u.vm.pc) :
    FrameSlotKept ir.cfg off s.vm u.vm ∧ u.coldMidBlock = false := by
  induction run with
  | nil s => exact ⟨FrameSlotKept.refl _ _ _, hot⟩
  | @cons s t u hstep hpc rest ih =>
    have hle := rest.pc_le
    have hpos := (ir.getSlot s.vm.pc).slotStride_pos
    obtain ⟨hk, hpath⟩ := path.uncons (by omega)
    have hone := keptOp_step ir sys off (ir.getSlot s.vm.pc) { s with coldMidBlock := false } rfl hk
    have ht : FrameSlotKept ir.cfg off s.vm t.vm ∧ t.coldMidBlock = false := by
      rcases stepPackedIr_hot_cases ir sys s hot with heq | ⟨c, vm, heq⟩
      · rcases hstep with h | ⟨n, short, h⟩
        · rw [heq] at h; rw [h] at hone; exact hone
        · rw [heq] at h; rw [h] at hone; exact hone
      · rcases hstep with h | ⟨n, short, h⟩ <;> rw [heq] at h <;> cases h
    obtain ⟨h1, h2⟩ := ih ht.2 (hpc ▸ hpath)
    exact ⟨ht.1.trans h1, h2⟩

theorem store_cont (ir : PackedIrProg) (sys : SyscallHandler) (w : MemWidth) (src : Reg)
    (off : Int16) (st t : PackedIrState)
    (h : stepOpView ir sys (.fastFrameStoreReg w src off) st false = .cont t) :
    t.vm.pc = st.vm.pc + 1 ∧ t.coldMidBlock = false := by
  simp only [stepOpView] at h
  split at h
  · cases h
  · injection h with h
    subst h
    exact ⟨rfl, rfl⟩

/-- **Store-to-load forwarding is sound in the guest semantics.** Let `plan` mark the 8-byte
    frame load at `pc'` as read from an XMM mirror. Then there is an 8-byte frame store of a
    register `src` to the same offset at an earlier slot `pc0` such that on every hot execution
    of the production semantics that performs the store at `pc0` and then runs operation by
    operation to `pc'`, the load at `pc'` does not fault and gives `dst` exactly the value
    `src` had at the store. -/
theorem plan_frame_forward_guest (ir : PackedIrProg) (sys : SyscallHandler) (n : Nat)
    (getBlock : Nat → MachBlock) (edges : Array WindowEdges.Entry)
    (hchain : ∀ i, i < n → (getBlock i).startPc < (getBlock i).endPc →
      SlicesChained ir (getBlock i))
    (pc' : Nat) (dst : Reg) (off : Int16)
    (hload : ir.getSlot pc' = .fastFrameLoad .b8 dst off)
    (hhint : (hint (plan ir n getBlock edges) pc').frame ≠ 0) :
    ∃ pc0 src, ir.getSlot pc0 = .fastFrameStoreReg .b8 src off ∧ pc0 < pc' ∧
      ∀ (s0 s1 sk : PackedIrState), s0.vm.pc = pc0 → s0.coldMidBlock = false →
        stepPackedIr ir sys s0 = .cont s1 → HotRun ir sys s1 sk → sk.vm.pc = pc' →
        1 ≤ sk.vm.cu.toInt → pc' < ir.numSlots → dst.toNat < sk.vm.regs.size →
        ∃ st', stepPackedIr ir sys sk = .cont st' ∧ st'.vm.getReg dst = s0.vm.getReg src := by
  obtain ⟨_, pc0, src, hs, _, hpath⟩ :=
    plan_frame_load ir n getBlock edges hchain pc' dst off hload hhint
  refine ⟨pc0, src, hs, by have := hpath.le; omega, ?_⟩
  intro s0 s1 sk h0 hot0 hstep0 run hk hcu hin hdst
  have hstore : stepOpView ir sys (.fastFrameStoreReg .b8 src off)
      { s0 with coldMidBlock := false } false = .cont s1 := by
    rcases stepPackedIr_hot_cases ir sys s0 hot0 with heq | ⟨c, vm, heq⟩
    · rw [heq, h0, hs] at hstep0; exact hstep0
    · rw [heq] at hstep0; cases hstep0
  obtain ⟨hpc1, hot1⟩ := store_cont ir sys _ _ _ _ _ hstore
  have hpath' : KeptPath ir off s1.vm.pc sk.vm.pc := by
    rw [hpc1, hk]
    show KeptPath ir off (s0.vm.pc + 1) pc'
    rw [h0]; exact hpath
  obtain ⟨hkept, hotk⟩ := run.keeps hot1 hpath'
  obtain ⟨st', hl, hv⟩ := mem2xmm_forward ir sys { s0 with coldMidBlock := false } s1
    { sk with coldMidBlock := false } src dst off false false hstore hkept hdst
  refine ⟨st', ?_, hv⟩
  rw [LoopSuperblock.step_hot hcu (by rw [hk]; exact hin) hotk, hk, hload]
  exact hl

#trjitt_verify_axioms HotRun.keeps
#trjitt_verify_axioms plan_frame_forward_guest

/-! ## 7. Hint well-formedness -/

theorem u8_cases_7_12 {c : UInt8} (h1 : 7 ≤ c) (h2 : c ≤ 12) :
    c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 := by
  have all : ∀ n : Fin 256, 7 ≤ UInt8.ofNat n.val → UInt8.ofNat n.val ≤ 12 →
      UInt8.ofNat n.val = 7 ∨ UInt8.ofNat n.val = 8 ∨ UInt8.ofNat n.val = 9 ∨
      UInt8.ofNat n.val = 10 ∨ UInt8.ofNat n.val = 11 ∨ UInt8.ofNat n.val = 12 := by decide +kernel
  have := all ⟨c.toNat, c.toNat_lt⟩
  rw [UInt8.ofNat_toNat] at this
  exact this h1 h2

theorem u8_cases_13_15 {c : UInt8} (h1 : 13 ≤ c) (h2 : c ≤ 15) : c = 13 ∨ c = 14 ∨ c = 15 := by
  have all : ∀ n : Fin 256, 13 ≤ UInt8.ofNat n.val → UInt8.ofNat n.val ≤ 15 →
      UInt8.ofNat n.val = 13 ∨ UInt8.ofNat n.val = 14 ∨ UInt8.ofNat n.val = 15 := by decide +kernel
  have := all ⟨c.toNat, c.toNat_lt⟩
  rw [UInt8.ofNat_toNat] at this
  exact this h1 h2

/-- A window mask has bits only at the slots `7..12`. -/
def MaskOk (m : UInt16) : Prop := m ||| 0x1F80 = 0x1F80

theorem maskOk_or {a b : UInt16} (ha : MaskOk a) (hb : MaskOk b) : MaskOk (a ||| b) := by
  unfold MaskOk at *
  rw [UInt16.or_assoc, hb, ha]

theorem maskOk_bit {x : UInt8} (h1 : 7 ≤ x) (h2 : x ≤ 12) : MaskOk (1 <<< x.toUInt16) := by
  unfold MaskOk
  rcases u8_cases_7_12 h1 h2 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Range and shape facts the emitter needs of a hint. -/
structure HintWf (h : Hint) : Prop where
  first : h.first.xmm = 0 ∨ (7 ≤ h.first.xmm ∧ h.first.xmm ≤ 12)
  second : h.second.xmm = 0 ∨ (7 ≤ h.second.xmm ∧ h.second.xmm ≤ 12)
  save0 : h.save0 = 0 ∨ (7 ≤ h.save0 ∧ h.save0 ≤ 12)
  save1 : h.save1 = 0 ∨ (7 ≤ h.save1 ∧ h.save1 ≤ 12)
  frame : h.frame = 0 ∨ (13 ≤ h.frame ∧ h.frame ≤ 15)
  incoming : MaskOk h.incoming
  invalidate : MaskOk h.invalidate
  repair : ∀ f ∈ h.repair, 13 ≤ f.xmm ∧ f.xmm ≤ 15
  repairDistinct : h.repair.Pairwise (fun a b => a.xmm ≠ b.xmm)

theorem hintWf_default : HintWf {} :=
  ⟨.inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl, rfl, rfl, (fun _ h => by cases h),
    List.Pairwise.nil⟩

def PlanWf (p : Plan) : Prop := ∀ k, HintWf (hint p k)

theorem planWf_set! {p : Plan} (hp : PlanWf p) (j : Nat) {h : Hint} (hh : HintWf h) :
    PlanWf (p.set! j h) := by
  intro k
  rw [hint_set!]
  split
  · exact hh
  · exact hp k

theorem setFrame_wf {p : Plan} (hp : PlanWf p) (j : Nat) {x : UInt8} (hx : 13 ≤ x ∧ x ≤ 15) :
    PlanWf (setFrame p j x) := by
  unfold setFrame
  rw [getElem!_eq_hint]
  exact planWf_set! hp j { hp j with frame := .inr hx }

theorem repairStep_wf {p : Plan} (hp : PlanWf p) (blk : MachBlock) (f : Frame) (j : Nat)
    (hx : 13 ≤ f.xmm ∧ f.xmm ≤ 15) : PlanWf (repairStep blk f p j) := by
  unfold repairStep
  split
  · split
    · rename_i hany
      rw [getElem!_eq_hint]
      refine planWf_set! hp _ { hp _ with repair := ?_, repairDistinct := ?_ }
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact hx
        · exact (hp _).repair g hg
      · refine List.pairwise_cons.mpr ⟨fun g hg heq => ?_, (hp _).repairDistinct⟩
        have : (hint p (blk.slices[j]!.startPc.toNat)).repair.any (fun x => x.xmm == f.xmm) = true :=
          List.any_eq_true.mpr ⟨g, hg, by simp [heq]⟩
        rw [getElem!_eq_hint] at hany
        simp [this] at hany
    · exact hp
  · exact hp

theorem forward_wf {p : Plan} (hp : PlanWf p) (blk : MachBlock) (si pc : Nat) (f : Frame)
    (hx : 13 ≤ f.xmm ∧ f.xmm ≤ 15) : PlanWf (forward p blk si pc f) := by
  rw [forward_eq]
  exact foldl_preserve _ PlanWf _ (fun b a _ hb => repairStep_wf hb blk f a hx) _
    (setFrame_wf (setFrame_wf hp _ hx) _ hx)

theorem saveHint_wf {p : Plan} (hp : PlanWf p) (w : Window) (hx : 7 ≤ w.xmm ∧ w.xmm ≤ 12) :
    PlanWf (saveHint p w) := by
  unfold saveHint
  rw [getElem!_eq_hint]
  split
  · exact planWf_set! hp _ { hp _ with save0 := .inr hx }
  · exact planWf_set! hp _ { hp _ with save1 := .inr hx }

theorem markStep_wf {p : Plan} (hp : PlanWf p) (events : Array Event) {mask : UInt16}
    (hm : MaskOk mask) (i : Nat) : PlanWf (markStep events mask p i) := by
  unfold markStep
  rw [getElem!_eq_hint]
  split
  · exact planWf_set! hp _ { hp _ with incoming := maskOk_or (hp _).incoming hm }
  · exact planWf_set! hp _ { hp _ with invalidate := maskOk_or (hp _).invalidate hm }

theorem setUse_wf {p : Plan} (hp : PlanWf p) (pc : Nat) (second : Bool) {u : Use}
    (hx : 7 ≤ u.xmm ∧ u.xmm ≤ 12) : PlanWf (setUse p pc second u) := by
  unfold setUse
  rw [getElem!_eq_hint]
  split
  · exact planWf_set! hp _ { hp _ with second := .inr hx }
  · exact planWf_set! hp _ { hp _ with first := .inr hx }

/-- What the planner state keeps true of its hints, its live windows and its cursor. -/
structure StateWf (s : State) : Prop where
  hints : PlanWf s.hints
  wins : ∀ w ∈ s.wins, 7 ≤ w.xmm ∧ w.xmm ≤ 12
  cursor : 7 ≤ s.cursor ∧ s.cursor ≤ 12

theorem findWin_mem {s : State} {pc : Nat} {g : WindowGuardPlan} {w : Window}
    (h : findWin s pc g = some w) : w ∈ s.wins := List.mem_of_find?_eq_some h

theorem request_wf {s : State} (hs : StateWf s) (pc : Nat) (g : WindowGuardPlan) (second : Bool) :
    StateWf (request s pc g second) := by
  rw [request_eq]
  split
  · exact hs
  · split
    · rename_i w hw
      have hx := hs.wins w (findWin_mem hw)
      refine ⟨?_, hs.wins, hs.cursor⟩
      unfold requestHit
      refine setUse_wf ?_ _ _ hx
      unfold markAll
      exact foldl_preserve _ PlanWf _ (fun b a _ hb => markStep_wf hb _ (maskOk_bit hx.1 hx.2) a) _
        (saveHint_wf hs.hints w hx)
    · refine ⟨hs.hints, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hs.cursor
        · exact hs.wins w (List.mem_filter.mp hw).1
      · show 7 ≤ (if s.cursor == 12 then 7 else s.cursor + 1) ∧
          (if s.cursor == 12 then 7 else s.cursor + 1) ≤ 12
        rcases u8_cases_7_12 hs.cursor.1 hs.cursor.2 with h | h | h | h | h | h <;> rw [h] <;> decide

theorem stateWf_mk {s : State} (hs : StateWf s) {wins : List Window}
    (hw : ∀ w ∈ wins, w ∈ s.wins) (events : Array Event) :
    StateWf ⟨s.hints, wins, events, s.cursor⟩ :=
  ⟨hs.hints, fun w h => hs.wins w (hw w h), hs.cursor⟩

theorem scanStep_fx (ir : PackedIrProg) (blk : MachBlock) (si : Nat) (x : Scan) :
    (scanStep ir blk si x).2.2.1 = x.2.2.1 ∨
    (scanStep ir blk si x).2.2.1 = if x.2.2.1 == 15 then 13 else x.2.2.1 + 1 := by
  obtain ⟨s, frames, fx, defs, pc⟩ := x
  unfold scanStep
  dsimp only
  generalize ir.getSlot pc = op
  cases op <;> try (exact .inl rfl)
  case macroOp kind sp ct ca r0 r1 r2 r3 a0 a1 => cases kind <;> exact .inl rfl
  case fastFrameStoreReg w src off =>
    dsimp only
    split
    · exact .inr rfl
    · exact .inl rfl
  case fastFrameLoad w dst off =>
    cases w <;> first | exact .inl rfl | (dsimp only; split <;> exact .inl rfl)

/-- The planner state, the live mirrors and the next mirror slot of a scan are in range. -/
def ScanWf (x : Scan) : Prop :=
  StateWf x.1 ∧ (∀ f ∈ x.2.1, 13 ≤ f.xmm ∧ f.xmm ≤ 15) ∧ (13 ≤ x.2.2.1 ∧ x.2.2.1 ≤ 15)

theorem scanStep_wf (ir : PackedIrProg) (blk : MachBlock) (si : Nat) (x : Scan) (h : ScanWf x) :
    ScanWf (scanStep ir blk si x) := by
  obtain ⟨hs, hf, hfx⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rcases scanStep_state ir blk si x with h | ⟨dst, off, frames', _, _, hsub, h⟩
    · rw [h]; exact hs
    · rw [h]
      unfold forwardAll
      refine foldl_preserve _ StateWf frames' ?_ _ hs
      intro s f hfm hsw
      split
      · exact ⟨forward_wf hsw.hints _ _ _ _ (hf f (hsub f hfm)), hsw.wins, hsw.cursor⟩
      · exact hsw
  · intro f hfm
    rcases scanStep_frames_mem ir blk si x f hfm with ⟨hm, _⟩ | ⟨_, _, _, _, hx, _⟩
    · exact hf f hm
    · rw [hx]; exact hfx
  · rcases scanStep_fx ir blk si x with h | h
    · rw [h]; exact hfx
    · rw [h]
      rcases u8_cases_13_15 hfx.1 hfx.2 with h' | h' | h' <;> rw [h'] <;> decide

theorem sliceHead_wf (ir : PackedIrProg) (blk : MachBlock) (sl : MachSlice) {s : State}
    (hs : StateWf s) : StateWf (sliceHead ir blk sl s) := by
  unfold sliceHead pushReplay
  split
  · exact hs
  · rename_i g _
    have h1 := request_wf hs sl.startPc.toNat g false
    dsimp only
    repeat' split
    all_goals first
      | exact h1
      | exact stateWf_mk h1 (fun _ h => h) _
      | exact stateWf_mk h1 (fun _ h => (List.mem_filter.mp h).1) _
  · exact stateWf_mk (request_wf (request_wf hs _ _ _) _ _ _) (fun _ h => h) _

theorem sliceStep_wf (ir : PackedIrProg) (blk : MachBlock) (x : State × List Frame × UInt8)
    (si : Nat)
    (h : StateWf x.1 ∧ (∀ f ∈ x.2.1, 13 ≤ f.xmm ∧ f.xmm ≤ 15) ∧ (13 ≤ x.2.2 ∧ x.2.2 ≤ 15)) :
    StateWf (sliceStep ir blk x si).1 ∧
      (∀ f ∈ (sliceStep ir blk x si).2.1, 13 ≤ f.xmm ∧ f.xmm ≤ 15) ∧
      (13 ≤ (sliceStep ir blk x si).2.2 ∧ (sliceStep ir blk x si).2.2 ≤ 15) := by
  unfold sliceStep
  dsimp only
  generalize hr : scanFuel _ _ _ _ = r
  have hinv : ScanWf r := by
    rw [← hr]
    exact scanFuel_inv _ _ ScanWf (fun y hy _ => scanStep_wf ir blk si y hy) _
      (sliceHead ir blk (sliceOf blk si) x.1, x.2.1, x.2.2, 0, (sliceOf blk si).startPc.toNat)
      ⟨sliceHead_wf ir blk _ h.1, h.2.1, h.2.2⟩
  split
  · exact ⟨stateWf_mk hinv.1 (fun _ h => (List.mem_filter.mp h).1) _, hinv.2.1, hinv.2.2⟩
  · exact hinv

theorem block_wf (ir : PackedIrProg) (blk : MachBlock) {s : State} (hs : StateWf s) :
    StateWf (block ir blk s) := by
  rw [block_eq]
  exact (foldl_preserve (sliceStep ir blk)
    (fun (x : State × List Frame × UInt8) => StateWf x.1 ∧
      (∀ f ∈ x.2.1, 13 ≤ f.xmm ∧ f.xmm ≤ 15) ∧ (13 ≤ x.2.2 ∧ x.2.2 ≤ 15)) _
    (fun b a _ hb => sliceStep_wf ir blk b a hb) (s, [], 13)
    ⟨hs, (fun _ h => by cases h), (by decide : (13 : UInt8) ≤ 13 ∧ (13 : UInt8) ≤ 15)⟩).1

theorem plan_stateWf (ir : PackedIrProg) (n : Nat) (getBlock : Nat → MachBlock)
    (edges : Array WindowEdges.Entry) :
    StateWf ((List.range' 0 n).foldl (planStep ir n getBlock edges) (planInit ir n getBlock)).1 := by
  refine foldl_preserve (planStep ir n getBlock edges)
    (fun (x : State × UInt32 × Option MachBlock) => StateWf x.1) _ ?_ _ ?_
  · intro x i _ hs
    unfold planStep
    dsimp only
    split
    · exact stateWf_mk hs (fun _ h => by cases h) _
    · apply block_wf
      unfold enterBlock
      repeat' split
      all_goals first
        | exact hs
        | exact stateWf_mk hs (fun _ h => h) _
        | exact stateWf_mk hs (fun _ h => by cases h) _
  · exact ⟨fun k => by
      show HintWf (hint (Array.replicate ir.numSlots {}) k)
      rw [hint_replicate]; exact hintWf_default, (fun _ h => by cases h),
      (by decide : (7 : UInt8) ≤ 7 ∧ (7 : UInt8) ≤ 12)⟩

/-- **Every hint of `plan` is well formed**: window slots are `0` or `7..12`, the frame slot is
    `0` or `13..15`, masks carry bits `7..12` only, and repair entries name distinct slots in
    `13..15`. -/
theorem plan_hintWf (ir : PackedIrProg) (n : Nat) (getBlock : Nat → MachBlock)
    (edges : Array WindowEdges.Entry) (pc : Nat) :
    HintWf (hint (plan ir n getBlock edges) pc) := by
  rw [plan_eq]
  exact (plan_stateWf ir n getBlock edges).hints pc

theorem u8_lt16_of_win {c : UInt8} (h : c = 0 ∨ (7 ≤ c ∧ c ≤ 12)) : c.toNat < 16 := by
  rcases h with rfl | h
  · decide
  · rcases u8_cases_7_12 h.1 h.2 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem u8_lt16_of_frame {c : UInt8} (h : c = 0 ∨ (13 ≤ c ∧ c ≤ 15)) : c.toNat < 16 := by
  rcases h with rfl | h
  · decide
  · rcases u8_cases_13_15 h.1 h.2 with rfl | rfl | rfl <;> decide

#trjitt_verify_axioms request_wf
#trjitt_verify_axioms forward_wf
#trjitt_verify_axioms plan_hintWf

/-! ## 8. The emitted helpers on hints of `plan` -/

section Emitted

open ZellicX86 Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs

theorem xreg_ne {a b : UInt8} (ha : a.toNat < 16) (hb : b.toNat < 16) (h : a ≠ b) :
    xreg a ≠ xreg b := by
  intro e
  have e' : a.toNat % 16 = b.toNat % 16 := congrArg Fin.val e
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e'
  exact h (UInt8.toNat_inj.mp e')

/-- `saveWindows` on a hint of `plan`: the range hypotheses of `x64_saveWindows_sound` hold. -/
theorem plan_saveWindows_sound (prof : Profile) (base : Addr) (st : EmitState)
    (ir : PackedIrProg) (n : Nat) (getBlock : Nat → MachBlock) (edges : Array WindowEdges.Entry)
    (pc : Nat) (buf : ByteArray) (off : Nat) (s : ZellicX86.State)
    (hem : EmittedAt st.cb (saveWindows st (hint (plan ir n getBlock edges) pc)).cb buf off)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (hrip : s.cpu.rip = base.add off)
    (htf : s.cpu.rflags.tf = false) :
    ExecSteps prof (saveWindowsSteps (hint (plan ir n getBlock edges) pc)) s (fun s' =>
      s' = afterSaveWindows (hint (plan ir n getBlock edges) pc) s ∧
      s'.cpu.rip = base.add (off +
        ((saveWindows st (hint (plan ir n getBlock edges) pc)).cb.bytes.size - st.cb.bytes.size)) ∧
      CodeBuf.LoadedX64 prof.feat s' base buf ∧
      s'.cpu.rflags.tf = false ∧ s'.proc = s.proc ∧ s'.cpu.pkru = s.cpu.pkru) :=
  x64_saveWindows_sound prof base st _ buf off s
    (u8_lt16_of_win (plan_hintWf ir n getBlock edges pc).save0)
    (u8_lt16_of_win (plan_hintWf ir n getBlock edges pc).save1) hem hload hrip htf

/-- `afterSaveWindows_spec` on a hint of `plan`: the two committed slots are different XMM
    registers as soon as the two slot bytes differ. -/
theorem plan_afterSaveWindows_spec (ir : PackedIrProg) (n : Nat) (getBlock : Nat → MachBlock)
    (edges : Array WindowEdges.Entry) (pc : Nat) (s : ZellicX86.State)
    (hne : (hint (plan ir n getBlock edges) pc).save0 ≠ 0 →
      (hint (plan ir n getBlock edges) pc).save1 ≠ 0 →
      (hint (plan ir n getBlock edges) pc).save0 ≠ (hint (plan ir n getBlock edges) pc).save1) :
    ((hint (plan ir n getBlock edges) pc).save0 ≠ 0 →
      xmmLo (afterSaveWindows (hint (plan ir n getBlock edges) pc) s)
        (xreg (hint (plan ir n getBlock edges) pc).save0) = s.cpu.gpr.get x64Win0) ∧
    ((hint (plan ir n getBlock edges) pc).save1 ≠ 0 →
      xmmLo (afterSaveWindows (hint (plan ir n getBlock edges) pc) s)
        (xreg (hint (plan ir n getBlock edges) pc).save1) = s.cpu.gpr.get x64Win1) ∧
    (afterSaveWindows (hint (plan ir n getBlock edges) pc) s).cpu.gpr = s.cpu.gpr ∧
    (∀ y : Fin 16, ((hint (plan ir n getBlock edges) pc).save0 ≠ 0 →
        y ≠ xreg (hint (plan ir n getBlock edges) pc).save0) →
      ((hint (plan ir n getBlock edges) pc).save1 ≠ 0 →
        y ≠ xreg (hint (plan ir n getBlock edges) pc).save1) →
      xmmLo (afterSaveWindows (hint (plan ir n getBlock edges) pc) s) y = xmmLo s y) :=
  afterSaveWindows_spec _ s fun h0 h1 =>
    xreg_ne (u8_lt16_of_win (plan_hintWf ir n getBlock edges pc).save0)
      (u8_lt16_of_win (plan_hintWf ir n getBlock edges pc).save1) (hne h0 h1)

/-- Non-nullable `restoreWindow` on a consumer hint of `plan`: the slot is a real XMM register. -/
theorem plan_restoreWindow_sound (prof : Profile) (base : Addr) (st : EmitState)
    (ir : PackedIrProg) (n : Nat) (getBlock : Nat → MachBlock) (edges : Array WindowEdges.Entry)
    (pc : Nat) (g : WindowGuardPlan) (u : X64Xmm.Use) (spill : Bool) (miss : UInt32)
    (buf : ByteArray) (off : Nat) (s : ZellicX86.State)
    (hu : u = (hint (plan ir n getBlock edges) pc).first ∨
      u = (hint (plan ir n getBlock edges) pc).second)
    (hnn : u.nullable = false)
    (hem : EmittedAt st.cb (restoreWindow st g u spill miss).cb buf off)
    (hload : CodeBuf.LoadedX64 prof.feat s base buf)
    (hrip : s.cpu.rip = base.add off)
    (htf : s.cpu.rflags.tf = false) :
    ExecSteps prof (restoreWindowSteps u spill) s (fun s' =>
      RestorePost g u spill s s' ∧
      s'.cpu.rip = base.add (off + ((restoreWindow st g u spill miss).cb.bytes.size - st.cb.bytes.size)) ∧
      CodeBuf.LoadedX64 prof.feat s' base buf ∧
      s'.cpu.rflags.tf = false ∧ s'.proc = s.proc ∧ s'.cpu.pkru = s.cpu.pkru) :=
  x64_restoreWindow_sound prof base st g u spill miss buf off s
    (by
      rcases hu with rfl | rfl
      · exact u8_lt16_of_win (plan_hintWf ir n getBlock edges pc).first
      · exact u8_lt16_of_win (plan_hintWf ir n getBlock edges pc).second)
    hnn hem hload hrip htf

end Emitted

#trjitt_verify_axioms plan_saveWindows_sound
#trjitt_verify_axioms plan_afterSaveWindows_spec
#trjitt_verify_axioms plan_restoreWindow_sound

/-! ## 9. A real instance of the chaining hypothesis -/

/-- The block `frameTestHints` plans: all of `ops` with the implicit plain slice. -/
def frameTestBlock (ops : List IrOpView) : MachBlock :=
  { blockId := 0, startPc := 0, endPc := ops.length.toUInt32, blockMaxCu := ops.length.toUInt32,
    liveIn := 0, liveOut := 0, slices := #[] }

/-- Store `r1` to `[r10+8]`, add to `r3`, load `[r10+8]` into `r2`, exit. -/
def forwardOps : List IrOpView :=
  [.fastFrameStoreReg .b8 1 8, .alu64Imm .add 3 64, .fastFrameLoad .b8 2 8, .exit]

theorem forwardOps_chained : SlicesChained (frameTestIr forwardOps) (frameTestBlock forwardOps) := by
  refine ⟨fun si hsi => ?_, fun si hsi => by
    have : si + 1 < 0 := hsi
    omega⟩
  have h0 : si = 0 := by
    have : si < 1 := hsi
    omega
  subst h0
  show Strides (frameTestIr forwardOps) 0 4
  exact .one (by decide +kernel) (.one (by decide +kernel) (.one (by decide +kernel)
    (.one (by decide +kernel) (.refl 4))))

theorem forwardOps_hint :
    (hint (plan (frameTestIr forwardOps) 1 (fun _ => frameTestBlock forwardOps) #[⟨.plain, false⟩])
      2).frame = 13 := by decide +kernel

/-- `plan_frame_forward_guest` applies to a real planned program: the hypotheses are satisfied
    by the four-operation test program, whose load at slot 2 is forwarded from the store at
    slot 0. -/
theorem forwardOps_forward_guest (sys : SyscallHandler) :
    ∃ pc0 src, (frameTestIr forwardOps).getSlot pc0 = .fastFrameStoreReg .b8 src 8 ∧ pc0 < 2 ∧
      ∀ (s0 s1 sk : PackedIrState), s0.vm.pc = pc0 → s0.coldMidBlock = false →
        stepPackedIr (frameTestIr forwardOps) sys s0 = .cont s1 →
        HotRun (frameTestIr forwardOps) sys s1 sk → sk.vm.pc = 2 →
        1 ≤ sk.vm.cu.toInt → 2 < (frameTestIr forwardOps).numSlots → (2 : Reg).toNat < sk.vm.regs.size →
        ∃ st', stepPackedIr (frameTestIr forwardOps) sys sk = .cont st' ∧
          st'.vm.getReg 2 = s0.vm.getReg src :=
  plan_frame_forward_guest (frameTestIr forwardOps) sys 1 (fun _ => frameTestBlock forwardOps)
    #[⟨.plain, false⟩] (fun _ _ _ => forwardOps_chained) 2 2 8 (by decide +kernel)
    (by rw [forwardOps_hint]; decide)

#trjitt_verify_axioms forwardOps_chained
#trjitt_verify_axioms forwardOps_forward_guest

/-! ## 10. Window certificates -/

/-- **What `covers` certifies.** The producer `a` and the consumer `b` guard the same base
    register with the same access right, the consumer's byte range
    `[b.minOff, b.minOff + b.span)` lies inside the producer's, and the pointer adjustment
    `b.minOff - a.minOff` is the exact difference of the two offsets (no 32-bit wrap). -/
theorem covers_spec {a b : WindowGuardPlan} (h : covers a b = true) :
    a.baseReg = b.baseReg ∧ a.writable = b.writable ∧ 0 < b.span.toNat ∧
    a.minOff.toInt ≤ b.minOff.toInt ∧
    b.minOff.toInt + b.span.toNat ≤ a.minOff.toInt + a.span.toNat ∧
    a.span.toNat < 2 ^ 31 ∧
    (b.minOff - a.minOff).toInt = b.minOff.toInt - a.minOff.toInt := by
  simp only [covers, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hb, hw⟩, hpos⟩, hle⟩, hlt⟩, hmin⟩, hd⟩ := h
  have hpos' : 0 < b.span.toNat := UInt32.lt_iff_toNat_lt.mp hpos
  have hle' : b.span.toNat ≤ a.span.toNat := UInt32.le_iff_toNat_le.mp hle
  have hlt' : a.span.toNat < 2147483648 := UInt32.lt_iff_toNat_lt.mp hlt
  have hmin' : a.minOff.toInt ≤ b.minOff.toInt := Int32.le_iff_toInt_le.mp hmin
  have hd' := UInt32.le_iff_toNat_le.mp hd
  rw [UInt32.toNat_sub_of_le _ _ hle, UInt32.toNat_sub] at hd'
  have ha := BitVec.toInt_eq_toNat_cond a.minOff.toBitVec
  have hb' := BitVec.toInt_eq_toNat_cond b.minOff.toBitVec
  have hau : a.minOff.toBitVec.toNat < 4294967296 := a.minOff.toBitVec.isLt
  have hbu : b.minOff.toBitVec.toNat < 4294967296 := b.minOff.toBitVec.isLt
  have ha2 : a.minOff.toUInt32.toNat = a.minOff.toBitVec.toNat := rfl
  have hb2 : b.minOff.toUInt32.toNat = b.minOff.toBitVec.toNat := rfl
  have ha3 : a.minOff.toInt = a.minOff.toBitVec.toInt := rfl
  have hb3 : b.minOff.toInt = b.minOff.toBitVec.toInt := rfl
  have hsz : (Int32.size : Int) = 4294967296 := rfl
  rw [ha2, hb2] at hd'
  rw [ha3, hb3] at hmin' ⊢
  have hlo := Int32.le_toInt a.minOff
  have hhi := Int32.toInt_lt b.minOff
  refine ⟨hb, hw, hpos', hmin', ?_, hlt', ?_⟩
  · split at ha <;> split at hb' <;> omega
  · rw [Int32.toInt_sub, ha3, hb3, Int.bmod_eq_of_le (by split at ha <;> split at hb' <;> omega)
      (by split at ha <;> split at hb' <;> omega)]

/-- Mask `m` contains every bit of `bit`. -/
def HasBits (m bit : UInt16) : Prop := m ||| bit = m

theorem hasBits_or_left {m bit : UInt16} (x : UInt16) (h : HasBits m bit) :
    HasBits (m ||| x) bit := by
  unfold HasBits at *
  rw [UInt16.or_assoc, UInt16.or_comm x bit, ← UInt16.or_assoc, h]

theorem hasBits_or_self (m bit : UInt16) : HasBits (m ||| bit) bit := by
  unfold HasBits
  rw [UInt16.or_assoc, UInt16.or_self]

/-- The hint at the event's slot tells the emitter to clear the slots of `bit` there:
    in `incoming` at a public block entry, in `invalidate` at a cold-replay rejoin. -/
def Marked (p : Plan) (e : Event) (bit : UInt16) : Prop :=
  if e.publicEntry then HasBits (hint p e.pc).incoming bit
  else HasBits (hint p e.pc).invalidate bit

theorem markStep_size (events : Array Event) (mask : UInt16) (p : Plan) (i : Nat) :
    (markStep events mask p i).size = p.size := array_set_bang_size _ _ _

theorem markStep_masks (events : Array Event) (mask : UInt16) (p : Plan) (i k : Nat) :
    (hint (markStep events mask p i) k).incoming =
      (if events[i]!.pc = k ∧ events[i]!.pc < p.size ∧ events[i]!.publicEntry = true then
        (hint p k).incoming ||| mask else (hint p k).incoming) ∧
    (hint (markStep events mask p i) k).invalidate =
      (if events[i]!.pc = k ∧ events[i]!.pc < p.size ∧ events[i]!.publicEntry = false then
        (hint p k).invalidate ||| mask else (hint p k).invalidate) := by
  unfold markStep
  rw [hint_set!, getElem!_eq_hint]
  by_cases hc : events[i]!.pc = k ∧ events[i]!.pc < p.size
  · rw [ite_pos' hc]
    obtain ⟨rfl, hlt⟩ := hc
    cases hp : events[i]!.publicEntry <;> simp [hlt]
  · rw [ite_neg' hc]
    constructor <;> rw [ite_neg'] <;> exact fun h => hc ⟨h.1, h.2.1⟩

theorem markStep_marked_self (events : Array Event) (bit : UInt16) (p : Plan) (i : Nat)
    (h : events[i]!.pc < p.size) : Marked (markStep events bit p i) events[i]! bit := by
  unfold Marked
  split
  · rename_i hpub
    have hc : events[i]!.pc = events[i]!.pc ∧ events[i]!.pc < p.size ∧
        events[i]!.publicEntry = true := ⟨rfl, h, hpub⟩
    rw [(markStep_masks events bit p i _).1, ite_pos' hc]
    exact hasBits_or_self _ _
  · rename_i hpub
    have hc : events[i]!.pc = events[i]!.pc ∧ events[i]!.pc < p.size ∧
        events[i]!.publicEntry = false := ⟨rfl, h, (Bool.not_eq_true _).mp hpub⟩
    rw [(markStep_masks events bit p i _).2, ite_pos' hc]
    exact hasBits_or_self _ _

theorem markStep_marked_mono (events : Array Event) (bit' : UInt16) (p : Plan) (i : Nat)
    {e : Event} {bit : UInt16} (h : Marked p e bit) : Marked (markStep events bit' p i) e bit := by
  unfold Marked at *
  split
  · rename_i hpub
    rw [ite_pos' hpub] at h
    rw [(markStep_masks events bit' p i _).1]
    split
    · exact hasBits_or_left _ h
    · exact h
  · rename_i hpub
    rw [ite_neg' hpub] at h
    rw [(markStep_masks events bit' p i _).2]
    split
    · exact hasBits_or_left _ h
    · exact h

theorem markAll_marked (s : State) (w : Window) (p : Plan) (i : Nat) (h1 : w.event ≤ i)
    (h2 : i < s.events.size) (h3 : s.events[i]!.pc < p.size) :
    Marked (markAll s w p) s.events[i]! (1 <<< w.xmm.toUInt16) := by
  unfold markAll
  have h := foldl_range_inv (markStep s.events (1 <<< w.xmm.toUInt16))
    (fun k (q : Plan) => q.size = p.size ∧ ∀ j, w.event ≤ j → j < k → s.events[j]!.pc < p.size →
      Marked q s.events[j]! (1 <<< w.xmm.toUInt16))
    (s.events.size - w.event) w.event p ⟨rfl, fun j hj hk => by omega⟩ ?_
  · exact h.2 i h1 (by omega) h3
  · intro k q _ _ ⟨hsz, hq⟩
    refine ⟨by rw [markStep_size, hsz], fun j hj hk hpc => ?_⟩
    by_cases hjk : j = k
    · subst hjk
      exact markStep_marked_self _ _ _ _ (by rw [hsz]; exact hpc)
    · exact markStep_marked_mono _ _ _ _ (hq j hj (by omega) hpc)

theorem markAll_size (s : State) (w : Window) (p : Plan) : (markAll s w p).size = p.size :=
  foldl_preserve (markStep s.events (1 <<< w.xmm.toUInt16)) (fun q => q.size = p.size) _
    (fun b a _ hb => by rw [markStep_size]; exact hb) _ rfl

theorem markStep_saves (events : Array Event) (mask : UInt16) (p : Plan) (i k : Nat) :
    (hint (markStep events mask p i) k).save0 = (hint p k).save0 ∧
    (hint (markStep events mask p i) k).save1 = (hint p k).save1 := by
  unfold markStep
  rw [hint_set!]
  split
  · rename_i h; rw [getElem!_eq_hint, h.1]; split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem setUse_masks (p : Plan) (pc : Nat) (second : Bool) (u : Use) (k : Nat) :
    (hint (setUse p pc second u) k).incoming = (hint p k).incoming ∧
    (hint (setUse p pc second u) k).invalidate = (hint p k).invalidate := by
  unfold setUse
  rw [hint_set!]
  split
  · rename_i h; rw [getElem!_eq_hint, h.1]; split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem setUse_marked {p : Plan} {e : Event} {bit : UInt16} (pc : Nat) (second : Bool) (u : Use)
    (h : Marked p e bit) : Marked (setUse p pc second u) e bit := by
  unfold Marked at *
  rw [(setUse_masks p pc second u _).1, (setUse_masks p pc second u _).2]
  exact h

/-- **The certificate `request` issues on a hit.** When `request` finds a live window `w`
    covering the guard `g` at `pc`:
    * `w` comes from another slot, covers `g`, and at most 32 events lie between;
    * the consumer hint at `pc` names `w`'s slot, the exact offset difference, and is nullable
      exactly when `w.event` is not the current event count;
    * the producer hint at `w.pc` commits `w`'s slot in `save0`/`save1` by window register;
    * every event recorded since `w` was allocated is marked with `w`'s slot bit. -/
theorem request_certificate (s : State) (pc : Nat) (g : WindowGuardPlan) (second : Bool)
    (w : Window) (hg : (decide (g.winSlot > 1) || decide (g.baseReg > 10)) = false)
    (hw : findWin s pc g = some w) (hpc : pc < s.hints.size) (hwpc : w.pc < s.hints.size) :
    w ∈ s.wins ∧ w.pc ≠ pc ∧ covers w.g g = true ∧ s.events.size - w.event ≤ 32 ∧
    (if second then (hint (request s pc g second).hints pc).second
      else (hint (request s pc g second).hints pc).first) =
        ⟨w.xmm, g.minOff - w.g.minOff, w.event != s.events.size⟩ ∧
    (if w.g.winSlot == 0 then (hint (request s pc g second).hints w.pc).save0
      else (hint (request s pc g second).hints w.pc).save1) = w.xmm ∧
    ∀ i, w.event ≤ i → i < s.events.size → s.events[i]!.pc < s.hints.size →
      Marked (request s pc g second).hints s.events[i]! (1 <<< w.xmm.toUInt16) := by
  have hfind := List.find?_some hw
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hfind
  obtain ⟨⟨hne, hev⟩, hcov⟩ := hfind
  have hreq : request s pc g second = requestHit s pc g second w := by
    rw [request_eq, hg, hw]
    rfl
  have hsz : (markAll s w (saveHint s.hints w)).size = s.hints.size := by
    rw [markAll_size]; exact array_set_bang_size _ _ _
  refine ⟨findWin_mem hw, hne, hcov, hev, ?_, ?_, ?_⟩
  · rw [hreq]
    unfold requestHit setUse useOf
    dsimp only
    have hc : pc = pc ∧ pc < (markAll s w (saveHint s.hints w)).size :=
      ⟨rfl, by rw [hsz]; exact hpc⟩
    rw [hint_set!, ite_pos' hc]
    cases second <;> rfl
  · rw [hreq]
    unfold requestHit setUse
    dsimp only
    have hc : ¬(pc = w.pc ∧ pc < (markAll s w (saveHint s.hints w)).size) :=
      fun h => hne h.1.symm
    rw [hint_set!, ite_neg' hc]
    have hmark : (hint (markAll s w (saveHint s.hints w)) w.pc).save0 =
          (hint (saveHint s.hints w) w.pc).save0 ∧
        (hint (markAll s w (saveHint s.hints w)) w.pc).save1 =
          (hint (saveHint s.hints w) w.pc).save1 :=
      foldl_preserve (markStep s.events (1 <<< w.xmm.toUInt16))
        (fun q => (hint q w.pc).save0 = (hint (saveHint s.hints w) w.pc).save0 ∧
          (hint q w.pc).save1 = (hint (saveHint s.hints w) w.pc).save1) _
        (fun b a _ hb => by rw [(markStep_saves _ _ b a w.pc).1, (markStep_saves _ _ b a w.pc).2]; exact hb)
        _ ⟨rfl, rfl⟩
    rw [hmark.1, hmark.2]
    unfold saveHint
    have hc2 : w.pc = w.pc ∧ w.pc < s.hints.size := ⟨rfl, hwpc⟩
    rw [hint_set!, ite_pos' hc2]
    split <;> rfl
  · intro i h1 h2 h3
    rw [hreq]
    unfold requestHit
    exact setUse_marked _ _ _ (markAll_marked s w _ i h1 h2 (by
      rw [show (saveHint s.hints w).size = s.hints.size from array_set_bang_size _ _ _]; exact h3))

#trjitt_verify_axioms covers_spec
#trjitt_verify_axioms request_certificate

end Trjitt.Backend.X64XmmPlanProofs
