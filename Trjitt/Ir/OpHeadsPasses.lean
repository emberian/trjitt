import Trjitt.Ir.FrameBoundsPasses
import Trjitt.Backend.OpHeads

/-!
# Verified and optimized programs start their blocks at operations

`HeadsWf` for the lift of a verified program, and for the output of every optimizer stage. The entry of a program
verified with a configuration may be the second slot of an `lddw`; it is a block start there and no operation, so
`HeadsWf` fails. Such a program traps before anything else runs, and the statements here leave it out.
-/

namespace Trjitt.Ir

open Trjitt.Sbpf Trjitt.Backend.Reach
open Trjitt.Ir.FusedPipeline Trjitt.Ir.DeadStoreAndCopyDce

/-! ## 1. Rewrites of single slots -/

/-- `op'` is as long as `op`, and sends control only where `op` does. -/
structure FlowSub (op' op : IrOpView) : Prop where
  stride : op'.slotStride = op.slotStride
  empty  : (op' == .empty) = (op == .empty)
  term   : op'.isBlockTerminator = true → op.isBlockTerminator = true ∧ ∀ p pc, starts p pc op' = starts p pc op

theorem FlowSub.refl (op : IrOpView) : FlowSub op op := ⟨rfl, rfl, fun h => ⟨h, fun _ _ => rfl⟩⟩

theorem FlowSub.trans {a b c : IrOpView} (h : FlowSub a b) (k : FlowSub b c) : FlowSub a c :=
  ⟨h.stride.trans k.stride, h.empty.trans k.empty, fun t =>
    ⟨(k.term (h.term t).1).1, fun p pc => ((h.term t).2 p pc).trans ((k.term (h.term t).1).2 p pc)⟩⟩

theorem mem_starts_congr {p' p : PackedIrProg} (h : ∀ i, i < p.numSlots → (p'.getSlot i == .empty) = (p.getSlot i == .empty))
    {pc i : Nat} {op : IrOpView} (hi : i < p.numSlots) (hm : i ∈ starts p' pc op) : i ∈ starts p pc op := by
  unfold starts at hm ⊢
  split at hm
  · rename_i t
    split at hm
    · rcases List.mem_singleton.mp hm with rfl
      split <;> simp
    · rename_i hne
      rcases List.mem_cons.mp hm with rfl | hm
      · rw [← h _ hi, if_neg hne]; exact List.mem_cons_self
      · rcases List.mem_singleton.mp hm with rfl
        split <;> simp
  · exact hm

/-- A stage that rewrites slots one by one and adds no leader keeps `HeadsWf`. -/
theorem _root_.Trjitt.Backend.Reach.HeadsWf.of_slots {p' p : PackedIrProg} (F : HeadsWf p) (hwf : PackedIrWf p)
    (hn : p'.numSlots = p.numSlots) (he : p'.entryPc = p.entryPc)
    (hb : (p.numSlots + 7) / 8 ≤ p'.leaders.bytes.size)
    (hl : ∀ i, i < p.numSlots → p'.isLeader i = true → Strides p 0 i)
    (hs : ∀ q, q < p.numSlots → FlowSub (p'.getSlot q) (p.getSlot q)) : HeadsWf p' := by
  have up : ∀ {i}, i < p.numSlots → Strides p 0 i → Strides p' 0 i := fun hi h =>
    h.congr fun j hj => (hs j (by omega)).stride
  have down : ∀ {i}, i < p.numSlots → Strides p' 0 i → Strides p 0 i := fun hi h =>
    h.congr fun j hj => (hs j (by omega)).stride.symm
  refine .of_edges (hn ▸ hb) (fun h => ?_) (fun i hi h => up (hn ▸ hi) (hl i (hn ▸ hi) h)) fun q i hq hlt ht hm hi => ?_
  · rw [he]; exact up hwf.entryLt (F.entry hwf.entryLt)
  · rw [hn] at hlt hi
    obtain ⟨t, e⟩ := (hs q hlt).term ht
    rw [e] at hm
    exact up hi (F.lands (down hlt hq) hlt t (mem_starts_congr (fun j hj => (hs j hj).empty) hi hm) hi)

theorem forwardSlotRel_flow {op' op : IrOpView} (h : ForwardSlotRel op' op) : FlowSub op' op := by
  obtain ⟨a, b, c, h1, h2, h3, h4⟩ := h
  have k4 : FlowSub op' c := by cases h4 <;> first | exact .refl _ | exact ⟨rfl, rfl, fun h => by cases h⟩
  have k3 : FlowSub c b := by cases h3 <;> first | exact .refl _ | exact ⟨rfl, rfl, fun h => by cases h⟩
  have k2 : FlowSub b a := by cases h2 <;> first | exact .refl _ | exact ⟨rfl, rfl, fun h => by cases h⟩
  have k1 : FlowSub a op := by
    cases h1 <;> first
      | exact .refl _
      | (refine ⟨rfl, rfl, fun h => ?_⟩; first | (cases h; done) | exact ⟨rfl, fun _ _ => rfl⟩)
  exact k4.trans (k3.trans (k2.trans k1))

theorem fusedFrameWinSlotRel_flow {op' op : IrOpView} (h : FusedFrameWinSlotRel op' op) : FlowSub op' op := by
  rcases h with rfl | ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ |
    ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl⟩
  · exact .refl _
  all_goals exact ⟨rfl, rfl, fun h => by cases h⟩

theorem winReindexSlotRel_flow {op' op : IrOpView} (h : WinReindexSlotRel op' op) : FlowSub op' op := by
  rcases h with rfl | ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩
  · exact .refl _
  all_goals exact ⟨rfl, rfl, fun h => by cases h⟩

theorem _root_.Trjitt.Backend.Reach.HeadsWf.of_hdr {p' p : PackedIrProg} (F : HeadsWf p) (hwf : PackedIrWf p)
    (h : ProgHeaderEq p' p) (hs : ∀ q, q < p.numSlots → FlowSub (p'.getSlot q) (p.getSlot q)) : HeadsWf p' :=
  F.of_slots hwf h.numSlots_eq h.entryPc_eq (by rw [h.leaders_eq]; exact F.bits)
    (fun i hi hl => F.leader hi (by rwa [h.isLeader_eq] at hl)) hs

theorem optimizePackedQuick_flow (p : PackedIrProg) (q : Nat) (hq : q < p.numSlots) :
    FlowSub ((optimizePackedQuick.run p).getSlot q) (p.getSlot q) := by
  obtain ⟨mid, h1, h2⟩ := optimizePackedQuick_slotRel p q hq
  exact (fusedFrameWinSlotRel_flow h2).trans (forwardSlotRel_flow h1)

theorem optimizePackedQuick_heads (p : PackedIrProg) (hwf : PackedIrWf p) (F : HeadsWf p) :
    HeadsWf (optimizePackedQuick.run p) :=
  F.of_hdr hwf (optimizePackedQuick_hdr p) (optimizePackedQuick_flow p)

theorem chainWindowPass_flow (p : PackedIrProg) (q : Nat) :
    FlowSub ((chainWindowPass.run p).getSlot q) (p.getSlot q) := winReindexSlotRel_flow ((chainWindowPass_rel p).slotRel q)

theorem chainWindowPass_heads (p : PackedIrProg) (hwf : PackedIrWf p) (F : HeadsWf p) : HeadsWf (chainWindowPass.run p) :=
  F.of_hdr hwf (chainWindowPass_rel p).hdr fun q _ => chainWindowPass_flow p q

theorem deadDefElimPass_flow (p : PackedIrProg) (q : Nat) :
    FlowSub ((deadDefElimPass.run p).getSlot q) (p.getSlot q) := by
  change FlowSub ((runDeadDefElim p).getSlot q) (p.getSlot q)
  rcases runDeadDefElim_pure p q with h | ⟨h, hd⟩
  · rw [h]; exact .refl _
  · rw [h]
    generalize p.getSlot q = op at hd
    cases op <;> first | exact ⟨rfl, rfl, fun h => by cases h⟩ | simp [pureDefDst] at hd

theorem deadDefElimPass_heads (p : PackedIrProg) (hwf : PackedIrWf p) (F : HeadsWf p) : HeadsWf (deadDefElimPass.run p) :=
  F.of_hdr hwf (deadDef_structure p).1 fun q _ => deadDefElimPass_flow p q

/-! ## 2. Programs whose slots are their own decoded text -/

theorem eq_empty {op : IrOpView} (h : (op == .empty) = true) : op = .empty := by
  cases op <;> first | rfl | cases h

set_option maxHeartbeats 2000000 in
theorem decode_lddw_parts {ver : Version} {text : ByteArray} {pc : Nat} {perm : Bool} {d : Sbpf.Reg} {v : UInt64}
    (h : decodeAtWithMode ver text pc perm = .ok (.lddw d v)) : ∃ w, readRawWord text (pc + 1) = some w ∧ w.opc = 0 := by
  unfold decodeAtWithMode at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases h1 : readRawWord text pc with
  | none => rw [h1] at h; cases h
  | some w =>
    rw [h1] at h
    dsimp only at h
    generalize Int32.ofUInt32 w.imm = immS at h
    clear h1
    split at h
    case h_1 =>
      split at h
      · cases h
      cases h2 : readRawWord text (pc + 1) with
      | none => rw [h2] at h; cases h
      | some w2 =>
        rw [h2] at h
        dsimp only at h
        split at h
        · cases h
        · rename_i hz
          exact ⟨w2, rfl, by simpa using hz⟩
    all_goals (exfalso; first
      | (cases h; done)
      | (revert h; (repeat' split) <;> (intro h; cases h; done)))

theorem decode_opc_zero {ver : Version} {text : ByteArray} {pc : Nat} {perm : Bool} {w : RawWord}
    (h : readRawWord text pc = some w) (h0 : w.opc = 0) : ∃ e, decodeAtWithMode ver text pc perm = .error e := by
  unfold decodeAtWithMode
  obtain ⟨o, a, b, c, d⟩ := w
  subst h0
  rw [h]
  exact ⟨_, rfl⟩

theorem decoded_lddw_next {p : PackedIrProg} {pc : Nat} {d : Sbpf.Reg} {v : UInt64}
    (h : DirectEntries.decoded p pc = .ok (.lddw d v)) : ∃ e, DirectEntries.decoded p (pc + 1) = .error e := by
  obtain ⟨w, h1, h2⟩ := decode_lddw_parts h
  exact decode_opc_zero h1 h2

/-- **Every occupied slot is an operation** of a program that agrees with its text: the only slot a walk
    passes over is the second one of an `lddw`, whose word decodes to nothing. -/
theorem strides_of_agrees {p : PackedIrProg} (h : ∀ i, i < p.numSlots → DirectEntries.agrees p i = true) :
    ∀ q, q < p.numSlots → p.getSlot q ≠ .empty → Strides p 0 q := by
  have key : ∀ q, q < p.numSlots → Strides p 0 q ∨ (p.getSlot q = .empty ∧ Strides p 0 (q + 1)) := by
    intro q
    induction q with
    | zero => exact fun _ => .inl (.refl _)
    | succ q ih =>
      intro hq
      rcases ih (by omega) with h1 | ⟨-, h1⟩
      · have ha := h q (by omega)
        unfold DirectEntries.agrees at ha
        split at ha
        · rename_i he
          have := h1.snoc
          rw [eq_empty he] at this
          exact .inl this
        · split at ha
          · rename_i i hi
            have hs := of_decide_eq_true ha
            have h2 := h1.snoc
            rw [hs, IrOpView.slotStride_ofInsn] at h2
            cases i with
            | lddw d v =>
              right
              obtain ⟨e, he⟩ := decoded_lddw_next hi
              have hb := h (q + 1) hq
              unfold DirectEntries.agrees at hb
              rw [he] at hb
              refine ⟨?_, h2⟩
              split at hb
              · rename_i he; exact eq_empty he
              · cases hb
            | _ => exact .inl h2
          · cases ha
      · exact .inl h1
  intro q hq hne
  rcases key q hq with h | ⟨h, -⟩
  · exact h
  · exact absurd h hne

/-! ## 3. Lifted verified programs -/

/-- Where a decoded branch goes. -/
def branchTarget (i : Nat) : Insn → Option Nat
  | .ja off | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
    some (jumpTargetPc i off)
  | _ => none

/-- What the second verifier pass establishes: branches go to instructions, and a leader was one before, is an
    instruction, or follows an instruction of one word. -/
structure Marked (insns : Array (Option Insn)) (lo hi : Nat) (l l' : Array Bool) : Prop where
  jumps   : ∀ i insn t, lo ≤ i → i < hi → insns[i]! = some insn → branchTarget i insn = some t → (insns[t]!).isSome = true
  leaders : ∀ j, l'[j]! = true → l[j]! = true ∨ (insns[j]!).isSome = true ∨
    ∃ i insn, insns[i]! = some insn ∧ insn.slots = 1 ∧ j = i + 1 ∧ i < hi

theorem set_bang_cases {l : Array Bool} {t j : Nat} (h : (l.set! t true)[j]! = true) : j = t ∨ l[j]! = true := by
  by_cases e : j = t
  · exact .inl e
  · rw [getElem_bang_set_bang_ne _ _ _ _ (Ne.symm e)] at h; exact .inr h

theorem markStep_marked {n : Nat} {insns : Array (Option Insn)} {i : Nat} {l l' : Array Bool} {perm : Bool}
    (h : verifyMarkLeadersStepWithMode n insns i l perm = .ok l') : Marked insns i (i + 1) l l' := by
  unfold verifyMarkLeadersStepWithMode at h
  cases hi : insns[i]! with
  | none =>
    rw [hi] at h; injection h with h; subst h
    refine ⟨fun k insn t h1 h2 h3 _ => ?_, fun j h => .inl h⟩
    obtain rfl : k = i := by omega
    rw [hi] at h3; cases h3
  | some insn =>
    rw [hi] at h
    dsimp only at h
    have next : ∀ {m : Array Bool} {j : Nat}, insn.slots = 1 →
        (if i + 1 < n then m.set! (i + 1) true else m)[j]! = true → m[j]! = true ∨ (∃ i' insn', insns[i']! = some insn' ∧
          insn'.slots = 1 ∧ j = i' + 1 ∧ i' < i + 1) := fun h1 h => by
      split at h
      · rcases set_bang_cases h with rfl | h
        · exact .inr ⟨i, insn, hi, h1, rfl, by omega⟩
        · exact .inl h
      · exact .inl h
    have jump : ∀ {t : Nat}, branchTarget i insn = some t → insn.slots = 1 →
        (match (if t ≥ n then Except.error (VerifyError.jumpOutOfBounds i t) else if (insns[t]!).isNone = true then
            .error (.jumpIntoLddwMiddle i t) else .ok () : Except VerifyError Unit) with
          | .error e => .error e
          | .ok () => .ok (if i + 1 < n then (l.set! t true).set! (i + 1) true else l.set! t true)) = Except.ok l' →
        Marked insns i (i + 1) l l' := fun {t} ht h1 h => by
      split at h
      · cases h
      · rename_i hc
        split at hc
        · cases hc
        split at hc
        · cases hc
        rename_i hsome
        have hsome : (insns[t]!).isSome = true := by
          cases hh : insns[t]! with
          | none => rw [hh] at hsome; exact absurd rfl hsome
          | some _ => rfl
        injection h with h; subst h
        refine ⟨fun k insn' t' g1 g2 g3 g4 => ?_, fun j hj => ?_⟩
        · obtain rfl : k = i := by omega
          rw [hi] at g3; injection g3 with g3; subst g3
          rw [ht] at g4; injection g4 with g4; subst g4
          exact hsome
        · rcases next h1 hj with hj | hj
          · rcases set_bang_cases hj with rfl | hj
            · exact .inr (.inl hsome)
            · exact .inl hj
          · exact .inr (.inr hj)
    have plain : branchTarget i insn = none → insn.slots = 1 →
        (if i + 1 < n then l.set! (i + 1) true else l) = l' → Marked insns i (i + 1) l l' := fun ht h1 h => by
      subst h
      refine ⟨fun k insn' t' g1 g2 g3 g4 => ?_, fun j hj => ?_⟩
      · obtain rfl : k = i := by omega
        rw [hi] at g3; injection g3 with g3; subst g3
        rw [ht] at g4; cases g4
      · rcases next h1 hj with hj | hj
        · exact .inl hj
        · exact .inr (.inr hj)
    cases insn with
    | ja off => exact jump rfl rfl h
    | jcc64Imm c dst off imm => exact jump rfl rfl h
    | jcc64Reg c dst src off => exact jump rfl rfl h
    | jcc32Imm c dst off imm => exact jump rfl rfl h
    | jcc32Reg c dst src off => exact jump rfl rfl h
    | callSyscall | callReg | exit => injection h with h; exact plain rfl rfl h
    | callImm t =>
      dsimp only at h
      split at h
      · injection h with h; exact plain rfl rfl h
      split at h
      · cases h
      · rename_i hc
        split at hc
        · cases hc
        split at hc
        · cases hc
        rename_i hsome
        injection h with h; subst h
        refine ⟨fun k insn' t' g1 g2 g3 g4 => ?_, fun j hj => ?_⟩
        · obtain rfl : k = i := by omega
          rw [hi] at g3; injection g3 with g3; subst g3
          cases g4
        · rcases next rfl hj with hj | hj
          · rcases set_bang_cases hj with rfl | hj
            · refine .inr (.inl ?_)
              cases hh : insns[j]! with
              | none => rw [hh] at hsome; exact absurd rfl hsome
              | some _ => rfl
            · exact .inl hj
          · exact .inr (.inr hj)
    | _ =>
      injection h with h; subst h
      refine ⟨fun k insn' t' g1 g2 g3 g4 => ?_, fun j hj => .inl hj⟩
      obtain rfl : k = i := by omega
      rw [hi] at g3; injection g3 with g3; subst g3
      cases g4

theorem markLoop_marked {n : Nat} {insns : Array (Option Insn)} {perm : Bool} : ∀ {rem i : Nat} {l l' : Array Bool},
    verifyMarkLeadersLoopWithMode n insns perm rem i l = .ok l' → Marked insns i (i + rem) l l'
  | 0, i, l, l', h => by
    injection h with h; subst h
    exact ⟨fun _ _ _ _ _ => by omega, fun _ h => .inl h⟩
  | rem + 1, i, l, l', h => by
    unfold verifyMarkLeadersLoopWithMode at h
    split at h
    · cases h
    · rename_i m hs
      have A := markStep_marked hs
      have B := markLoop_marked h
      refine ⟨fun k insn t h1 h2 h3 h4 => ?_, fun j hj => ?_⟩
      · by_cases e : k = i
        · subst e; exact A.jumps k insn t (Nat.le_refl _) (by omega) h3 h4
        · exact B.jumps k insn t (by omega) (by omega) h3 h4
      · rcases B.leaders j hj with h | h | ⟨a, b, c, d, e, g⟩
        · rcases A.leaders j h with h | h | ⟨a, b, c, d, e, g⟩
          · exact .inl h
          · exact .inr (.inl h)
          · exact .inr (.inr ⟨a, b, c, d, e, by omega⟩)
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨a, b, c, d, e, by omega⟩)

theorem liftSlotsLoop_leader_cases (prog : VerifiedProgram) : ∀ (rem i : Nat) (slots : ByteArray) (bs : BitSet) {j : Nat},
    (liftSlotsLoop prog rem i slots bs).2.test j = true → bs.test j = true ∨ prog.isLeader[j]! = true
  | 0, _, _, _, _, h => .inl h
  | rem + 1, i, slots, bs, j, h => by
    dsimp only [liftSlotsLoop] at h
    rcases liftSlotsLoop_leader_cases prog rem (i + 1) _ _ h with h | h
    · split at h
      · rename_i hl
        rcases test_set_cases h with rfl | h
        · exact .inr hl
        · exact .inl h
      · exact .inl h
    · exact .inr h

theorem ofInsn_ne_empty (i : Insn) : IrOpView.ofInsn i ≠ .empty := by cases i <;> exact fun h => by cases h

/-- A lifted program whose instructions lie on the walk from slot 0, with the leaders of the second verifier pass. -/
theorem lift_heads_of_walk (prog : VerifiedProgram) (text : ByteArray) (l0 : Array Bool)
    (on : ∀ i, i < prog.numSlots → (prog.insns[i]!).isSome = true → Strides (liftVerifiedProgramWithRaw prog text) 0 i)
    (hm : Marked prog.insns 0 prog.numSlots l0 prog.isLeader)
    (hl0 : ∀ j, l0[j]! = true → j = 0 ∨ j = prog.entryPc)
    (hent : prog.entryPc < prog.numSlots → (prog.insns[prog.entryPc]!).isSome = true) :
    HeadsWf (liftVerifiedProgramWithRaw prog text) := by
  have hslot := liftVerifiedProgramWithRaw_getSlot prog text
  refine .of_edges ?_ (fun hn => on _ hn (hent hn)) (fun i hi h => ?_) fun q i hq hlt ht hs hi => ?_
  · show (prog.numSlots + 7) / 8 ≤ (liftSlotsLoop prog prog.numSlots 0 _ _).2.bytes.size
    rw [(liftSlotsLoop_size prog _ _ _ _).2]
    show _ ≤ (zeroByteArray _).size
    rw [zeroByteArray_size]; exact Nat.le_refl _
  · have h : (liftSlotsLoop prog prog.numSlots 0 _ _).2.test i = true := h
    rcases liftSlotsLoop_leader_cases prog _ _ _ _ h with h | h
    · rw [FastFrontend.bitSet_test_empty] at h; cases h
    · rcases hm.leaders i h with h | h | ⟨a, insn, h1, h2, rfl, h4⟩
      · rcases hl0 i h with rfl | rfl
        · exact .refl _
        · exact on _ hi (hent hi)
      · exact on i hi h
      · have hi : a + 1 < prog.numSlots := hi
        have h5 := (on a (by omega) (by rw [h1]; rfl)).snoc
        rw [hslot a (by omega), h1] at h5
        dsimp only at h5
        rwa [IrOpView.slotStride_ofInsn, h2] at h5
  · have hlt : q < prog.numSlots := hlt
    have hq' := hq.snoc
    have hj := hm.jumps q
    rw [hslot q hlt] at ht hs hq'
    cases hh : prog.insns[q]! with
    | none => rw [hh] at ht; cases ht
    | some insn =>
      rw [hh] at ht hs hq'
      dsimp only at ht hs hq'
      have go : ∀ {t}, branchTarget q insn = some t → i = t → Strides (liftVerifiedProgramWithRaw prog text) 0 i := fun h e =>
        on i hi (e ▸ hj insn _ (Nat.zero_le _) (by omega) hh h)
      cases insn with
      | ja off => exact go rfl (List.mem_singleton.mp hs)
      | jcc64Imm | jcc64Reg | jcc32Imm | jcc32Reg =>
        rcases List.mem_cons.mp hs with h | h
        · exact go rfl h
        · rw [List.mem_singleton.mp h]; exact hq'
      | callImm t =>
        have hs : i ∈ (if (liftVerifiedProgramWithRaw prog text).getSlot t.toUInt32.toNat == .empty then _ else _) := hs
        split at hs
        · rw [List.mem_singleton.mp hs]; exact hq'
        · rename_i hne
          rcases List.mem_cons.mp hs with h | h
          · refine on i hi ?_
            rw [← h, hslot i hi] at hne
            cases hh : prog.insns[i]! with
            | none => rw [hh] at hne; exact absurd rfl hne
            | some _ => rfl
          · rw [List.mem_singleton.mp h]; exact hq'
      | callSyscall => rw [List.mem_singleton.mp hs]; exact hq'
      | callReg | exit => cases hs
      | _ => cases ht

/-- A lifted program whose instructions decode from its text, with the leaders of the second verifier pass. -/
theorem lift_heads (prog : VerifiedProgram) (text : ByteArray) (l0 : Array Bool)
    (hdec : ∀ q insn, q < prog.numSlots → prog.insns[q]! = some insn →
      decodeAtWithMode prog.version text q prog.version.staticSyscalls = .ok insn)
    (hm : Marked prog.insns 0 prog.numSlots l0 prog.isLeader)
    (hl0 : ∀ j, l0[j]! = true → j = 0 ∨ j = prog.entryPc)
    (hent : prog.entryPc < prog.numSlots → (liftVerifiedProgramWithRaw prog text).getSlot prog.entryPc ≠ .empty) :
    HeadsWf (liftVerifiedProgramWithRaw prog text) := by
  have hslot := liftVerifiedProgramWithRaw_getSlot prog text
  have hag : ∀ i, i < prog.numSlots → DirectEntries.agrees (liftVerifiedProgramWithRaw prog text) i = true := fun i hi => by
    unfold DirectEntries.agrees
    rw [hslot i hi]
    cases h : prog.insns[i]! with
    | none => rfl
    | some insn =>
      dsimp only
      split
      · rfl
      · have : DirectEntries.decoded (liftVerifiedProgramWithRaw prog text) i = .ok insn := hdec i insn hi h
        rw [this]
        exact decide_eq_true rfl
  have hslot' : ∀ i, i < prog.numSlots →
      ((liftVerifiedProgramWithRaw prog text).getSlot i ≠ .empty ↔ (prog.insns[i]!).isSome = true) := fun i hi => by
    rw [hslot i hi]
    cases prog.insns[i]! with
    | none => exact ⟨fun h => absurd rfl h, fun h => by cases h⟩
    | some insn => exact ⟨fun _ => rfl, fun _ => ofInsn_ne_empty insn⟩
  exact lift_heads_of_walk prog text l0 (fun i hi h => strides_of_agrees hag i hi ((hslot' i hi).2 h)) hm hl0
    fun hn => (hslot' _ hn).1 (hent hn)

theorem replicate_false_bang {n j : Nat} : (Array.replicate n false)[j]! ≠ true := fun h => by
  by_cases hj : j < n
  · rw [getElem!_pos _ j (by simpa using hj), Array.getElem_replicate] at h; cases h
  · rw [getElem!_neg _ j (by simpa using hj)] at h; cases h

theorem leaders0_cases {n e : Nat} {j : Nat} (h : (((Array.replicate n false).set! 0 true).set! e true)[j]! = true) :
    j = 0 ∨ j = e := by
  rcases set_bang_cases h with h | h
  · exact .inr h
  · rcases set_bang_cases h with h | h
    · exact .inl h
    · exact absurd h replicate_false_bang

/-- **A verified program starts its blocks at operations (`verifyProgramWithConfig`)**, unless it is entered in the
    second slot of an `lddw`. -/
theorem verifyProgramWithConfig_heads (ver : Version) (text : ByteArray) (entryPc : Nat) (cfg : AgaveConfig)
    (prog : VerifiedProgram) (h : verifyProgramWithConfig ver text entryPc cfg = .ok prog)
    (hent : (liftVerifiedProgramWithRaw prog text).getSlot prog.entryPc ≠ .empty) :
    HeadsWf (liftVerifiedProgramWithRaw prog text) := by
  revert hent
  dsimp only [verifyProgramWithConfig, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases hdec : verifyDecodeLoopWithMode ver text (text.size / 8) 0
      (Array.replicate (text.size / 8) none) ver.staticSyscalls with
  | error e => rw [hdec] at h; cases h
  | ok insns =>
    rw [hdec] at h; dsimp only at h
    cases hmk : verifyMarkLeadersLoopWithMode (text.size / 8) insns ver.staticSyscalls
        (text.size / 8) 0 (((Array.replicate (text.size / 8) false).set! 0 true).set! entryPc true) with
    | error e => rw [hmk] at h; cases h
    | ok leaders =>
      rw [hmk] at h; injection h with hp; subst hp
      intro hent
      have hm := markLoop_marked hmk
      rw [Nat.zero_add] at hm
      exact lift_heads _ text _ (fun q insn hq hi => (verifyDecodeLoopWithMode_all_checked ver text _ insns hdec q insn hq hi).1)
        hm (fun _ => leaders0_cases) (fun _ => hent)

/-- **A strictly verified program starts its blocks at operations (`verifyProgram`).** -/
theorem verifyProgram_heads (ver : Version) (text : ByteArray) (entryPc : Nat)
    (prog : VerifiedProgram) (h : verifyProgram ver text entryPc = .ok prog) :
    HeadsWf (liftVerifiedProgramWithRaw prog text) := by
  dsimp only [verifyProgram, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases hdec : verifyDecodeLoop ver text (text.size / 8) 0 (Array.replicate (text.size / 8) none) with
  | error e => rw [hdec] at h; cases h
  | ok insns =>
    rw [hdec] at h; dsimp only at h
    split at h; · cases h
    rename_i hsome
    cases hmk : verifyMarkLeadersLoop (text.size / 8) insns (text.size / 8) 0
        (((Array.replicate (text.size / 8) false).set! 0 true).set! entryPc true) with
    | error e => rw [hmk] at h; cases h
    | ok leaders =>
      rw [hmk] at h; injection h with hp; subst hp
      have hm := markLoop_marked hmk
      rw [Nat.zero_add] at hm
      refine lift_heads _ text _ (fun q insn hq hi => decodeAtWithMode_mono_permissive ver text q insn
        (verifyDecodeLoopWithMode_all_checked ver text false insns hdec q insn hq hi).1) hm (fun _ => leaders0_cases) fun hn => ?_
      rw [liftVerifiedProgramWithRaw_getSlot _ text _ hn]
      show (match insns[entryPc]! with | none => IrOpView.empty | some insn => .ofInsn insn) ≠ .empty
      cases hh : insns[entryPc]! with
      | none => rw [hh] at hsome; exact absurd rfl hsome
      | some insn => exact ofInsn_ne_empty insn

#trjitt_verify_axioms optimizePackedQuick_heads
#trjitt_verify_axioms verifyProgramWithConfig_heads
#trjitt_verify_axioms verifyProgram_heads

end Trjitt.Ir
