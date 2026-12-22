import Trjitt.Backend.X64LazyBlockProofs
import Trjitt.Backend.X64LazySound

/-!
# The slots of a lazily formed block

`X64Lazy.nextBlock` forms a block from raw opcode bytes and the leader bitmap; `emitRunLoop` walks
it by decoding. For a program `X64Lazy.verify` accepts, both visit the same slots, each holds the
instruction the reference verifier decoded there, and every one but the last falls through
(`nextBlock_interior_linear`): no call, jump or `exit` is interior to a block.
-/

namespace Trjitt.Backend.X64Lazy
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Emit.X64Encoder
open X64IsaLemmas X64Emit X64CodeBuf X64EmitOps

set_option maxHeartbeats 400000 in
/-- The decoder yields a two-slot instruction exactly for opcode `0x18`, and nothing for opcode 0. -/
theorem decode_slots_opc {ver : Version} {text : ByteArray} {pc : Nat} {perm : Bool} {insn : Insn}
    {w : RawWord} (h : decodeAtWithMode ver text pc perm = .ok insn)
    (hw : readRawWord text pc = some w) :
    w.opc ≠ 0 ∧ insn.slots = if w.opc == 0x18 then 2 else 1 := by
  by_cases h18 : w.opc = 0x18
  · refine ⟨by rw [h18]; decide, ?_⟩
    simp only [h18, BEq.rfl, ↓reduceIte]
    simp only [decodeAtWithMode, hw, h18, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at h
    repeat' split at h
    all_goals first | (cases h; rfl) | cases h
  · have hne : (w.opc == 0x18) = false := by simpa using h18
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [decodeAtWithMode, hw, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at h
    split at h
    all_goals first
      | (exfalso; exact h18 (by assumption))
      | (rename_i ho; refine ⟨by rw [ho]; decide, ?_⟩
         first | (cases h; rfl) | (repeat' split at h) <;> first | (cases h; rfl) | cases h)
      | cases h

/-- What the verifier's decode pass leaves in its result: every filled slot passed the checks,
    and unless it is the last instruction the slot after it is filled too. -/
theorem decodeLoop_facts {ver : Version} {text : ByteArray} {n : Nat} {perm : Bool}
    (hperm : perm = ver.staticSyscalls) (pc : Nat) (insns0 insnsF : _)
    (h : verifyDecodeLoopWithMode ver text n pc insns0 perm = .ok insnsF) (hsz : insns0.size = n)
    (hnone : ∀ t, pc ≤ t → t < n → insns0[t]! = none) :
    insnsF.size = n ∧ (∀ t, t < pc → insnsF[t]! = insns0[t]!) ∧
    (pc < n → ∃ insn, insnsF[pc]! = some insn) ∧
    ∀ t insn, pc ≤ t → t < n → insnsF[t]! = some insn →
      SlotOk ver text n t insn ∧ (t + insn.slots < n → ∃ i', insnsF[t + insn.slots]! = some i') := by
  subst hperm
  by_cases hpc : pc < n
  · rw [verifyDecodeLoopWithMode] at h
    simp only [hpc, ↓reduceDIte] at h
    cases hdec : decodeAtWithMode ver text pc ver.staticSyscalls with
    | error e => rw [hdec] at h; cases h
    | ok insn =>
      rw [hdec] at h; dsimp only at h
      cases hr : readRawWord text pc with
      | none => rw [hr] at h; cases h
      | some w =>
        rw [hr] at h; dsimp only at h
        cases hreg : checkRegistersRaw ver pc w insn with
        | error e => rw [hreg] at h; cases h
        | ok u =>
          rw [hreg] at h; dsimp only at h
          cases hst : checkInsnStaticWithMode ver pc n insn ver.staticSyscalls with
          | error e => rw [hst] at h; cases h
          | ok u' =>
            rw [hst] at h; dsimp only at h
            have hpos := insn.slots_pos
            obtain ⟨h1, h2, h3, h4⟩ := decodeLoop_facts rfl (pc + insn.slots)
              (insns0.set! pc (some insn)) insnsF h (by rw [array_set_bang_size]; exact hsz)
              (fun t ht htn => by
                rw [getElem_bang_set_bang_ne _ _ _ _ (by omega)]; exact hnone t (by omega) htn)
            have hself : insnsF[pc]! = some insn := by
              rw [h2 pc (by omega)]; exact getElem_bang_set_bang_self _ _ _ (by omega)
            refine ⟨h1, fun t ht => ?_, fun _ => ⟨insn, hself⟩, fun t i' ht htn hi => ?_⟩
            · rw [h2 t (by omega), getElem_bang_set_bang_ne _ _ _ _ (by omega)]
            · rcases Nat.lt_trichotomy t (pc + insn.slots) with hlt | heq | hgt
              · by_cases htp : t = pc
                · subst htp
                  rw [hself] at hi; cases hi
                  exact ⟨⟨hdec, w, hr, hreg, hst⟩, h3⟩
                · rw [h2 t hlt, getElem_bang_set_bang_ne _ _ _ _ (by omega), hnone t ht htn] at hi
                  cases hi
              · exact h4 t i' (by omega) htn hi
              · exact h4 t i' (by omega) htn hi
  · rw [decodeLoop_done hpc] at h
    cases h
    exact ⟨hsz, fun _ _ => rfl, fun h => absurd h hpc, fun t _ h1 h2 => by omega⟩
termination_by n - pc

theorem verified_slot_facts {ver : Version} {text : ByteArray} {entry : Nat}
    {cfg : AgaveConfig} {prog : VerifiedProgram}
    (h : verifyProgramWithConfig ver text entry cfg = .ok prog) {t : Nat} {insn : Insn}
    (ht : t < prog.numSlots) (hi : prog.insns[t]! = some insn) :
    SlotOk ver text prog.numSlots t insn ∧
      (t + insn.slots < prog.numSlots → ∃ i', prog.insns[t + insn.slots]! = some i') := by
  obtain ⟨-, -, -, hn, hloop⟩ := verifyProgramWithConfig_fields h
  rw [hn] at ht ⊢
  exact (decodeLoop_facts rfl 0 _ _ hloop (by simp) (fun t _ ht => by simp [ht])).2.2.2 t insn
    (Nat.zero_le _) ht hi

theorem opSlotAdvance_ofInsn (insn : Insn) : opSlotAdvance (IrOpView.ofInsn insn) = insn.slots := by
  cases insn <;> rfl

/-- The slots a block's emission walks: each holds the verified instruction there, and each but
    the last falls through. -/
structure WalkOk (ir : PackedIrProg) (prog : VerifiedProgram) (pc cost : Nat) : Prop where
  slot : ∀ k, k < cost → slotAfter ir pc k < prog.numSlots ∧ ∃ insn,
    prog.insns[slotAfter ir pc k]! = some insn ∧ decoded ir (slotAfter ir pc k) = .ofInsn insn
  fall : ∀ k, k + 1 < cost → linear (decoded ir (slotAfter ir pc k)) = true

/-- **`nextBlock` walks exactly the slots `emitRunLoop` visits, and all but the last are linear.**
    For a program `verify` accepts and a block starting at an instruction, the block ends at the
    slot `insnCount` instructions on, every slot before that decodes to the verified instruction,
    and every one except the last is a fall-through op: no call, jump or `exit` is interior. -/
theorem nextBlock_interior_linear {ver : Version} {cfg : AgaveConfig} {text : ByteArray}
    {entry : Nat} {ir : PackedIrProg} (h : verify ver cfg text entry = .ok ir) :
    ∃ prog, verifyProgramWithConfig ver text entry cfg = .ok prog ∧ ir.numSlots = prog.numSlots ∧
      ∀ pc, pc < prog.numSlots → (∃ insn, prog.insns[pc]! = some insn) →
        (nextBlock ir pc).endPc = slotAfter ir pc (nextBlock ir pc).insnCount ∧
        WalkOk ir prog pc (nextBlock ir pc).insnCount := by
  obtain ⟨prog, hprog, hver, -, -, hnum, htext, hlead⟩ := verify_sound ver cfg text entry ir h
  obtain ⟨hpv, -, -, hpn, -⟩ := verifyProgramWithConfig_fields hprog
  refine ⟨prog, hprog, hnum, fun pc hpc hins => ?_⟩
  -- what one filled slot tells the block scan
  have hslot : ∀ t insn, t < prog.numSlots → prog.insns[t]! = some insn →
      decoded ir t = .ofInsn insn ∧ ir.rawText.get! (8 * t) ≠ 0 ∧
      insn.slots = (if (ir.rawText.get! (8 * t) == 0x18) = true then 2 else 1) := by
    intro t insn ht hi
    obtain ⟨⟨hdec, w, hread, -, -⟩, -⟩ := verified_slot_facts hprog ht hi
    obtain ⟨w', hr', ho'⟩ := readRawWord_opc text t (by omega)
    rw [hread] at hr'; cases hr'
    have h2 := decode_slots_opc hdec hread
    rw [ho'] at h2
    refine ⟨?_, by rw [htext]; exact h2.1, by rw [htext]; exact h2.2⟩
    unfold decoded
    rw [hver, hpv, htext, hdec]
  let I : Nat × Nat → Prop := fun s => s.1 = slotAfter ir pc s.2 ∧ s.1 < prog.numSlots ∧
    (∃ insn, prog.insns[s.1]! = some insn) ∧ WalkOk ir prog pc s.2 ∧
    ∀ k, k < s.2 → linear (decoded ir (slotAfter ir pc k)) = true
  let Q : Nat × Nat → Prop := fun s => s.1 = slotAfter ir pc s.2 ∧ WalkOk ir prog pc s.2
  have key : Q ((nextBlock ir pc).endPc, (nextBlock ir pc).insnCount) := by
    unfold nextBlock
    simp only [Id.run, bind, pure]
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    refine list_forIn_id_post I Q _ (fun s hs => ⟨hs.1, hs.2.2.2.1⟩) ?_ _ _
      ⟨rfl, hpc, hins, ⟨fun k hk => absurd hk (Nat.not_lt_zero k),
        fun k hk => absurd hk (Nat.not_lt_zero _)⟩, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    rintro a ⟨stop, cost⟩ ⟨hs, hlt, ⟨insn, hi⟩, hwalk, hlin⟩
    dsimp only at hs hlt hi hwalk hlin ⊢
    obtain ⟨hdec, hop, hsl⟩ := hslot stop insn hlt hi
    have hnext : stop + (if (ir.rawText.get! (8 * stop) == 24) = true then 2 else 1) =
        slotAfter ir pc (cost + 1) := by
      rw [← hsl, slotAfter, ← hs, hdec, opSlotAdvance_ofInsn]
    have hwalk' : WalkOk ir prog pc (cost + 1) := by
      refine ⟨fun k hk => ?_, fun k hk => hlin k (by omega)⟩
      rcases Nat.lt_or_ge k cost with h1 | h1
      · exact hwalk.slot k h1
      · obtain rfl : k = cost := by omega
        rw [← hs]; exact ⟨hlt, insn, hi, hdec⟩
    by_cases hc : (decide ((stop + if (ir.rawText.get! (8 * stop) == 24) = true then 2 else 1) ≥
          ir.numSlots) ||
        ir.leaders.test (stop + if (ir.rawText.get! (8 * stop) == 24) = true then 2 else 1) ||
        ir.rawText.get! (8 * stop) == 0) = true
    · simp only [hc, ↓reduceIte]
      exact ⟨hnext, hwalk'⟩
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, Bool.not_eq_true] at hc
      obtain ⟨⟨hge, hnl⟩, -⟩ := hc
      have hsl' : insn.slots = if ir.rawText.get! (8 * stop) = 24 then 2 else 1 := by simpa using hsl
      rw [← hsl'] at hge hnl
      rw [← hsl] at hnext ⊢
      have hlt' : stop + insn.slots < prog.numSlots := by omega
      refine ⟨hnext, hlt', ?_, hwalk', fun k hk => ?_⟩
      · exact (verified_slot_facts hprog hlt hi).2 hlt'
      · rcases Nat.lt_or_ge k cost with h1 | h1
        · exact hlin k h1
        · obtain rfl : k = cost := by omega
          rw [← hs, hdec]
          refine verified_interior_linear hprog stop insn hlt hi hlt' ?_
          rw [← hlead _ hlt']; exact hnl
  exact key

#trjitt_verify_axioms decode_slots_opc
#trjitt_verify_axioms decodeLoop_facts
#trjitt_verify_axioms nextBlock_interior_linear
end Trjitt.Backend.X64Lazy
