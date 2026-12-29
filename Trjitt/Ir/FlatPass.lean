-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatEntry

/-!
# The optimizer of `Full` as one pass

`optimize` gives a program whose slots are its text's to `run` and every other to `runAny`. `full` is that as a pass like the others; `full_targetIrWf` is what the back ends ask for.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab

theorem fits_spec {p : PackedIrProg} (h : fits p = true) (hl : p.numSlots < 2 ^ 27) :
    p.numSlots < 2 ^ 24 ∧ Sized p ∧ (p.leaders.numBits = p.numSlots ∧ p.leaders.bytes.size = (p.numSlots + 7) / 8) ∧ p.isLeader p.entryPc = true := by
  unfold fits at h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h0, ⟨h1, hl, by omega, h5⟩, ⟨h3, h4⟩, h6⟩

theorem plainSlot_spec {p : PackedIrProg} {q : Nat} (h : plainSlot (p.getSlotRaw q) = true) : PlainAt p q := by
  unfold plainSlot at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1, h.2.imp id And.right⟩

theorem plainTo_spec {p : PackedIrProg} : ∀ {k : Nat}, plainTo p k = true → ∀ q < k, PlainAt p q
  | 0, _, q, hq => by omega
  | k + 1, h, q, hq => by
    unfold plainTo at h
    split at h
    · rename_i h1
      by_cases e : q = k
      · subst e; exact plainSlot_spec h1
      · exact plainTo_spec h q (by omega)
    · cases h

theorem own_spec {p : PackedIrProg} (h : own p = true) : (∀ q < p.numSlots, DirectEntries.agrees p q = true) ∧ ∀ q < p.numSlots, PlainAt p q := by
  unfold own at h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨out, ho⟩ := Option.isSome_iff_exists.mp h1
  exact ⟨fun i hi => DirectEntries.scan_ok p out _ _ _ ho i (by omega) (by omega), plainTo_spec h2⟩

set_option maxHeartbeats 1000000 in
/-- What a call's opcode decodes to is a call. -/
theorem decode_call {ver : Version} {text : ByteArray} {pc : Nat} {perm : Bool} {i : Insn} {w : _} (hw : readRawWord text pc = some w) (ho : w.opc = 0x85 ∨ w.opc = 0x8d)
    (h : decodeAtWithMode ver text pc perm = .ok i) : (IrOpView.ofInsn i).isCall = true := by
  unfold decodeAtWithMode at h
  simp only [hw, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  rcases ho with ho | ho <;> rw [ho] at h <;> (try dsimp only at h) <;> (repeat' split at h) <;> first | (cases h; done) | (injection h with h; subst h; rfl) | contradiction | (exfalso; revert ‹(_ : UInt8) = _›; decide) | simp_all

theorem own_calls {p : PackedIrProg} (h : ∀ q < p.numSlots, DirectEntries.agrees p q = true) : CallsShown p := fun q hq hr => by
  rcases hr with hr | ⟨-, hne, hraw⟩
  · exact hr
  have ha := h q hq
  unfold DirectEntries.agrees at ha
  split at ha
  · rename_i e; exact absurd (eq_empty e) hne
  split at ha
  · rename_i i hd
    rw [of_decide_eq_true ha]
    unfold rawTextIsCallOpcode at hraw
    dsimp only at hraw
    split at hraw
    · rename_i hlt
      unfold DirectEntries.decoded at hd
      cases hw : readRawWord p.rawText q with
      | none => unfold decodeAtWithMode at hd; simp [hw, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hd
      | some w =>
        have hopc : w.opc = p.rawText.get! (8 * q) := by
          unfold readRawWord at hw
          dsimp only at hw
          split at hw
          · injection hw with hw; rw [← hw, Nat.mul_comm q 8]
          · cases hw
        refine decode_call hw ?_ hd
        simp only [Bool.or_eq_true, beq_iff_eq] at hraw
        rw [hopc]; exact hraw
    · cases hraw
  · cases ha

theorem run_good (p : PackedIrProg) (ho : own p = true) : Good (run p) p := by
  unfold run
  split
  · rename_i h
    obtain ⟨hsm, hz, hb, he⟩ := fits_spec h.2 h.1
    obtain ⟨ha, hp⟩ := own_spec ho
    dsimp only
    split
    · exact .refl p
    · rename_i hf
      obtain ⟨h1, h2, h3, h4⟩ := starts_ok p hz hp (own_calls ha) (by simpa using hf)
      rw [show p.leaders.numBits = p.numSlots from hb.1]
      exact walks_good p h1 hb he true _ h4 (fun _ => ⟨ha, h3⟩) _ .empty (.inr ⟨rfl, own_calls ha⟩) h2 hsm
  · exact .refl p

theorem runAny_good (p : PackedIrProg) : Good (runAny p) p := by
  unfold runAny
  split
  · rename_i h
    obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp h.2
    obtain ⟨hsm, hz, hb, he⟩ := fits_spec h2 h.1
    dsimp only
    split
    · exact .refl p
    · rename_i hf
      obtain ⟨h1, h2, h4⟩ := startsAny_ok p hz (plainTo_spec h3) (by simpa using hf)
      rw [show p.leaders.numBits = p.numSlots from hb.1]
      exact walks_good p h1 hb he false _ h4 (fun e => by cases e) _ p.rawText (.inl rfl) h2 hsm
  · exact .refl p

/-! ## One walk at a time

For a program written out in full the kernel can run the optimizer, but every write into a table costs it a walk over the table. So a witness runs the walks one by one, from tables that are
written out as well. -/

theorem rear_of {ver : Version} {cfg : AgaveConfig} {e : Nat} {n flags : UInt32} {slots lead : ByteArray} {t : Tables} {d : Order} {f : Walked} {r : Lives} {g : Degrees} {s2 L s3 : ByteArray}
    (hf : forward { order := d.order, nb := t.nb, least := (FusedPipeline.frameMin ver cfg).toInt32.toUInt32, manual := ver.manualStackFrameBump, r10Win := !cfg.enableStackFrameGaps
                    swap := ver.swapSubImm, callx := flags &&& 2 != 0 } 0 0 0 0 0 0 0 0 0 slots (fresh 144 5) (ByteArray.emptyWithCapacity 65536) .empty d.B = f)
    (hr : backward f.s (effects.push (if flags &&& 3 != 0 then 0x3F else 1)) d.order t.nb t.nb 0 0 0 (fresh (n <<< 1) 6) (ByteArray.emptyWithCapacity 4096) f.B 0 = r)
    (hg : degrees r.B t.nb 0 0xFFFFFFFF (fresh (n + 16) 7) = g) (hc : chains r.B t.nb 0 0 0 0 0 false f.s = s2)
    (hl : (if g.seen &&& 128 == 0 then allLive r.L else settle s2 (effects.push (if flags &&& 3 != 0 then 0x3F else 1)) t.H t.nb 0xFFFFFFFF 0 r.wait r.B r.L) = L)
    (hb : bury r.dead L (r.dead.size.toUInt32 >>> 3) s2 = s3) :
    rear ver cfg e n slots lead flags t d = macros { L, D := g.D, n, swap := ver.swapSubImm, pqr := ver.enablePqr, callx := flags &&& 2 != 0 } arms e.toUInt32 0 (slot s3 0) s3 lead := by
  subst hf hr hg hc hl hb; rfl

/-- `runAny` for a program that its walks take. -/
theorem runAny_of {p : PackedIrProg} {n : UInt32} (hn : n.toNat < 2 ^ 27) (en : p.numSlots.toUInt32 = n) (h27 : p.numSlots < 2 ^ 27) (hp : (fits p && plainTo p p.numSlots) = true) {first : Starts}
    (h1 : startsAny p.slots p.rawText n 0 0 (fresh (setSize n) 0) = first) (hf : first.flags &&& 4 = 0) {t : Tables}
    (ht : tables n hn p.entryPc.toUInt32 p.slots p.rawText false first.bits (p.leaders.bytes.copySlice 0 (fresh (setSize n) 11) 0 p.leaders.bytes.size) = t) (hH : t.H.size ≠ 0) {d : Order}
    (hd : dfs t.nb ((t.nb <<< 2) + 4) 0 (entered t).B (entered t).order (fresh ((t.nb <<< 2) + 4) 4) (entered t).left t.nb = d) {r : Done}
    (hr : rear p.version p.cfg p.entryPc n p.slots (t.lead.extract 0 p.leaders.bytes.size) first.flags t d = r) :
    runAny p = { p with slots := r.s, leaders := ⟨p.leaders.numBits, r.lead⟩ } := by
  subst en h1
  unfold runAny
  rw [dite_eq_left ⟨h27, hp⟩]
  dsimp only
  rw [ite_eq_right (by simpa using hf)]
  have w := walks_eq p.version p.cfg p.entryPc p.numSlots.toUInt32 hn p.slots p.leaders.bytes p.rawText false (startsAny p.slots p.rawText p.numSlots.toUInt32 0 0 (fresh (setSize p.numSlots.toUInt32) 0))
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at w
  rw [ht, hd, hr, ite_eq_right (by simpa using hH)] at w
  rw [w]

theorem optimize_good (p : PackedIrProg) : Good (optimize p) p := by
  unfold optimize
  split
  · rename_i h; exact run_good p h
  · exact runAny_good p

/-- **`Full`'s optimizer.** -/
def full : VerifiedPackedPass packedSemantics.runFuel where
  name := "full"
  run := optimize
  entryPc_eq p := (optimize_good p).entry
  wf p := (optimize_good p).wf
  sound p := (optimize_good p).sound

theorem full_header (p : PackedIrProg) : SameHeader (full.run p) p := (optimize_good p).hdr
theorem full_operandWf (p : PackedIrProg) (h : OperandWf p) : OperandWf (full.run p) := (optimize_good p).opWf h
/-- Whatever the program: one that already holds macros, windows or frame operations comes back as it is. -/
theorem full_targetIrWf (p : PackedIrProg) (h : TargetIrWf p) : TargetIrWf (full.run p) := (optimize_good p).ir h

end Trjitt.Ir.FlatOptimizer

#trjitt_verify_axioms Trjitt.Ir.FlatOptimizer.full
#trjitt_verify_axioms Trjitt.Ir.FlatOptimizer.full_targetIrWf
#trjitt_verify_axioms Trjitt.Ir.FlatOptimizer.full_header
