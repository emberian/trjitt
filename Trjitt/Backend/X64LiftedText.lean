import Trjitt.Backend.X64PlainCover
import Trjitt.VerifierPasses

/-!
# Verified programs are plain and fit their text

What the verifier's two passes establish of the lifted program: every slot holds the instruction its text decodes to (`lifted_plain`), the
slot behind every call is a leader, and no branch goes in front of slot 0 (`lifted_text`).
-/

namespace Trjitt.Backend.X64PlannerCover

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64ReturnSites

section
variable {ver : Version} {text : ByteArray} {entry : Nat} {cfg : AgaveConfig} {prog : VerifiedProgram}

/-- The two passes behind a verified program. -/
theorem passes (h : verifyProgramWithConfig ver text entry cfg = .ok prog) : prog.version = ver ∧ prog.numSlots = text.size / 8 ∧
    verifyDecodeLoopWithMode ver text (text.size / 8) 0 (Array.replicate (text.size / 8) none) ver.staticSyscalls = .ok prog.insns ∧
    ∃ l0 : Array Bool, l0.size = text.size / 8 ∧ verifyMarkLeadersLoopWithMode (text.size / 8) prog.insns ver.staticSyscalls (text.size / 8) 0 l0 = .ok prog.isLeader := by
  dsimp only [verifyProgramWithConfig, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases hdec : verifyDecodeLoopWithMode ver text (text.size / 8) 0 (Array.replicate (text.size / 8) none) ver.staticSyscalls with
  | error e => rw [hdec] at h; cases h
  | ok insns =>
    rw [hdec] at h; dsimp only at h
    cases hmk : verifyMarkLeadersLoopWithMode (text.size / 8) insns ver.staticSyscalls (text.size / 8) 0
        (((Array.replicate (text.size / 8) false).set! 0 true).set! entry true) with
    | error e => rw [hmk] at h; cases h
    | ok leaders =>
      rw [hmk] at h; injection h with hp; subst hp
      exact ⟨rfl, rfl, rfl, _, by simp, hmk⟩

/-- **A verified program is plain.** -/
theorem lifted_plain (h : verifyProgramWithConfig ver text entry cfg = .ok prog) : Plain (liftVerifiedProgramWithRaw prog text) := by
  obtain ⟨hv, hn, hdec, -⟩ := passes h
  have hslot := liftVerifiedProgramWithRaw_getSlot prog text
  refine ⟨fun pc hpc => ?_, fun pc hpc hs => ?_⟩
  · rw [hslot pc hpc]
    cases prog.insns[pc]! with
    | none => exact .inl rfl
    | some i => exact .inr ⟨i, rfl⟩
  · refine decodeLoop_walk (ver := ver) (text := text) (perm := ver.staticSyscalls) (b := prog.insns) (fun q hq => hslot q hq) hs
      (Array.replicate (text.size / 8) none) ?_ ?_ hpc
    · show _ = prog.numSlots; rw [hn]; simp
    · show verifyDecodeLoopWithMode ver text prog.numSlots 0 _ _ = _; rw [hn]; exact hdec

/-- **The text and the leaders of a verified program fit its slots.** -/
theorem lifted_text (h : verifyProgramWithConfig ver text entry cfg = .ok prog) (hsz : text.size / 8 < 2 ^ 23)
    (hent : ((liftVerifiedProgramWithRaw prog text).getSlot prog.entryPc == .empty) = false) : TextWf (liftVerifiedProgramWithRaw prog text) := by
  have P := lifted_plain h
  obtain ⟨hv, hn, hdec, l0, hl0, hmk⟩ := passes h
  have hslot := liftVerifiedProgramWithRaw_getSlot prog text
  have F := verifyProgramWithConfig_heads ver text entry cfg prog h fun e => by rw [e] at hent; cases hent
  have checked := verifyDecodeLoopWithMode_all_checked ver text ver.staticSyscalls prog.insns hdec
  have after : ∀ q x, q < prog.numSlots → prog.insns[q]! = some x → callLike x = true → afterB (liftVerifiedProgramWithRaw prog text) (q + 1) = true := by
    intro q x hq hx hc
    unfold afterB
    by_cases e : q + 1 = prog.numSlots
    · rw [show decide (q + 1 = (liftVerifiedProgramWithRaw prog text).numSlots) = true from decide_eq_true e]; rfl
    · have hlt : q + 1 < prog.numSlots := by omega
      have := (markLoop_calls _ _ _ _ hl0 hmk).2 q x (Nat.zero_le _) (by omega) hx hc (by omega)
      have hL : (liftVerifiedProgramWithRaw prog text).isLeader (q + 1) = true :=
        liftSlotsLoop_leader_set prog prog.numSlots 0 _ _ (q + 1) (Nat.zero_le _) (by omega)
          (by show _ < (zeroByteArray _).size; rw [zeroByteArray_size]; omega) this
      rw [hL, Bool.or_true]
  -- what the text says at an occupied slot is what the slot holds
  have word : ∀ pc, pc < prog.numSlots → ((liftVerifiedProgramWithRaw prog text).getSlot pc == .empty) = false → ∀ i,
      decodeAtWithMode prog.version text pc prog.version.staticSyscalls = .ok i → prog.insns[pc]! = some i ∧
        checkInsnStaticWithMode ver pc (text.size / 8) i ver.staticSyscalls = .ok () := by
    intro pc hpc he i hi
    rw [hv] at hi
    rw [hslot pc hpc] at he
    cases hx : prog.insns[pc]! with
    | none => rw [hx] at he; cases he
    | some x =>
      obtain ⟨c1, c2⟩ := checked pc x (by omega) hx
      rw [hi] at c1; injection c1 with c1; subst c1
      exact ⟨rfl, c2⟩
  refine ⟨fun pc hpc hl => ?_, fun pc hpc hc => ?_, fun pc hpc _ he i hi => ?_, fun pc hpc _ he x hi => ?_⟩
  · cases he : (liftVerifiedProgramWithRaw prog text).getSlot pc == .empty with
    | false => rfl
    | true => exact absurd (eq_empty he) (P.walk pc hpc (F.leader hpc hl))
  · rw [hslot pc hpc] at hc
    cases hx : prog.insns[pc]! with
    | none => rw [hx] at hc; rcases hc with ⟨_, hc⟩ | ⟨_, hc⟩ <;> cases hc
    | some x =>
      refine after pc x hpc hx ?_
      rw [hx] at hc
      cases x <;> first | rfl | (rcases hc with ⟨_, hc⟩ | ⟨_, hc⟩ <;> cases hc)
  · obtain ⟨w1, w2⟩ := word pc hpc he i hi
    have hj := checked_jump w2
    cases i with
    | ja d => exact decide_eq_true (hj d (.inl rfl))
    | jcc64Imm c r d k => exact decide_eq_true (hj d (.inr (.inl ⟨_, _, _, rfl⟩)))
    | jcc64Reg c r s d => exact decide_eq_true (hj d (.inr (.inr (.inl ⟨_, _, _, rfl⟩))))
    | jcc32Imm c r d k => exact decide_eq_true (hj d (.inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩)))))
    | jcc32Reg c r s d => exact decide_eq_true (hj d (.inr (.inr (.inr (.inr ⟨_, _, _, rfl⟩)))))
    | callImm t =>
      have ht : t < 2 ^ 32 := by have : t ≤ text.size / 8 := decoded_call hi; omega
      show (decide (t < 2 ^ 32) && afterB (liftVerifiedProgramWithRaw prog text) (pc + 1)) = true
      rw [decide_eq_true ht, Bool.true_and]; exact after pc _ hpc w1 rfl
    | callReg r => exact after pc _ hpc w1 rfl
    | callSyscall r => exact after pc _ hpc w1 rfl
    | _ => rfl
  · obtain ⟨w1, -⟩ := word pc hpc he _ hi
    exact ⟨pc, hpc, x, by rw [hslot pc hpc, w1]; rfl⟩

end

#trjitt_verify_axioms lifted_plain
#trjitt_verify_axioms lifted_text

end Trjitt.Backend.X64PlannerCover
