import Trjitt.Backend.Arm64ColdSeg

/-!
# The emitter writes the listed stepper

`core_eq` is that statement, `core_chk` that the stepper binds each of its labels once.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.ColdOp Trjitt.Backend.Arm64IsaLemmas

open_private Trjitt.Backend.Arm64ColdStepper.emitArm64ColdAlu64Cases Trjitt.Backend.Arm64ColdStepper.emitArm64ColdAlu32Cases
  Trjitt.Backend.Arm64ColdStepper.emitArm64ColdMemAndEndianCases Trjitt.Backend.Arm64ColdStepper.emitArm64ColdMidCases
  Trjitt.Backend.Arm64ColdStepper.emitArm64MidCallPush from Trjitt.Backend.Arm64ColdStepper

set_option maxHeartbeats 200000
set_option maxRecDepth 16384

theorem core_seg (b : CodeBuf) (o : Array UInt32) (P : Par) :
    emitArm64ColdStepperCore b o P.pool P.tl P.ts P.ooc P.div P.av P.mid P.dict P.fixed = coreS (fun k => (pushN o k).size.toUInt32) P (b, o) := by
  obtain ⟨pool, tl, ts, ooc, dv, av, mid, dict, fixed⟩ := P
  cases mid <;> cases fixed <;> kernel_rfl

/-! ## Label operations -/

def caseOps : Nat → Nat → List (Option Nat)
  | _, 0 => []
  | c, k + 1 => none :: some c :: caseOps (c + 1) k

theorem ops_cases (n : Nat) (l : List Case) : ∀ c, (∀ x ∈ l, plain x.body = true) → ops (casesL n c l) = caseOps c l.length := by
  induction l with
  | nil => intros; rfl
  | cons x l ih =>
    intro c h
    rw [casesL, ops_append, ih _ fun y hy => h y (List.mem_cons_of_mem _ hy)]
    unfold caseL
    rw [ops_append, ops_append, plain_ops (h x List.mem_cons_self)]
    rfl

/-- The label operations of the mid-block part, from its first case on; `s` counts its cases with a body of plain code. -/
def midOps (s : Nat) : List (Option Nat) :=
  let e := 81 + (26 + s + 1)
  caseOps 81 2 ++ ([none] ++ caseOps 84 11 ++ [some 83]) ++ ([none] ++ caseOps 96 11 ++ [some 95]) ++ caseOps 107 s ++ [none, some (107 + s)] ++
    [some 6, some 7, some 8, some 27, some 9, some 10, some 11, some 12, some 13, some 14, some 16, some 17, some 15] ++
    [none, none, some e, some (e + 1), some 18, some 19, none, none, some (e + 3), some (e + 2), some 20, some 21, some 22, some 23, some 24]

def coreOps (P : Par) : List (Option Nat) :=
  List.replicate 28 none ++ [some 0, some 26, some 25, some 1, some 2, some 3, some 4, some 5] ++ caseOps 28 53 ++
  match P.mid with
  | none => [some 6, some 7, some 8, some 27, some 9, some 10, some 11, some 12, some 13, some 14]
  | some mc => midOps (if mc.hasSyscalls then 3 else 2)

theorem ops_jcc (n c : Nat) (tag : UInt8) (is32 : Bool) (t p : UInt32) : ops (jccCaseL n c tag is32 t p) = [none] ++ caseOps (c + 1) 11 ++ [some c] := rfl

theorem ops_tail (l : Nat → UInt32) (P : Par) : ops (tailL l P) = [some 6, some 7, some 8, some 27, some 9, some 10, some 11, some 12, some 13, some 14] := by
  obtain ⟨pool, tl, ts, ooc, dv, av, mid, dict, fixed⟩ := P
  cases mid <;> cases fixed <;> rfl

theorem ops_head (l : Nat → UInt32) (P : Par) : ops (headL l P) = List.replicate 28 none ++ [some 0, some 26, some 25, some 1, some 2, some 3, some 4, some 5] := by
  obtain ⟨pool, tl, ts, ooc, dv, av, mid, dict, fixed⟩ := P
  cases mid <;> rfl

theorem midB_len (mc : Arm64ColdMidConfig) (l : Nat → UInt32) : (midB mc l).length = if mc.hasSyscalls then 3 else 2 := by
  unfold midB; cases mc.hasSyscalls <;> rfl

theorem ops_mid (n : Nat) (mc : Arm64ColdMidConfig) (l : Nat → UInt32) : ops (midL n 81 mc l) = caseOps 81 2 ++ ([none] ++ caseOps 84 11 ++ [some 83]) ++
    ([none] ++ caseOps 96 11 ++ [some 95]) ++ caseOps 107 (midB mc l).length ++ [none, some (107 + (midB mc l).length)] := by
  unfold midL
  rw [ops_append, ops_append, ops_append, ops_append, ops_jcc, ops_jcc, ops_cases _ _ _ (midB_plain mc l),
    ops_cases _ _ _ (List.all_eq_true.mp (show (midA (l 22) (l 16)).all (fun x => plain x.body) = true from rfl))]
  simp only [List.append_assoc]
  rfl

theorem ops_jump (l : Nat → UInt32) (P : Par) (mc : Arm64ColdMidConfig) (e : Nat) : ops (jumpL l P mc e) = [none, none, some e, some (e + 1)] := by
  obtain ⟨pool, tl, ts, ooc, dv, av, mid, dict, fixed⟩ := P
  cases fixed <;> rfl

theorem ops_call (mc : Arm64ColdMidConfig) : ops (callL mc) = [some 18, some 19] := by
  unfold callL
  rw [ops_append, ops_append, plain_ops (callPush_plain _ _)]; rfl

theorem core_ops (n : Nat) (P : Par) : ops (coreL n P) = coreOps P := by
  unfold coreL coreOps
  rw [ops_append, ops_append, ops_append, ops_append, ops_head, ops_cases _ _ _ (alu64_plain _ _ _), ops_cases _ _ _ (alu32_plain _ _ _), ops_cases _ _ _ (mem_plain _ _ _ _ _ _)]
  cases P.mid with
  | none => dsimp only; rw [ops_tail]; rfl
  | some mc =>
    dsimp only
    rw [ops_append, ops_append, ops_append, ops_append, ops_append, ops_append, ops_mid, ops_tail, ops_jump, ops_call]
    unfold midOps midCount
    rw [midB_len]
    cases mc.hasSyscalls <;> rfl

/-- **Each label is bound once**, after its allocation. -/
theorem core_chk (n : Nat) (P : Par) : chk 0 [] (ops (coreL n P)) = true := by
  rw [core_ops]
  unfold coreOps
  cases P.mid with
  | none => decide +kernel
  | some mc => dsimp only; cases mc.hasSyscalls <;> decide +kernel

/-! ## The whole -/

/-- Ids given one by one, or by number. -/
theorem jump_ids (n e : Nat) (P : Par) (mc : Arm64ColdMidConfig) (q : Out) :
    (let l1 := with2 (lid n) (lid n e) (lid n (e + 1)); emitS l1 (jumpL l1 P mc 28 ++ callA mc) q) = emitL n (jumpL (lid n) P mc e ++ callA mc) q := by
  obtain ⟨pool, tl, ts, ooc, dv, av, mid, dict, fixed⟩ := P
  cases fixed <;> kernel_rfl

theorem callB_ids (n : Nat) (a b : UInt32) (q : Out) : emitS (with2 (lid n) a b) callB q = emitL n callB q := by kernel_rfl

theorem disp_ids (n e : Nat) (P : Par) (mc : Arm64ColdMidConfig) (q : Out) :
    (let l1 := with2 (lid n) (lid n e) (lid n (e + 1)); emitS l1 (dispL l1 P mc 28 ++ haltsL mc) q) = emitL n (dispL (lid n) P mc e ++ haltsL mc) q := by
  kernel_rfl


theorem size_after {n c : Nat} {q : Out} (h : q.2.size = n + c) (is : List L) : (emitL n is q).2.size = n + (c + allocs is) := by
  rw [emitL_offs_size, h]; omega

/-- **The emitter writes the listed stepper.** -/
theorem core_eq (b : CodeBuf) (o : Array UInt32) (P : Par) :
    emitArm64ColdStepperCore b o P.pool P.tl P.ts P.ooc P.div P.av P.mid P.dict P.fixed = emitL o.size (coreL o.size P) (b, o) := by
  rw [core_seg, show (fun k => (pushN o k).size.toUInt32) = lid o.size from funext fun k => by rw [pushN_size]]
  generalize hn : o.size = n
  have h0 : (emitL n (headL (lid n) P) (b, o)).2.size = n + 28 := by
    rw [size_after (c := 0) hn, allocs_ops, ops_head]; rfl
  unfold coreS
  rw [emitS_lid, alu64_run, alu32_run, mem_run]
  obtain ⟨a1, b1⟩ := cases_eq (alu64 (lid n 7) (lid n 11) (lid n 12)) h0 (alu64_plain _ _ _)
  rw [a1] at b1 ⊢
  have b1 : (emitL n (casesL n 28 (alu64 (lid n 7) (lid n 11) (lid n 12))) (emitL n (headL (lid n) P) (b, o))).2.size = n + 49 := b1
  obtain ⟨a2, b2⟩ := cases_eq (alu32 (lid n 6) (lid n 11) (lid n 12)) b1 (alu32_plain _ _ _)
  rw [a2] at b2 ⊢
  have b2 : (emitL n (casesL n 49 (alu32 (lid n 6) (lid n 11) (lid n 12))) (emitL n (casesL n 28 (alu64 (lid n 7) (lid n 11) (lid n 12))) (emitL n (headL (lid n) P) (b, o)))).2.size = n + 65 := b2
  obtain ⟨a3, b3⟩ := cases_eq (memL (lid n 27) (lid n 7) (lid n 8) (lid n 14) P.tl P.ts) b2 (mem_plain _ _ _ _ _ _)
  rw [a3] at b3 ⊢
  unfold coreL tailS
  rw [emitL_append, emitL_append, emitL_append, emitL_append]
  revert b3
  generalize emitL n (casesL n 65 _) _ = q
  intro b3
  have b3 : q.2.size = n + 81 := b3
  cases P.mid with
  | none =>
    dsimp only
    rw [emitS_lid]
  | some mc =>
    dsimp only
    obtain ⟨a4, b4⟩ := mid_eq b3 mc (lid n)
    rw [a4]
    rw [emitL_append, emitL_append, emitL_append, emitL_append, emitL_append, emitL_append]
    generalize emitL n (midL n 81 mc (lid n)) q = q4 at b4 ⊢
    generalize midCount mc (lid n) = k at b4 ⊢
    rw [emitS_lid, emitL_append]
    have b5 : (emitL n (takenL (lid n)) (emitL n (tailL (lid n) P) q4)).2.size = n + (81 + k) := by
      rw [size_after (size_after b4 _), allocs_ops, allocs_ops, ops_tail]; rfl
    generalize emitL n (takenL (lid n)) (emitL n (tailL (lid n) P) q4) = q5 at b5 ⊢
    rw [Array.size_push, b5, show n + (81 + k) + 1 = n + (81 + k + 1) by omega, jump_ids]
    rw [callB_ids, callPush_code]
    generalize hq : emitL n (jumpL (lid n) P mc (81 + k) ++ callA mc) q5 = q6
    have b6 : q6.2.size = n + (81 + k + 2) := by
      rw [← hq, size_after b5, allocs_ops, ops_append, ops_jump]; rfl
    have e7 : (codeOf (callPushL mc.ver mc.cfg) q6.1, q6.2) = emitL n (callPushL mc.ver mc.cfg) q6 := (codeOf_eq (callPush_plain _ _) n q6.1 q6.2).symm
    rw [e7]
    have b8 : (emitL n callB (emitL n (callPushL mc.ver mc.cfg) q6)).2.size = n + (81 + k + 2) := by
      rw [size_after (size_after b6 _), allocs_ops, allocs_ops, plain_ops (callPush_plain _ _)]; rfl
    rw [Array.size_push, b8, show n + (81 + k + 2) + 1 = n + (81 + k + 2 + 1) by omega, disp_ids]
    unfold callL
    rw [emitL_append, emitL_append, emitL_append, ← hq, emitL_append]

#trjitt_verify_axioms core_eq
#trjitt_verify_axioms core_chk

end Trjitt.Backend.Arm64Cold
