-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.SlotSpecPhaseMain

/-!
# A host for residuals with phases (`Trjitt.Ir.SlotSpec`)

`PhaseHost` lists what `phases_sound` asks of a host's system calls. The reference handler meets it (`slotHandler_phaseHost`), so the premise can be met.
-/

namespace Trjitt.Ir.SlotSpec

open Trjitt.Sbpf Trjitt.SvmSyscalls Trjitt.Backend
set_option linter.deprecated false

def mapOut (f : Nat → Nat) : StepOutcome → StepOutcome
  | .cont s => .cont (relabel f s)
  | .halt c v => .halt c (relabel f v)

variable (f : Nat → Nat)

@[simp] theorem relabel_mem (s : VmState) : (relabel f s).mem = s.mem := rfl
@[simp] theorem relabel_getReg (s : VmState) (r : Reg) : (relabel f s).getReg r = s.getReg r := rfl
@[simp] theorem relabel_rd (s : VmState) : (relabel f s).returnData = s.returnData := rfl
@[simp] theorem relabel_rp (s : VmState) : (relabel f s).returnProgramId = s.returnProgramId := rfl

theorem consumeCu_relabel (s : VmState) (k : UInt64) : consumeCu (relabel f s) k = (consumeCu s k).map (relabel f) := by
  unfold consumeCu
  show (if s.cu < 0 || k > s.cu.toUInt64 then none else _) = _
  split <;> rfl

theorem mapOut_ite (c : Prop) [Decidable c] (a b : StepOutcome) : mapOut f (if c then a else b) = if c then mapOut f a else mapOut f b := by split <;> rfl

theorem sysvarWrite_relabel (c : SyscallCfg) (s : VmState) (d : UInt64) (b : ByteArray) (r : UInt64) : sysvarWrite c (relabel f s) d b r = mapOut f (sysvarWrite c s d b r) := by
  unfold sysvarWrite
  simp only [relabel_mem]
  split <;> rfl

theorem typedSysvar_relabel (c : SyscallCfg) (id : ByteArray) (a n : Nat) (k : UInt64) (s : VmState) : typedSysvar c id a n k (relabel f s) = mapOut f (typedSysvar c id a n k s) := by
  unfold typedSysvar
  rw [consumeCu_relabel]
  cases consumeCu s k with
  | none => rfl
  | some s1 =>
    simp only [Option.map_some, relabel_mem, relabel_getReg, sysvarWrite_relabel]
    repeat' split
    all_goals rfl

theorem typedGetter_relabel (c : SyscallCfg) (h : UInt32) (s : VmState) : typedGetter c h (relabel f s) = mapOut f (typedGetter c h s) := by
  unfold typedGetter
  cases sysvarImage c h with
  | none => rfl
  | some bs =>
    simp only
    rw [consumeCu_relabel]
    cases consumeCu s (100 + UInt64.ofNat bs.size) with
    | none => rfl
    | some s1 =>
      simp only [Option.map_some, relabel_mem, relabel_getReg, sysvarWrite_relabel]
      split <;> rfl

theorem getSysvar_relabel (c : SyscallCfg) (s : VmState) : getSysvar c (relabel f s) = mapOut f (getSysvar c s) := by
  unfold getSysvar
  simp only [relabel_getReg, consumeCu_relabel]
  cases consumeCu s (100 + memOpCuCost (s.getReg 4)) with
  | none => rfl
  | some s1 =>
    simp only [Option.map_some, relabel_mem, sysvarWrite_relabel]
    repeat' split
    all_goals rfl

theorem pdaInputs_relabel (c : SyscallCfg) (s : VmState) (n : UInt64) : pdaInputs c (relabel f s) n = pdaInputs c s n := rfl

theorem handlePda_relabel (c : SyscallCfg) (h : UInt32) (s : VmState) : handlePdaSyscall c h (relabel f s) = mapOut f (handlePdaSyscall c h s) := by
  unfold handlePdaSyscall
  simp only [pdaInputs_relabel, relabel_getReg, consumeCu_relabel]
  split
  · cases pdaInputs c s 16 with
    | none => rfl
    | some p =>
      cases consumeCu s pdaUnits with
      | none => rfl
      | some s1 => simp only [Option.map_some, sysvarWrite_relabel]; split <;> rfl
  split
  · cases pdaInputs c s 15 with
    | none => rfl
    | some p =>
      simp only
      cases pdaFind c.crypto p.1 p.2 0 255 with
      | none =>
        cases consumeCu s (pdaUnits * 256) with
        | none => rfl
        | some s1 => simp only [Option.map_some, sysvarWrite_relabel]
      | some q =>
        simp only
        cases consumeCu s (pdaUnits * (q.1.toUInt64 + 1)) with
        | none => rfl
        | some s1 =>
          simp only [Option.map_some, relabel_mem]
          by_cases ho : (!pdaOutsApart c.vm s1.mem (s.getReg 4) (s.getReg 5)) = true
          · simp only [ho, ↓reduceIte]; rfl
          simp only [ho, Bool.false_eq_true, ↓reduceIte]
          cases writeGuestSlice c.vm s1.mem (s.getReg 4) q.2 with
          | none => rfl
          | some m1 => exact sysvarWrite_relabel f c { s1 with mem := m1 } _ _ _
  · rfl

theorem handleSysvar_relabel (c : SyscallCfg) (h : UInt32) (s : VmState) : handleSysvarSyscall c h (relabel f s) = mapOut f (handleSysvarSyscall c h s) := by
  unfold handleSysvarSyscall
  simp only [typedSysvar_relabel, getSysvar_relabel, handlePda_relabel]
  repeat' split
  all_goals rfl

theorem sha256Feed_relabel (cfg : AgaveConfig) (d : ByteArray) (o : Nat) : ∀ (k i : Nat) (s : VmState) (h : Sha256State),
    sha256FeedSlices cfg d o k i (relabel f s) h = match sha256FeedSlices cfg d o k i s h with
      | .error (e, v) => .error (e, relabel f v)
      | .ok (v, h') => .ok (relabel f v, h')
  | 0, _, _, _ => rfl
  | k + 1, i, s, h => by
    unfold sha256FeedSlices
    simp only [consumeCu_relabel]
    cases consumeCu s (if Sbpf.readU64LE d (o + i * 16 + 8) / 2 ≥ 10 then Sbpf.readU64LE d (o + i * 16 + 8) / 2 else 10) with
    | none => rfl
    | some s1 =>
      simp only [Option.map_some, relabel_mem]
      split
      · exact sha256Feed_relabel cfg d o k (i + 1) s1 h
      cases resolveReadSlice cfg s1.mem (Sbpf.readU64LE d (o + i * 16)) (Sbpf.readU64LE d (o + i * 16 + 8)) with
      | none => rfl
      | some p => exact sha256Feed_relabel cfg d o k (i + 1) s1 _

theorem handleMainnet_relabel (c : SyscallCfg) (h : UInt32) (s : VmState) : handleMainnetSyscall c h (relabel f s) = mapOut f (handleMainnetSyscall c h s) := by
  unfold handleMainnetSyscall
  dsimp only
  rw [mapOut_ite]
  refine ite_congr rfl (fun _ => ?_) fun _ => ?_
  · simp only [relabel_getReg, consumeCu_relabel]
    cases consumeCu s 100 with
    | none => rfl
    | some s1 => simp only [Option.map_some, relabel_mem]; split <;> rfl
  rw [mapOut_ite]
  refine ite_congr rfl (fun _ => ?_) fun _ => ?_
  · simp only [relabel_getReg, consumeCu_relabel]
    cases consumeCu s 100 with
    | none => rfl
    | some s1 =>
      simp only [Option.map_some, relabel_mem]
      first | (rw [mapOut_ite]; refine ite_congr rfl (fun _ => rfl) fun _ => ?_) | (split; · rfl)
      cases resolveReadSlice c.vm s1.mem (s.getReg 1) (s.getReg 2 * 16) with
      | none => rfl
      | some p =>
        simp only
        first | (rw [mapOut_ite]; refine ite_congr rfl (fun _ => rfl) fun _ => ?_) | (split; · rfl)
        cases logDataSumLengths p.1 p.2 (s.getReg 2).toNat 0 0 with
        | none => rfl
        | some n =>
          simp only [consumeCu_relabel]
          first | (rw [mapOut_ite]; refine ite_congr rfl (fun _ => rfl) fun _ => ?_) | (split; · rfl)
          cases consumeCu s1 (s.getReg 2 * 100 + n) with
          | none => rfl
          | some s2 => simp only [Option.map_some, relabel_mem]; rw [mapOut_ite]; exact ite_congr rfl (fun _ => rfl) fun _ => rfl
  rw [mapOut_ite]
  refine ite_congr rfl (fun _ => ?_) fun _ => ?_
  · simp only [relabel_getReg, consumeCu_relabel]
    cases consumeCu s 100 <;> rfl
  rw [mapOut_ite]
  refine ite_congr rfl (fun _ => ?_) fun _ => ?_
  · simp only [relabel_getReg, consumeCu_relabel]
    cases consumeCu s (s.getReg 2 / 250 + 100) with
    | none => rfl
    | some s1 =>
      simp only [Option.map_some, relabel_mem, relabel_rp]
      first | (rw [mapOut_ite]; refine ite_congr rfl (fun _ => rfl) fun _ => ?_) | (split; · rfl)
      split <;> rfl
  rw [mapOut_ite]
  refine ite_congr rfl (fun _ => ?_) fun _ => ?_
  · simp only [relabel_getReg, consumeCu_relabel]
    cases consumeCu s 100 with
    | none => rfl
    | some s1 =>
      simp only [Option.map_some, relabel_rd, consumeCu_relabel]
      have go : ∀ n : UInt64, (if (n == 0) = true then StepOutcome.cont ((relabel f s1).setReg 0 s1.returnData.size.toUInt64) else
          match (consumeCu s1 ((n + 32) / 250)).map (relabel f) with
          | none => .halt .syscallAbort { relabel f s1 with cu := 0 }
          | some st2 =>
            match blitGuestSliceFrom c.vm st2.mem (s.getReg 1) st2.returnData 0 n with
            | none => .halt .syscallAbort st2
            | some mem1 =>
              match writeGuestSlice c.vm mem1 (s.getReg 3) (if st2.returnProgramId.size == 32 then st2.returnProgramId else zeroPubkey32) with
              | none => .halt .syscallAbort st2
              | some mem2 => .cont ({ st2 with mem := mem2 }.setReg 0 s1.returnData.size.toUInt64)) =
          mapOut f (if (n == 0) = true then StepOutcome.cont (s1.setReg 0 s1.returnData.size.toUInt64) else
            match consumeCu s1 ((n + 32) / 250) with
            | none => .halt .syscallAbort { s1 with cu := 0 }
            | some st2 =>
              match blitGuestSliceFrom c.vm st2.mem (s.getReg 1) st2.returnData 0 n with
              | none => .halt .syscallAbort st2
              | some mem1 =>
                match writeGuestSlice c.vm mem1 (s.getReg 3) (if st2.returnProgramId.size == 32 then st2.returnProgramId else zeroPubkey32) with
                | none => .halt .syscallAbort st2
                | some mem2 => .cont ({ st2 with mem := mem2 }.setReg 0 s1.returnData.size.toUInt64)) := by
        intro n
        rw [mapOut_ite]
        refine ite_congr rfl (fun _ => rfl) fun _ => ?_
        cases consumeCu s1 ((n + 32) / 250) with
        | none => rfl
        | some s2 =>
          simp only [Option.map_some, relabel_mem, relabel_rd]
          cases blitGuestSliceFrom c.vm s2.mem (s.getReg 1) s2.returnData 0 n with
          | none => rfl
          | some m1 =>
            by_cases hp : (s2.returnProgramId.size == 32) = true
            · simp only [relabel_rp, hp, ↓reduceIte]
              cases writeGuestSlice c.vm m1 (s.getReg 3) s2.returnProgramId <;> rfl
            · simp only [relabel_rp, hp, Bool.false_eq_true, ↓reduceIte]
              cases writeGuestSlice c.vm m1 (s.getReg 3) zeroPubkey32 <;> rfl
      exact go _
  rw [mapOut_ite]
  refine ite_congr rfl (fun _ => ?_) fun _ => ?_
  · simp only [relabel_getReg, consumeCu_relabel]
    first | (rw [mapOut_ite]; refine ite_congr rfl (fun _ => rfl) fun _ => ?_) | (split; · rfl)
    cases consumeCu s 85 with
    | none => rfl
    | some s1 =>
      simp only [Option.map_some, relabel_mem, sha256Feed_relabel]
      first | (rw [mapOut_ite]; refine ite_congr rfl (fun _ => rfl) fun _ => ?_) | (split; · rfl)
      cases resolveReadSlice c.vm s1.mem (s.getReg 1) (s.getReg 2 * 16) with
      | none => rfl
      | some p =>
        simp only
        first | (rw [mapOut_ite]; refine ite_congr rfl (fun _ => rfl) fun _ => ?_) | (split; · rfl)
        cases sha256FeedSlices c.vm p.1 p.2 (s.getReg 2).toNat 0 s1 sha256Init with
        | error e => rfl
        | ok q => simp only [relabel_mem]; split <;> rfl
  · exact handleSysvar_relabel f c h s

theorem builtin_relabel (c : SyscallCfg) (h : UInt32) (s : VmState) : solanaBuiltinSyscallHandler c h (relabel f s) = mapOut f (solanaBuiltinSyscallHandler c h s) := by
  unfold solanaBuiltinSyscallHandler
  dsimp only
  rw [mapOut_ite]
  refine ite_congr rfl (fun _ => ?_) fun _ => ?_
  · rfl
  rw [mapOut_ite]
  refine ite_congr rfl (fun _ => ?_) fun _ => ?_
  · simp only [relabel_getReg, consumeCu_relabel]
    cases consumeCu s (s.getReg 2) with
    | none => rfl
    | some s1 => simp only [Option.map_some, relabel_mem]; split <;> rfl
  rw [mapOut_ite]
  refine ite_congr rfl (fun _ => ?_) fun _ => ?_
  · simp only [relabel_getReg, consumeCu_relabel]
    generalize hk : (if s.getReg 2 ≥ 100 then s.getReg 2 else 100) = k
    rw [show (@ite UInt64 (s.getReg 2 ≥ 100) (UInt64.decLe 100 ((relabel f s).getReg 2)) (s.getReg 2) 100) = k from hk]
    cases consumeCu s k with
    | none => rfl
    | some s1 =>
      simp only [Option.map_some, relabel_mem]
      first | (rw [mapOut_ite]; refine ite_congr rfl (fun _ => rfl) fun _ => ?_) | (split; · rfl)
      first | (rw [mapOut_ite]; exact ite_congr rfl (fun _ => rfl) fun _ => rfl) | (split <;> rfl)
  rw [mapOut_ite]
  refine ite_congr rfl (fun _ => ?_) fun _ => ?_
  · simp only [relabel_getReg, consumeCu_relabel]
    cases consumeCu s 100 <;> rfl
  rw [mapOut_ite]
  refine ite_congr rfl (fun _ => ?_) fun _ => ?_
  · simp only [relabel_getReg, consumeCu_relabel]
    cases consumeCu s (memOpCuCost (s.getReg 3)) with
    | none => rfl
    | some s1 =>
      simp only [Option.map_some, relabel_mem]
      first | (rw [mapOut_ite]; refine ite_congr rfl (fun _ => rfl) fun _ => ?_) | (split; · rfl)
      first | (rw [mapOut_ite]; refine ite_congr rfl (fun _ => rfl) fun _ => ?_) | (split; · rfl)
      first | (rw [mapOut_ite]; exact ite_congr rfl (fun _ => rfl) fun _ => rfl) | (split <;> rfl)
  rw [mapOut_ite]
  refine ite_congr rfl (fun _ => ?_) fun _ => ?_
  · simp only [relabel_getReg, consumeCu_relabel]
    cases consumeCu s (memOpCuCost (s.getReg 3)) with
    | none => rfl
    | some s1 =>
      simp only [Option.map_some, relabel_mem]
      first | (rw [mapOut_ite]; refine ite_congr rfl (fun _ => rfl) fun _ => ?_) | (split; · rfl)
      first | (rw [mapOut_ite]; exact ite_congr rfl (fun _ => rfl) fun _ => rfl) | (split <;> rfl)
  rw [mapOut_ite]
  refine ite_congr rfl (fun _ => ?_) fun _ => ?_
  · simp only [relabel_getReg, consumeCu_relabel]
    cases consumeCu s (memOpCuCost (s.getReg 3)) with
    | none => rfl
    | some s1 => simp only [Option.map_some, relabel_mem]; split <;> rfl
  rw [mapOut_ite]
  refine ite_congr rfl (fun _ => ?_) fun _ => ?_
  · simp only [relabel_getReg, consumeCu_relabel]
    cases consumeCu s (memOpCuCost (s.getReg 3)) with
    | none => rfl
    | some s1 =>
      simp only [Option.map_some, relabel_mem]
      first | (rw [mapOut_ite]; refine ite_congr rfl (fun _ => rfl) fun _ => ?_) | (split; · rfl)
      first | (rw [mapOut_ite]; refine ite_congr rfl (fun _ => rfl) fun _ => ?_) | (split; · rfl)
      first | (rw [mapOut_ite]; refine ite_congr rfl (fun _ => rfl) fun _ => ?_) | (split; · rfl)
      first | (rw [mapOut_ite]; exact ite_congr rfl (fun _ => rfl) fun _ => rfl) | (split <;> rfl)
  · exact handleMainnet_relabel f c h s

theorem slotHandler_blind (c : SyscallCfg) : Blind (slotHandler c) := by
  intro f h s
  have e : slotHandler c h (relabel f s) = mapOut f (slotHandler c h s) := by
    unfold slotHandler
    simp only [typedGetter_relabel, builtin_relabel]
    first | (rw [mapOut_ite]; exact ite_congr rfl (fun _ => rfl) fun _ => rfl) | (split <;> rfl)
  rw [e]
  cases slotHandler c h s <;> rfl

/-- **The contract can be met**: the reference handler meets it, with the model of the calls it makes. -/
theorem slotHandler_phaseHost (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (hM : M.Sound (slotHandler c)) : PhaseHost c allow M (slotHandler c) where
  model := hM
  exact := fun _ _ _ _ h => h
  poor  := fun _ _ _ _ ⟨_, _, _, _, hr, hk⟩ h0 h1 => sysSkip_poor hr hk h0 h1
  pcWf  := slotHandler_pcWf c
  blind := slotHandler_blind c
  bail  := by
    intro s s' h
    have : slotHandler c SYS_BAIL s = .halt .syscallAbort s := by
      unfold slotHandler solanaBuiltinSyscallHandler handleMainnetSyscall handleSysvarSyscall handlePdaSyscall
      rfl
    rw [this] at h; cases h

namespace BudgetExample

def cfg : SyscallCfg := { vm := {} }
def allow : UInt32 → Bool := fun _ => true
def st : VmState := {
  regs := #[0, 0x400000000, 7, 1, 0, 0, 0, 0, 0, 0, 0], frames := #[], pc := 0, cu := 1
  mem := { (default : GuestMem) with input := ⟨0x400000000, ⟨#[0]⟩, true⟩ } }
def marks : Marks := ⟨⟨Array.replicate 11 0⟩, .empty, .empty, ⟨#[0]⟩, #[], #[]⟩
def kept := (BitSet.empty 1).set 0
def prog (h : UInt32) : PackedIrProg :=
  ({ version := .v1, entryPc := 0, numSlots := 1, leaders := kept,
     slots := ⟨Array.replicate 16 0⟩, rawText := .empty } : PackedIrProg).setSlot 0 (.callSyscall h)
def cert (h : UInt32) : PhCert := ⟨prog h, ⟨1, #[]⟩, kept, {}⟩
def last : VmState := { st with cu := 0 }

theorem matches_st : PrefixRel marks st st :=
  ⟨rfl, ⟨rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩,
    ⟨rfl, by decide, by decide, fun _ _ => rfl⟩,
    ⟨⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩, ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩,
      ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩, rfl, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩⟩

/-- One CU pays for the instruction. Both real calls return syscallAbort
with zero remaining, but only the ten-unit memset was unpaid. -/
theorem phases_sound_nonvacuous :
    certPhases cfg allow .stop (prog SYS_ABORT) (prog SYS_ABORT) (cert SYS_ABORT) kept ⟨2, 0⟩ st marks = none ∧
    packedSemantics.runFuel (prog SYS_ABORT) (slotHandler cfg) 1 st = .halt .syscallAbort last ∧
    packedSemantics.runFuel (prog SYS_SOL_MEMSET) (slotHandler cfg) 1 st = .halt .syscallAbort last ∧
    ¬ Dies cfg allow (prog SYS_ABORT) (slotHandler cfg) { vm := st } ∧
    Dies cfg allow (prog SYS_SOL_MEMSET) (slotHandler cfg) { vm := st } ∧
    ∃ f, packedSemantics.runFuel (prog SYS_ABORT) (slotHandler cfg) f ((cert SYS_ABORT).φ.map st) =
      .halt .syscallAbort ((cert SYS_ABORT).φ.map last) := by
  have hc : certPhases cfg allow .stop (prog SYS_ABORT) (prog SYS_ABORT) (cert SYS_ABORT) kept ⟨2, 0⟩ st marks = none := by decide +kernel
  have land : KeptLand (prog SYS_ABORT) kept kept 1 (slotHandler cfg) { vm := st } := by
    intro m v _ lt _ r eq
    change v.pc < 1 at lt
    rw [show v.pc = 0 by omega, show (prog SYS_ABORT).getSlot 0 = .callSyscall SYS_ABORT by rfl] at eq
    cases eq
  have ha : stepPackedIr (prog SYS_ABORT) (slotHandler cfg) { vm := st } = .halt .syscallAbort last := by rfl
  have hm : stepPackedIr (prog SYS_SOL_MEMSET) (slotHandler cfg) { vm := st } = .halt .syscallAbort last := by rfl
  have genuine : ¬ Dies cfg allow (prog SYS_ABORT) (slotHandler cfg) { vm := st } := by
    rw [dies_iff_halt ha]
    rintro (⟨h, _⟩ | ⟨_, _, _, _, h, k, t, T, S, S', _, op, _, _, _, _, _, price, _⟩)
    · cases h
    change IrOpView.callSyscall SYS_ABORT = .callSyscall h at op
    cases op
    have no : sysSkip cfg SYS_ABORT t T S = none := by rfl
    rw [no] at price; cases price
  have run : packedSemantics.runFuel (prog SYS_ABORT) (slotHandler cfg) 1 st = .halt .syscallAbort last := by
    change packedSemantics.runState _ _ 1 { vm := st } = _
    simp only [PackedSemantics.runState, packedSemantics, ha]
  have runMem : packedSemantics.runFuel (prog SYS_SOL_MEMSET) (slotHandler cfg) 1 st = .halt .syscallAbort last := by
    change packedSemantics.runState _ _ 1 { vm := st } = _
    simp only [PackedSemantics.runState, packedSemantics, hm]
  refine ⟨hc, run, runMem, genuine, (dies_iff_halt hm).mpr (.inr ⟨rfl, by decide, rfl, by decide, ?_⟩), ?_⟩
  · let S := Prov.here st marks
    let result := sysSkip cfg SYS_SOL_MEMSET st marks S
    have price : result = some (10, (result.getD (0, S)).2) := by rfl
    exact ⟨SYS_SOL_MEMSET, 10, st, marks, S, _, last, rfl, rfl,
      ⟨rfl, matches_st.frames, matches_st.regs, matches_st.mem⟩, rfl, rfl, rfl, price, by decide, by decide, by decide⟩
  · have h := phases_sound hc (slotHandler_phaseHost cfg allow .stop (SysModel.stop_sound _)) matches_st land
    rcases h.1 1 _ _ run (by decide) with gave | ok | fail
    · exact absurd gave.2 (by decide +kernel)
    · exact ok
    · exact absurd fail.1 genuine

end BudgetExample

#trjitt_verify_axioms BudgetExample.phases_sound_nonvacuous
#trjitt_verify_axioms slotHandler_phaseHost

end Trjitt.Ir.SlotSpec
