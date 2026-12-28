import Trjitt.Backend.Arm64DriverTables
import Trjitt.Backend.Arm64OpSimDiv
import Trjitt.Backend.Arm64SyscallHelper
import Trjitt.Backend.Arm64LoadLazy

/-!
# The lookup helpers in the image

The slot theorems ask for the helper as a list of words in the program (`HelperAt`). `loadWords_emitted` and
`storeWords_emitted` say that these are the words the emitter writes, for every version, and `Fits.loadHelper`
and `Fits.storeHelper` that they are where the driver's calls go.
-/

namespace Trjitt.Backend.Arm64Driver
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64Relocation

set_option maxRecDepth 20000

theorem fast_emitted (b : CodeBuf) (w : Bool) : emitArm64ExtFast b w = b.emitArm64Words (fastWords w) := by
  unfold emitArm64ExtFast emitArm64ExtSearch emitArm64GuessTry fastWords tryWords tryHead tryFlags tryHit lookWords fastHead hintWords checkWords searchLoop foundWords flagWords hitWords outWords
  cases w <;> simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc, CodeBuf.emitArm64Words] <;> rfl

theorem loadWords_emitted (b : CodeBuf) (ver : Version) (cfg : AgaveConfig) (hg : cfg.enableStackFrameGaps = false) :
    emitSlowMemHelperToBuf b ver cfg false = b.emitArm64Words (lazyLoadHelperWords ver) := by
  unfold emitSlowMemHelperToBuf lazyLoadHelperWords storeEnterWords guardWords loadLookupWords probeWords rodataWords
    loadTableWords storeSearchWords loadEntryWords missWords storeLeaveWords lazyWords cowHeadWords loadSaveWords
    restoreWords loadTailWords
  cases hro : ver.lowerRodataVaddr <;>
    simp only [hg, hro, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.cons_append,
      List.nil_append, List.append_assoc, CodeBuf.emitArm64Words, emitWords_append, tableFill_emitted _ ver cfg hg] <;>
    (generalize tableFillWords ver = ws;
     simp only [emitArm64Word_size, emitArm64Words_size, Nat.add_assoc, Nat.add_sub_add_left, Nat.reduceAdd,
       Nat.reduceSub, Nat.reduceDiv];
     rw [show (472 + (4 * ws.length + 8) - 36) / 4 = 111 + ws.length by omega];
     rfl)

theorem storeWords_emitted (b : CodeBuf) (ver : Version) (cfg : AgaveConfig) (hg : cfg.enableStackFrameGaps = false) :
    emitSlowMemHelperToBuf b ver cfg true = b.emitArm64Words (storeHelperWords ver) := by
  unfold emitSlowMemHelperToBuf storeHelperWords storeEnterWords guardWords storeLookupWords probeWords storeTableWords storeSearchWords storeEntryWords storeMissWords
    storeLeaveWords cowWords cowHeadWords saveWords restoreWords cowTailWords tailWords
  simp only [hg, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_true, List.cons_append, List.nil_append, List.append_assoc, CodeBuf.emitArm64Words,
    emitWords_append, tableFill_emitted _ ver cfg hg]
  generalize tableFillWords ver = ws
  simp only [emitArm64Word_size, emitArm64Words_size, Nat.add_assoc, Nat.add_sub_add_left, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv]
  rw [show (460 + (4 * ws.length + 8) - 36) / 4 = 108 + ws.length by omega]
  rfl

/-! ## In the program -/

section
variable {ir : PackedIrProg} {plan : MachPlan} (F : Fits ir plan) {base : BitVec 64} {s : ArmState}
include F

omit F in
theorem Fits.helperAt {k : UInt32} {w : Bool} {ws : List (BitVec 32)} (h : AtWordOf ir plan (fidWord ir plan k) (fun b => (b.emitArm64Words (fastWords w)).emitArm64Words ws))
    (hl : CodeBuf.LoadedArm64 s base (image ir plan)) : HelperAt w base (fidWord ir plan k) s ws := by
  obtain ⟨b, w1, z, x⟩ := h
  have x1 := (Arm64Call.emitWords_ext _ ws).trans x
  refine .inr ⟨Arm64Call.hasWords_emitted hl _ w1 z x1, ?_⟩
  refine Arm64Call.hasWords_emitted hl _ (Arm64Call.emitWords_wf w1 _) ?_ x
  rw [emitArm64Words_size, z, fastWords_length]; omega

/-- **The load helper is where slow loads call it.** -/
theorem Fits.loadHelper (hg : plan.cfg.enableStackFrameGaps = false) (hl : CodeBuf.LoadedArm64 s base (image ir plan)) :
    HelperAt false base (fidWord ir plan 8) s (lazyLoadHelperWords plan.version) := by
  refine Fits.helperAt ?_ hl
  obtain ⟨b, w, z, x⟩ := F.load.word F
  exact ⟨b, w, z, by
    show CodeBufExtends ((b.emitArm64Words (fastWords false)).emitArm64Words (lazyLoadHelperWords plan.version)) _
    rw [← fast_emitted, ← loadWords_emitted _ _ _ hg]; exact x⟩

/-- **The store helper is where slow stores call it.** -/
theorem Fits.storeHelper (hg : plan.cfg.enableStackFrameGaps = false) (hl : CodeBuf.LoadedArm64 s base (image ir plan)) :
    HelperAt true base (fidWord ir plan 9) s (storeHelperWords plan.version) := by
  refine Fits.helperAt ?_ hl
  obtain ⟨b, w, z, x⟩ := F.store.word F
  exact ⟨b, w, z, by
    show CodeBufExtends ((b.emitArm64Words (fastWords true)).emitArm64Words (storeHelperWords plan.version)) _
    rw [← fast_emitted, ← storeWords_emitted _ _ _ hg]; exact x⟩

/-- **The syscall helper is where syscall slots call it.** -/
theorem Fits.syscallHelper (hg : plan.cfg.enableStackFrameGaps = false) (h : plan.hasSyscalls = true) (hl : CodeBuf.LoadedArm64 s base (image ir plan)) :
    HasWords base (fidWord ir plan 10) s (syscallWords plan.version (fixedFrame4K plan.version plan.cfg)) := by
  obtain ⟨b, w, z, x⟩ := (F.syscall h).word F
  refine Arm64Call.hasWords_emitted hl _ w z ?_
  rw [← syscallWords_emitted _ _ _ hg]; exact x

end

#trjitt_verify_axioms loadWords_emitted
#trjitt_verify_axioms storeWords_emitted
#trjitt_verify_axioms Fits.loadHelper
#trjitt_verify_axioms Fits.storeHelper
#trjitt_verify_axioms Fits.syscallHelper

end Trjitt.Backend.Arm64Driver
