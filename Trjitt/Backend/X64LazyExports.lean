import Trjitt.ExportsProved
import Trjitt.Backend.X64LazyBlockFormProofs

/-!
# What the preparation of `Lazy` and `Compact` code returns

`trjitt_host_compile_with_registries` calls `trjitt_lazy_prepare_host` for these two modes. `lazy_prepare_export`: a status of 0 means that the
text verifies once its calls are resolved, exactly as for the other modes (`ExportsProved.registries_export`), and that the prepared program
has the verified program's version, configuration, entry, text and block starts. `trjitt_host_compile_with_config` calls
`trjitt_lazy_prepare_config`, and `lazy_prepare_config_export` says the same of the text as the host gave it. `config_modes_agree`: that is the
text `Quick` and `Full` compile through that call, so a `Tiered` handle is one program before and after it is promoted. `LazyText.blocks`: every block the emitters form from it holds
the verified instructions, and only its last one can leave it.

This is about the input of the emitters. No theorem says yet what a run of their code does.
-/

set_option autoImplicit false

namespace Trjitt.Backend.X64Lazy

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.CAbiExports
open Trjitt.ExportsProved (Text)
open Trjitt.EndToEnd (mkAgaveConfig_targetWf)

/-- `ir` is the text `T` as the lazy emitters read it. -/
structure LazyText (T : Text) (ir : PackedIrProg) : Prop where
  ver     : ir.version = T.ver
  cfg     : ir.cfg = T.cfg
  entry   : ir.entryPc = T.prog.entryPc
  slots   : ir.numSlots = T.prog.numSlots
  text    : ir.rawText = T.text
  leaders : ∀ i, i < T.prog.numSlots → ir.isLeader i = T.prog.isLeader[i]!
  source  : verify T.ver T.cfg T.text T.entry = .ok ir

theorem lazyText_of_verify (T : Text) {ir : PackedIrProg} (h : verify T.ver T.cfg T.text T.entry = .ok ir) : LazyText T ir := by
  obtain ⟨prog, hp, h1, h2, h3, h4, h5, h6⟩ := verify_sound _ _ _ _ _ h
  obtain rfl : prog = T.prog := Except.ok.inj (hp.symm.trans T.ok)
  obtain ⟨hv, -, hc, -, -⟩ := verifyProgramWithConfig_fields T.ok
  exact ⟨h1.trans hv, h2.trans hc, h3, h4, h5, h6, h⟩

/-- **The blocks the emitters form are straight**: a block that starts at an instruction visits verified instructions, ends where the emitter says,
    and none before the last is a call, a jump or an exit. -/
theorem LazyText.blocks {T : Text} {ir : PackedIrProg} (h : LazyText T ir) {pc : Nat} (hpc : pc < T.prog.numSlots)
    (hi : ∃ insn, T.prog.insns[pc]! = some insn) :
    (nextBlock ir pc).endPc = slotAfter ir pc (nextBlock ir pc).insnCount ∧ WalkOk ir T.prog pc (nextBlock ir pc).insnCount := by
  obtain ⟨prog, hp, -, hw⟩ := nextBlock_interior_linear h.source
  obtain rfl : prog = T.prog := Except.ok.inj (hp.symm.trans T.ok)
  exact hw pc hpc hi

section
variable {code : ByteArray} {startPc : UInt64} {sbpfVer : UInt32} {textVaddr : UInt64} {maxCallDepth stackFrameSize : UInt32}
  {syscallKeys funcKeysAndPcs : ByteArray}

theorem prepareLazyText_ok {ver : Version} {text : ByteArray} (hdepth : 0 < maxCallDepth.toNat) (hdepth' : maxCallDepth.toNat < 2 ^ 31)
    (hframe : stackFrameSize.toNat < 2 ^ 31) (hslots : text.size / 8 < 2 ^ 23)
    (hOk : (prepareLazyText ver text startPc textVaddr maxCallDepth stackFrameSize 0).1[0]! = 0) :
    ∃ T : Text, T.ver = ver ∧ T.cfg = mkAgaveConfig textVaddr maxCallDepth stackFrameSize 0 ∧ T.entry = startPc.toNat ∧ T.text = text ∧
      LazyText T (prepareLazyText ver text startPc textVaddr maxCallDepth stackFrameSize 0).2.1 := by
  unfold prepareLazyText at hOk ⊢
  dsimp only at hOk ⊢
  cases hl : verify ver (mkAgaveConfig textVaddr maxCallDepth stackFrameSize 0) text startPc.toNat with
  | error e => rw [hl] at hOk; exact absurd (show (verifyErrorToCode e).toUInt64 = 0 from hOk) (verifyErrorToCode_ne_zero e)
  | ok ir =>
    rw [hl] at hOk
    dsimp only at hOk ⊢
    split at hOk
    · exact absurd (show (-8 : Int64).toUInt64 = 0 from hOk) (by decide)
    · rename_i hn
      obtain ⟨prog, hp, -⟩ := verify_sound _ _ _ _ _ hl
      let T : Text := ⟨ver, _, _, _, prog, hp, mkAgaveConfig_targetWf _ _ _ hdepth hdepth' hframe, hslots⟩
      refine ⟨T, rfl, rfl, rfl, rfl, ?_⟩
      rw [ite_eq_right hn]
      exact lazyText_of_verify T hl

/-- **What a status of 0 means**: the program that `Lazy` and `Compact` compile from is the verified text. -/
theorem lazy_prepare_export (hdepth : 0 < maxCallDepth.toNat) (hdepth' : maxCallDepth.toNat < 2 ^ 31) (hframe : stackFrameSize.toNat < 2 ^ 31)
    (hslots : code.size / 8 < 2 ^ 23)
    (hOk : (prepareLazyHost code startPc sbpfVer textVaddr maxCallDepth stackFrameSize 0 syscallKeys funcKeysAndPcs).1[0]! = 0) :
    ∃ T : Text, Version.ofFlags sbpfVer = some T.ver ∧ T.cfg = mkAgaveConfig textVaddr maxCallDepth stackFrameSize 0 ∧ T.entry = startPc.toNat ∧
      T.text = Trjitt.LegacyRegistry.resolveLegacyCalls T.ver syscallKeys funcKeysAndPcs code ∧
      LazyText T (prepareLazyHost code startPc sbpfVer textVaddr maxCallDepth stackFrameSize 0 syscallKeys funcKeysAndPcs).2.1 := by
  unfold prepareLazyHost at hOk ⊢
  cases hv : Version.ofFlags sbpfVer with
  | none => rw [hv] at hOk; exact absurd (show (-2 : Int64).toUInt64 = 0 from hOk) (by decide)
  | some ver =>
    rw [hv] at hOk
    dsimp only at hOk ⊢
    obtain ⟨T, rfl, h2, h3, h4, h5⟩ := prepareLazyText_ok hdepth hdepth' hframe (by rw [Trjitt.LegacyRegistry.resolveLegacyCalls_size]; exact hslots) hOk
    exact ⟨T, rfl, h2, h3, h4, h5⟩

/-- **The same for text whose calls are resolved**: it is taken as the host gave it. -/
theorem lazy_prepare_config_export (hdepth : 0 < maxCallDepth.toNat) (hdepth' : maxCallDepth.toNat < 2 ^ 31) (hframe : stackFrameSize.toNat < 2 ^ 31)
    (hslots : code.size / 8 < 2 ^ 23)
    (hOk : (prepareLazyConfig code startPc sbpfVer textVaddr maxCallDepth stackFrameSize 0).1[0]! = 0) :
    ∃ T : Text, Version.ofFlags sbpfVer = some T.ver ∧ T.cfg = mkAgaveConfig textVaddr maxCallDepth stackFrameSize 0 ∧ T.entry = startPc.toNat ∧
      T.text = code ∧ LazyText T (prepareLazyConfig code startPc sbpfVer textVaddr maxCallDepth stackFrameSize 0).2.1 := by
  unfold prepareLazyConfig at hOk ⊢
  cases hv : Version.ofFlags sbpfVer with
  | none => rw [hv] at hOk; exact absurd (show (-2 : Int64).toUInt64 = 0 from hOk) (by decide)
  | some ver =>
    rw [hv] at hOk
    dsimp only at hOk ⊢
    obtain ⟨T, rfl, h2, h3, h4, h5⟩ := prepareLazyText_ok hdepth hdepth' hframe hslots hOk
    exact ⟨T, rfl, h2, h3, h4, h5⟩

/-- **Every mode of `trjitt_host_compile_with_config` is about one text.** When the lazy preparation answers 0, the image the same call gives under
    `Quick` or `Full`, for any number of threads and any layout hint, is the image of the text the lazy code is made from. -/
theorem config_modes_agree (hdepth : 0 < maxCallDepth.toNat) (hdepth' : maxCallDepth.toNat < 2 ^ 31) (hframe : stackFrameSize.toNat < 2 ^ 31)
    (hslots : code.size / 8 < 2 ^ 23)
    (hOk : (prepareLazyConfig code startPc sbpfVer textVaddr maxCallDepth stackFrameSize 0).1[0]! = 0) (workers : UInt32) (preset : OptPreset)
    (arch : UInt32) (order : ByteArray) :
    ∃ T : Text, LazyText T (prepareLazyConfig code startPc sbpfVer textVaddr maxCallDepth stackFrameSize 0).2.1 ∧
      ((compileCodeWithConfigCAbiPresetWorkers workers preset code startPc sbpfVer arch textVaddr maxCallDepth stackFrameSize 0 order).1 = 0 →
        verifyAndCompilePackedWithWorkers workers.toNat (orderOf order) preset T.ver T.cfg T.text T.entry arch =
          .ok (compileCodeWithConfigCAbiPresetWorkers workers preset code startPc sbpfVer arch textVaddr maxCallDepth stackFrameSize 0 order).2) := by
  obtain ⟨T, h1, h2, h3, h4, h5⟩ := lazy_prepare_config_export hdepth hdepth' hframe hslots hOk
  refine ⟨T, h5, fun h => ?_⟩
  unfold compileCodeWithConfigCAbiPresetWorkers at h ⊢
  rw [h1] at h ⊢
  dsimp only at h ⊢
  rw [← h2, ← h3, ← h4] at h ⊢
  cases hc : verifyAndCompilePackedWithWorkers workers.toNat (orderOf order) preset T.ver T.cfg T.text T.entry arch with
  | error e => rw [hc] at h; exact absurd (show (verifyErrorToCode e).toUInt64 = 0 from h) (verifyErrorToCode_ne_zero e)
  | ok bytes =>
    rw [hc] at h
    dsimp only at h ⊢
    split at h
    · exact absurd (show (-7 : Int64).toUInt64 = 0 from h) (by decide)
    · rename_i hb; rw [ite_eq_right hb]

end

/-! ## The status can be 0 -/

/-- `mov64 r0, 42; exit` -/
def smallText : ByteArray := ⟨#[0xb7, 0, 0, 0, 0x2a, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0]⟩

/-- A call of the next function in text whose calls are resolved, `v0`: `mov64 r0, 1; call +1; exit; add64 r0, 41; exit`. -/
def callText : ByteArray := ⟨#[0xb7, 0, 0, 0, 1, 0, 0, 0, 0x85, 0x10, 0, 0, 1, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0, 0x07, 0, 0, 0, 41, 0, 0, 0,
  0x95, 0, 0, 0, 0, 0, 0, 0]⟩

theorem call_prepared : (prepareLazyConfig callText 0 0 0x100000000 64 4096 0).1[0]! = 0 := by decide +kernel

/-- Looked up in empty tables it is another program: its call would be a system call. -/
theorem call_resolved_again : Trjitt.LegacyRegistry.resolveLegacyCalls .v0 .empty .empty callText ≠ callText := by decide +kernel

theorem small_prepared : (prepareLazyHost smallText 0 3 0x100000000 64 4096 0 .empty .empty).1[0]! = 0 := by decide +kernel

#trjitt_verify_axioms lazyText_of_verify
#trjitt_verify_axioms LazyText.blocks
#trjitt_verify_axioms lazy_prepare_export
#trjitt_verify_axioms lazy_prepare_config_export
#trjitt_verify_axioms config_modes_agree
#trjitt_verify_axioms small_prepared
#trjitt_verify_axioms call_prepared
#trjitt_verify_axioms call_resolved_again

end Trjitt.Backend.X64Lazy
