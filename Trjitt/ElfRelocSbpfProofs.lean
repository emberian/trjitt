import Trjitt.Sbpf
import Trjitt.ElfRelocLoaderProofs

/-!
# `parseElf` well-formedness

Lifts `ElfReloc.loadRelocatedElf_wf` and the resource bound to `Sbpf.parseElf`, and ties the
sBPF `Version` it reports to the file's `e_flags`.
-/

namespace Trjitt.Sbpf

open Trjitt.ElfReloc Trjitt.ElfReloc.Elf64Spec

/-- The `e_flags` value of each sBPF version. -/
def Version.flags : Version → UInt32
  | .v0 => 0 | .v1 => 1 | .v2 => 2 | .v3 => 3

theorem Version.ofFlags_eq_some {f : UInt32} {v : Version} (h : Version.ofFlags f = some v) :
    f = v.flags := by
  unfold Version.ofFlags at h
  split at h <;> first | (cases h; rfl) | cases h

theorem Version.ofFlags_flags (v : Version) : Version.ofFlags v.flags = some v := by
  cases v <;> rfl

/-- **`parseElf_wf`.** A parsed image reports the version its `e_flags` names, has a text
    of whole 8-byte slots with the entry inside it, and maps no more bytes than the file has. -/
theorem parseElf_wf {elf : ByteArray} {img : LoadedElf} (h : parseElf elf = .ok img) :
    HeaderOk elf ∧ eFlags elf = img.version.flags ∧
    img.text.size % 8 = 0 ∧ img.entryPc < img.text.size / 8 ∧
    img.text.size ≤ elf.size ∧ img.rodata.size ≤ elf.size := by
  unfold parseElf at h
  cases hl : loadRelocatedElf elf with
  | error msg => rw [hl] at h; cases h
  | ok rel =>
    rw [hl] at h
    have hwf := loadRelocatedElf_wf hl
    have hsz := loadRelocatedElf_sizes hl
    cases hv : Version.ofFlags rel.eFlags with
    | none => simp [hv] at h
    | some ver =>
      simp only [hv] at h
      have himg := Except.ok.inj h
      subst himg
      exact ⟨hwf.1, by rw [← hwf.2.1]; exact Version.ofFlags_eq_some hv, hwf.2.2.2.1, hwf.2.2.2.2,
        hsz.1, hsz.2⟩

#trjitt_verify_axioms Version.ofFlags_eq_some
#trjitt_verify_axioms parseElf_wf

end Trjitt.Sbpf
