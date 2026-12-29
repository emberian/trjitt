import Trjitt.ExportsProved
import Trjitt.ElfRelocLoaderProofs

/-!
# From an ELF file to a machine return

The C export uses the flexible loader and the runtime verifier. The strict v3
profile below describes the ordered segment prefix checked by Agave and
Firedancer. The last section relates the two legacy read-only mappings.
-/

set_option autoImplicit false

namespace Trjitt.ExportsProved

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.CAbiExports Trjitt.ElfReloc
open Trjitt.Backend.TargetCfgSim

/-- The backend bound is on the relocated text. A bound on the file suffices. -/
def ElfFits (elf : ByteArray) : Prop :=
  ∀ rel, loadRelocatedElf elf = .ok rel → rel.text.size / 8 < 2 ^ 23

theorem elfFits_of_size {elf : ByteArray} (h : elf.size < 2 ^ 26) : ElfFits elf := by
  intro rel hr
  have := (loadRelocatedElf_sizes hr).1
  omega

/-- All fields of the loaded image, including the offsets and relocation count. -/
def loadedImage (r : RelocatedElf) (v : Version) : LoadedElf :=
  ⟨v, r.rodata, r.rodataVaddr, r.text, r.textVaddr, r.entryPc, r.textFileOff,
   r.rodataFileOff, r.rodataFileOff?, r.relocCount⟩

/-- Verification uses the compilation policy, including the runtime checks
    for v3 calls. The metadata-only export uses a different verifier. -/
structure ElfImage (elf : ByteArray) (arch : UInt32) where
  rel : RelocatedElf
  ver : Version
  prog : VerifiedProgram
  relocated : loadRelocatedElf elf = .ok rel
  version : Version.ofFlags rel.eFlags = some ver
  parsed : parseElf elf = .ok (loadedImage rel ver)
  verified : verifyProgramWithConfig ver rel.text rel.entryPc { textVaddr := rel.textVaddr } = .ok prog

namespace ElfImage

variable {elf : ByteArray} {arch : UInt32} (i : ElfImage elf arch)

abbrev loaded := loadedImage i.rel i.ver

def checked (hfit : ElfFits elf) : Text :=
  ⟨i.ver, { textVaddr := i.rel.textVaddr }, i.rel.text, i.rel.entryPc, i.prog, i.verified,
    ⟨rfl, by change 0 < (64 : Nat); decide, by change 64 < (2 : Nat) ^ 31; decide,
      by change 4096 < (2 : Nat) ^ 31; decide⟩, hfit i.rel i.relocated⟩

/-- The image a pipeline makes of the relocated text. -/
abbrev artifact (o : OptPreset := .full) : CompiledArtifact :=
  let ir := o.pass.run (liftVerifiedProgramWithRaw i.prog i.loaded.text)
  compileFor arch #[] ir (planFor ir)

/-- The whole result, so the bytes passed to the host are tied to the same
    relocation and entry point as the interpreter. -/
def Returned : Prop :=
  compileElfCAbi elf arch =
    (#[0, versionToUInt64 i.ver, i.loaded.entryPc.toUInt64,
       if i.ver.lowerRodataVaddr then 0 else i.loaded.rodataVaddr,
       (FrameUse.frameUse i.ver i.loaded.text).toUInt64], i.artifact.code, i.loaded.rodata) ∧
  i.artifact.code.size ≠ 0

/-- The same of `trjitt_cabi_compile_elf_preset_workers`, the export that `ffi/lean_svm_jit_cabi.c` calls for an ELF, with the
    pipeline and the number of threads the host chose. -/
def ReturnedBy (workers : UInt32) (o : OptPreset) : Prop :=
  compileElfCAbiPresetWorkers workers o elf arch =
    (#[0, versionToUInt64 i.ver, i.loaded.entryPc.toUInt64,
       if i.ver.lowerRodataVaddr then 0 else i.loaded.rodataVaddr,
       (FrameUse.frameUse i.ver i.loaded.text).toUInt64], (i.artifact o).code, i.loaded.rodata) ∧
  (i.artifact o).code.size ≠ 0

end ElfImage

variable {elf : ByteArray} {arch : UInt32}

/-- The number of threads does not show in what the ELF export returns. -/
theorem compileElfCAbiPresetWorkers_eq (workers : UInt32) (o : OptPreset) (elf : ByteArray) (arch : UInt32) :
    compileElfCAbiPresetWorkers workers o elf arch = compileElfCAbiPreset o elf arch := by
  unfold compileElfCAbiPresetWorkers compileElfParallel
  split
  · rfl
  · rw [verifyAndCompilePackedWithWorkers_eq, ← verifyAndCompilePackedFast_eq]; rfl

/-- **The ELF export the host calls**, for either pipeline and any number of threads: invert every failure branch. The last
    one is the test of the image itself, so status 0 says that `rejectImage` let the bytes through. -/
theorem elf_export_tested {workers : UInt32} {o : OptPreset} (hok : (compileElfCAbiPresetWorkers workers o elf arch).1[0]! = 0) :
    ∃ i : ElfImage elf arch, i.ReturnedBy workers o ∧ rejectImage arch (i.artifact o).code = false := by
  rw [compileElfCAbiPresetWorkers_eq] at hok
  generalize hr : compileElfCAbiPreset o elf arch = result at hok
  have he := hr
  -- Reduce the private compileElfUsing up to the first match.
  conv at he => lhs; whnf
  cases hl : loadRelocatedElf elf with
  | error msg =>
    rw [hl] at he
    rw [← he] at hok
    have hn : (elfErrorMsgToCode msg).toUInt64 ≠ 0 := by
      unfold elfErrorMsgToCode
      repeat' first | decide | split
    exact absurd hok hn
  | ok rel =>
    simp only [hl] at he
    cases hv : Version.ofFlags rel.eFlags with
    | none =>
      rw [hv] at he
      rw [← he] at hok
      exact absurd (show (-2 : Int64).toUInt64 = 0 from hok) (by decide)
    | some ver =>
      simp only [hv, verifyAndCompilePackedFast_eq, verifyAndCompilePackedWithPreset_eq] at he
      cases hp : verifyProgramWithConfig ver rel.text rel.entryPc { textVaddr := rel.textVaddr } with
      | error e =>
        simp only [imageOf, FastFrontend.verifyAndLiftPacked, hp, Functor.map, Except.map,
          bind, Except.bind] at he
        rw [← he] at hok
        exact absurd hok (verifyErrorToCode_ne_zero e)
      | ok prog =>
        rw [imageOf_of_verified hp] at he
        dsimp only at he
        have parsed : parseElf elf = .ok (loadedImage rel ver) := by
          simp only [parseElf, hl, hv]
          rfl
        let i : ElfImage elf arch := ⟨rel, ver, prog, hl, hv, parsed, hp⟩
        split at he
        · rw [← he] at hok
          exact absurd (show (-7 : Int64).toUInt64 = 0 from hok) (by decide)
        · rename_i hn
          change ¬ rejectImage arch (i.artifact o).code = true at hn
          have ht : rejectImage arch (i.artifact o).code = false := Bool.eq_false_iff.mpr hn
          exact ⟨i, ⟨(compileElfCAbiPresetWorkers_eq workers o elf arch).trans (hr.trans he.symm), (rejectImage_false ht).1⟩, ht⟩

/-- The same without the test. -/
theorem elf_export_workers {workers : UInt32} {o : OptPreset} (hok : (compileElfCAbiPresetWorkers workers o elf arch).1[0]! = 0) :
    ∃ i : ElfImage elf arch, i.ReturnedBy workers o := by
  obtain ⟨i, hi, -⟩ := elf_export_tested hok
  exact ⟨i, hi⟩

/-- **An x86-64 image the ELF export returns has room for every displacement.** No premise but status 0: the caller owes no
    size test of its own. -/
theorem elf_export_workers_x64_size {workers : UInt32} {o : OptPreset}
    (hok : (compileElfCAbiPresetWorkers workers o elf 2).1[0]! = 0) :
    let b := (compileElfCAbiPresetWorkers workers o elf 2).2.1
    b.size ≠ 0 ∧ 3 * b.size < 2 ^ 31 := by
  obtain ⟨i, hi, ht⟩ := elf_export_tested hok
  dsimp only
  rw [hi.1]
  exact ⟨hi.2, (rejectImage_false ht).2 rfl⟩

/-- The same of the full pipeline on one thread. -/
theorem elf_export_x64_size (hok : (compileElfCAbi elf 2).1[0]! = 0) :
    let b := (compileElfCAbi elf 2).2.1
    b.size ≠ 0 ∧ 3 * b.size < 2 ^ 31 := by
  have h := elf_export_workers_x64_size (workers := 1) (o := .full) (elf := elf)
    (by rw [compileElfCAbiPresetWorkers_eq]; exact hok)
  rw [compileElfCAbiPresetWorkers_eq] at h
  exact h

/-- The full pipeline on one thread. -/
theorem elf_export (hok : (compileElfCAbi elf arch).1[0]! = 0) :
    ∃ i : ElfImage elf arch, i.Returned := by
  obtain ⟨i, h1, h2⟩ := elf_export_workers (workers := 1) (o := .full) (elf := elf) (arch := arch)
    (by rw [compileElfCAbiPresetWorkers_eq]; exact hok)
  exact ⟨i, (compileElfCAbiPresetWorkers_eq 1 .full elf arch).symm.trans h1, h2⟩

/-- A successful x86-64 ELF export and its machine return under the backend host contract. The export tested the size of
    the image (`elf_export_x64_size`). -/
theorem elf_export_x64_ends (hfit : ElfFits elf) (hok : (compileElfCAbi elf 2).1[0]! = 0)
    : ∃ i : ElfImage elf 2, i.Returned ∧
    ∀ {s : X64AdequacyBundle.Site} {sys : SyscallHandler} (_ : TargetSyscallWf sys)
    (host : X64AdequacyBundle.Host s i.artifact i.ver (i.checked hfit).cfg sys)
    {fuel : Nat} {vm vmF : VmState} {code : ExitCode} {m : X64AdequacyBundle.HostedState}
    (_ : (i.checked hfit).Starts vm) (_ : X64AdequacyBundle.Entered host vm m)
    (_ : Sbpf.runFuel i.prog sys fuel vm = .halt code vmF),
    (∃ k m', 1 ≤ k ∧ StepN host.machine k m m' ∧ X64Adequacy.atCleanReturn s.abi m'.1.1 ∧
      Reads (X64Adequacy.readExitCode s.abi m'.1.1) (X64Adequacy.readRemCu s.abi m'.1.1) (X64Adequacy.readHaltPc s.abi m'.1.1)
        (X64Adequacy.readRetR0 s.abi m'.1.1) code vmF ∧
      (code = .ok → SyscallsMetered sys → X64ProgramMem.HostReads s.abi vmF.mem m'.1.1 ∧ m'.2 = .of vmF) ∧
      (code = .outOfCompute → SyscallsMetered sys → m'.2 = .of vmF ∨ ∃ v,
        packedSemantics.runFuel ((i.checked hfit).ir .full) sys fuel vm = .halt .outOfCompute v ∧
        X64HostOracle.HostSide.of v = .of vmF ∧ X64Safe.CallTrace host.machine ((i.checked hfit).ir .full) sys vm m m' v)) ∨
    (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0) := by
  obtain ⟨i, hi⟩ := elf_export hok
  refine ⟨i, hi, ?_⟩
  intro s sys hsys host fuel vm vmF code m hvm hm hrun
  have hcode := (elf_export_x64_size hok).2
  rw [hi.1] at hcode
  exact image_x64_ends (i.checked hfit) .full (order := #[]) hcode hsys host hvm hm hrun

/-- A successful ARM64 ELF export and its machine return under the backend host contract. -/
theorem elf_export_arm64_ends (hfit : ElfFits elf) (hok : (compileElfCAbi elf 1).1[0]! = 0)
    : ∃ i : ElfImage elf 1, i.Returned ∧
    ∀ {s : Arm64AdequacyBundle.Arm64Site}
    {sys : SyscallHandler} (_ : TargetSyscallWf sys)
    (host : Arm64AdequacyBundle.Arm64Host s i.artifact i.ver (i.checked hfit).cfg sys)
    {fuel : Nat} {vm vmF : VmState} {code : ExitCode} {m : Arm64AdequacyBundle.ArmHostedState}
    (_ : (i.checked hfit).Starts vm) (_ : Arm64AdequacyBundle.Entered host vm m)
    (_ : Sbpf.runFuel i.prog sys fuel vm = .halt code vmF),
    (∃ k m', 1 ≤ k ∧ StepN host.machine k m m' ∧ Arm64AdequacyBundle.atCleanReturn s m' ∧
      Reads (Arm64AdequacyBundle.readExitCode s m') (Arm64AdequacyBundle.readRemCu s m') (Arm64AdequacyBundle.readHaltPc s m')
        (Arm64AdequacyBundle.readRetR0 s m') code vmF ∧
      (code = .ok → SyscallsMetered sys → Arm64ProgramSim.HostReads host.env vmF.mem m'.1 ∧ m'.2 = .of vmF)) ∨
    (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0) := by
  obtain ⟨i, hi⟩ := elf_export hok
  refine ⟨i, hi, ?_⟩
  intro s sys hsys host fuel vm vmF code m hvm hm hrun
  exact image_arm64_ends (i.checked hfit) .full (order := #[]) hi.2 hsys host hvm hm hrun

#trjitt_verify_axioms elfFits_of_size
#trjitt_verify_axioms compileElfCAbiPresetWorkers_eq
#trjitt_verify_axioms elf_export_tested
#trjitt_verify_axioms elf_export_workers
#trjitt_verify_axioms elf_export_workers_x64_size
#trjitt_verify_axioms elf_export_x64_size
#trjitt_verify_axioms elf_export
#trjitt_verify_axioms elf_export_x64_ends
#trjitt_verify_axioms elf_export_arm64_ends

end Trjitt.ExportsProved

namespace Trjitt.ElfReloc

open Elf64Spec

/-! ## Strict v3

Agave's `load_with_strict_parser` zips the table with the remaining expected
headers. Firedancer's `fd_sbpf_elf_peek_strict` uses the same bounded loop.
The **whole** table counts towards the initial file offset, even when only
one or two headers are inspected. Neither checks e_type, section fields or
p_align. The version dispatch is included here (`e_flags = 3`).
-/

namespace StrictV3

def tableEnd (b : ByteArray) := 64 + ePhnum b * 56
def ph (i : Nat) := 64 + i * 56
def flags (b : ByteArray) (i : Nat) := readU32LE b (ph i + 4)
def off (b : ByteArray) (i : Nat) := (readU64LE b (ph i + 8)).toNat
def len (b : ByteArray) (i : Nat) := (readU64LE b (ph i + 32)).toNat
def segment (b : ByteArray) (i : Nat) := b.extract (off b i) (off b i + len b i)
def textIndex (b : ByteArray) : Nat := if flags b 0 = 4 then 1 else 0

def Header (b : ByteArray) : Prop :=
  (b.get! 0 = 0x7f ∧ b.get! 1 = 0x45 ∧ b.get! 2 = 0x4c ∧ b.get! 3 = 0x46) ∧
  b.get! 4 = 2 ∧ b.get! 5 = 1 ∧ b.get! 6 = 1 ∧ eOsabi b = 0 ∧ readU64LE b 8 = 0 ∧
  eMachine b = 247 ∧ readU32LE b 20 = 1 ∧ eFlags b = 3 ∧ ePhoff b = 64 ∧
  readU16LE b 52 = 64 ∧ ePhentsize b = 56 ∧ 0 < ePhnum b ∧ tableEnd b ≤ b.size

instance (b : ByteArray) : Decidable (Header b) := by unfold Header; infer_instance

/-- A single PT_LOAD at the expected file position, with exact permissions
    and identical physical and virtual addresses. -/
def Load (b : ByteArray) (i pos : Nat) (perm : UInt32) (addr : UInt64) : Prop :=
  readU32LE b (ph i) = 1 ∧ flags b i = perm ∧ off b i = pos ∧
  off b i < b.size ∧ off b i % 8 = 0 ∧ readU64LE b (ph i + 16) = addr ∧
  readU64LE b (ph i + 24) = addr ∧ len b i = (readU64LE b (ph i + 40)).toNat ∧
  off b i + len b i ≤ b.size ∧ len b i % 8 = 0 ∧ len b i < 2 ^ 32

instance (b : ByteArray) (i pos : Nat) (perm : UInt32) (addr : UInt64) :
    Decidable (Load b i pos perm addr) := by unfold Load; infer_instance

/-- The last byte of the first instruction must lie in bytecode. Both
    endpoints are slot aligned, so this is equivalent to entry containment.
    Overflowing entries cannot reach the bytecode region. -/
def Entry (b : ByteArray) (i : Nat) : Prop :=
  (eEntry b).toNat % 8 = 0 ∧ 0x100000000 ≤ (eEntry b).toNat + 7 ∧
  (eEntry b).toNat + 7 < 0x100000000 + len b i

instance (b : ByteArray) (i : Nat) : Decidable (Entry b i) := by unfold Entry; infer_instance

def Ordered (b : ByteArray) : Prop :=
  (if flags b 0 = 4 then
    Load b 0 (tableEnd b) 4 0 ∧ Load b 1 (tableEnd b + len b 0) 1 0x100000000
   else Load b 0 (tableEnd b) 1 0x100000000) ∧ Entry b (textIndex b)

instance (b : ByteArray) : Decidable (Ordered b) := by
  unfold Ordered
  split <;> infer_instance

/-- Direct slicing, without relocation, section processing or a table scan. -/
def image (b : ByteArray) : RelocatedElf :=
  let i := textIndex b
  { eFlags := 3
    rodata := if i = 1 then segment b 0 else ByteArray.empty
    rodataVaddr := 0
    text := segment b i
    textVaddr := 0x100000000
    entryPc := ((eEntry b).toNat - 0x100000000) / 8
    textFileOff := off b i
    rodataFileOff := if i = 1 then off b 0 else 0
    rodataFileOff? := if i = 1 then some (off b 0) else none }

end StrictV3

open StrictV3

/-- Exact strict v3 acceptance profile, allowing unused trailing headers. -/
def StrictV3ElfSpec (b : ByteArray) : Prop :=
  64 ≤ b.size ∧ Header b ∧ textIndex b < ePhnum b ∧ Ordered b

/-- Guard each read by the extent of the file header, table and required
    prefix, respectively. In particular, a sole PF_R header is invalid. -/
def loadStrictV3 (b : ByteArray) : Except String RelocatedElf :=
  if 64 ≤ b.size then
    if Header b then
      if textIndex b < ePhnum b then
        if Ordered b then .ok (image b) else .error "invalid v3 PT_LOAD or entry"
      else .error "missing v3 bytecode header"
    else .error "invalid v3 ELF header"
  else .error "ELF header < 64 bytes"

theorem loadStrictV3_ok_iff {b : ByteArray} {r : RelocatedElf} :
    loadStrictV3 b = .ok r ↔ StrictV3ElfSpec b ∧ r = image b := by
  unfold loadStrictV3 StrictV3ElfSpec
  repeat' split
  all_goals simp_all [eq_comm, and_assoc] <;> omega

/-- The flexible loader scans beyond the reference prefix. PT_NULL and all
    other non-PT_LOAD headers are harmless, even with arbitrary payloads. -/
def NoExtraLoads (b : ByteArray) : Prop :=
  ∀ j, textIndex b < j → j < ePhnum b → readU32LE b (ph j) ≠ 1

namespace StrictV3

private theorem scan_tail (b : ByteArray) (n i : Nat)
    (h : ∀ j, i ≤ j → j < i + n → readU32LE b (ph j) ≠ 1)
    (t : ByteArray) (toff : Nat) (r : ByteArray) (roff cnt : Nat) :
    loadRelocatedElf.readSegments b 64 56 n i t 0x100000000 0x100000000 toff r 0 0 roff cnt true =
      .ok (t, 0x100000000, 0x100000000, toff, r, 0, 0, roff, cnt, true) := by
  induction n generalizing i with
  | zero => rw [loadRelocatedElf.readSegments]; rfl
  | succ n ih =>
    have hn : readU32LE b (64 + i * 56) ≠ 1 := h i (by omega) (by omega)
    rw [loadRelocatedElf.readSegments]
    simp only [beq_iff_eq, hn, ↓reduceIte]
    exact ih (i + 1) (fun j hj hj' => h j (by omega) (by omega))

private theorem scan_text (b : ByteArray) (n i pos : Nat)
    (hx : Load b i pos 1 0x100000000)
    (h : ∀ j, i < j → j < i + (n + 1) → readU32LE b (ph j) ≠ 1)
    (r : ByteArray) (roff cnt : Nat) :
    loadRelocatedElf.readSegments b 64 56 (n + 1) i ByteArray.empty 0x100000000 0 0 r 0 0 roff cnt false =
      .ok (segment b i, 0x100000000, 0x100000000, off b i, r, 0, 0, roff, cnt, true) := by
  obtain ⟨ht, hf, -, -, -, hv, -, -, hb, -⟩ := hx
  unfold flags at hf
  unfold off len at hb
  unfold ph at ht hf hv hb
  rw [loadRelocatedElf.readSegments]
  simp only [ht, hf, hv, Nat.not_lt.mpr hb, beq_self_eq_true, ↓reduceIte]
  exact scan_tail b n (i + 1) (fun j hj hj' => h j (by omega) (by omega)) _ _ _ _ _

private theorem scan (b : ByteArray) (hn : textIndex b < ePhnum b) (ho : Ordered b)
    (htail : NoExtraLoads b) :
    loadRelocatedElf.readSegments b 64 56 (ePhnum b) 0 ByteArray.empty 0x100000000 0 0
      ByteArray.empty 0 0 0 0 false =
      .ok ((image b).text, 0x100000000, 0x100000000, (image b).textFileOff, (image b).rodata,
        0, 0, (image b).rodataFileOff, textIndex b, true) := by
  unfold NoExtraLoads at htail
  obtain ⟨ho, -⟩ := ho
  by_cases first : flags b 0 = 4
  · simp only [image, textIndex, first, ↓reduceIte] at hn ho htail ⊢
    obtain ⟨⟨ht, hf, -, -, -, hv, -, -, hb, -⟩, hx⟩ := ho
    obtain ⟨n, he⟩ : ∃ n, ePhnum b = n + 1 + 1 := ⟨ePhnum b - 2, by omega⟩
    unfold flags at hf
    unfold off len at hb
    unfold ph at ht hf hv hb
    rw [he, loadRelocatedElf.readSegments]
    simp only [ht, hf, hv, Nat.not_lt.mpr hb, beq_self_eq_true, ↓reduceIte]
    exact scan_text b n 1 _ hx (fun j hj hj' => htail j hj (by omega)) _ _ _
  · simp only [image, textIndex, first, ↓reduceIte] at hn ho htail ⊢
    obtain ⟨n, he⟩ : ∃ n, ePhnum b = n + 1 := ⟨ePhnum b - 1, by omega⟩
    rw [he]
    exact scan_text b n 0 _ ho (fun j hj hj' => htail j hj (by omega)) _ _ _

private theorem text_bounds {b : ByteArray} (ho : Ordered b) :
    (image b).text.size = len b (textIndex b) ∧ (image b).text.size % 8 = 0 := by
  obtain ⟨ho, -⟩ := ho
  have hx : ∃ p, Load b (textIndex b) p 1 0x100000000 := by
    unfold textIndex
    split <;> rename_i h
    · exact ⟨_, ((ite_eq_left h).mp ho).2⟩
    · exact ⟨_, (ite_eq_right h).mp ho⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, hb, ha, _⟩ := hx
  simp only [image, segment, ByteArray.size_extract]
  omega

private theorem consume {α β : Type} {x : Except String α} {a : α} {f : α → Except String β}
    (h : x = .ok a) : (x >>= f) = f a := by rw [h]; rfl

end StrictV3

/-- With no further PT_LOAD, the independent ordered reader and the
    flexible ELF loader agree on every field of the relocated result. -/
theorem StrictV3ElfSpec.relocated {b : ByteArray} (h : StrictV3ElfSpec b) (tail : NoExtraLoads b) :
    loadRelocatedElf b = .ok (image b) := by
  obtain ⟨sz, ⟨mag, cl, le, -, -, -, mach, -, ver, pho, -, ent, -, extent⟩, hn, ho⟩ := h
  have hdr : HeaderOk b := ⟨sz, mag, cl, le, .inl mach, by rw [ver]; exact UInt32.le_refl _⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := headerOk_guards hdr
  have gs : ¬ SectionPath b := fun hs => hs.1 ver
  have gt : ¬ (decide (ePhentsize b < 56) || decide (ePhoff b + ePhnum b * ePhentsize b > b.size)) = true := by
    simp [ent, pho, Nat.not_lt.mpr (show 64 + ePhnum b * 56 ≤ b.size from extent)]
  have scanOk := scan b hn ho tail
  rw [← pho, ← ent] at scanOk
  have hv : readU32LE b 48 = 3 := ver
  have hro : (if readU32LE b 48 == 3 then (0 : UInt64) else 0x100000000) = 0 := by simp [hv]
  obtain ⟨hsize, ha⟩ := text_bounds ho
  obtain ⟨hal, hlo, hhi⟩ := ho.2
  have ge : 0x100000000 ≤ (eEntry b).toNat := by omega
  have pc : ((eEntry b).toNat - 0x100000000) % 8 = 0 := by omega
  have lt : (eEntry b).toNat - 0x100000000 < (image b).text.size := by omega
  unfold loadRelocatedElf
  refine (guard_pass g1).trans ?_
  refine (guard_pass g2).trans ?_
  refine (guard_pass g3).trans ?_
  refine (guard_pass g4).trans ?_
  refine (guard_pass g5).trans ?_
  refine (ite_eq_right (fun hc => gs ((sectionPath_iff b).mp hc))).trans ?_
  refine (guard_pass gt).trans ?_
  rw [hro]
  refine (consume scanOk).trans ?_
  change 0x100000000 ≤ (readU64LE b 24).toNat at ge
  unfold eEntry at pc lt
  simp only [hv, beq_self_eq_true, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
    bind, Except.bind, pure, Except.pure, bne_self_eq_false, Bool.and_false, Bool.and_true,
    UInt64.reduceToNat, Nat.not_lt.mpr ge, decide_eq_false, ge, ha, pc, Nat.not_le.mpr lt,
    Bool.or_false, Bool.false_and, Bool.true_or, beq_iff_eq]
  by_cases hi : textIndex b = 1 <;> simp [image, eEntry, hi]

theorem loadStrictV3_agrees {b : ByteArray} (h : StrictV3ElfSpec b) (tail : NoExtraLoads b) :
    loadStrictV3 b = .ok (image b) ∧ loadRelocatedElf b = .ok (image b) :=
  ⟨loadStrictV3_ok_iff.mpr ⟨h, rfl⟩, h.relocated tail⟩

/-- A 184-byte file with one executable slot. The second header is a
    PT_LOAD starting at offset 185. The strict prefix ends after header
    zero, but the flexible scan rejects the out-of-bounds second segment. -/
private def extraLoadExample : ByteArray := ⟨#[
  127,69,76,70,2,1,1,0, 0,0,0,0,0,0,0,0,
  3,0,247,0,1,0,0,0,    0,0,0,0,1,0,0,0,
  64,0,0,0,0,0,0,0,     0,0,0,0,0,0,0,0,
  3,0,0,0,64,0,56,0,    2,0,0,0,0,0,0,0,
  -- PF_X, file offset 176, VM start 2^32, one slot.
  1,0,0,0,1,0,0,0,      176,0,0,0,0,0,0,0,
  0,0,0,0,1,0,0,0,      0,0,0,0,1,0,0,0,
  8,0,0,0,0,0,0,0,      8,0,0,0,0,0,0,0,
  8,0,0,0,0,0,0,0,
  -- Trailing PT_LOAD.
  1,0,0,0,4,0,0,0,      185,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,      0,0,0,0,0,0,0,0,
  8,0,0,0,0,0,0,0,      8,0,0,0,0,0,0,0,
  8,0,0,0,0,0,0,0,
  149,0,0,0,0,0,0,0]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem strictV3_extra_load :
    ∃ b, StrictV3ElfSpec b ∧ loadStrictV3 b = .ok (image b) ∧
      loadRelocatedElf b = .error "PT_LOAD out of bounds" := by
  have hs : loadStrictV3 extraLoadExample = .ok (image extraLoadExample) := by rfl
  exact ⟨extraLoadExample, (loadStrictV3_ok_iff.mp hs).1, hs, rfl⟩

#trjitt_verify_axioms strictV3_extra_load
#trjitt_verify_axioms loadStrictV3_ok_iff
#trjitt_verify_axioms loadStrictV3_agrees

end Trjitt.ElfReloc

namespace Trjitt.ExportsProved

open Trjitt.ElfReloc Trjitt.Sbpf

/-- Specialize either machine theorem's witness to a strict v3 file. -/
theorem ElfImage.strictV3 {b : ByteArray} {arch : UInt32} (i : ElfImage b arch)
    (hs : StrictV3ElfSpec b) (tail : NoExtraLoads b) :
    i.loaded = loadedImage (StrictV3.image b) .v3 ∧
    verifyProgramWithConfig .v3 (StrictV3.image b).text (StrictV3.image b).entryPc
      { textVaddr := 0x100000000 } = .ok i.prog := by
  have hr := Except.ok.inj (i.relocated.symm.trans (hs.relocated tail))
  have hv := i.version
  rw [hr] at hv
  have v : i.ver = .v3 := (Option.some.inj (show some .v3 = some i.ver from hv)).symm
  have hp := i.verified
  rw [hr, v] at hp
  exact ⟨by unfold loaded; rw [hr, v], hp⟩

#trjitt_verify_axioms ElfImage.strictV3

end Trjitt.ExportsProved

namespace Trjitt.ElfReloc

open Trjitt.Sbpf
open Trjitt.Backend.X64StoreFaultGuest (Within offsetOf_eq_some_iff offsetOf_eq_none_iff)
open Trjitt.Backend.Arm64SlowMem (readRegionBytes_congr)
open Trjitt.Analysis (mapVm)

/-! ## Legacy rodata

The base is a parameter. Legacy region 1 starts at 2^32, while v3 maps
rodata at zero. All endpoint arithmetic below is in Nat. `lowestAddr` is
relative to the region start, never an absolute guest address.
-/

inductive RodataLayout where
  | compact
  | regionStart
  deriving DecidableEq, Repr

/-- For a validated span, prepend the bytes below the first mapped section. -/
def toRegionStartRodata (lowestAddr : Nat) (compact : ByteArray) : ByteArray :=
  (List.replicate lowestAddr (0 : UInt8)).toByteArray ++ compact

@[simp] theorem toRegionStartRodata_size (lo : Nat) (d : ByteArray) :
    (toRegionStartRodata lo d).size = lo + d.size := by
  simp [toRegionStartRodata]

theorem toRegionStartRodata_zero (lo : Nat) (d : ByteArray) {j : Nat} (hj : j < lo) :
    (toRegionStartRodata lo d).get! j = 0 := by
  rw [get!_eq_getElem!, getElem!_pos _ _ (by simp; omega)]
  unfold toRegionStartRodata
  rw [ByteArray.getElem_append_left (by simpa using hj), List.getElem_toByteArray,
    List.getElem_replicate]

theorem toRegionStartRodata_byte (lo : Nat) (d : ByteArray) {j : Nat} (hj : j < d.size) :
    (toRegionStartRodata lo d).get! (lo + j) = d.get! j := by
  rw [get!_eq_getElem!, get!_eq_getElem!, getElem!_pos _ _ (by simp [hj]), getElem!_pos d j hj]
  unfold toRegionStartRodata
  rw [ByteArray.getElem_append_right (by simp)]
  simp

namespace RodataLayout

def gap (base : UInt64) (r : MemRegion) : Nat := r.vaddr.toNat - base.toNat

/-- `r` is the compact rodata region. -/
def region (layout : RodataLayout) (base : UInt64) (r : MemRegion) : MemRegion :=
  match layout with
  | .compact => r
  | .regionStart => ⟨base, toRegionStartRodata (gap base r) r.data, false⟩

def regionBase (e : LoadedElf) : UInt64 :=
  if e.version.lowerRodataVaddr then 0 else 0x100000000

/-- The loader's rodata address is already absolute. As with toRegionStartRodata,
    validate the span before allocating the prefixed image. -/
def ofElf (layout : RodataLayout) (e : LoadedElf) : MemRegion :=
  layout.region (regionBase e) ⟨e.rodataVaddr, e.rodata, false⟩

/-- This is the expression in tests/TokenCertificate.lean, including the
    subtraction of the region-1 base. No assumption on the data bytes. -/
theorem tokenCertificate_image (e : LoadedElf) (hv : e.version = .v0) :
    (ofElf .regionStart e).data =
      (List.replicate (e.rodataVaddr.toNat - 0x100000000) (0 : UInt8)).toByteArray ++ e.rodata := by
  unfold ofElf regionBase
  rw [hv]
  rfl

theorem tokenCertificate_288 (e : LoadedElf) (hv : e.version = .v0)
    (haddr : e.rodataVaddr.toNat = 0x100000000 + 288) :
    (ofElf .regionStart e).data = toRegionStartRodata 288 e.rodata := by
  rw [tokenCertificate_image e hv, haddr]
  rfl

variable {base : UInt64} {r : MemRegion} {a n : UInt64}

/-- Exact readable intervals, including full-width containment at the top. -/
theorem readable_iff (layout : RodataLayout) (hb : base ≤ r.vaddr) (a n : UInt64) :
    (∃ o, (layout.region base r).offsetOf a n = some o) ↔
    (match layout with | .compact => r.vaddr.toNat | .regionStart => base.toNat) ≤ a.toNat ∧
      a.toNat + n.toNat ≤ r.vaddr.toNat + r.data.size := by
  have h := UInt64.le_iff_toNat_le.mp hb
  constructor
  · rintro ⟨o, ho⟩
    have hw := (offsetOf_eq_some_iff.mp ho).1
    cases layout <;> simp only [Within, region, toRegionStartRodata_size, gap] at hw ⊢ <;> omega
  · intro hw
    refine ⟨_, offsetOf_eq_some_iff.mpr ⟨?_, rfl⟩⟩
    cases layout <;> simp only [Within, region, toRegionStartRodata_size, gap] at hw ⊢ <;> omega

/-- Exactly the extra starts served by region-start rodata. This includes a
    read that starts in the prefix and continues into the compact image. -/
def PrefixOnly (base : UInt64) (r : MemRegion) (a n : UInt64) : Prop :=
  base.toNat ≤ a.toNat ∧ a.toNat < r.vaddr.toNat ∧
    a.toNat + n.toNat ≤ r.vaddr.toNat + r.data.size

theorem offset_shift (hb : base ≤ r.vaddr) (h : ¬ PrefixOnly base r a n) :
    (region .regionStart base r).offsetOf a n = (r.offsetOf a n).map (gap base r + ·) := by
  have hb' := UInt64.le_iff_toNat_le.mp hb
  unfold PrefixOnly at h
  cases ho : r.offsetOf a n with
  | none =>
    have hn := offsetOf_eq_none_iff.mp ho
    apply offsetOf_eq_none_iff.mpr
    simp only [Within, region, toRegionStartRodata_size, gap] at hn ⊢
    omega
  | some o =>
    obtain ⟨hw, he⟩ := offsetOf_eq_some_iff.mp ho
    apply offsetOf_eq_some_iff.mpr
    simp only [Within, region, toRegionStartRodata_size, gap] at hw ⊢
    omega

theorem read_shift (base : UInt64) {w : MemWidth} {o : Nat}
    (ho : r.offsetOf a w.bytes = some o) :
    readRegionBytes (region .regionStart base r) w (gap base r + o) = readRegionBytes r w o := by
  have ⟨⟨_, h⟩, he⟩ := offsetOf_eq_some_iff.mp ho
  apply readRegionBytes_congr
  intro j hj
  rw [Nat.add_assoc]
  exact toRegionStartRodata_byte _ _ (by omega)

def read (r : MemRegion) (w : MemWidth) (a : UInt64) : Option UInt64 :=
  (r.offsetOf a w.bytes).map (readRegionBytes r w)

/-- For an isolated rodata lookup the condition is necessary and sufficient.
    Other regions can shadow the lookup in a complete GuestMem. -/
theorem read_agrees_iff (hb : base ≤ r.vaddr) (w : MemWidth) (a : UInt64) :
    read (region .regionStart base r) w a = read (region .compact base r) w a ↔
      ¬ PrefixOnly base r a w.bytes := by
  constructor
  · intro he hp
    obtain ⟨o, ho⟩ := (readable_iff .regionStart hb a w.bytes).mpr ⟨hp.1, hp.2.2⟩
    have hn : r.offsetOf a w.bytes = none :=
      offsetOf_eq_none_iff.mpr (fun h => Nat.not_le.mpr hp.2.1 h.1)
    change read _ _ _ = read r w a at he
    rw [read, read, ho, hn] at he
    contradiction
  · intro h
    change read _ _ _ = read r w a
    rw [read, read, offset_shift hb h]
    cases ho : r.offsetOf a w.bytes with
    | none => rfl
    | some o => exact congrArg some (read_shift base ho)

theorem read_mapped (hb : base ≤ r.vaddr) (w : MemWidth) (a : UInt64)
    (lo : r.vaddr.toNat ≤ a.toNat) (hi : a.toNat + w.bytes.toNat ≤ r.vaddr.toNat + r.data.size) :
    ∃ v, read (region .compact base r) w a = some v ∧ read (region .regionStart base r) w a = some v := by
  obtain ⟨o, ho⟩ := (readable_iff .compact hb a w.bytes).mpr ⟨lo, hi⟩
  rw [(read_agrees_iff hb w a).mpr (fun hp => Nat.not_le.mpr hp.2.1 lo)]
  exact ⟨_, by rw [read, ho]; rfl, by rw [read, ho]; rfl⟩

/-- Change only the read-only mapping. Other regions keep their priority. -/
def extendMem (base : UInt64) (m : GuestMem) : GuestMem :=
  { m with rodata := region .regionStart base m.rodata }

/-- Both ordinary and gapped stacks, with arbitrary extension regions. -/
theorem load_agrees (cfg : AgaveConfig) (m : GuestMem) (w : MemWidth) (a : UInt64)
    (hb : base ≤ m.rodata.vaddr) (h : ¬ PrefixOnly base m.rodata a w.bytes) :
    (extendMem base m).loadWithCfg cfg w a = m.loadWithCfg cfg w a := by
  have hs := offset_shift hb h
  cases hg : cfg.enableStackFrameGaps with
  | false =>
    rw [Trjitt.Backend.X64StoreFaultGuest.loadWithCfg_eq hg,
        Trjitt.Backend.X64StoreFaultGuest.loadWithCfg_eq hg]
    simp only [extendMem, hs]
    cases ho : m.rodata.offsetOf a w.bytes with
    | none => rfl
    | some o => simp only [Option.map_some, read_shift base ho]
  | true =>
    simp only [GuestMem.loadWithCfg, hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte, extendMem, hs]
    cases ho : m.rodata.offsetOf a w.bytes with
    | none => rfl
    | some o =>
      have he := read_shift base ho
      unfold readRegionBytes at he
      simp only [Option.map_some, he]

/-- Stores cannot modify rodata. An extra mapping could, however, hide
    an extension region, so the same address condition suffices here. -/
theorem store_agrees (cfg : AgaveConfig) (m : GuestMem) (w : MemWidth) (a v : UInt64)
    (hb : base ≤ m.rodata.vaddr) (h : ¬ PrefixOnly base m.rodata a w.bytes) :
    (extendMem base m).storeWithCfg cfg w a v =
      (m.storeWithCfg cfg w a v).map (extendMem base) := by
  have hs := offset_shift hb h
  cases hg : cfg.enableStackFrameGaps <;>
    simp only [GuestMem.storeWithCfg, hg, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte, GuestMem.store, extendMem, hs]
  all_goals
    repeat' first | rfl | split
    all_goals simp_all [extendMem]

def extend (base : UInt64) (s : VmState) : VmState :=
  { s with mem := extendMem base s.mem }

/-- Address condition evaluated only in the compact execution. -/
def SharedAccess (base : UInt64) (s : VmState) (w : MemWidth) (reg : Reg) (off : Int16) : Prop :=
  base ≤ s.mem.rodata.vaddr ∧
    ¬ PrefixOnly base s.mem.rodata (s.getReg reg + Int64.toUInt64 (Int64.ofInt off.toInt)) w.bytes

/-- A host call may observe arbitrary fields, so require it to commute with
    the mapping change at the actual call, after charging the instruction. -/
def Compatible (base : UInt64) (sys : SyscallHandler) (s : VmState) : Insn → Prop
  | .ldx w _ src off => SharedAccess base s w src off
  | .stx w dst _ off | .stImm w dst off _ => SharedAccess base s w dst off
  | .callSyscall hash =>
    let arg := { s with pc := s.pc + 1, cu := s.cu - 1 }
    sys hash (extend base arg) = mapVm (extend base) (sys hash arg)
  | _ => True

def SafeStep (base : UInt64) (p : VerifiedProgram) (sys : SyscallHandler) (s : VmState) : Prop :=
  ¬ s.cu ≤ 0 → ¬ s.pc ≥ p.numSlots →
    ∀ insn, p.insns[s.pc]! = some insn → Compatible base sys s insn

set_option maxHeartbeats 1600000 in
theorem step_agrees (p : VerifiedProgram) (sys : SyscallHandler) (s : VmState)
    (h : SafeStep base p sys s) :
    stepInsn p sys (extend base s) = mapVm (extend base) (stepInsn p sys s) := by
  by_cases hc : s.cu ≤ 0
  · simp only [stepInsn, extend, hc, ↓reduceIte, mapVm]
  by_cases hp : s.pc ≥ p.numSlots
  · simp only [stepInsn, extend, hc, hp, ↓reduceIte, mapVm]
  cases hi : p.insns[s.pc]! with
  | none => simp only [stepInsn, extend, hc, hp, hi, ↓reduceIte, mapVm]
  | some i =>
    have ha := h hc hp i hi
    cases i <;> simp only [stepInsn, extend, hc, hp, hi, ↓reduceIte, Insn.slots]
    case ldx w dst src off =>
      obtain ⟨hb, hf⟩ := ha
      have he := load_agrees p.cfg s.mem w _ hb hf
      simp only [VmState.getReg, VmState.setReg] at he ⊢
      rw [he]
      split <;> rfl
    case stx w dst src off =>
      obtain ⟨hb, hf⟩ := ha
      have he := store_agrees p.cfg s.mem w _ (s.getReg src) hb hf
      simp only [VmState.getReg] at he ⊢
      rw [he]
      cases s.mem.storeWithCfg p.cfg w (s.regs[dst.toNat]! + Int64.toUInt64 (Int64.ofInt off.toInt))
        s.regs[src.toNat]! <;> rfl
    case stImm w dst off imm =>
      obtain ⟨hb, hf⟩ := ha
      have he := store_agrees p.cfg s.mem w _ (sext32To64 imm) hb hf
      simp only [VmState.getReg] at he ⊢
      rw [he]
      cases s.mem.storeWithCfg p.cfg w (s.regs[dst.toNat]! + Int64.toUInt64 (Int64.ofInt off.toInt))
        (sext32To64 imm) <;> rfl
    case callReg reg =>
      simp only [VmState.getReg, VmState.setReg]
      by_cases hd : s.frames.size + 1 ≥ p.cfg.maxCallDepth
      · simp only [hd, ↓reduceIte, mapVm, extend]
      simp only [hd, ↓reduceIte]
      by_cases hv : s.regs[reg.toNat]! < p.cfg.textVaddr
      · simp only [hv, ↓reduceIte, mapVm, extend]
      simp only [hv, ↓reduceIte]
      by_cases ht : (s.regs[reg.toNat]! - p.cfg.textVaddr).toNat / 8 ≥ p.numSlots <;>
        simp only [ht, ↓reduceIte, mapVm, extend]
    case callSyscall hash =>
      simp only [Compatible, extend] at ha
      rw [ha]
      cases sys hash { s with pc := s.pc + 1, cu := s.cu - 1 } <;> rfl
    all_goals
      first | rfl | simp only [VmState.getReg, VmState.setReg]
      repeat' first | rfl | split
      all_goals simp_all [mapVm, extend]

/-- Inspect addresses and host calls along just the compact trace, stopping
    on the first halt. No premise refers to a second interpreter run. -/
def SafeTrace (base : UInt64) (p : VerifiedProgram) (sys : SyscallHandler) : Nat → VmState → Prop
  | 0, _ => True
  | n + 1, s => SafeStep base p sys s ∧
    match stepInsn p sys s with
    | .cont t => SafeTrace base p sys n t
    | .halt _ _ => True

/-- Exact refinement up to changing the read-only mapping. All registers,
    frames, writable memory, CU, fault fields and return data are preserved. -/
theorem runFuel_agrees (p : VerifiedProgram) (sys : SyscallHandler) (fuel : Nat) (s : VmState)
    (h : SafeTrace base p sys fuel s) :
    runFuel p sys fuel (extend base s) = mapVm (extend base) (runFuel p sys fuel s) := by
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [SafeTrace] at h
    obtain ⟨hs, ht⟩ := h
    rw [runFuel, step_agrees p sys s hs, runFuel]
    cases he : stepInsn p sys s with
    | halt c t => rfl
    | cont t =>
      rw [he] at ht
      exact ih t ht

/-- Install either layout of a loaded ELF in a common initial VM. -/
def install (layout : RodataLayout) (e : LoadedElf) (s : VmState) : VmState :=
  { s with mem := { s.mem with rodata := layout.ofElf e } }

/-- A halted compact execution also halts with the same code and the
    corresponding final state when started with the prefixed ELF image. -/
theorem runFuel_ofElf (e : LoadedElf) (p : VerifiedProgram) (sys : SyscallHandler)
    (fuel : Nat) (s t : VmState) (code : ExitCode)
    (hs : SafeTrace (regionBase e) p sys fuel (install .compact e s))
    (hr : runFuel p sys fuel (install .compact e s) = .halt code t) :
    runFuel p sys fuel (install .regionStart e s) = .halt code (extend (regionBase e) t) := by
  have he := runFuel_agrees p sys fuel _ hs
  rw [hr] at he
  exact he

#trjitt_verify_axioms runFuel_ofElf
#trjitt_verify_axioms tokenCertificate_288
#trjitt_verify_axioms readable_iff
#trjitt_verify_axioms read_agrees_iff
#trjitt_verify_axioms read_mapped
#trjitt_verify_axioms runFuel_agrees

end RodataLayout

#trjitt_verify_axioms toRegionStartRodata_zero
#trjitt_verify_axioms toRegionStartRodata_byte

end Trjitt.ElfReloc
