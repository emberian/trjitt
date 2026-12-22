import Trjitt.Backend.Arm64VerifiedTarget

/-!
# ARM64 ABI boundary for arbitrary code, context and guest state

`MovExit.entry` fixes the code, context and stack addresses and one guest state. The states
below are built for every `Arm64Arch`, every image and every `VmState`, and the halt relation is
read back through the context exactly as the C caller reads it.
-/

namespace Trjitt.Backend.Arm64Adequacy

open BitVec
open Trjitt.Sbpf
open Trjitt.Tactics.LnsymSim
open Trjitt.Tactics.FrameSpec
open Trjitt.Backend.Arm64IsaLemmas
open Trjitt.Backend.Arm64MemCallProofs

/-! ## Arrays of 64-bit words in LNSym memory -/

/-- Store `f 0 .. f (k-1)` as consecutive little-endian 64-bit words at `base`. -/
def writeWords (base : BitVec 64) (f : Nat → BitVec 64) : Nat → ArmState → ArmState
  | 0, s => s
  | k + 1, s => write_mem_bytes 8 (base + BitVec.ofNat 64 (8 * k)) (f k) (writeWords base f k s)

theorem writeWords_program (base : BitVec 64) (f : Nat → BitVec 64) (k : Nat) (s : ArmState) :
    (writeWords base f k s).program = s.program := by
  induction k with
  | zero => rfl
  | succ k ih => rw [writeWords, write_mem_bytes_program, ih]

theorem r_writeWords (fld : StateField) (base : BitVec 64) (f : Nat → BitVec 64) (k : Nat)
    (s : ArmState) : r fld (writeWords base f k s) = r fld s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [writeWords, r_of_write_mem_bytes, ih]

/-- An 8-byte store is read back by an 8-byte load at the same address. -/
theorem read8_write8_same (a v : BitVec 64) (s : ArmState) (ha : a.toNat + 8 ≤ 2 ^ 64) :
    read_mem_bytes 8 a (write_mem_bytes 8 a v s) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hj8 : j / 8 < 8 := by omega
  have hadd : (a + BitVec.ofNat 64 (j / 8)).toNat = a.toNat + j / 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, Memory.getLsbD_read_bytes (by omega),
    Memory.write_mem_bytes_eq_mem_write_bytes, Memory.getLsbD_write_bytes ha]
  have hnlt : ¬ a + BitVec.ofNat 64 (j / 8) < a := by
    rw [BitVec.lt_def, hadd]; omega
  have hnge : ¬ (a + BitVec.ofNat 64 (j / 8)).toNat ≥ a.toNat + 8 := by rw [hadd]; omega
  have hsub : (a + BitVec.ofNat 64 (j / 8) - a).toNat = j / 8 := by
    rw [BitVec.toNat_sub, hadd]; omega
  rw [ite_eq_right hnlt, ite_eq_right hnge, hsub, BitVec.getLsbD_extractLsByte]
  have h1 : j % 8 ≤ 7 := by omega
  have h2 : j / 8 * 8 + j % 8 = j := by omega
  simp [hj, h1, h2]

/-- An 8-byte store does not change an 8-byte load from a disjoint address range. -/
theorem read8_write8_disjoint (a b v : BitVec 64) (s : ArmState)
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64)
    (hd : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    read_mem_bytes 8 a (write_mem_bytes 8 b v s) = read_mem_bytes 8 a s := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hj8 : j / 8 < 8 := by omega
  have hadd : (a + BitVec.ofNat 64 (j / 8)).toNat = a.toNat + j / 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, Memory.State.read_mem_bytes_eq_mem_read_bytes,
    Memory.getLsbD_read_bytes (by omega), Memory.getLsbD_read_bytes (by omega),
    Memory.write_mem_bytes_eq_mem_write_bytes, Memory.getLsbD_write_bytes hb]
  by_cases hlt : a + BitVec.ofNat 64 (j / 8) < b
  · rw [ite_eq_left hlt]
  · rw [ite_eq_right hlt]
    have hge : (a + BitVec.ofNat 64 (j / 8)).toNat ≥ b.toNat + 8 := by
      rw [BitVec.lt_def, hadd] at hlt
      rw [hadd]; omega
    rw [ite_eq_left hge]

/-- Every word of the array is read back. -/
theorem read_writeWords (base : BitVec 64) (f : Nat → BitVec 64) (k i : Nat) (s : ArmState)
    (hi : i < k) (hfit : base.toNat + 8 * k ≤ 2 ^ 64) :
    read_mem_bytes 8 (base + BitVec.ofNat 64 (8 * i)) (writeWords base f k s) = f i := by
  have haddr : ∀ m, m < k → (base + BitVec.ofNat 64 (8 * m)).toNat = base.toNat + 8 * m := by
    intro m hm
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  induction k with
  | zero => omega
  | succ k ih =>
    rw [writeWords]
    by_cases hik : i = k
    · subst hik
      exact read8_write8_same _ _ _ (by rw [haddr i (by omega)]; omega)
    · rw [read8_write8_disjoint _ _ _ _ (by rw [haddr i (by omega)]; omega)
        (by rw [haddr k (by omega)]; omega)
        (by rw [haddr i (by omega), haddr k (by omega)]; omega)]
      exact ih (by omega) (by omega) (fun m hm => haddr m (by omega))

/-! ## Entry -/

/-- The eleven guest registers followed by the compute meter, as stored at the context. -/
def contextWord (vm : VmState) (k : Nat) : BitVec 64 :=
  if k < 11 then (vm.getReg k.toUInt8).toBitVec else vm.cu.toBitVec

/-- The context does not wrap around the address space. -/
def ArchWf (a : Arm64Arch) : Prop := a.ctx.toNat + 200 ≤ 2 ^ 64

/-- The image at `a.base`, the context pointer in x0, the caller's stack pointer and return
    address, and the guest registers and meter of `vm` stored in the context. -/
def abiEntry (a : Arm64Arch) (code : ByteArray) (vm : VmState) : ArmState :=
  let s := set_program ArmState.default (wordsToProgram a.base (imageWords code))
  let s := w .PC a.base (w (.GPR 31#5) a.sp (w (.GPR 30#5) a.ret (w (.GPR xCtx) a.ctx s)))
  writeWords a.ctx (contextWord vm) 12 s

theorem abiEntry_loaded (a : Arm64Arch) (code : ByteArray) (vm : VmState)
    (hs : code.size < 2 ^ 64) : CodeBuf.LoadedArm64 (abiEntry a code vm) a.base code := by
  have hl := programLoadedAt_set_program ArmState.default a.base (imageWords code)
    (by simp only [imageWords, List.length_ofFn]; omega)
  intro i hi
  have h := hl i (by simp only [imageWords, List.length_ofFn]; omega)
  simp only [imageWords, List.getElem_ofFn] at h
  unfold fetch_inst at *
  simp only [abiEntry, writeWords_program, w_program]
  exact h

theorem abiEntry_context (a : Arm64Arch) (code : ByteArray) (vm : VmState) (hwf : ArchWf a) :
    contextRegs a.ctx (abiEntry a code vm) vm := by
  unfold ArchWf at hwf
  refine ⟨fun i => ?_, ?_⟩
  · have h := read_writeWords a.ctx (contextWord vm) 12 i.val
      (w .PC a.base (w (.GPR 31#5) a.sp (w (.GPR 30#5) a.ret (w (.GPR xCtx) a.ctx
        (set_program ArmState.default (wordsToProgram a.base (imageWords code)))))))
      (by omega) (by omega)
    rw [contextWord, ite_eq_left i.isLt] at h
    exact h
  · have h := read_writeWords a.ctx (contextWord vm) 12 11
      (w .PC a.base (w (.GPR 31#5) a.sp (w (.GPR 30#5) a.ret (w (.GPR xCtx) a.ctx
        (set_program ArmState.default (wordsToProgram a.base (imageWords code)))))))
      (by omega) (by omega)
    rw [contextWord, ite_eq_right (by omega)] at h
    exact h

/-- Program counter, context pointer, stack pointer, link register and error flag at entry. -/
theorem abiEntry_regs (a : Arm64Arch) (code : ByteArray) (vm : VmState) :
    r .PC (abiEntry a code vm) = a.base ∧ r (.GPR xCtx) (abiEntry a code vm) = a.ctx ∧
    r (.GPR 31#5) (abiEntry a code vm) = a.sp ∧ r (.GPR 30#5) (abiEntry a code vm) = a.ret ∧
    r .ERR (abiEntry a code vm) = .None := by
  simp only [abiEntry, r_writeWords]
  refine ⟨r_of_w_same, ?_, ?_, ?_, ?_⟩
  · rw [r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide),
      r_of_w_same]
  · rw [r_of_w_different (by decide), r_of_w_same]
  · rw [r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_same]
  · rw [r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide),
      r_of_w_different (by decide)]
    with_unfolding_all rfl

/-! ## Region metadata and guest memory at entry

`TargetAdequacyBundle.abi_entry_nonvacuous` asks for an entry state for the canonical empty
guest memory. The four regions then have length zero, and `abiEntry` already describes them:
the context words past the meter are zero, which is the metadata of four empty regions. -/

/-- A 64-bit load reads zero from a memory that is zero everywhere. -/
theorem read8_zero (a : BitVec 64) (s : ArmState) (hz : ∀ x, s.mem x = 0#8) :
    read_mem_bytes 8 a s = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, Memory.getLsbD_read_bytes (by omega), hz]
  simp

/-- A word array does not change a 64-bit load above it. -/
theorem read_above_writeWords (base : BitVec 64) (f : Nat → BitVec 64) (k : Nat) (s : ArmState)
    (x : BitVec 64) (hfit : base.toNat + 8 * k ≤ 2 ^ 64) (hx : base.toNat + 8 * k ≤ x.toNat)
    (hx8 : x.toNat + 8 ≤ 2 ^ 64) :
    read_mem_bytes 8 x (writeWords base f k s) = read_mem_bytes 8 x s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have haddr : (base + BitVec.ofNat 64 (8 * k)).toNat = base.toNat + 8 * k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [writeWords, read8_write8_disjoint _ _ _ _ hx8 (by rw [haddr]; omega)
      (Or.inr (by rw [haddr]; omega))]
    exact ih (by omega) (by omega)

/-- The context words from offset 96 up to the end of the context are zero at entry. -/
theorem abiEntry_read_above (a : Arm64Arch) (code : ByteArray) (vm : VmState) (d : Nat)
    (hd : 96 ≤ d) (hd8 : d + 8 ≤ 200) (hwf : ArchWf a) :
    read_mem_bytes 8 (a.ctx + BitVec.ofNat 64 d) (abiEntry a code vm) = 0#64 := by
  unfold ArchWf at hwf
  have haddr : (a.ctx + BitVec.ofNat 64 d).toNat = a.ctx.toNat + d := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  unfold abiEntry
  rw [read_above_writeWords _ _ _ _ _ (by omega) (by rw [haddr]; omega) (by rw [haddr]; omega)]
  refine read8_zero _ _ (fun x => ?_)
  simp only [ArmState.mem_w_eq_mem, set_program]
  rfl

/-- The arena of an entry with four empty guest regions: only the context address matters. -/
def entryArena (a : Arm64Arch) : Trjitt.Emit.MemAndCallSim.NativeArena :=
  { codeBase := a.base, codeBytes := 0, ctxBase := a.ctx, spBase := 0, spSize := 0,
    rodataPtr := 0, rodataLen := 0, stackPtr := 0, stackLen := 0, heapPtr := 0, heapLen := 0,
    inputPtr := 0, inputLen := 0 }

/-- **Region metadata at entry**, for every architecture record, image and guest state: the
    context pointer is in x0 and the eight metadata words the prologue reads describe four
    empty regions. -/
theorem abiEntry_ctxMetadata (a : Arm64Arch) (code : ByteArray) (vm : VmState) (hwf : ArchWf a) :
    Trjitt.Emit.MemAndCallSim.CtxMetadataLoaded (entryArena a) (abiEntry a code vm) :=
  ⟨(abiEntry_regs a code vm).2.1,
   abiEntry_read_above a code vm 104 (by omega) (by omega) hwf,
   abiEntry_read_above a code vm 112 (by omega) (by omega) hwf,
   abiEntry_read_above a code vm 120 (by omega) (by omega) hwf,
   abiEntry_read_above a code vm 128 (by omega) (by omega) hwf,
   abiEntry_read_above a code vm 136 (by omega) (by omega) hwf,
   abiEntry_read_above a code vm 144 (by omega) (by omega) hwf,
   abiEntry_read_above a code vm 152 (by omega) (by omega) hwf,
   abiEntry_read_above a code vm 160 (by omega) (by omega) hwf⟩

/-- **Guest memory at entry** for the canonical empty guest memory of any version. -/
theorem abiEntry_guestMem (a : Arm64Arch) (code : ByteArray) (vm : VmState) (ver : Version)
    (hmem : vm.mem = canonicalEmptyGuestMem ver) :
    Trjitt.Emit.MemAndCallSim.GuestMemMapped (entryArena a) vm.mem (abiEntry a code vm) := by
  rw [hmem]
  refine ⟨rfl, rfl, ?_, rfl, rfl, ?_, rfl, rfl, ?_, rfl, rfl, ?_⟩ <;>
    exact fun i hi => absurd hi (Nat.not_lt_zero i)

/-! ## Return -/

/-- The caller is resumed at its return address with its stack pointer and no model error. -/
def atCleanReturn (a : Arm64Arch) (s : ArmState) : Prop :=
  r .ERR s = .None ∧ r .PC s = a.ret ∧ r (.GPR 31#5) s = a.sp

def readExitCode (a : Arm64Arch) (s : ArmState) : UInt32 :=
  UInt32.ofBitVec (read_mem_bytes 4 (a.ctx + 96#64) s)

def readRemCu (a : Arm64Arch) (s : ArmState) : Int64 :=
  Int64.ofBitVec (read_mem_bytes 8 (a.ctx + 88#64) s)

def readHaltPc (a : Arm64Arch) (s : ArmState) : UInt64 :=
  UInt64.ofBitVec (read_mem_bytes 8 (a.ctx + 192#64) s)

def readRetR0 (a : Arm64Arch) (s : ArmState) : UInt64 :=
  UInt64.ofBitVec (read_mem_bytes 8 a.ctx s)

/-- What the C caller observes at any state satisfying the halt relation: the conclusion
    `TargetAdequacyBundle.sim_observes_halt` demands, for every exit code and guest state. -/
theorem haltRel_observes (a : Arm64Arch) (code : ExitCode) (vm : VmState) (s : ArmState)
    (h : haltRel a.ctx a.sp a.ret code vm s) :
    atCleanReturn a s ∧
    (code ≠ .syscallAbort → readExitCode a s = code.toUInt32) ∧
    (code = .syscallAbort → readExitCode a s ≠ 0) ∧
    readRemCu a s = vm.cu ∧
    readHaltPc a s = vm.pc.toUInt64 ∧
    (code = .ok → readRetR0 a s = vm.getReg 0) := by
  obtain ⟨herr, hpc, hsp, ⟨hregs, hcu⟩, hcode, hhalt⟩ := h
  have hec : readExitCode a s = code.toUInt32 := by
    unfold readExitCode; rw [hcode]
  refine ⟨⟨herr, hpc, hsp⟩, fun _ => hec, ?_, ?_, ?_, fun _ => ?_⟩
  · rintro rfl
    rw [hec]
    decide
  · unfold readRemCu; rw [hcu]; rfl
  · unfold readHaltPc; rw [hhalt]; rfl
  · have h0 := hregs ⟨0, by decide⟩
    unfold readRetR0
    have haddr : a.ctx + BitVec.ofNat 64 (8 * (⟨0, by decide⟩ : Fin 11).val) = a.ctx := by
      simp
    rw [haddr] at h0
    rw [h0]
    rfl

#trjitt_verify_axioms writeWords_program
#trjitt_verify_axioms r_writeWords
#trjitt_verify_axioms read8_write8_same
#trjitt_verify_axioms read8_write8_disjoint
#trjitt_verify_axioms read_writeWords
#trjitt_verify_axioms abiEntry_loaded
#trjitt_verify_axioms abiEntry_context
#trjitt_verify_axioms abiEntry_regs
#trjitt_verify_axioms read8_zero
#trjitt_verify_axioms read_above_writeWords
#trjitt_verify_axioms abiEntry_read_above
#trjitt_verify_axioms abiEntry_ctxMetadata
#trjitt_verify_axioms abiEntry_guestMem
#trjitt_verify_axioms haltRel_observes

end Trjitt.Backend.Arm64Adequacy
