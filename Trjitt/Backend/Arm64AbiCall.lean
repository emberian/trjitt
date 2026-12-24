import Trjitt.Backend.Arm64ProgramSim

/-!
# A C call exists on ARM64

`callState img vm` is an entry state for every image below 2 GiB and every guest state whose memory is a
stack: the image in instruction and data memory, the context filled in, and room on the native stack for the
frame of a compiled program. `callState_call` says that it is an `AbiCall`, so the whole-program theorems speak
about calls that exist.
-/

namespace Trjitt.Backend.Arm64ProgramSim

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64MemCallProofs Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.Arm64Call Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64Adequacy
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.X64Adequacy (openLen openLen_all)
open Trjitt.Backend.Arm64IsaLemmas (xCtx)

/-- Where the call puts the image, the context, the native stack and the guest stack. -/
def codeAt : BitVec 64 := 0x100000000#64
def ctxAt : BitVec 64 := 0x200000000#64
def nativeAt : BitVec 64 := 0x10000000000#64
def guestAt : BitVec 64 := 0x40000000000#64

/-- The image, and zero elsewhere. -/
def imageMem (img : ByteArray) : Memory := fun x =>
  if codeAt.toNat ≤ x.toNat ∧ x.toNat < codeAt.toNat + img.size then (img.get! (x.toNat - codeAt.toNat)).toBitVec else 0#8

/-- The native frame's base: room for 64 bytes a call, one slot's scratch and one host call below it. -/
def frameBase (D : Nat) : BitVec 64 := nativeAt + BitVec.ofNat 64 (80 * D + 1024)

def callEnv (D : Nat) (img : ByteArray) : HostEnv where
  ctx := ctxAt
  code := ⟨codeAt, img.size⟩
  stack := ⟨nativeAt, 80 * D + 4096⟩
  image := imageMem img

/-- The 35 words of the context. -/
def callWord (vm : VmState) (k : Nat) : BitVec 64 :=
  if k < 12 then contextWord vm k
  else if k = 13 then 0x80000000000#64
  else if k = 14 then BitVec.ofNat 64 vm.mem.rodata.data.size
  else if k = 15 then guestAt
  else if k = 16 then BitVec.ofNat 64 vm.mem.stack.data.size
  else if k = 17 then 0x100000000000#64
  else if k = 18 then BitVec.ofNat 64 vm.mem.heap.data.size
  else if k = 19 then 0x200000000000#64
  else if k = 20 then BitVec.ofNat 64 vm.mem.input.data.size
  else if k = 21 then vm.mem.rodata.vaddr.toBitVec
  else if k = 22 then 0x500000#64
  else if k = 25 then guestAt
  else if k = 26 then BitVec.ofNat 64 (openLen vm.mem.stack (2 ^ 32))
  else if k = 27 then 0x100000000000#64
  else if k = 28 then BitVec.ofNat 64 (openLen vm.mem.heap (2 ^ 32))
  else if k = 29 then 0x200000000000#64
  else if k = 30 then BitVec.ofNat 64 (openLen vm.mem.input (2 ^ 32))
  else 0#64

/-- **The state in which the C caller enters the image.** -/
def callState (D : Nat) (img : ByteArray) (ra : BitVec 64) (vm : VmState) : ArmState :=
  let s := set_program { ArmState.default with mem := imageMem img } (wordsToProgram codeAt (imageWords img))
  writeWords ctxAt (callWord vm) 35
    (w .PC codeAt (w (.GPR 31#5) (frameBase D + 192#64) (w (.GPR 30#5) ra (w (.GPR xCtx) ctxAt s))))

/-- The layout of guest memory in this call. -/
def callLayout (m : GuestMem) : HostLayout where
  flatPtr := fun rid => match rid with
    | .rodata => 0x80000000000#64 | .stack => guestAt | .heap => 0x100000000000#64 | .input => 0x200000000000#64
  opened := fun rid => openLen (getRegion m rid) (2 ^ 32)
  acct := fun _ => 0
  extPtr := 0
  count := 0
  ext := fun _ => ⟨0, 0, 0, 0⟩
  home := fun _ => .table

section
variable {D : Nat} {img : ByteArray} {ra : BitVec 64} {vm : VmState}

theorem call_mem {x : BitVec 64} (h : x.toNat < ctxAt.toNat ∨ ctxAt.toNat + 280 ≤ x.toNat) : (callState D img ra vm).mem x = imageMem img x := by
  unfold callState
  dsimp only
  rw [writeWords_other _ _ _ _ (by decide) (by omega)]
  simp only [ArmState.mem_w_eq_mem, set_program]

theorem call_field {k : Nat} (hk : k < 35) : (callEnv D img).field64 (callState D img ra vm) (8 * k) = callWord vm k :=
  read_writeWords ctxAt (callWord vm) 35 k _ hk (by decide)

theorem call_wf (hD : D < 2 ^ 31) (hs : img.size < 2 ^ 31) : EnvWf (callEnv D img) := by
  have e1 : ctxAt.toNat = 0x200000000 := rfl
  have e2 : codeAt.toNat = 0x100000000 := rfl
  have e3 : nativeAt.toNat = 0x10000000000 := rfl
  constructor <;> simp only [HostEnv.ctxSpan, callEnv, HostSpan.canonicalLa48, la48UserLimit, HostSpan.disjoint] <;> omega

theorem call_base (hD : D < 2 ^ 31) : (frameBase D).toNat = nativeAt.toNat + (80 * D + 1024) := by
  have e3 : nativeAt.toNat = 0x10000000000 := rfl
  exact add_toNat (by omega)

theorem call_at (hs : img.size < 2 ^ 31) : AtWord codeAt img 0 (callState D img ra vm) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · have hl := programLoadedAt_set_program { ArmState.default with mem := imageMem img } codeAt (imageWords img) (by simp only [imageWords, List.length_ofFn]; omega)
    have h := hl i (by simp only [imageWords, List.length_ofFn]; omega)
    simp only [imageWords, List.getElem_ofFn] at h
    unfold fetch_inst at *
    simp only [callState, writeWords_program, w_program]
    exact h
  · unfold callState
    dsimp only
    rw [r_writeWords, r_of_w_same]
    decide

theorem call_image (hs : img.size < 2 ^ 31) : ImageAt (callEnv D img) codeAt img := by
  refine ⟨rfl, fun k hk => ?_⟩
  have e2 : codeAt.toNat = 0x100000000 := rfl
  have e : (codeAt + BitVec.ofNat 64 k).toNat = codeAt.toNat + k := add_toNat (by omega)
  show imageMem img _ = _
  unfold imageMem
  rw [e, ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-- The canonical guest stack is the zeroed slab. -/
theorem canonicalStackGuestMem_stack_data (ver : Version) (S : Nat) :
    (canonicalStackGuestMem ver S).stack.data = zeroByteArray S := by
  have hs : (canonicalStackGuestMem ver S).stack.data.data.size = (zeroByteArray S).data.size :=
    (canonicalStackGuestMem_stack_size ver S).trans (zeroByteArray_size S).symm
  refine ByteArray.ext (Array.ext hs fun i h h' => ?_)
  have hz : (zeroByteArray S).data[i]! = 0 := ArenaSlabs.zeroByteArray_get! S i
  rw [getElem!_pos _ i h'] at hz
  rw [hz]
  simp [canonicalStackGuestMem]

theorem call_mapped {ver : Version} {S : Nat} (hD : D < 2 ^ 31) (hs : img.size < 2 ^ 31) (hS : S ≤ 2 ^ 32) (hm : vm.mem = canonicalStackGuestMem ver S) :
    GuestMapped ver (callEnv D img) (callLayout vm.mem) vm.mem (callState D img ra vm) := by
  have e1 : ctxAt.toNat = 0x200000000 := rfl
  have e2 : codeAt.toNat = 0x100000000 := rfl
  have e3 : nativeAt.toNat = 0x10000000000 := rfl
  have e4 : guestAt.toNat = 0x40000000000 := rfl
  have hz : vm.mem.stack.data.size = S := by rw [hm]; exact canonicalStackGuestMem_stack_size ver S
  have hext : vm.mem.extRegions.size = 0 := by rw [hm]; rfl
  have w := fun {k : Nat} (hk : k < 35) => call_field (D := D) (img := img) (ra := ra) (vm := vm) hk
  have hn : ∀ i, ¬ i < vm.mem.extRegions.size := by rw [hext]; exact fun i => Nat.not_lt_zero i
  have lens : ∀ rid, (getRegion vm.mem rid).data.size ≤ 2 ^ 32 := fun rid => by
    cases rid with
    | stack => show vm.mem.stack.data.size ≤ _; omega
    | rodata => rw [hm]; exact Nat.zero_le _
    | heap => rw [hm]; exact Nat.zero_le _
    | input => rw [hm]; exact Nat.zero_le _
  -- the four flat regions: pointer and length
  have flat : ∀ rid, 0x40000000000 ≤ ((callLayout vm.mem).flatPtr rid).toNat ∧ ((callLayout vm.mem).flatPtr rid).toNat + (getRegion vm.mem rid).data.size ≤ 0x200000000001 := by
    intro rid
    cases rid with
    | stack => exact ⟨Nat.le_refl _, by show guestAt.toNat + vm.mem.stack.data.size ≤ _; omega⟩
    | rodata => rw [hm]; exact ⟨show 0x40000000000 ≤ (0x80000000000#64 : BitVec 64).toNat by decide, show (0x80000000000#64 : BitVec 64).toNat + 0 ≤ _ by decide⟩
    | heap => rw [hm]; exact ⟨show 0x40000000000 ≤ (0x100000000000#64 : BitVec 64).toNat by decide, show (0x100000000000#64 : BitVec 64).toNat + 0 ≤ _ by decide⟩
    | input => rw [hm]; exact ⟨show 0x40000000000 ≤ (0x200000000000#64 : BitVec 64).toNat by decide, show (0x200000000000#64 : BitVec 64).toNat + 0 ≤ _ by decide⟩
  have own : ∀ sp, (callLayout vm.mem).Owns vm.mem sp → (sp = ⟨0, 0⟩ ∨ ∃ rid, sp = ⟨(callLayout vm.mem).flatPtr rid, (getRegion vm.mem rid).data.size⟩) := by
    intro sp h
    cases h with
    | flat rid => exact .inr ⟨rid, rfl⟩
    | table => exact .inl rfl
    | ext i h => exact absurd h (hn i)
  refine
    { flat_vaddr := fun rid hr => ?_, flat_size := fun rid hr => ?_, rodata_vaddr := ?_, rodata_ro := by rw [hm]; rfl
      rodata_nowrap := ?_, rodata_low := ?_, rodata_size := by rw [hm]; exact Nat.zero_le _
      leave := fun h => absurd (Eq.trans (show (0#64 : BitVec 64) = _ from rfl) ((w (k := 24) (by decide)).symm.trans h)) (show ¬ (0#64 = memLeaveWord) by decide)
      flat_ptr := fun rid => ?_, flat_len := fun rid => ?_, flat_wptr := fun rid hr => ?_, flat_wlen := fun rid hr => ?_
      flat_sync := fun rid i hi => ?_, ext_count := ?_, ext_ptr := w (k := 33) (by decide), ext_ptr_ne := fun h => absurd rfl h
      ext_at := fun i hi => absurd hi (Nat.not_lt_zero i), ext_ok := .empty rfl hext fun rid => openLen_all (lens rid), ext_sync := fun i _ hi => absurd hi (hn i), ext_sorted := fun _ j _ hj => absurd hj (hn j)
      ext_nowrap := fun i hi => absurd hi (hn i), ext_flat_disj := fun i hi => absurd hi (hn i)
      owned_canon := fun sp h => ?_, owned_sep := fun sp h => ?_, owned_code := fun sp h => ?_, owned_nonnull := fun sp h => ?_, apart := ?_ }
  · cases rid with
    | rodata => exact absurd rfl hr
    | stack => rw [hm]; rfl
    | heap => rw [hm]; rfl
    | input => rw [hm]; rfl
  · have := (flat rid).2
    cases rid with
    | rodata => exact absurd rfl hr
    | stack => show vm.mem.stack.data.size ≤ _; omega
    | heap => rw [hm]; exact Nat.zero_le _
    | input => rw [hm]; exact Nat.zero_le _
  · split
    · rename_i h; rw [hm]; show (if ver.lowerRodataVaddr then (0 : UInt64) else _) = 0; rw [ite_eq_left h]
    · exact w (k := 21) (by decide)
  · rw [hm]; show (if ver.lowerRodataVaddr then (0 : UInt64) else 0x100000000).toNat + 0 ≤ _; split <;> decide
  · rw [hm]; show (if ver.lowerRodataVaddr then (0 : UInt64) else 0x100000000).toNat + 0 ≤ _; split <;> decide
  · cases rid with
    | rodata => exact w (k := 13) (by decide)
    | stack => exact w (k := 15) (by decide)
    | heap => exact w (k := 17) (by decide)
    | input => exact w (k := 19) (by decide)
  · cases rid with
    | rodata => exact w (k := 14) (by decide)
    | stack => exact w (k := 16) (by decide)
    | heap => exact w (k := 18) (by decide)
    | input => exact w (k := 20) (by decide)
  · cases rid with
    | rodata => exact absurd rfl hr
    | stack => exact w (k := 25) (by decide)
    | heap => exact w (k := 27) (by decide)
    | input => exact w (k := 29) (by decide)
  · cases rid with
    | rodata => exact absurd rfl hr
    | stack => exact w (k := 26) (by decide)
    | heap => exact w (k := 28) (by decide)
    | input => exact w (k := 30) (by decide)
  · have hf := flat rid
    have ea : ((callLayout vm.mem).flatPtr rid + BitVec.ofNat 64 i).toNat = ((callLayout vm.mem).flatPtr rid).toNat + i := add_toNat (by omega)
    rw [call_mem (.inr (by omega))]
    unfold imageMem
    rw [ite_eq_right (by omega)]
    cases rid with
    | stack =>
      rw [hm]
      show 0#8 = ((canonicalStackGuestMem ver S).stack.data.get! i).toBitVec
      rw [canonicalStackGuestMem_stack_data, ArenaSlabs.zeroByteArray_get!]; rfl
    | rodata => rw [hm] at hi; exact absurd hi (Nat.not_lt_zero _)
    | heap => rw [hm] at hi; exact absurd hi (Nat.not_lt_zero _)
    | input => rw [hm] at hi; exact absurd hi (Nat.not_lt_zero _)
  · exact w (k := 34) (by decide)
  · rcases own sp h with rfl | ⟨rid, rfl⟩
    · unfold HostSpan.canonicalLa48 la48UserLimit; decide
    · have := flat rid
      unfold HostSpan.canonicalLa48 la48UserLimit; dsimp only; omega
  · rcases own sp h with rfl | ⟨rid, rfl⟩
    · exact ⟨.inl (Nat.zero_le _), .inl (Nat.zero_le _)⟩
    · have := flat rid
      refine ⟨.inr ?_, .inr ?_⟩
      · show ctxAt.toNat + 0x918 ≤ ((callLayout vm.mem).flatPtr rid).toNat; omega
      · show nativeAt.toNat + (80 * D + 4096) ≤ ((callLayout vm.mem).flatPtr rid).toNat; omega
  · rcases own sp h with rfl | ⟨rid, rfl⟩
    · exact .inl (Nat.zero_le _)
    · have := flat rid
      refine .inr ?_
      show codeAt.toNat + img.size ≤ ((callLayout vm.mem).flatPtr rid).toNat; omega
  · rcases own sp h with rfl | ⟨rid, rfl⟩
    · exact fun h => absurd rfl h
    · intro _ e
      have := (flat rid).1
      have e : (callLayout vm.mem).flatPtr rid = 0 := e
      rw [e] at this
      exact absurd this (by decide)
  · intro o o' h h' hne
    have ht : X64HostOracle.span (callLayout vm.mem) vm.mem .table = ⟨0, 0⟩ := rfl
    cases o with
    | ext i => exact absurd h (hn i)
    | table => rw [ht]; exact .inl (Nat.zero_le _)
    | flat r =>
      cases o' with
      | ext i => exact absurd h' (hn i)
      | table => rw [ht]; exact .inr (Nat.zero_le _)
      | flat r' =>
        show HostSpan.disjoint ⟨(callLayout vm.mem).flatPtr r, _⟩ ⟨(callLayout vm.mem).flatPtr r', _⟩
        have z : ∀ r, r ≠ .stack → (getRegion vm.mem r).data.size = 0 := fun r hr => by cases r <;> first | exact absurd rfl hr | (rw [hm]; rfl)
        have hstk : (getRegion vm.mem .stack).data.size = S := hz
        unfold HostSpan.disjoint
        cases r <;> cases r' <;> first
          | exact absurd rfl hne
          | (simp only [z _ (by decide : MemRegionId.rodata ≠ .stack), z _ (by decide : MemRegionId.heap ≠ .stack), z _ (by decide : MemRegionId.input ≠ .stack), hstk]
             simp only [callLayout, e4, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
             omega)

/-- **`callState` is a C call.** -/
theorem callState_call {ver : Version} {S : Nat} (hD : D < 2 ^ 31) (hs : img.size < 2 ^ 31) (hS : S ≤ 2 ^ 32) (hm : vm.mem = canonicalStackGuestMem ver S) :
    AbiCall ver (callEnv D img) (frameBase D) ra vm (callState D img ra vm) := by
  have e1 : ctxAt.toNat = 0x200000000 := rfl
  have e2 : codeAt.toNat = 0x100000000 := rfl
  have e3 : nativeAt.toNat = 0x10000000000 := rfl
  have hb := call_base hD
  have hw := call_wf hD hs
  have reg : ∀ f, r f (callState D img ra vm) = r f (w .PC codeAt (w (.GPR 31#5) (frameBase D + 192#64) (w (.GPR 30#5) ra (w (.GPR xCtx) ctxAt
      (set_program { ArmState.default with mem := imageMem img } (wordsToProgram codeAt (imageWords img))))))) := fun f => by unfold callState; exact r_writeWords _ _ _ _ _
  refine { err := ?_, ctx := ?_, link := ?_, sp := ?_, align := ?_, wf := hw, room := ?_, regs := ⟨fun i => ?_, ?_⟩, memory := ⟨callLayout vm.mem, call_mapped hD hs hS hm⟩, ready := ⟨?_, ?_, ?_⟩ }
  · rw [reg, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide)]
    with_unfolding_all rfl
  · rw [reg, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_same]; rfl
  · rw [reg, r_of_w_different (by decide), r_of_w_different (by decide), r_of_w_same]
  · rw [reg, r_of_w_different (by decide), r_of_w_same]
  · unfold Aligned
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb, BitVec.extractLsb'_toNat, hb, e3, Nat.shiftRight_zero, BitVec.toNat_ofNat]
    show _ = 0
    omega
  · show nativeAt.toNat + 192 ≤ _ ∧ _ ≤ nativeAt.toNat + (80 * D + 4096); omega
  · have := call_field (D := D) (img := img) (ra := ra) (vm := vm) (k := i.val) (by omega)
    refine this.trans ?_
    unfold callWord contextWord
    rw [ite_eq_left (by omega), ite_eq_left i.isLt]
  · exact call_field (k := 11) (by decide)
  · have h22 : (callEnv D img).tramp (callState D img ra vm) = 0x500000#64 := call_field (k := 22) (by decide)
    rw [h22]; decide
  · have h22 : (callEnv D img).tramp (callState D img ra vm) = 0x500000#64 := call_field (k := 22) (by decide)
    rw [h22]
    show ¬ (codeAt.toNat ≤ _ ∧ _)
    rw [e2]
    exact fun h => absurd h.1 (by decide)
  · intro x h1 h2
    have h1 : codeAt.toNat ≤ x.toNat := h1
    have h2 : x.toNat < codeAt.toNat + img.size := h2
    exact call_mem (.inl (by omega))

#trjitt_verify_axioms call_mapped
#trjitt_verify_axioms callState_call

end

end Trjitt.Backend.Arm64ProgramSim
