import Trjitt.Backend.Arm64TxHost
import Trjitt.Backend.Arm64LiftedRun
import Trjitt.Backend.Arm64ProgramMem
import Trjitt.Backend.Arm64ColdCheck
import Trjitt.Backend.X64TxEntry
import Trjitt.Backend.X64ProgramWitness
import Trjitt.SolanaMemorySyscalls

/-!
# Compiled ARM64 programs on a transaction, with the built-in syscalls

`txState` is the state in which the C caller enters the image for guest memory with contents in all four
regions and with mapped accounts, some of them copy-on-write (`TxMem`, the memory of the x86-64 theorems).
`txState_call`: it is an `AbiCall`. `whole_tx_run` runs any covered program on it, with a host that exists
(`memoryHost`), for syscalls that write guest memory. The cold stepper is a hypothesis there (`Cold`);
`checked_tx_run` discharges it for programs that `stepperB` accepts, indirect calls included.
The `_mem` statements add the guest's final memory: after `ok` the C caller finds every flat region and every account
as the guest left it, a copy-on-write account behind the pointer to its private copy.
`solana_tx_run` is the instance for the built-in Solana syscalls. `lifted_tx_run` is the statement for a verified program
compiled without the optimizer, against the reference sBPF interpreter, once `arm64CoverB` and `stepperB` accept it.
`lifted_universal_tx_run_mem` holds for every verified program and evaluates no block: `arm64FitsB` is about the image.
-/

namespace Trjitt.Backend.Arm64ProgramSim

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64MemCallProofs Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.Arm64Call Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64Adequacy
open Trjitt.Backend.X64HostOracle (HostLayout HostSide ExtEntry)
open Trjitt.Backend.X64EntryLive (TxMem txEntryOf entryWord arenaByte table_byte account_byte two_pow_toNat)
open Trjitt.Backend.Arm64IsaLemmas (xCtx)

/-! ## 1. The C call -/

/-- Where the call puts the flat regions. The region table is at `2^43`, the accounts at `2^44` and above. -/
def txPtr : MemRegionId → BitVec 64
  | .rodata => BitVec.ofNat 64 (2 ^ 41) | .stack => BitVec.ofNat 64 (2 ^ 42)
  | .heap => BitVec.ofNat 64 (5 * 2 ^ 40) | .input => BitVec.ofNat 64 (6 * 2 ^ 40)

/-- The host's memory: the image, the flat regions, the region table and the accounts. -/
def txMemory (img : ByteArray) (m : GuestMem) (cow : Nat → Bool) : Memory := fun x =>
  if x.toNat < 2 ^ 41 then imageMem img x
  else if x.toNat < 2 ^ 42 then (m.rodata.data.get! (x.toNat - 2 ^ 41)).toBitVec
  else if x.toNat < 5 * 2 ^ 40 then (m.stack.data.get! (x.toNat - 2 ^ 42)).toBitVec
  else if x.toNat < 6 * 2 ^ 40 then (m.heap.data.get! (x.toNat - 5 * 2 ^ 40)).toBitVec
  else if x.toNat < 2 ^ 43 then (m.input.data.get! (x.toNat - 6 * 2 ^ 40)).toBitVec
  else arenaByte m cow x.toNat

/-- The 35 words of the context. -/
def txWord (vm : VmState) (k : Nat) : BitVec 64 :=
  if k < 12 then contextWord vm k
  else if k = 13 then txPtr .rodata
  else if k = 14 then BitVec.ofNat 64 vm.mem.rodata.data.size
  else if k = 15 then txPtr .stack
  else if k = 16 then BitVec.ofNat 64 vm.mem.stack.data.size
  else if k = 17 then txPtr .heap
  else if k = 18 then BitVec.ofNat 64 vm.mem.heap.data.size
  else if k = 19 then txPtr .input
  else if k = 20 then BitVec.ofNat 64 vm.mem.input.data.size
  else if k = 21 then vm.mem.rodata.vaddr.toBitVec
  else if k = 22 then 0x500000#64
  else if k = 25 then txPtr .stack
  else if k = 26 then BitVec.ofNat 64 (if vm.mem.stack.writable then vm.mem.stack.data.size else 0)
  else if k = 27 then txPtr .heap
  else if k = 28 then BitVec.ofNat 64 (if vm.mem.heap.writable then vm.mem.heap.data.size else 0)
  else if k = 29 then txPtr .input
  else if k = 30 then BitVec.ofNat 64 (if vm.mem.input.writable then vm.mem.input.data.size else 0)
  else if k = 33 then BitVec.ofNat 64 (2 ^ 43)
  else if k = 34 then BitVec.ofNat 64 vm.mem.extRegions.size
  else 0#64

/-- **The state in which the C caller enters the image.** -/
def txState (D : Nat) (img : ByteArray) (ra : BitVec 64) (cow : Nat → Bool) (vm : VmState) : ArmState :=
  let s := set_program { ArmState.default with mem := txMemory img vm.mem cow } (wordsToProgram codeAt (imageWords img))
  writeWords ctxAt (txWord vm) 35
    (w .PC codeAt (w (.GPR 31#5) (frameBase D + 192#64) (w (.GPR 30#5) ra (w (.GPR xCtx) ctxAt s))))

def txLayout (m : GuestMem) (cow : Nat → Bool) : HostLayout where
  flatPtr := txPtr
  extPtr := BitVec.ofNat 64 (2 ^ 43)
  ext := txEntryOf m cow

section
variable {D : Nat} {img : ByteArray} {ra : BitVec 64} {vm : VmState} {cow : Nat → Bool} {ver : Version}

theorem tx_mem {x : BitVec 64} (h : x.toNat < ctxAt.toNat ∨ ctxAt.toNat + 280 ≤ x.toNat) : (txState D img ra cow vm).mem x = txMemory img vm.mem cow x := by
  unfold txState
  dsimp only
  rw [writeWords_other _ _ _ _ (by decide) (by omega)]
  simp only [ArmState.mem_w_eq_mem, set_program]

theorem tx_field {k : Nat} (hk : k < 35) : (callEnv D img).field64 (txState D img ra cow vm) (8 * k) = txWord vm k :=
  read_writeWords ctxAt (txWord vm) 35 k _ hk (by decide)

theorem tx_at (hs : img.size < 2 ^ 31) : AtWord codeAt img 0 (txState D img ra cow vm) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · have hl := programLoadedAt_set_program { ArmState.default with mem := txMemory img vm.mem cow } codeAt (imageWords img) (by simp only [imageWords, List.length_ofFn]; omega)
    have h := hl i (by simp only [imageWords, List.length_ofFn]; omega)
    simp only [imageWords, List.getElem_ofFn] at h
    unfold fetch_inst at *
    simp only [txState, writeWords_program, w_program]
    exact h
  · unfold txState
    dsimp only
    rw [r_writeWords, r_of_w_same]
    decide

/-- A flat region and where it is. -/
theorem tx_flat (hm : TxMem ver vm.mem) (rid : MemRegionId) :
    2 ^ 41 ≤ (txPtr rid).toNat ∧ (txPtr rid).toNat + (getRegion vm.mem rid).data.size ≤ 2 ^ 43 ∧
      ∀ i, i < (getRegion vm.mem rid).data.size → (txPtr rid + BitVec.ofNat 64 i).toNat = (txPtr rid).toNat + i ∧
        txMemory img vm.mem cow (txPtr rid + BitVec.ofNat 64 i) = ((getRegion vm.mem rid).data.get! i).toBitVec := by
  have hs := hm.size rid
  have p1 : (txPtr .rodata).toNat = 2 ^ 41 := rfl
  have p2 : (txPtr .stack).toNat = 2 ^ 42 := rfl
  have p3 : (txPtr .heap).toNat = 5 * 2 ^ 40 := rfl
  have p4 : (txPtr .input).toNat = 6 * 2 ^ 40 := rfl
  have b : 2 ^ 41 ≤ (txPtr rid).toNat ∧ (txPtr rid).toNat ≤ 6 * 2 ^ 40 := by cases rid <;> omega
  refine ⟨b.1, by omega, fun i hi => ?_⟩
  have e : (txPtr rid + BitVec.ofNat 64 i).toNat = (txPtr rid).toNat + i := add_toNat (by omega)
  refine ⟨e, ?_⟩
  unfold txMemory
  rw [e]
  cases rid with
  | rodata => rw [p1, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]; rfl
  | stack => rw [p2, if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]; rfl
  | heap => rw [p3, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]; rfl
  | input => rw [p4, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]; rfl

/-- **Guest memory is mapped**, accounts included. -/
theorem tx_mapped (hm : TxMem ver vm.mem) (hD : D < 2 ^ 31) (hs : img.size < 2 ^ 31) :
    GuestMapped ver (callEnv D img) (txLayout vm.mem cow) vm.mem (txState D img ra cow vm) := by
  have e1 : ctxAt.toNat = 0x200000000 := rfl
  have e2 : codeAt.toNat = 0x100000000 := rfl
  have e3 : nativeAt.toNat = 0x10000000000 := rfl
  have hn := hm.count
  have w := fun {k : Nat} (hk : k < 35) => tx_field (D := D) (img := img) (ra := ra) (cow := cow) (vm := vm) hk
  have elen : ∀ i, i < vm.mem.extRegions.size → ((txLayout vm.mem cow).ext i).len.toNat = (vm.mem.extRegions[i]!).data.size := fun i hi => by
    have := hm.extLen i hi
    exact two_pow_toNat (by omega)
  have eptr : ∀ i, i < vm.mem.extRegions.size → ((txLayout vm.mem cow).ext i).hostPtr.toNat = 2 ^ 44 + i * 2 ^ 33 := fun i hi => two_pow_toNat (by omega)
  have tptr : (txLayout vm.mem cow).extPtr.toNat = 2 ^ 43 := two_pow_toNat (by omega)
  have high : ∀ x : BitVec 64, 2 ^ 43 ≤ x.toNat → (txState D img ra cow vm).mem x = arenaByte vm.mem cow x.toNat := by
    intro x hx
    rw [tx_mem (.inr (by omega))]
    unfold txMemory
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have tab : ∀ i, i < vm.mem.extRegions.size → ∀ k, k < 32 → (txState D img ra cow vm).mem ((txLayout vm.mem cow).extPtr + BitVec.ofNat 64 (32 * i + k)) =
      (entryWord (txEntryOf vm.mem cow i) (k / 8) >>> (8 * (k % 8))).setWidth 8 := by
    intro i hi k hk
    have e : ((txLayout vm.mem cow).extPtr + BitVec.ofNat 64 (32 * i + k)).toNat = 2 ^ 43 + (32 * i + k) := by rw [add_toNat (by omega), tptr]
    rw [high _ (by omega), e]
    exact table_byte hm hi hk
  have word : ∀ i, i < vm.mem.extRegions.size → ∀ q n, q < 4 → n ≤ 8 → n ≠ 0 →
      read_mem_bytes n ((txLayout vm.mem cow).extPtr + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 (8 * q)) (txState D img ra cow vm) = (entryWord (txEntryOf vm.mem cow i) q).setWidth (n * 8) := by
    intro i hi q n hq hn h0
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, Memory.getLsbD_read_bytes (by omega)]
    have e : (txLayout vm.mem cow).extPtr + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 (b / 8) =
        (txLayout vm.mem cow).extPtr + BitVec.ofNat 64 (32 * i + (8 * q + b / 8)) := by
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    rw [e, tab i hi (8 * q + b / 8) (by omega)]
    have h1 : (8 * q + b / 8) / 8 = q := by omega
    have h2 : (8 * q + b / 8) % 8 = b / 8 := by omega
    have h3 : 8 * (b / 8) + b % 8 = b := by omega
    have h4 : b % 8 < 8 := by omega
    rw [h1, h2]
    simp [hb, h3, h4]
  have own : ∀ sp, (txLayout vm.mem cow).Owns vm.mem sp → 2 ^ 41 ≤ sp.base.toNat ∧ sp.base.toNat + sp.len < 2 ^ 46 := by
    intro sp h
    cases h with
    | flat rid => have := tx_flat (img := img) (cow := cow) hm rid; dsimp only [txLayout]; omega
    | table => dsimp only; omega
    | ext i hi =>
      have := elen i hi
      have := eptr i hi
      have := hm.extLen i hi
      dsimp only; omega
  refine
    { flat_vaddr := fun rid hr => ?_, flat_size := fun rid _ => hm.size rid, rodata_vaddr := ?_, rodata_ro := hm.ro
      rodata_nowrap := Nat.le_trans hm.low (by decide), rodata_low := hm.low, rodata_size := hm.size .rodata
      flat_ptr := fun rid => ?_, flat_len := fun rid => ?_, flat_wptr := fun rid hr => ?_, flat_wlen := fun rid hr => ?_
      flat_sync := fun rid i hi => ?_, ext_count := w (k := 34) (by decide), ext_ptr := w (k := 33) (by decide)
      ext_ptr_ne := fun _ => show (BitVec.ofNat 64 (2 ^ 43)) ≠ 0 by decide
      ext_at := fun i hi => ?_, ext_rel := fun i hi => ?_, ext_sorted := hm.sorted, ext_nowrap := hm.nowrap, ext_flat_disj := hm.apart
      owned_canon := fun sp h => ?_, owned_sep := fun sp h => ?_, owned_code := fun sp h => ?_, owned_nonnull := fun sp h _ e => ?_, apart := ?_ }
  · cases rid with
    | rodata => exact absurd rfl hr
    | stack => exact hm.stack
    | heap => exact hm.heap
    | input => exact hm.input
  · by_cases hv : ver.lowerRodataVaddr = true
    · rw [if_pos hv]; exact hm.rodata hv
    · rw [if_neg hv]; exact w (k := 21) (by decide)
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
  · obtain ⟨h1, -, h3⟩ := tx_flat (img := img) (cow := cow) hm rid
    obtain ⟨h4, h5⟩ := h3 i hi
    exact (tx_mem (.inr (by show _ ≤ (txPtr rid + BitVec.ofNat 64 i).toNat; omega))).trans h5
  · have w0 := word i hi 0 8 (by decide) (by decide) (by decide)
    have w3 := word i hi 3 4 (by decide) (by decide) (by decide)
    rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at w0
    refine ⟨w0.trans (BitVec.setWidth_eq _), (word i hi 1 8 (by decide) (by decide) (by decide)).trans (BitVec.setWidth_eq _),
      (word i hi 2 8 (by decide) (by decide) (by decide)).trans (BitVec.setWidth_eq _), w3.trans ?_⟩
    show ((txEntryOf vm.mem cow i).flags.setWidth 64).setWidth 32 = _
    apply BitVec.eq_of_toNat_eq
    have := (txEntryOf vm.mem cow i).flags.isLt
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (a := (txEntryOf vm.mem cow i).flags.toNat) (b := 2 ^ 64) (by omega), Nat.mod_eq_of_lt this]
    rfl
  · have hfl : ((txLayout vm.mem cow).ext i).flags = if (vm.mem.extRegions[i]!).writable then (if cow i then 2 else 1) else 0 := rfl
    refine ⟨rfl, ?_, Nat.le_of_eq (elen i hi), fun _ => elen i hi, fun k hk => ?_, fun k h1 h2 => ?_⟩
    · rw [hfl]
      cases (vm.mem.extRegions[i]!).writable <;> cases cow i <;> decide
    · rw [elen i hi] at hk
      have hl := hm.extLen i hi
      have e : (((txLayout vm.mem cow).ext i).hostPtr + BitVec.ofNat 64 k).toNat = 2 ^ 44 + i * 2 ^ 33 + k := by
        rw [add_toNat (by rw [eptr i hi]; omega), eptr i hi]
      rw [high _ (by omega), e]
      exact account_byte hm hi hk
    · rw [elen i hi] at h1; omega
  · have := own sp h
    unfold HostSpan.canonicalLa48 la48UserLimit; omega
  · have := own sp h
    refine ⟨.inr ?_, .inr ?_⟩
    · show ctxAt.toNat + 0x918 ≤ sp.base.toNat; omega
    · show nativeAt.toNat + (80 * D + 4096) ≤ sp.base.toNat; omega
  · have := own sp h
    refine .inr ?_
    show codeAt.toNat + img.size ≤ sp.base.toNat; omega
  · have := (own sp h).1
    rw [e] at this
    exact absurd this (by decide)
  · have se : ∀ i, i < vm.mem.extRegions.size → (X64HostOracle.span (txLayout vm.mem cow) vm.mem (.ext i)).base.toNat = 2 ^ 44 + i * 2 ^ 33 ∧
        (X64HostOracle.span (txLayout vm.mem cow) vm.mem (.ext i)).len ≤ 2 ^ 32 := fun i hi => ⟨eptr i hi, Nat.le_trans (Nat.le_of_eq (elen i hi)) (hm.extLen i hi)⟩
    have st : (X64HostOracle.span (txLayout vm.mem cow) vm.mem .table).base.toNat = 2 ^ 43 ∧ (X64HostOracle.span (txLayout vm.mem cow) vm.mem .table).len ≤ 2 ^ 16 := ⟨tptr, by
      show 32 * vm.mem.extRegions.size ≤ _; omega⟩
    have sf : ∀ rid, (X64HostOracle.span (txLayout vm.mem cow) vm.mem (.flat rid)).base.toNat + (X64HostOracle.span (txLayout vm.mem cow) vm.mem (.flat rid)).len ≤ 2 ^ 43 :=
      fun rid => (tx_flat (img := img) (cow := cow) hm rid).2.1
    intro o o' h h' hne
    unfold HostSpan.disjoint
    cases o with
    | ext i =>
      have a1 := se i h
      cases o' with
      | ext j =>
        have a2 := se j h'
        have : i ≠ j := fun e => hne (by rw [e])
        omega
      | table => omega
      | flat r => have := sf r; omega
    | table =>
      cases o' with
      | ext j => have a2 := se j h'; omega
      | table => exact absurd rfl hne
      | flat r => have := sf r; omega
    | flat r =>
      have a1 := sf r
      cases o' with
      | ext j => have a2 := se j h'; omega
      | table => omega
      | flat r' =>
        have b := fun rid => show (X64HostOracle.span (txLayout vm.mem cow) vm.mem (.flat rid)).len ≤ 2 ^ 32 from hm.size rid
        have p1 : (X64HostOracle.span (txLayout vm.mem cow) vm.mem (.flat .rodata)).base.toNat = 2 ^ 41 := rfl
        have p2 : (X64HostOracle.span (txLayout vm.mem cow) vm.mem (.flat .stack)).base.toNat = 2 ^ 42 := rfl
        have p3 : (X64HostOracle.span (txLayout vm.mem cow) vm.mem (.flat .heap)).base.toNat = 5 * 2 ^ 40 := rfl
        have p4 : (X64HostOracle.span (txLayout vm.mem cow) vm.mem (.flat .input)).base.toNat = 6 * 2 ^ 40 := rfl
        have b1 := b r
        have b2 := b r'
        cases r <;> cases r' <;> first | exact absurd rfl hne | omega

/-- **`txState` is a C call.** -/
theorem txState_call (hm : TxMem ver vm.mem) (hD : D < 2 ^ 31) (hs : img.size < 2 ^ 31) :
    AbiCall ver (callEnv D img) (frameBase D) ra vm (txState D img ra cow vm) := by
  have e2 : codeAt.toNat = 0x100000000 := rfl
  have e1 : ctxAt.toNat = 0x200000000 := rfl
  have e3 : nativeAt.toNat = 0x10000000000 := rfl
  have hb := call_base hD
  have reg : ∀ f, r f (txState D img ra cow vm) = r f (w .PC codeAt (w (.GPR 31#5) (frameBase D + 192#64) (w (.GPR 30#5) ra (w (.GPR xCtx) ctxAt
      (set_program { ArmState.default with mem := txMemory img vm.mem cow } (wordsToProgram codeAt (imageWords img))))))) := fun f => by unfold txState; exact r_writeWords _ _ _ _ _
  have h22 : (callEnv D img).tramp (txState D img ra cow vm) = 0x500000#64 := tx_field (k := 22) (by decide)
  refine { err := ?_, ctx := ?_, link := ?_, sp := ?_, align := ?_, wf := call_wf hD hs, room := ?_, regs := ⟨fun i => ?_, ?_⟩
           memory := ⟨txLayout vm.mem cow, fun i _ => ?_, tx_mapped hm hD hs⟩
           ready := ⟨by rw [h22]; decide, ?_, fun x h1 h2 => ?_⟩ }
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
  · refine (tx_field (D := D) (img := img) (ra := ra) (cow := cow) (vm := vm) (k := i.val) (by omega)).trans ?_
    unfold txWord contextWord
    rw [ite_eq_left (by omega), ite_eq_left i.isLt]
  · exact tx_field (k := 11) (by decide)
  · show (if (vm.mem.extRegions[i]!).writable then (if cow i then (2 : BitVec 32) else 1) else 0) &&& 4 = 0
    cases (vm.mem.extRegions[i]!).writable <;> cases cow i <;> decide
  · rw [h22]
    show ¬ (codeAt.toNat ≤ _ ∧ _)
    rw [e2]
    exact fun h => absurd h.1 (by decide)
  · have h1 : codeAt.toNat ≤ x.toNat := h1
    have h2 : x.toNat < codeAt.toNat + img.size := h2
    refine (tx_mem (.inl (by omega))).trans ?_
    unfold txMemory
    rw [if_pos (by omega)]
    rfl

end

#trjitt_verify_axioms tx_mapped
#trjitt_verify_axioms txState_call

end Trjitt.Backend.Arm64ProgramSim

/-! ## 2. Runs -/

namespace Trjitt.Backend.Arm64ProgramWitness

open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.SvmSyscalls
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64Relocation
open Trjitt.Backend.Arm64ProgramSim Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64CoverCheck
open Trjitt.Backend.Arm64Cold (stepperB cold_of_check)
open Trjitt.Backend.Arm64MemCallProofs (AtWord)
open Trjitt.Backend.X64HostOracle (HostSide)
open Trjitt.Backend.X64EntryLive (TxMem)

/-- The start states: a transaction's memory, eleven registers. All contents are free. -/
structure TxBegins (ir : PackedIrProg) (vm : VmState) : Prop where
  entry : EntryState ir vm
  mem   : TxMem ir.version vm.mem

/-- **The image runs as the guest does**: `Runs` on the memory of a transaction. -/
def TxRuns (ir : PackedIrProg) (plan : MachPlan) {sys : SyscallHandler} (hsys : MemorySyscalls sys) (cow : Nat → Bool) (ra : BitVec 64)
    (vm : VmState) (code : ExitCode) (vmF : VmState) : Prop :=
  let img := (compileArm64 ir plan).code
  let D := ir.cfg.maxCallDepth
  ∃ hw : EnvWf (callEnv D img), (∃ (k : Nat) (m' : ArmState × HostSide), 1 ≤ k ∧
    StepN (oracleMachine (memoryHost ir.version (callEnv D img) hw hsys)) k (txState D img ra cow vm, .of vm) m' ∧
    Observed ctxAt (frameBase D + 192#64) ra code vmF m'.1) ∨ (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0)

variable {ir : PackedIrProg} {plan : MachPlan}

/-- **Every covered program with a small image, on every transaction**, once the cold stepper serves it. -/
theorem whole_tx_run {W : PackedIrState → ArmState → Prop} (hC : Covered ir plan) (hs : (compileArm64 ir plan).code.size < 2 ^ 31)
    {sys : SyscallHandler} (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys)
    (ra : BitVec 64) (cold : ∀ hw : EnvWf (callEnv ir.cfg.maxCallDepth (compileArm64 ir plan).code),
      Cold ir plan (memoryHost ir.version _ hw hsys) codeAt (frameBase ir.cfg.maxCallDepth + 192#64) ra (frameBase ir.cfg.maxCallDepth) W)
    (cow : Nat → Bool) (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : TxBegins ir vm) (hF : HasFrames ir → StackIn ir vm)
    (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) : TxRuns ir plan hsys cow ra vm code vmF := by
  unfold TxRuns
  intro img D
  have hd : D < 2 ^ 31 := hC.wf.callDepth_lt
  have hw : EnvWf (callEnv D img) := call_wf hd hs
  refine ⟨hw, ?_⟩
  have C := txState_call (ra := ra) (cow := cow) S.mem hd hs
  have X : Setting ir plan (memoryHost ir.version (callEnv D img) hw hsys) codeAt (frameBase D) :=
    { cov := hC, serves := memoryHost_serves _ _ _ hsys, img := by rw [← compiled_image hC.share]; exact call_image hs, wf := hw, room := C.room.2
      deep := fun _ => by rw [call_base hd]; show nativeAt.toNat + 192 + 80 * D ≤ _; omega
      place := fun _ => ⟨by decide, by decide⟩
      sysWf := hwf }
  exact covered_whole_run (sp := frameBase D + 192#64) (ra := ra) X (cold hw) fuel (m := (txState D img ra cow vm, .of vm))
    S.entry S.entry.regsWf rfl hF C.sp (by rw [← compiled_image hC.share]; exact tx_at hs) C hrun

/-- **The image runs as the guest does, and the accounts end as the guest left them**: `TxRuns` with the guest's final
    memory in the C caller's hands after `ok` (`ObservedMem`). -/
def TxRunsMem (ir : PackedIrProg) (plan : MachPlan) {sys : SyscallHandler} (hsys : MemorySyscalls sys) (cow : Nat → Bool) (ra : BitVec 64)
    (vm : VmState) (code : ExitCode) (vmF : VmState) : Prop :=
  let img := (compileArm64 ir plan).code
  let D := ir.cfg.maxCallDepth
  ∃ hw : EnvWf (callEnv D img), (∃ (k : Nat) (m' : ArmState × HostSide), 1 ≤ k ∧
    StepN (oracleMachine (memoryHost ir.version (callEnv D img) hw hsys)) k (txState D img ra cow vm, .of vm) m' ∧
    ObservedMem (callEnv D img) (frameBase D + 192#64) ra code vmF m'.1) ∨ (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0)

theorem TxRunsMem.runs {sys : SyscallHandler} {hsys : MemorySyscalls sys} {ir : PackedIrProg} {plan : MachPlan} {cow : Nat → Bool} {ra : BitVec 64}
    {vm vmF : VmState} {code : ExitCode} (h : TxRunsMem ir plan hsys cow ra vm code vmF) : TxRuns ir plan hsys cow ra vm code vmF := by
  obtain ⟨hw, ⟨k, m', h1, h2, h3, -⟩ | h⟩ := h
  · exact ⟨hw, .inl ⟨k, m', h1, h2, h3⟩⟩
  · exact ⟨hw, .inr h⟩

/-- A syscall that may write memory never halts with `ok`. -/
theorem memorySyscalls_notOk {sys : SyscallHandler} (hsys : MemorySyscalls sys) : SyscallsNotOk sys := fun hash vm vm' hr h => by
  have q := hsys.writes hash vm hr
  rw [h] at q
  exact q.1 rfl

/-- **Every covered program with a small image, on every transaction**, with the final memory, once the cold stepper serves it. -/
theorem whole_tx_run_mem {W : PackedIrState → ArmState → Prop} (hC : Covered ir plan) (hs : (compileArm64 ir plan).code.size < 2 ^ 31)
    {sys : SyscallHandler} (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys)
    (ra : BitVec 64) (cold : ∀ hw : EnvWf (callEnv ir.cfg.maxCallDepth (compileArm64 ir plan).code),
      ColdTo (ObservedMem (callEnv ir.cfg.maxCallDepth (compileArm64 ir plan).code) (frameBase ir.cfg.maxCallDepth + 192#64) ra) ir plan (memoryHost ir.version _ hw hsys) codeAt (frameBase ir.cfg.maxCallDepth + 192#64) ra (frameBase ir.cfg.maxCallDepth) W)
    (cow : Nat → Bool) (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : TxBegins ir vm) (hF : HasFrames ir → StackIn ir vm)
    (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) : TxRunsMem ir plan hsys cow ra vm code vmF := by
  unfold TxRunsMem
  intro img D
  have hd : D < 2 ^ 31 := hC.wf.callDepth_lt
  have hw : EnvWf (callEnv D img) := call_wf hd hs
  refine ⟨hw, ?_⟩
  have C := txState_call (ra := ra) (cow := cow) S.mem hd hs
  have X : Setting ir plan (memoryHost ir.version (callEnv D img) hw hsys) codeAt (frameBase D) :=
    { cov := hC, serves := memoryHost_serves _ _ _ hsys, img := by rw [← compiled_image hC.share]; exact call_image hs, wf := hw, room := C.room.2
      deep := fun _ => by rw [call_base hd]; show nativeAt.toNat + 192 + 80 * D ≤ _; omega
      place := fun _ => ⟨by decide, by decide⟩
      sysWf := hwf }
  exact covered_run_mem (sp := frameBase D + 192#64) (ra := ra) X (memorySyscalls_notOk hsys) (cold hw) fuel (m := (txState D img ra cow vm, .of vm))
    S.entry S.entry.regsWf rfl hF C.sp (by rw [← compiled_image hC.share]; exact tx_at hs) C hrun

/-- **Every checked program with a small image, on every transaction**, with the final memory. -/
theorem checked_tx_run_mem (hC : Covered ir plan) (hB : stepperB ir plan = true)
    (hs : (compileArm64 ir plan).code.size < 2 ^ 31) {sys : SyscallHandler} (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys)
    (ra : BitVec 64) (cow : Nat → Bool) (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : TxBegins ir vm) (hF : HasFrames ir → StackIn ir vm)
    (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) : TxRunsMem ir plan hsys cow ra vm code vmF := by
  have hd : ir.cfg.maxCallDepth < 2 ^ 31 := hC.wf.callDepth_lt
  refine whole_tx_run_mem (W := Arm64Cold.InText ir plan (callEnv ir.cfg.maxCallDepth (compileArm64 ir plan).code) codeAt (frameBase ir.cfg.maxCallDepth + 192#64) ra
    (frameBase ir.cfg.maxCallDepth)) hC hs hsys hwf ra (fun hw => ?_) cow fuel S hF hrun
  have X : Setting ir plan (memoryHost ir.version (callEnv ir.cfg.maxCallDepth (compileArm64 ir plan).code) hw hsys) codeAt (frameBase ir.cfg.maxCallDepth) :=
    { cov := hC, serves := memoryHost_serves _ _ _ hsys, img := by rw [← compiled_image hC.share]; exact call_image hs, wf := hw
      room := (txState_call (ra := ra) (cow := cow) S.mem hd hs).room.2
      deep := fun _ => by rw [call_base hd]; show nativeAt.toNat + 192 + 80 * _ ≤ _; omega
      place := fun _ => ⟨by decide, by decide⟩
      sysWf := hwf }
  exact cold_of_check X (endsMem (memorySyscalls_notOk hsys)) hB

/-- **A checked program with the built-in Solana syscalls**, with the final memory, for every configuration of them. -/
theorem solana_tx_run_mem (hC : Covered ir plan) (hB : stepperB ir plan = true)
    (hs : (compileArm64 ir plan).code.size < 2 ^ 31) (c : SyscallCfg)
    (ra : BitVec 64) (cow : Nat → Bool) (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : TxBegins ir vm) (hF : HasFrames ir → StackIn ir vm)
    (hrun : packedSemantics.runFuel ir (solanaBuiltinSyscallHandler c) fuel vm = .halt code vmF) :
    TxRunsMem ir plan (solanaBuiltin_memorySyscalls c) cow ra vm code vmF :=
  checked_tx_run_mem hC hB hs _ (solanaBuiltin_targetWf c) ra cow fuel S hF hrun

/-- **Every checked program with a small image, on every transaction.** -/
theorem checked_tx_run (hC : Covered ir plan) (hB : stepperB ir plan = true)
    (hs : (compileArm64 ir plan).code.size < 2 ^ 31) {sys : SyscallHandler} (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys)
    (ra : BitVec 64) (cow : Nat → Bool) (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : TxBegins ir vm) (hF : HasFrames ir → StackIn ir vm)
    (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) : TxRuns ir plan hsys cow ra vm code vmF :=
  (checked_tx_run_mem hC hB hs hsys hwf ra cow fuel S hF hrun).runs

/-- **A checked program with the built-in Solana syscalls**, for every configuration of them. -/
theorem solana_tx_run (hC : Covered ir plan) (hB : stepperB ir plan = true)
    (hs : (compileArm64 ir plan).code.size < 2 ^ 31) (c : SyscallCfg)
    (ra : BitVec 64) (cow : Nat → Bool) (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : TxBegins ir vm) (hF : HasFrames ir → StackIn ir vm)
    (hrun : packedSemantics.runFuel ir (solanaBuiltinSyscallHandler c) fuel vm = .halt code vmF) :
    TxRuns ir plan (solanaBuiltin_memorySyscalls c) cow ra vm code vmF :=
  (solana_tx_run_mem hC hB hs c ra cow fuel S hF hrun).runs

/-- **A verified program without the optimizer**, once `arm64CoverB` and `stepperB` accept it. What the
    reference interpreter computes with the built-in syscalls, the image computes, and the C caller holds the final memory. -/
theorem lifted_tx_run_mem {ver : Version} {text : ByteArray} {entry : Nat} {prog : VerifiedProgram}
    (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) (hsz : text.size / 8 < 2 ^ 23)
    {plan : MachPlan} (hp : plan = buildMachPlan (liftVerifiedProgramWithRaw prog text) (FastFrontend.buildBlockBoundsCfg (liftVerifiedProgramWithRaw prog text)))
    (checked : arm64CoverB (liftVerifiedProgramWithRaw prog text) plan = true)
    (c : SyscallCfg) (ra : BitVec 64)
    (served : stepperB (liftVerifiedProgramWithRaw prog text) plan = true)
    (cow : Nat → Bool) (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : TxBegins (liftVerifiedProgramWithRaw prog text) vm)
    (hF : HasFrames (liftVerifiedProgramWithRaw prog text) → StackIn (liftVerifiedProgramWithRaw prog text) vm)
    (hrun : Sbpf.runFuel prog (solanaBuiltinSyscallHandler c) fuel vm = .halt code vmF) :
    TxRunsMem (liftVerifiedProgramWithRaw prog text) plan (solanaBuiltin_memorySyscalls c) cow ra vm code vmF := by
  have wf := verifyProgramWithConfig_targetIrWf _ _ _ _ (targetConfigWf_forVersion ver) _ verified hsz
  have canon : CanonicalPlanWf packedSemantics (liftVerifiedProgramWithRaw prog text) plan := by
    rw [hp]; exact buildMachPlan_canonicalWf _ wf.toPackedIrWf wf.numSlots_lt
  have hC := covered_of_check wf canon (fun h => X64ProgramWitness.lifted_frameSafe verified wf ((verifyProgramWithConfig_raw_operandOk verified).1 ▸ h.fixed wf)) checked
  exact checked_tx_run_mem hC served (image_fits hC checked) _ (solanaBuiltin_targetWf c) ra cow fuel S hF
    ((verifyProgramWithConfig_liftWithRaw_eq_sbpf ver text entry (.forVersion ver) prog verified (by omega) _ fuel vm).trans hrun)

theorem lifted_tx_run {ver : Version} {text : ByteArray} {entry : Nat} {prog : VerifiedProgram}
    (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) (hsz : text.size / 8 < 2 ^ 23)
    {plan : MachPlan} (hp : plan = buildMachPlan (liftVerifiedProgramWithRaw prog text) (FastFrontend.buildBlockBoundsCfg (liftVerifiedProgramWithRaw prog text)))
    (checked : arm64CoverB (liftVerifiedProgramWithRaw prog text) plan = true)
    (c : SyscallCfg) (ra : BitVec 64)
    (served : stepperB (liftVerifiedProgramWithRaw prog text) plan = true)
    (cow : Nat → Bool) (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : TxBegins (liftVerifiedProgramWithRaw prog text) vm)
    (hF : HasFrames (liftVerifiedProgramWithRaw prog text) → StackIn (liftVerifiedProgramWithRaw prog text) vm)
    (hrun : Sbpf.runFuel prog (solanaBuiltinSyscallHandler c) fuel vm = .halt code vmF) :
    TxRuns (liftVerifiedProgramWithRaw prog text) plan (solanaBuiltin_memorySyscalls c) cow ra vm code vmF :=
  (lifted_tx_run_mem verified hsz hp checked c ra served cow fuel S hF hrun).runs

/-- **Every verified program without the optimizer, on every transaction**, against the reference interpreter. No block and no instruction
    is evaluated; `arm64FitsB` is about the entry and the emitted image. -/
theorem lifted_universal_tx_run_mem {ver : Version} {text : ByteArray} {entry : Nat} {prog : VerifiedProgram}
    (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) (hsz : text.size / 8 < 2 ^ 23)
    (hfits : arm64FitsB (liftVerifiedProgramWithRaw prog text) = true) (c : SyscallCfg) (ra : BitVec 64)
    (cow : Nat → Bool) (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : TxBegins (liftVerifiedProgramWithRaw prog text) vm)
    (hF : HasFrames (liftVerifiedProgramWithRaw prog text) → StackIn (liftVerifiedProgramWithRaw prog text) vm)
    (hrun : Sbpf.runFuel prog (solanaBuiltinSyscallHandler c) fuel vm = .halt code vmF) :
    TxRunsMem (liftVerifiedProgramWithRaw prog text) (X64PlannerCover.planOf (liftVerifiedProgramWithRaw prog text)) (solanaBuiltin_memorySyscalls c) cow ra vm code vmF :=
  have h := lifted_checks verified hsz hfits
  lifted_tx_run_mem verified hsz rfl h.1 c ra h.2 cow fuel S hF hrun

/-! ## Through the optimizer -/

theorem TxRunsMem.congr {sys : SyscallHandler} {hsys : MemorySyscalls sys} {cow : Nat → Bool} {ra : BitVec 64} {vm vmF vmF' : VmState} {code : ExitCode}
    (h : TxRunsMem ir plan hsys cow ra vm code vmF) (hpc : vmF'.pc = vmF.pc) (hcu : vmF'.cu = vmF.cu) (hm : vmF'.mem = vmF.mem) (hr : code = .ok → vmF'.getReg 0 = vmF.getReg 0) :
    TxRunsMem ir plan hsys cow ra vm code vmF' := by
  obtain ⟨hw, ⟨k, m', h1, h2, h3, h4⟩ | ⟨h1, h2⟩⟩ := h
  · exact ⟨hw, .inl ⟨k, m', h1, h2, ⟨h3.err, h3.pc, h3.sp, h3.exit, h3.abort, by rw [hcu]; exact h3.cu, by rw [hpc]; exact h3.halt, fun e => by rw [hr e]; exact h3.r0 e⟩, fun e => by rw [hm]; exact h4 e⟩⟩
  · exact ⟨hw, .inr ⟨h1, by rw [hcu]; exact h2⟩⟩

section Optimized
variable {ver : Version} {text : ByteArray} {entry : Nat} {prog : VerifiedProgram}

/-- **A verified program through an optimizer pass, on a transaction**: a C call of the image returns what the run of the program as
    verified returns, and leaves its final memory. -/
theorem pass_tx_run_mem (opt : VerifiedPackedPass packedSemantics.runFuel) (wf : TargetIrWf (opt.run (liftVerifiedProgramWithRaw prog text)))
    (safe : ver.manualStackFrameBump = false → Trjitt.Ir.FrameSafe (opt.run (liftVerifiedProgramWithRaw prog text)))
    (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog)
    (hver : (opt.run (liftVerifiedProgramWithRaw prog text)).version = (liftVerifiedProgramWithRaw prog text).version)
    (hcfg : (opt.run (liftVerifiedProgramWithRaw prog text)).cfg = (liftVerifiedProgramWithRaw prog text).cfg) {plan : MachPlan}
    (hp : plan = buildMachPlan (opt.run (liftVerifiedProgramWithRaw prog text)) (FastFrontend.buildBlockBoundsCfg (opt.run (liftVerifiedProgramWithRaw prog text))))
    (checked : arm64CoverB (opt.run (liftVerifiedProgramWithRaw prog text)) plan = true) (served : stepperB (opt.run (liftVerifiedProgramWithRaw prog text)) plan = true)
    {sys : SyscallHandler} (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys) (ra : BitVec 64) (cow : Nat → Bool) (fuel : Nat) {vm vmF : VmState} {code : ExitCode}
    (S : TxBegins (liftVerifiedProgramWithRaw prog text) vm) (hF : StackIn (liftVerifiedProgramWithRaw prog text) vm)
    (hrun : packedSemantics.runFuel (liftVerifiedProgramWithRaw prog text) sys fuel vm = .halt code vmF) :
    TxRunsMem (opt.run (liftVerifiedProgramWithRaw prog text)) plan hsys cow ra vm code vmF := by
  have canon : CanonicalPlanWf packedSemantics (opt.run (liftVerifiedProgramWithRaw prog text)) plan := by
    rw [hp]; exact buildMachPlan_canonicalWf _ wf.toPackedIrWf wf.numSlots_lt
  have hC := covered_of_check wf canon (fun h => safe ((hver.trans (verifyProgramWithConfig_raw_operandOk verified).1) ▸ h.fixed wf)) checked
  obtain ⟨he, hm⟩ := S
  have S' : TxBegins (opt.run (liftVerifiedProgramWithRaw prog text)) vm := ⟨⟨he.regsWf, he.pc.trans (opt.entryPc_eq _).symm, he.frames⟩, by rw [hver]; exact hm⟩
  have hF' : StackIn (opt.run (liftVerifiedProgramWithRaw prog text)) vm := ⟨hF.writable, by rw [hver, hcfg]; exact hF.covers⟩
  have hs := opt.sound (liftVerifiedProgramWithRaw prog text) sys hwf.pcWf fuel vm he
  rw [hrun] at hs
  revert hs
  cases ho : packedSemantics.runFuel (opt.run (liftVerifiedProgramWithRaw prog text)) sys fuel vm with
  | cont => intro hs; exact hs.elim
  | halt code' vmF' =>
    intro hs
    obtain ⟨rfl, q1, q2, q3, q4, q5⟩ := hs
    exact (checked_tx_run_mem hC served (image_fits hC checked) hsys hwf ra cow fuel S' (fun _ => hF') ho).congr q1.symm q2.symm q4.symm fun e => (q5 e).symm

/-- **A Solana program through the Quick pipeline, on a transaction**: what the reference interpreter computes with the built-in syscalls, the image computes, and the
    C caller holds the final memory. Mainnet's SPL Token passes the evaluations. -/
theorem quick_solana_run_mem (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) (hsz : text.size / 8 < 2 ^ 23) {ir : PackedIrProg}
    (hir : ir = FusedPipeline.optimizePackedQuick.run (liftVerifiedProgramWithRaw prog text)) {plan : MachPlan} (hp : plan = buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir))
    (checked : arm64CoverB ir plan = true) (served : stepperB ir plan = true) (c : SyscallCfg) (ra : BitVec 64) (cow : Nat → Bool) (fuel : Nat) {vm vmF : VmState} {code : ExitCode}
    (S : TxBegins (liftVerifiedProgramWithRaw prog text) vm) (hF : StackIn (liftVerifiedProgramWithRaw prog text) vm)
    (hrun : Sbpf.runFuel prog (solanaBuiltinSyscallHandler c) fuel vm = .halt code vmF) : TxRunsMem ir plan (solanaBuiltin_memorySyscalls c) cow ra vm code vmF := by
  subst hir
  have wf0 := verifyProgramWithConfig_targetIrWf _ _ _ _ (targetConfigWf_forVersion ver) _ verified hsz
  have hh := SameHeader.of_hdr (FusedPipeline.optimizePackedQuick_hdr (liftVerifiedProgramWithRaw prog text))
  exact pass_tx_run_mem _ (optimizePackedQuick_targetIrWf _ wf0 (fresh_lifted prog text)) (fun hv => optimizedQuick_frameSafe verified hv) verified hh.1 hh.2.1 hp checked served _ (solanaBuiltin_targetWf c) ra cow fuel S hF
    ((verifyProgramWithConfig_liftWithRaw_eq_sbpf ver text entry (.forVersion ver) prog verified (by omega) _ fuel vm).trans hrun)

/-- The same through the full pipeline, for the programs that pass. -/
theorem full_solana_run_mem (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) (hsz : text.size / 8 < 2 ^ 23) {ir : PackedIrProg}
    (hir : ir = FusedPipeline.optimizePackedFusedFull.run (liftVerifiedProgramWithRaw prog text)) {plan : MachPlan} (hp : plan = buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir))
    (checked : arm64CoverB ir plan = true) (served : stepperB ir plan = true) (c : SyscallCfg) (ra : BitVec 64) (cow : Nat → Bool) (fuel : Nat) {vm vmF : VmState} {code : ExitCode}
    (S : TxBegins (liftVerifiedProgramWithRaw prog text) vm) (hF : StackIn (liftVerifiedProgramWithRaw prog text) vm)
    (hrun : Sbpf.runFuel prog (solanaBuiltinSyscallHandler c) fuel vm = .halt code vmF) : TxRunsMem ir plan (solanaBuiltin_memorySyscalls c) cow ra vm code vmF := by
  have wf0 := verifyProgramWithConfig_targetIrWf _ _ _ _ (targetConfigWf_forVersion ver) _ verified hsz
  have h1 := optimizePackedFusedFull_targetIrWf _ wf0 (fresh_lifted prog text)
  have h2 := fun hv => optimizedFull_frameSafe verified hv
  obtain ⟨h3, h4, -⟩ := optimizePackedFusedFull_header (liftVerifiedProgramWithRaw prog text)
  generalize FusedPipeline.optimizePackedFusedFull = opt at *
  subst hir
  exact pass_tx_run_mem opt h1 h2 verified h3 h4 hp checked served _ (solanaBuiltin_targetWf c) ra cow fuel S hF
    ((verifyProgramWithConfig_liftWithRaw_eq_sbpf ver text entry (.forVersion ver) prog verified (by omega) _ fuel vm).trans hrun)

end Optimized

#trjitt_verify_axioms whole_tx_run
#trjitt_verify_axioms lifted_tx_run
#trjitt_verify_axioms lifted_tx_run_mem
#trjitt_verify_axioms lifted_universal_tx_run_mem
#trjitt_verify_axioms checked_tx_run
#trjitt_verify_axioms solana_tx_run
#trjitt_verify_axioms whole_tx_run_mem
#trjitt_verify_axioms checked_tx_run_mem
#trjitt_verify_axioms solana_tx_run_mem
#trjitt_verify_axioms pass_tx_run_mem
#trjitt_verify_axioms quick_solana_run_mem
#trjitt_verify_axioms full_solana_run_mem

end Trjitt.Backend.Arm64ProgramWitness
