import Trjitt.Backend.X64MemGuest

/-!
# An answer is the handler's answer

`copied_sys`, `set_sys`, `differed_sys`: when the routine answered a call, the pure handler
`solanaBuiltinSyscallHandler` continues from the same guest state, with `r0 = 0` and 10 units
less, and with exactly the guest memory the host now holds.
-/

namespace Trjitt.Backend.X64MemRoutine
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec ZellicX86 Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.FrameSpec Trjitt.Emit.MemAndCallSim Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Stepper Trjitt.Emit.X64Encoder
open Trjitt.Backend.BackwardBuf (copySlice_inPlace_get!_mid copySlice_inPlace_get!_left copySlice_inPlace_get!_right)
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64HostOracle
open Trjitt.Backend.X64StoreFault Trjitt.Backend.X64StoreFaultGuest Trjitt.Backend.X64MemFill
open Trjitt.Backend.X64OpSimMem (WinPtr)
open Trjitt.SvmSyscalls Trjitt.DiscreteExtRegions

/-! ## Byte arrays -/

theorem blit_size {dst src : ByteArray} {o so n : Nat} : (blitBytesSlice dst o src so n).size = dst.size := blitBytesSlice_size _ _ _ _ _

theorem blit_eq {dst src : ByteArray} {o so n : Nat} (h1 : so + n ≤ src.size) (h2 : o + n ≤ dst.size) :
    blitBytesSlice dst o src so n = src.copySlice so dst o n false := by
  unfold blitBytesSlice; simp [h1, h2]

theorem blit_in {dst src : ByteArray} {o so n i : Nat} (h1 : so + n ≤ src.size) (h2 : o + n ≤ dst.size) (hi : i < n) :
    (blitBytesSlice dst o src so n).get! (o + i) = src.get! (so + i) := by
  rw [blit_eq h1 h2]; exact copySlice_inPlace_get!_mid _ _ _ _ _ _ _ h1 h2 hi

theorem blit_out {dst src : ByteArray} {o so n j : Nat} (h1 : so + n ≤ src.size) (h2 : o + n ≤ dst.size) (hj : j < dst.size)
    (h : j < o ∨ o + n ≤ j) : (blitBytesSlice dst o src so n).get! j = dst.get! j := by
  rw [blit_eq h1 h2]
  rcases h with h | h
  · exact copySlice_inPlace_get!_left _ _ _ _ _ _ _ h1 h2 h
  · exact copySlice_inPlace_get!_right _ _ _ _ _ _ _ h1 h2 h hj

theorem fill_go (o : Nat) (v : UInt8) : ∀ (k : Nat) (acc : ByteArray) (j : Nat), o + k ≤ acc.size →
    (fillBytesSpec.go o v k acc).get! j = if o ≤ j ∧ j < o + k then v else acc.get! j := by
  intro k
  induction k with
  | zero => intro acc j _; rw [fillBytesSpec.go, ite_eq_right (by omega)]
  | succ k ih =>
    intro acc j h
    rw [fillBytesSpec.go, ih _ _ (by rw [ByteArray.size_set!]; omega)]
    by_cases hj : j = o + k
    · subst hj
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      exact Trjitt.Ir.byteArray_get!_set!_self_pb _ _ _ (by omega)
    · rw [Trjitt.Ir.byteArray_get!_set!_ne_pb _ _ _ _ (Ne.symm hj)]
      by_cases h1 : o ≤ j ∧ j < o + k
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]

theorem fill_get {b : ByteArray} {o n j : Nat} {v : UInt8} (h : o + n ≤ b.size) :
    (fillBytes b o n v).get! j = if o ≤ j ∧ j < o + n then v else b.get! j := fill_go o v n b j h

/-! ## The compare -/

theorem cmp_go_eq (b1 b2 : ByteArray) : ∀ (n i1 i2 : Nat), (∀ j, j < n → b1.get! (i1 + j) = b2.get! (i2 + j)) →
    compareBytesDiffAt.go b1 b2 i1 i2 n = 0 := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro i1 i2 h
    have h0 := h 0 (by omega)
    rw [Nat.add_zero, Nat.add_zero] at h0
    unfold compareBytesDiffAt.go
    simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact ih _ _ fun j hj => by have := h (j + 1) (by omega); rwa [show i1 + 1 + j = i1 + (j + 1) by omega, show i2 + 1 + j = i2 + (j + 1) by omega]

theorem cmp_go_ne (b1 b2 : ByteArray) : ∀ (i n i1 i2 : Nat), i < n → (∀ j, j < i → b1.get! (i1 + j) = b2.get! (i2 + j)) →
    b1.get! (i1 + i) ≠ b2.get! (i2 + i) →
    compareBytesDiffAt.go b1 b2 i1 i2 n = Int32.ofUInt32 ((b1.get! (i1 + i)).toUInt32 - (b2.get! (i2 + i)).toUInt32) := by
  intro i
  induction i with
  | zero =>
    intro n i1 i2 hi _ hne
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_zero, Nat.add_zero] at hne ⊢
    unfold compareBytesDiffAt.go
    simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte, Nat.add_zero]
  | succ i ih =>
    intro n i1 i2 hi h hne
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h0 := h 0 (by omega)
    rw [Nat.add_zero, Nat.add_zero] at h0
    unfold compareBytesDiffAt.go
    simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [ih n (i1 + 1) (i2 + 1) (by omega) (fun j hj => by have := h (j + 1) (by omega); rwa [show i1 + 1 + j = i1 + (j + 1) by omega, show i2 + 1 + j = i2 + (j + 1) by omega])
      (by rwa [show i1 + 1 + i = i1 + (i + 1) by omega, show i2 + 1 + i = i2 + (i + 1) by omega]),
      show i1 + 1 + i = i1 + (i + 1) by omega, show i2 + 1 + i = i2 + (i + 1) by omega]

theorem diff_is {a b : Nat → Byte} {b1 b2 : ByteArray} {o1 o2 n : Nat} {r : BitVec 32} (h : Diff a b n r)
    (ha : ∀ i, i < n → a i = (b1.get! (o1 + i)).toBitVec) (hb : ∀ i, i < n → b i = (b2.get! (o2 + i)).toBitVec) :
    (compareBytesDiffAt b1 o1 b2 o2 n).toUInt32.toBitVec = r := by
  have inj : ∀ {x y : UInt8}, x.toBitVec = y.toBitVec ↔ x = y := fun {x y} => ⟨fun h => UInt8.eq_of_toBitVec_eq h, fun h => by rw [h]⟩
  rcases h with ⟨q, rfl⟩ | ⟨i, hi, q, hne, rfl⟩
  · unfold compareBytesDiffAt
    rw [cmp_go_eq _ _ _ _ _ fun j hj => inj.mp (by rw [← ha j hj, ← hb j hj]; exact q j hj)]
    rfl
  · unfold compareBytesDiffAt
    rw [cmp_go_ne _ _ i _ _ _ hi (fun j hj => inj.mp (by rw [← ha j (by omega), ← hb j (by omega)]; exact q j hj))
      (fun e => hne (by rw [ha i hi, hb i hi, e]))]
    rw [ha i hi, hb i hi]
    rfl

/-! ## The handler -/

section
variable {prof : Profile} {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {HL : HostLayout} {c : SyscallCfg} {vm : VmState}
  {s0 s' : State} {hp n : Nat}

/-- The guest state after an answered call. -/
def answer (vm : VmState) (m : GuestMem) : VmState := { vm with cu := vm.cu - 10, mem := m }.setReg 0 0

theorem units_ok (hcu : 0 ≤ vm.cu.toInt) (h10 : 10 ≤ vm.cu.toUInt64.toNat) {l : UInt64} (hl : l.toNat < 2750) :
    consumeCu vm (memOpCuCost l) = some { vm with cu := vm.cu - 10 } := by
  have hc : memOpCuCost l = 10 := by
    unfold memOpCuCost
    have h : (l / 250).toNat ≤ 10 := by
      rw [UInt64.toNat_div]
      show l.toNat / 250 ≤ 10
      omega
    dsimp only
    split
    · rename_i h'
      rw [ge_iff_le, UInt64.le_iff_toNat_le] at h'
      exact UInt64.toNat_inj.mp (Nat.le_antisymm h h')
    · rfl
  have h1 : ¬ (vm.cu < 0) := by rw [Int64.lt_iff_toInt_lt]; show ¬ vm.cu.toInt < 0; omega
  have h2 : ¬ ((10 : UInt64) > vm.cu.toUInt64) := by rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]; show ¬ _ < 10; omega
  unfold consumeCu
  simp only [hc, h1, h2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem copied_sys (hc : c.vm = cfg) (hg : cfg.enableStackFrameGaps = false) {hash : UInt32} (hh : hash = SYS_SOL_MEMCPY ∨ hash = SYS_SOL_MEMMOVE)
    (hcu : 0 ≤ vm.cu.toInt) (h15 : s0.cpu.gpr.get r15 = vm.cu.toBitVec) (hn : (vm.getReg 3).toNat = n)
    (h : Copied prof ver env HL vm.mem s0 hp (vm.getReg 1) (vm.getReg 2) n s') :
    ∃ m', solanaBuiltinSyscallHandler c hash vm = .cont (answer vm m') ∧ GuestMapped ver prof.feat env HL m' s' ∧
      ∃ sC D, EnvOk prof.feat env sC ∧ Answered env s0 hp sC D n (fun i => s'.proc.mm.mem.readByte (D.add i)) s' ∧ GuestMapped ver prof.feat env HL vm.mem sC ∧
        (∃ va, WinPtr HL vm.mem va n true D) ∧
        m'.extRegions.size = vm.mem.extRegions.size ∧
        ∀ i, i < vm.mem.extRegions.size → (m'.extRegions[i]!).data.size = (vm.mem.extRegions[i]!).data.size := by
  subst hc
  obtain ⟨sC, D, S, hm, henv, wD, wS, h0, hlt, h10, hap, hA⟩ := h
  obtain ⟨buf, so, R, hso, hrd⟩ := read_slice hm hg wS h0 hn
  obtain ⟨d, off, L, hwr, hoff, hv, hD, hfit⟩ := write_slice hm hg wD h0 hn
  have hA' := hA
  obtain ⟨frC, hpk, g', mem, vec, cf, zf, is, fr, hval, -⟩ := hA
  have hne : (vm.getReg 3 == 0) = false := by rw [beq_eq_false_iff_ne]; intro e; rw [e] at hn; simp at hn; omega
  have hpos : (vm.getReg 3 > 0) := by rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hn]; exact h0
  have hb : blitGuestSliceFrom c.vm vm.mem (vm.getReg 1) buf so (vm.getReg 3) =
      some (vm.mem.setSlice d (blitBytesSlice (d.region vm.mem).data off buf so n)) := by
    unfold blitGuestSliceFrom
    rw [hne, L]
    simp only [Bool.false_eq_true, ↓reduceIte, hwr, hn]
  have hu := units_ok (vm := vm) hcu (by have : vm.cu.toUInt64.toNat = vm.cu.toBitVec.toNat := rfl; rw [this, ← h15]; exact h10) (by rw [hn]; exact hlt)
  have hdiff : ¬ absDiffU64 (vm.getReg 1) (vm.getReg 2) < vm.getReg 3 := by
    unfold absDiffU64
    rw [UInt64.lt_iff_toNat_lt, hn]
    split
    · rename_i hge
      rw [UInt64.toNat_sub_of_le _ _ hge]
      rw [ge_iff_le, UInt64.le_iff_toNat_le] at hge
      omega
    · rename_i hge
      have hle : vm.getReg 1 ≤ vm.getReg 2 := by rw [UInt64.le_iff_toNat_le]; rw [ge_iff_le, UInt64.le_iff_toNat_le] at hge; omega
      rw [UInt64.toNat_sub_of_le _ _ hle]
      rw [UInt64.le_iff_toNat_le] at hle
      omega
  refine ⟨vm.mem.setSlice d (blitBytesSlice (d.region vm.mem).data off buf so n), ?_, ?_, sC, D, henv, ?_, hm, ⟨_, wD⟩, setSlice_ext_eq blit_size⟩
  · rcases hh with rfl | rfl
    · simp only [solanaBuiltinSyscallHandler, show (SYS_SOL_MEMCPY == SYS_ABORT) = false by decide, show (SYS_SOL_MEMCPY == SYS_SOL_PANIC) = false by decide,
        show (SYS_SOL_MEMCPY == SYS_SOL_LOG) = false by decide, show (SYS_SOL_MEMCPY == SYS_SOL_LOG_64) = false by decide,
        show (SYS_SOL_MEMCPY == SYS_SOL_LOG_COMPUTE_UNITS) = false by decide, BEq.rfl, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hu, hdiff, decide_false, Bool.and_false, R, hb]
      rfl
    · simp only [solanaBuiltinSyscallHandler, show (SYS_SOL_MEMMOVE == SYS_ABORT) = false by decide, show (SYS_SOL_MEMMOVE == SYS_SOL_PANIC) = false by decide,
        show (SYS_SOL_MEMMOVE == SYS_SOL_LOG) = false by decide, show (SYS_SOL_MEMMOVE == SYS_SOL_LOG_64) = false by decide, show (SYS_SOL_MEMMOVE == SYS_SOL_MEMCPY) = false by decide,
        show (SYS_SOL_MEMMOVE == SYS_SOL_LOG_COMPUTE_UNITS) = false by decide, BEq.rfl, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hu, R, hb]
      rfl
  · subst hD
    refine mapped_setSlice (V := fun i => sC.proc.mm.mem.readByte (S.add i)) hm henv hv hfit blit_size (fun i hi => ?_)
      (fun j hj ho => blit_out hso hoff (by rw [blit_size] at hj; exact hj) ho) (is.pkru.trans hpk.symm) (by rw [is.mem]; exact fr) (fun i hi => by rw [is.mem]; exact hval i hi)
    rw [blit_in hso hoff hi]; exact (hrd i hi).symm
  · obtain ⟨q1, q2, g2, mem2, v2, c2, z2, is2, fr2, hv2, rest⟩ := hA'
    exact ⟨q1, q2, g2, mem2, v2, c2, z2, is2, fr2, fun i _ => by rw [is2.mem], rest⟩

theorem set_sys (hc : c.vm = cfg) (hg : cfg.enableStackFrameGaps = false)
    (hcu : 0 ≤ vm.cu.toInt) (h15 : s0.cpu.gpr.get r15 = vm.cu.toBitVec) (hn : (vm.getReg 3).toNat = n)
    (h : Set prof ver env HL vm.mem s0 hp (vm.getReg 1) (vm.getReg 2) n s') :
    ∃ m', solanaBuiltinSyscallHandler c SYS_SOL_MEMSET vm = .cont (answer vm m') ∧ GuestMapped ver prof.feat env HL m' s' ∧
      ∃ sC D, EnvOk prof.feat env sC ∧ Answered env s0 hp sC D n (fun i => s'.proc.mm.mem.readByte (D.add i)) s' ∧ GuestMapped ver prof.feat env HL vm.mem sC ∧
        (∃ va, WinPtr HL vm.mem va n true D) ∧
        m'.extRegions.size = vm.mem.extRegions.size ∧
        ∀ i, i < vm.mem.extRegions.size → (m'.extRegions[i]!).data.size = (vm.mem.extRegions[i]!).data.size := by
  subst hc
  obtain ⟨sC, D, hm, henv, wD, h0, hlt, h10, hA⟩ := h
  obtain ⟨d, off, L, hwr, hoff, hv, hD, hfit⟩ := write_slice hm hg wD h0 hn
  have hA' := hA
  obtain ⟨frC, hpk, g', mem, vec, cf, zf, is, fr, hval, -⟩ := hA
  have hne : (vm.getReg 3 == 0) = false := by rw [beq_eq_false_iff_ne]; intro e; rw [e] at hn; simp at hn; omega
  have hb : fillGuestSlice c.vm vm.mem (vm.getReg 1) (vm.getReg 3) (vm.getReg 2).toUInt8 =
      some (vm.mem.setSlice d (fillBytes (d.region vm.mem).data off n (vm.getReg 2).toUInt8)) := by
    unfold fillGuestSlice
    rw [hne, L]
    simp only [Bool.false_eq_true, ↓reduceIte, hwr, hn]
  have hu := units_ok (vm := vm) hcu (by have : vm.cu.toUInt64.toNat = vm.cu.toBitVec.toNat := rfl; rw [this, ← h15]; exact h10) (by rw [hn]; exact hlt)
  refine ⟨vm.mem.setSlice d (fillBytes (d.region vm.mem).data off n (vm.getReg 2).toUInt8), ?_, ?_, sC, D, henv, ?_, hm, ⟨_, wD⟩, setSlice_ext_eq (fillBytes_size _ off n (vm.getReg 2).toUInt8)⟩
  rotate_left
  · subst hD
    refine mapped_setSlice (V := fun _ => (vm.getReg 2).toBitVec.setWidth 8) hm henv hv hfit (fillBytes_size _ off n (vm.getReg 2).toUInt8) (fun i hi => ?_)
      (fun j hj ho => ?_) (is.pkru.trans hpk.symm) (by rw [is.mem]; exact fr) (fun i hi => by rw [is.mem]; exact hval i hi)
    · rw [fill_get hoff, ite_eq_left (by omega)]; rfl
    · rw [fill_get hoff, ite_eq_right (by omega)]
  · obtain ⟨q1, q2, g2, mem2, v2, c2, z2, is2, fr2, hv2, rest⟩ := hA'
    exact ⟨q1, q2, g2, mem2, v2, c2, z2, is2, fr2, fun i _ => by rw [is2.mem], rest⟩
  · simp only [solanaBuiltinSyscallHandler, show (SYS_SOL_MEMSET == SYS_ABORT) = false by decide, show (SYS_SOL_MEMSET == SYS_SOL_PANIC) = false by decide,
      show (SYS_SOL_MEMSET == SYS_SOL_LOG) = false by decide, show (SYS_SOL_MEMSET == SYS_SOL_LOG_64) = false by decide, show (SYS_SOL_MEMSET == SYS_SOL_MEMCPY) = false by decide,
      show (SYS_SOL_MEMSET == SYS_SOL_MEMMOVE) = false by decide,
      show (SYS_SOL_MEMSET == SYS_SOL_LOG_COMPUTE_UNITS) = false by decide, BEq.rfl, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hu, hb]
    rfl

theorem le32_get (v : UInt32) {i : Nat} (hi : i < 4) : ((le32Bytes v).get! i).toBitVec = (v.toBitVec >>> (8 * i)).setWidth 8 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> rfl

theorem differed_sys (hc : c.vm = cfg) (hg : cfg.enableStackFrameGaps = false)
    (hcu : 0 ≤ vm.cu.toInt) (h15 : s0.cpu.gpr.get r15 = vm.cu.toBitVec) (hn : (vm.getReg 3).toNat = n)
    (h : Differed prof ver env HL vm.mem s0 hp (vm.getReg 1) (vm.getReg 2) (vm.getReg 4) n s') :
    ∃ m', solanaBuiltinSyscallHandler c SYS_SOL_MEMCMP vm = .cont (answer vm m') ∧ GuestMapped ver prof.feat env HL m' s' ∧
      ∃ sC D, EnvOk prof.feat env sC ∧ Answered env s0 hp sC D 4 (fun i => s'.proc.mm.mem.readByte (D.add i)) s' ∧ GuestMapped ver prof.feat env HL vm.mem sC ∧
        (∃ va, WinPtr HL vm.mem va 4 true D) ∧
        m'.extRegions.size = vm.mem.extRegions.size ∧
        ∀ i, i < vm.mem.extRegions.size → (m'.extRegions[i]!).data.size = (vm.mem.extRegions[i]!).data.size := by
  subst hc
  obtain ⟨sC, A, B, D, r, hm, henv, wA, wB, wD, t2, tl, t4, h0, hlt, h10, hdf, hA⟩ := h
  obtain ⟨b1, o1, R1, -, q1⟩ := read_slice hm hg wA h0 hn
  obtain ⟨b2, o2, R2, -, q2⟩ := read_slice hm hg wB h0 hn
  obtain ⟨d, off, L, hwr, hoff, hv, hD, hfit⟩ := write_slice (len := 4) hm hg wD (by omega) rfl
  have hr := diff_is hdf q1 q2
  have hA' := hA
  obtain ⟨frC, hpk, g', mem, vec, cf, zf, is, fr, hval, -⟩ := hA
  have hs4 : (le32Bytes (compareBytesDiffAt b1 o1 b2 o2 n).toUInt32).size = 4 := rfl
  have hb : writeGuestSlice c.vm vm.mem (vm.getReg 4) (le32Bytes (compareBytesDiffAt b1 o1 b2 o2 (vm.getReg 3).toNat).toUInt32) =
      some (vm.mem.setSlice d (blitBytesSlice (d.region vm.mem).data off (le32Bytes (compareBytesDiffAt b1 o1 b2 o2 n).toUInt32) 0 4)) := by
    rw [hn]
    unfold writeGuestSlice blitGuestSliceFrom
    rw [hs4]
    simp only [show ((4 : Nat) == 0) = false by decide, show ¬ (4 ≥ UInt64.size) by decide, show (UInt64.ofNat 4 == 0) = false by decide,
      show UInt64.ofNat 4 = (4 : UInt64) from rfl, show ((4 : UInt64) == 0) = false by decide, L, Bool.false_eq_true, ↓reduceIte, hwr, show (4 : UInt64).toNat = 4 from rfl]
  have hu := units_ok (vm := vm) hcu (by have : vm.cu.toUInt64.toNat = vm.cu.toBitVec.toNat := rfl; rw [this, ← h15]; exact h10) (by rw [hn]; exact hlt)
  have hsv : vm.mem.stack.vaddr.toNat = 2 * 2 ^ 32 := by
    rw [show vm.mem.stack.vaddr = _ from hm.flat_vaddr .stack (by decide)]; rfl
  have hal : hostAligned c vm.mem (vm.getReg 4) 4 4 = true := by
    unfold hostAligned hostOffset
    rw [slice_flat hg, offset_hit (r := vm.mem.stack) (len := 4) (by omega) (by show _ + 4 ≤ _; omega)]
    simp only [Bool.or_eq_true, beq_iff_eq]
    exact .inr (by omega)
  refine ⟨vm.mem.setSlice d (blitBytesSlice (d.region vm.mem).data off (le32Bytes (compareBytesDiffAt b1 o1 b2 o2 n).toUInt32) 0 4), ?_, ?_, sC, D, henv, ?_, hm, ⟨_, wD⟩, setSlice_ext_eq blit_size⟩
  rotate_left
  · subst hD
    refine mapped_setSlice (V := fun i => (r >>> (8 * i)).setWidth 8) hm henv hv hfit blit_size (fun i hi => ?_)
      (fun j hj ho => blit_out (by rw [hs4]; omega) hoff (by rw [blit_size] at hj; exact hj) ho) (is.pkru.trans hpk.symm) (by rw [is.mem]; exact fr) (fun i hi => by rw [is.mem]; exact hval i hi)
    rw [blit_in (by rw [hs4]; omega) hoff hi, Nat.zero_add, le32_get _ hi, hr]
  · obtain ⟨q1, q2, g2, mem2, v2, c2, z2, is2, fr2, hv2, rest⟩ := hA'
    exact ⟨q1, q2, g2, mem2, v2, c2, z2, is2, fr2, fun i _ => by rw [is2.mem], rest⟩
  · simp only [solanaBuiltinSyscallHandler, show (SYS_SOL_MEMCMP == SYS_ABORT) = false by decide, show (SYS_SOL_MEMCMP == SYS_SOL_PANIC) = false by decide,
      show (SYS_SOL_MEMCMP == SYS_SOL_LOG) = false by decide, show (SYS_SOL_MEMCMP == SYS_SOL_LOG_64) = false by decide, show (SYS_SOL_MEMCMP == SYS_SOL_MEMCPY) = false by decide,
      show (SYS_SOL_MEMCMP == SYS_SOL_MEMMOVE) = false by decide, show (SYS_SOL_MEMCMP == SYS_SOL_MEMSET) = false by decide,
      show (SYS_SOL_MEMCMP == SYS_SOL_LOG_COMPUTE_UNITS) = false by decide, BEq.rfl, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hu, R1, R2, hb, hal, Bool.not_true]
    rfl

end

#trjitt_verify_axioms copied_sys
#trjitt_verify_axioms set_sys
#trjitt_verify_axioms differed_sys
#trjitt_verify_axioms diff_is

end Trjitt.Backend.X64MemRoutine
