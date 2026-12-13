import Trjitt.AxiomGate
import Trjitt.ArenaSlabs
import Trjitt.Ir.Passes

/-!
# Generation-Stamped `GenTable` & `PotentialArena11` Verified IR Passes (`Trjitt.Ir.ArenaPasses`)

Live, zero-collision `VerifiedPackedPass packedSemantics.runFuel` compiler passes backed directly
by the `O(1)`-clear generation-stamped slabs from `Trjitt.ArenaSlabs`:

1. **`potentialAffineOriginsPass`** (`ArenaSlabs.PotentialArena11`):
   - Tracks 11-register weighted affine potentials `vm[r] = vm[root] + sext32To64 delta` in a
     generation-stamped `176`-byte unboxed slab with `O(1)` `curGen + 1` clear on unknown
     barriers, `O(1)` path-compressed `derive`, `O(1)` `canonicalize`, and diamond `meet`.
   - Rewrites `[r + off] → [root + (delta + off)]` via `BitVecBridges.affine_mem_vaddr_eq`.
2. **`genSpillForwardPass`** (`ArenaSlabs.GenTable` with `cap = 16`):
   - Tracks 16 cached `[r10 + off]` `.b8` stack slots in a single generation-stamped `128`-byte
     slab whose `clear` executes in **1 CPU add (`curGen + 1`, `0` heap allocations)** on
     non-`r10` stores, `.frameBump`, calls, `fastWinStore*`, and unknown barriers!
   - Preserves non-overlapping `r10` stores via `PassBase.guestMem_loadWithCfg_storeWithCfg_b8_disjoint_r10`
     and forwards exact `.b8` `[r10 + off]` loads to `mov64Reg dst cachedReg`.
3. **`optimizePackedArena`**:
   - Composed verified optimization pipeline (`potentialAffineOriginsPass >>> genSpillForwardPass >>> frameAndWindowRcePass`).

Strictly `[propext, Classical.choice, Quot.sound]`; ZERO `sorry`, ZERO custom `axiom`,
ZERO `bv_decide`, ZERO `native_decide`, ZERO runtime validators.
-/

namespace Trjitt.Ir.ArenaPasses

open Trjitt.Sbpf
open Trjitt.ArenaSlabs
open Trjitt.Ir
open Trjitt.Backend
open Trjitt.Backend.BitVecBridges

/-! ## 1. Bit-Arithmetic Bridges (`sext32To64` ↔ `sextInt64`, Signed Negation) -/

private theorem sext32To64_eq_sextInt64 (d : Int32) :
    sext32To64 d = sextInt64 d.toInt := by
  unfold sext32To64 sextInt64
  apply UInt64.eq_of_toBitVec_eq
  rfl

private theorem sext32To64_neg_of_gt_min (imm : Int32) (hgt : -2147483648 < imm.toInt) :
    sext32To64 (Int32.ofInt (-imm.toInt)) = -sext32To64 imm := by
  have hle : imm.toInt ≤ 2147483647 := by
    have hlt := imm.toBitVec.toInt_lt
    change imm.toInt < (2 ^ 31 : Int) at hlt
    omega
  have hneg : (Int32.ofInt (-imm.toInt)).toInt = -imm.toInt := by
    change (BitVec.ofInt 32 (-imm.toInt)).toInt = -imm.toInt
    rw [BitVec.toInt_ofInt, Int.bmod_def]
    have hdiv : ((2 ^ 32 : Nat) + 1 : Int) / 2 = 2147483648 := by decide
    rw [hdiv]
    by_cases hnn : 0 ≤ -imm.toInt
    · rw [Int.emod_eq_of_lt hnn (by omega), ite_eq_left (by omega)]
    · have hm : (-imm.toInt) % (2 ^ 32 : Nat) = -imm.toInt + (2 ^ 32 : Nat) := by
        have h1 : (-imm.toInt + (2 ^ 32 : Nat)) % (2 ^ 32 : Nat) = -imm.toInt + (2 ^ 32 : Nat) :=
          Int.emod_eq_of_lt (by omega) (by omega)
        have h2 : (-imm.toInt + (2 ^ 32 : Nat)) % (2 ^ 32 : Nat) = (-imm.toInt) % (2 ^ 32 : Nat) :=
          Int.add_emod_right _ _
        omega
      rw [hm, ite_eq_right (by omega)]
      omega
  rw [sext32To64_eq_sextInt64, sext32To64_eq_sextInt64, hneg]
  unfold sextInt64
  apply UInt64.eq_of_toBitVec_eq
  change BitVec.ofInt 64 (-imm.toInt) = -BitVec.ofInt 64 imm.toInt
  rw [BitVec.ofInt_neg]

private theorem u64_sub_eq_add_neg (a b : UInt64) : a - b = a + (-b) := by
  apply UInt64.eq_of_toBitVec_eq
  change a.toBitVec - b.toBitVec = a.toBitVec + (-b.toBitVec)
  exact BitVec.sub_eq_add_neg a.toBitVec b.toBitVec

private theorem potentialHolds_sameRegs (a : PotentialArena11) (vm1 vm2 : VmState)
    (hregs : vm2.regs = vm1.regs) (h : a.Holds vm1) : a.Holds vm2 := by
  intro r hr root delta hg
  have h1 := h r hr root delta hg
  have hgr : ∀ x, vm2.getReg x = vm1.getReg x := fun x => by unfold VmState.getReg; rw [hregs]
  rw [hgr, hgr]
  exact h1

private theorem potentialHolds_setReg_self (a : PotentialArena11) (vm : VmState) (dst : Reg)
    (_hwf : RegsWf vm) (h : a.Holds vm) :
    a.Holds (vm.setReg dst (vm.getReg dst)) := by
  apply potentialHolds_sameRegs a vm _ _ h
  unfold VmState.setReg VmState.getReg
  dsimp only
  by_cases hlt : dst.toNat < vm.regs.size
  · apply Array.ext
    · simp
    · intro i hi1 hi2
      by_cases heq : i = dst.toNat
      · have h1 : (vm.regs.set! dst.toNat (vm.regs[dst.toNat]!))[dst.toNat]! = vm.regs[dst.toNat]! :=
          getElem_bang_set_bang_self vm.regs dst.toNat _ hlt
        rw [← heq] at h1
        have hpos1 : (vm.regs.set! dst.toNat (vm.regs[dst.toNat]!))[i]! =
            (vm.regs.set! dst.toNat (vm.regs[dst.toNat]!))[i]'hi1 := getElem!_pos _ i hi1
        have hpos2 : vm.regs[i]! = vm.regs[i]'hi2 := getElem!_pos vm.regs i hi2
        rw [← hpos1, ← hpos2, heq]
        exact getElem_bang_set_bang_self vm.regs dst.toNat _ hlt
      · have h1 : (vm.regs.set! dst.toNat (vm.regs[dst.toNat]!))[i]! = vm.regs[i]! :=
          getElem_bang_set_bang_ne vm.regs dst.toNat i _ (Ne.symm heq)
        rw [getElem!_pos _ i hi1, getElem!_pos vm.regs i hi2] at h1
        exact h1
  · apply Array.ext
    · simp
    · intro i hi1 hi2
      have hne : dst.toNat ≠ i := by omega
      have h1 : (vm.regs.set! dst.toNat (vm.regs[dst.toNat]!))[i]! = vm.regs[i]! :=
        getElem_bang_set_bang_ne vm.regs dst.toNat i _ hne
      rw [getElem!_pos _ i hi1, getElem!_pos vm.regs i hi2] at h1
      exact h1

/-! ## 2. Pass 1: `potentialAffineOriginsPass` (`PotentialArena11`, `O(1)` `curGen + 1` Clear) -/

/-- Forward abstract transfer over `PotentialArena11` (`O(1)` path-compressed `derive`, `O(1)` `clear`). -/
def potentialTransferOp (p : PackedIrProg) (a : PotentialArena11) (op : IrOpView) : PotentialArena11 :=
  match op with
  | .alu64Reg .mov dst src =>
    if dst == src then a
    else if src.toNat < 11 then a.derive dst src 0
    else a.kill dst
  | .alu64Imm .add dst imm =>
    if dst.toNat < 11 then a.derive dst dst imm else a.kill dst
  | .alu64Imm .sub dst imm =>
    if !p.version.swapSubImm && dst.toNat < 11 && -2147483648 < imm.toInt then
      a.derive dst dst (Int32.ofInt (-imm.toInt))
    else a.kill dst
  | .frameBump delta =>
    a.derive 10 10 delta
  | .alu64Imm _ dst _ | .alu64Reg _ dst _ | .alu32Imm _ dst _ | .alu32Reg _ dst _
  | .endian _ dst | .lddw dst _ | .ldx _ dst _ _ | .fastFrameLoad _ dst _ | .fastWinLoad _ _ dst _ _ _ =>
    a.kill dst
  | .stx _ _ _ _ | .stImm _ _ _ _ | .fastFrameStoreReg _ _ _ | .fastFrameStoreImm _ _ _
  | .fastWinStoreReg _ _ _ _ _ _ | .fastWinStoreImm _ _ _ _ _ _
  | .ja _ | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _
  | .nop _ | .checkedWindow _ _ _ _ _ | .fusedCmpBranch _ _ _ _ _ _ _ _ _ => a
  | .callImm _ | .callSyscall _ | .callReg _ | .exit | .empty | .macroOp _ _ _ _ _ _ _ _ _ _ =>
    a.clear

/-- Single-slot affine base-register rewriter backed by `PotentialArena11.get?`. -/
def potentialRewriteOp (_ : PackedIrProg) (a : PotentialArena11) (op : IrOpView) : IrOpView :=
  match op with
  | .ldx w dst src off =>
    if src.toNat < 11 then
      match a.get? src with
      | some (root, delta) =>
        let d : Int := delta.toInt + off.toInt
        if -32768 ≤ d && d ≤ 32767 then .ldx w dst root (Int16.ofInt d) else op
      | none => op
    else op
  | .stx w dst src off =>
    if dst.toNat < 11 then
      match a.get? dst with
      | some (root, delta) =>
        let d : Int := delta.toInt + off.toInt
        if -32768 ≤ d && d ≤ 32767 then .stx w root src (Int16.ofInt d) else op
      | none => op
    else op
  | .stImm w dst off imm =>
    if dst.toNat < 11 then
      match a.get? dst with
      | some (root, delta) =>
        let d : Int := delta.toInt + off.toInt
        if -32768 ≤ d && d ≤ 32767 then .stImm w root (Int16.ofInt d) imm else op
      | none => op
    else op
  | _ => op

private theorem potentialRewriteOp_wf (p : PackedIrProg) (a : PotentialArena11) (op : IrOpView)
    (hne : potentialRewriteOp p a op ≠ op) : (potentialRewriteOp p a op).WellFormed := by
  cases op <;> simp only [potentialRewriteOp] at hne ⊢
  all_goals try exact absurd rfl hne
  all_goals (repeat split) <;> try exact absurd rfl hne
  all_goals trivial

private theorem potentialRewriteOp_emp (p : PackedIrProg) (a : PotentialArena11) (op : IrOpView) :
    (potentialRewriteOp p a op == .empty) = (op == .empty) := by
  cases op <;> simp only [potentialRewriteOp]
  all_goals (repeat split) <;> rfl

private theorem potentialRewriteOp_step (p' p : PackedIrProg) (sys : SyscallHandler)
    (a : PotentialArena11) (st : PackedIrState)
    (hhdr : ProgHeaderEq p' p)
    (hemp : ∀ q, (p'.getSlot q == .empty) = (p.getSlot q == .empty))
    (hmprot : (∃ kind sp ct ca r0 r1 r2 r3 a0 a1, p.getSlot st.vm.pc = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1) →
      p'.getSlot (st.vm.pc + 1) = p.getSlot (st.vm.pc + 1) ∧
      p'.getSlot (st.vm.pc + 3) = p.getSlot (st.vm.pc + 3))
    (_ : RegsWf st.vm) (hholds : a.Holds st.vm) :
    stepOpView p' sys (potentialRewriteOp p a (p.getSlot st.vm.pc)) st false =
      stepOpView p sys (p.getSlot st.vm.pc) st false := by
  have hgr : ∀ r, ({ st.vm with cu := st.vm.cu - 1 }).getReg r = st.vm.getReg r := fun _ => rfl
  cases hop : p.getSlot st.vm.pc with
  | ldx w dst src off =>
    simp only [potentialRewriteOp]
    by_cases hsrc : src.toNat < 11
    · simp only [hsrc, ↓reduceIte]
      cases hg : a.get? src with
      | none =>
        exact stepOpView_congr_prog p' p sys (.ldx w dst src off) st false hhdr hemp
          (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
      | some rd =>
        rcases rd with ⟨root, delta⟩
        dsimp only
        by_cases hrange : (-32768 ≤ delta.toInt + off.toInt && delta.toInt + off.toInt ≤ 32767) = true
        · simp only [hrange, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hrange
          have horig : st.vm.getReg src = st.vm.getReg root + sextInt64 delta.toInt := by
            have h1 := (hholds src hsrc root delta hg).2
            rwa [sext32To64_eq_sextInt64] at h1
          have haddr : st.vm.getReg src + sextInt64 off.toInt =
              st.vm.getReg root + sextInt64 (Int16.ofInt (delta.toInt + off.toInt)).toInt :=
            affine_mem_vaddr_eq _ _ _ off horig hrange.1 hrange.2
          simp only [stepOpView, hhdr.cfg_eq, IrOpView.slotSpan, hgr, Bool.false_and, ← haddr]
        · simp only [hrange, Bool.false_eq_true, ↓reduceIte]
          exact stepOpView_congr_prog p' p sys (.ldx w dst src off) st false hhdr hemp
            (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
    · simp only [hsrc, ↓reduceIte]
      exact stepOpView_congr_prog p' p sys (.ldx w dst src off) st false hhdr hemp
        (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
  | stx w dst src off =>
    simp only [potentialRewriteOp]
    by_cases hdst : dst.toNat < 11
    · simp only [hdst, ↓reduceIte]
      cases hg : a.get? dst with
      | none =>
        exact stepOpView_congr_prog p' p sys (.stx w dst src off) st false hhdr hemp
          (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
      | some rd =>
        rcases rd with ⟨root, delta⟩
        dsimp only
        by_cases hrange : (-32768 ≤ delta.toInt + off.toInt && delta.toInt + off.toInt ≤ 32767) = true
        · simp only [hrange, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hrange
          have horig : st.vm.getReg dst = st.vm.getReg root + sextInt64 delta.toInt := by
            have h1 := (hholds dst hdst root delta hg).2
            rwa [sext32To64_eq_sextInt64] at h1
          have haddr : st.vm.getReg dst + sextInt64 off.toInt =
              st.vm.getReg root + sextInt64 (Int16.ofInt (delta.toInt + off.toInt)).toInt :=
            affine_mem_vaddr_eq _ _ _ off horig hrange.1 hrange.2
          simp only [stepOpView, hhdr.cfg_eq, IrOpView.slotSpan, hgr, Bool.false_and, ← haddr]
        · simp only [hrange, Bool.false_eq_true, ↓reduceIte]
          exact stepOpView_congr_prog p' p sys (.stx w dst src off) st false hhdr hemp
            (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
    · simp only [hdst, ↓reduceIte]
      exact stepOpView_congr_prog p' p sys (.stx w dst src off) st false hhdr hemp
        (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
  | stImm w dst off imm =>
    simp only [potentialRewriteOp]
    by_cases hdst : dst.toNat < 11
    · simp only [hdst, ↓reduceIte]
      cases hg : a.get? dst with
      | none =>
        exact stepOpView_congr_prog p' p sys (.stImm w dst off imm) st false hhdr hemp
          (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
      | some rd =>
        rcases rd with ⟨root, delta⟩
        dsimp only
        by_cases hrange : (-32768 ≤ delta.toInt + off.toInt && delta.toInt + off.toInt ≤ 32767) = true
        · simp only [hrange, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hrange
          have horig : st.vm.getReg dst = st.vm.getReg root + sextInt64 delta.toInt := by
            have h1 := (hholds dst hdst root delta hg).2
            rwa [sext32To64_eq_sextInt64] at h1
          have haddr : st.vm.getReg dst + sextInt64 off.toInt =
              st.vm.getReg root + sextInt64 (Int16.ofInt (delta.toInt + off.toInt)).toInt :=
            affine_mem_vaddr_eq _ _ _ off horig hrange.1 hrange.2
          simp only [stepOpView, hhdr.cfg_eq, IrOpView.slotSpan, hgr, Bool.false_and, ← haddr]
        · simp only [hrange, Bool.false_eq_true, ↓reduceIte]
          exact stepOpView_congr_prog p' p sys (.stImm w dst off imm) st false hhdr hemp
            (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
    · simp only [hdst, ↓reduceIte]
      exact stepOpView_congr_prog p' p sys (.stImm w dst off imm) st false hhdr hemp
        (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
  | _ =>
    dsimp only [potentialRewriteOp]
    exact stepOpView_congr_prog p' p sys _ st false hhdr hemp (fun hm => hmprot (by rw [hop]; exact hm))

private theorem potentialTransferOp_sound (p : PackedIrProg) (sys : SyscallHandler)
    (a : PotentialArena11) (st st' : PackedIrState) (hwf : RegsWf st.vm) (hholds : a.Holds st.vm)
    (hni : ∀ tgt, p.getSlot st.vm.pc ≠ .callImm tgt) (hns : ∀ h, p.getSlot st.vm.pc ≠ .callSyscall h)
    (hnr : ∀ r, p.getSlot st.vm.pc ≠ .callReg r) (hnx : p.getSlot st.vm.pc ≠ .exit) :
    (stepOpView p sys (p.getSlot st.vm.pc) st false = .cont st' →
      (potentialTransferOp p a (p.getSlot st.vm.pc)).Holds st'.vm) ∧
    (∀ e sv, stepOpView p sys (p.getSlot st.vm.pc) st false = .contSpan e st' sv →
      (potentialTransferOp p a (p.getSlot st.vm.pc)).Holds st'.vm) := by
  have hgr : ∀ r, ({ st.vm with cu := st.vm.cu - 1 }).getReg r = st.vm.getReg r := fun _ => rfl
  have hwf0 : RegsWf { st.vm with cu := st.vm.cu - 1 } := hwf
  have hh0 : a.Holds { st.vm with cu := st.vm.cu - 1 } := potentialHolds_sameRegs a _ _ rfl hholds
  cases hop : p.getSlot st.vm.pc with
  | empty => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
  | callImm tgt => exact absurd hop (hni tgt)
  | callSyscall h => exact absurd hop (hns h)
  | callReg r => exact absurd hop (hnr r)
  | exit => exact absurd hop hnx
  | macroOp _ _ _ _ _ _ _ _ _ _ =>
    exact ⟨fun _ => PotentialArena11.holds_clear a _, fun _ _ _ => PotentialArena11.holds_clear a _⟩
  | alu64Reg aop dst src =>
    by_cases hmov : aop = .mov
    · subst hmov
      simp only [stepOpView, evalAlu64, potentialTransferOp, hgr]
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      by_cases hds : (dst == src) = true
      · have hEq : dst = src := beq_iff_eq.mp hds
        subst hEq
        simp only [hds, ↓reduceIte]
        exact potentialHolds_sameRegs a _ _ rfl (potentialHolds_setReg_self a _ dst hwf0 hh0)
      · simp only [hds, Bool.false_eq_true, ↓reduceIte]
        by_cases hsrc : src.toNat < 11
        · simp only [hsrc, ↓reduceIte]
          have hd := PotentialArena11.holds_derive hwf hh0 dst src 0 hsrc
          rw [show sext32To64 0 = 0 by decide, UInt64.add_zero] at hd
          exact potentialHolds_sameRegs _ _ _ rfl hd
        · simp only [hsrc, ↓reduceIte]
          exact potentialHolds_sameRegs _ _ _ rfl (PotentialArena11.holds_kill hwf hh0 dst _)
    · have htKill : potentialTransferOp p a (.alu64Reg aop dst src) = a.kill dst := by
        cases aop with
        | mov => exact absurd rfl hmov
        | _ => rfl
      rw [htKill]
      simp only [stepOpView]
      cases evalAlu64 p.version aop false (({ st.vm with cu := st.vm.cu - 1 }).getReg dst)
          (({ st.vm with cu := st.vm.cu - 1 }).getReg src) with
      | none => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      | some v =>
        refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        exact potentialHolds_sameRegs _ _ _ rfl (PotentialArena11.holds_kill hwf hh0 dst v)
  | alu64Imm aop dst imm =>
    by_cases hadd : aop = .add
    · subst hadd
      simp only [stepOpView, evalAlu64, potentialTransferOp, hgr]
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      by_cases hdst : dst.toNat < 11
      · simp only [hdst, ↓reduceIte]
        have hd := PotentialArena11.holds_derive hwf hh0 dst dst imm hdst
        exact potentialHolds_sameRegs _ _ _ rfl hd
      · simp only [hdst, ↓reduceIte]
        exact potentialHolds_sameRegs _ _ _ rfl (PotentialArena11.holds_kill hwf hh0 dst _)
    · by_cases hsub : aop = .sub
      · subst hsub
        cases hsw : p.version.swapSubImm with
        | true =>
          have htKill : potentialTransferOp p a (.alu64Imm .sub dst imm) = a.kill dst := by
            unfold potentialTransferOp; simp [hsw]
          rw [htKill]
          simp only [stepOpView, evalAlu64, hsw, Bool.true_and, ↓reduceIte]
          refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
          injection h with h; subst h
          exact potentialHolds_sameRegs _ _ _ rfl (PotentialArena11.holds_kill hwf hh0 dst _)
        | false =>
          simp only [stepOpView, evalAlu64, potentialTransferOp, hsw, hgr, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
          injection h with h; subst h
          by_cases hc : (!false && dst.toNat < 11 && -2147483648 < imm.toInt) = true
          · simp only [hc, ↓reduceIte]
            have hc1 := (Bool.and_eq_true _ _).mp hc
            have hc2 := (Bool.and_eq_true _ _).mp hc1.1
            have hdst : dst.toNat < 11 := decide_eq_true_eq.mp hc2.2
            have hgt : -2147483648 < imm.toInt := decide_eq_true_eq.mp hc1.2
            have hval : st.vm.getReg dst - sext32To64 imm =
                st.vm.getReg dst + sext32To64 (Int32.ofInt (-imm.toInt)) := by
              rw [sext32To64_neg_of_gt_min imm hgt, u64_sub_eq_add_neg]
            have hd := PotentialArena11.holds_derive hwf hh0 dst dst (Int32.ofInt (-imm.toInt)) hdst
            rw [← hval] at hd
            exact potentialHolds_sameRegs _ _ _ rfl hd
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            exact potentialHolds_sameRegs _ _ _ rfl (PotentialArena11.holds_kill hwf hh0 dst _)
      · have htKill : potentialTransferOp p a (.alu64Imm aop dst imm) = a.kill dst := by
          cases aop with
          | add => exact absurd rfl hadd
          | sub => exact absurd rfl hsub
          | _ => rfl
        rw [htKill]
        simp only [stepOpView]
        cases evalAlu64 p.version aop true (({ st.vm with cu := st.vm.cu - 1 }).getReg dst) (sext32To64 imm) with
        | none => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
        | some v =>
          refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
          injection h with h; subst h
          exact potentialHolds_sameRegs _ _ _ rfl (PotentialArena11.holds_kill hwf hh0 dst v)
  | frameBump delta =>
    simp only [stepOpView, potentialTransferOp, hgr]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    have hd := PotentialArena11.holds_derive hwf hh0 10 10 delta (by decide)
    exact potentialHolds_sameRegs _ _ _ rfl hd
  | alu32Imm aop dst imm =>
    simp only [stepOpView, potentialTransferOp]
    cases evalAlu32 p.version aop true (({ st.vm with cu := st.vm.cu - 1 }).getReg dst) (sext32To64 imm) with
    | none => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    | some v =>
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      exact potentialHolds_sameRegs _ _ _ rfl (PotentialArena11.holds_kill hwf hh0 dst v)
  | alu32Reg aop dst src =>
    simp only [stepOpView, potentialTransferOp]
    cases evalAlu32 p.version aop false (({ st.vm with cu := st.vm.cu - 1 }).getReg dst)
        (({ st.vm with cu := st.vm.cu - 1 }).getReg src) with
    | none => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    | some v =>
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      exact potentialHolds_sameRegs _ _ _ rfl (PotentialArena11.holds_kill hwf hh0 dst v)
  | endian _ dst | lddw dst _ =>
    simp only [stepOpView, potentialTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    exact potentialHolds_sameRegs _ _ _ rfl (PotentialArena11.holds_kill hwf hh0 dst _)
  | ldx _ dst _ _ | fastFrameLoad _ dst _ | fastWinLoad _ _ dst _ _ _ =>
    simp only [stepOpView, potentialTransferOp]
    split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      exact potentialHolds_sameRegs _ _ _ rfl (PotentialArena11.holds_kill hwf hh0 dst _)
  | stx _ _ _ _ | stImm _ _ _ _ | fastFrameStoreReg _ _ _ | fastFrameStoreImm _ _ _
  | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ =>
    simp only [stepOpView, potentialTransferOp]
    split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      exact potentialHolds_sameRegs a _ _ rfl hholds
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    simp only [stepOpView, potentialTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    exact potentialHolds_sameRegs a _ _ rfl hholds
  | checkedWindow _ _ _ _ _ =>
    simp only [stepOpView, potentialTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    unfold PackedIrState.setWin; split <;> exact potentialHolds_sameRegs a _ _ rfl hholds
  | nop _ =>
    simp only [stepOpView, stepMacroFixed, stepMacroCond, potentialTransferOp]
    split
    · split <;> exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · split
      · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        exact potentialHolds_sameRegs a _ _ rfl hholds
      · refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
        injection h with _ h _; subst h
        exact potentialHolds_sameRegs a _ _ rfl hholds
  | fusedCmpBranch _ _ _ _ _ _ _ _ _ =>
    simp only [stepOpView, potentialTransferOp]
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
    injection h with _ h _; subst h
    exact potentialHolds_sameRegs a _ _ rfl hholds

/-- `RpoDataflowSpec` backed by `ArenaSlabs.PotentialArena11`. -/
def potentialAffineOriginsSpec : RpoDataflowSpec where
  name           := "potentialAffineOrigins"
  State          := PotentialArena11
  empty          := PotentialArena11.empty
  holds          := fun _ a vm => a.Holds vm
  holds_empty    := fun _ vm => PotentialArena11.holds_empty vm
  meet           := PotentialArena11.meet
  meet_left      := fun _ _ _ _ h1 => PotentialArena11.holds_meet_left h1
  meet_right     := fun _ _ _ _ h2 => PotentialArena11.holds_meet_right h2
  rewriteOp      := potentialRewriteOp
  rewrite_wf     := potentialRewriteOp_wf
  rewrite_emp    := potentialRewriteOp_emp
  rewrite_step   := potentialRewriteOp_step
  transferOp     := potentialTransferOp
  transfer_sound := potentialTransferOp_sound

/-- **Verified `PotentialArena11` Affine-Origins Pass (`potentialAffineOriginsPass`):**
    Generation-stamped `O(1)`-clear 11-register weighted potential arena pass. -/
def potentialAffineOriginsPass : VerifiedPackedPass packedSemantics.runFuel :=
  mkRpoDataflowPass potentialAffineOriginsSpec

theorem potentialAffineOriginsPass_numSlots_eq (p : PackedIrProg) :
    (potentialAffineOriginsPass.run p).numSlots = p.numSlots :=
  mkRpoDataflowPass_numSlots_eq potentialAffineOriginsSpec p

/-! ## 3. Pass 2: `genSpillForwardPass` (`GenTable 16`, `O(1)` `curGen + 1` Clear) -/

@[inline] private def genSlotIdx (off : Int16) : Nat :=
  (off.toUInt16.toNat / 8) % 16

@[inline] private def genSlotPack (off : Int16) (reg : Reg) : UInt32 :=
  off.toUInt16.toUInt32 ||| ((reg.toUInt32 + 1) <<< 16)

@[inline] private def genSlotValid (w : UInt32) : Bool :=
  let tag := w >>> 16
  1 ≤ tag && tag ≤ 11

@[inline] private def genSlotOff (w : UInt32) : Int16 :=
  Int16.ofUInt16 w.toUInt16

@[inline] private def genSlotReg (w : UInt32) : Reg :=
  ((w >>> 16) - 1).toUInt8

private theorem genSlotValid_zero : genSlotValid 0 = false := by decide

private theorem bitvec_getLsbD_ge_ap {w : Nat} (x : BitVec w) {i : Nat} (hi : w ≤ i) :
    x.getLsbD i = false := by
  rw [BitVec.getLsbD, Nat.testBit]
  have hpow : 2 ^ w ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
  have hlt : x.toNat < 2 ^ i := Nat.lt_of_lt_of_le x.isLt hpow
  have hdiv : x.toNat >>> i = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hlt
  rw [hdiv]; rfl

private theorem genSlotPack_unpack (off : Int16) (reg : Reg) (hreg : reg.toNat < 11) :
    genSlotValid (genSlotPack off reg) = true ∧
    genSlotOff (genSlotPack off reg) = off ∧
    genSlotReg (genSlotPack off reg) = reg := by
  have hhi : (genSlotPack off reg) >>> 16 = reg.toUInt32 + 1 := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h16m : ((16 : UInt32).toBitVec % 32#32).toNat = 16 := by decide
    rw [UInt32.toBitVec_shiftRight]
    change ((genSlotPack off reg).toBitVec >>> ((16 : UInt32).toBitVec % 32#32).toNat).getLsbD i = _
    rw [h16m, BitVec.getLsbD_ushiftRight]
    unfold genSlotPack
    rw [UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_shiftLeft]
    have hoffU : off.toUInt16.toUInt32.toBitVec = off.toUInt16.toBitVec.setWidth 32 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
      change off.toUInt16.toUInt32.toNat = off.toUInt16.toBitVec.toNat % 2 ^ 32
      rw [UInt16.toNat_toUInt32]; exact (Nat.mod_eq_of_lt (Nat.lt_trans off.toUInt16.toBitVec.isLt (by omega))).symm
    rw [hoffU, BitVec.getLsbD_setWidth]
    change ((decide (16 + i < 32) && off.toUInt16.toBitVec.getLsbD (16 + i)) ||
      ((reg.toUInt32 + 1).toBitVec <<< ((16 : UInt32).toBitVec % 32#32).toNat).getLsbD (16 + i)) = _
    rw [h16m, BitVec.getLsbD_shiftLeft, bitvec_getLsbD_ge_ap _ (by omega)]
    by_cases hi16 : i < 16
    · simp [show 16 + i < 32 by omega, show ¬ (16 + i < 16) by omega, show 16 + i - 16 = i by omega]
    · have hge : (reg.toUInt32 + 1).toBitVec.getLsbD i = false := by
        have hlt16 : (reg.toUInt32 + 1).toBitVec.toNat < 2 ^ 16 := by
          change (reg.toUInt32 + 1).toNat < 2 ^ 16
          rw [UInt32.toNat_add, UInt8.toNat_toUInt32]
          change (reg.toNat + 1) % 2 ^ 32 < 2 ^ 16; omega
        rw [BitVec.getLsbD, Nat.testBit]
        have hpow : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        have hdiv : (reg.toUInt32 + 1).toBitVec.toNat >>> i = 0 := by
          rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt16 hpow)
        rw [hdiv]; rfl
      rw [hge]; simp [show ¬ (16 + i < 32) by omega]
  have hlo : (genSlotPack off reg).toUInt16 = off.toUInt16 := by
    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hto16 : ∀ x : UInt32, x.toUInt16.toBitVec = x.toBitVec.setWidth 16 := fun x => by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]; exact UInt32.toNat_toUInt16 x
    have h16m : ((16 : UInt32).toBitVec % 32#32).toNat = 16 := by decide
    rw [hto16, BitVec.getLsbD_setWidth]
    unfold genSlotPack
    rw [UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_shiftLeft]
    have hoffU : off.toUInt16.toUInt32.toBitVec = off.toUInt16.toBitVec.setWidth 32 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
      change off.toUInt16.toUInt32.toNat = off.toUInt16.toBitVec.toNat % 2 ^ 32
      rw [UInt16.toNat_toUInt32]; exact (Nat.mod_eq_of_lt (Nat.lt_trans off.toUInt16.toBitVec.isLt (by omega))).symm
    rw [hoffU, BitVec.getLsbD_setWidth]
    change (decide (i < 16) && ((decide (i < 32) && off.toUInt16.toBitVec.getLsbD i) ||
      ((reg.toUInt32 + 1).toBitVec <<< ((16 : UInt32).toBitVec % 32#32).toNat).getLsbD i)) = _
    rw [h16m, BitVec.getLsbD_shiftLeft]
    simp [hi, show i < 32 by omega]
  have haddNat : (reg.toUInt32 + 1).toNat = reg.toNat + 1 := by
    rw [UInt32.toNat_add, UInt8.toNat_toUInt32]
    change (reg.toNat + 1) % 2 ^ 32 = reg.toNat + 1; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_, ?_⟩
  · unfold genSlotValid; rw [hhi]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    have h1 : (1 : UInt32) ≤ reg.toUInt32 + 1 := by change 1 ≤ (reg.toUInt32 + 1).toNat; omega
    have h11 : reg.toUInt32 + 1 ≤ (11 : UInt32) := by change (reg.toUInt32 + 1).toNat ≤ 11; omega
    exact ⟨h1, h11⟩
  · unfold genSlotOff; rw [hlo]
  · unfold genSlotReg; rw [hhi]
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (reg.toUInt32 + 1 - 1).toUInt8.toNat = reg.toNat
    rw [UInt32.toNat_toUInt8, UInt32.toNat_sub]; simp only [UInt32.toNat_ofNat]; omega

/-- Look up an `.b8` `[r10 + off]` cache hit in `GenTable` (`0..10` on hit, `0xFF` on miss). -/
@[inline] def genSlotLookup (t : GenTable) (off : Int16) : UInt8 :=
  let w := t.lookup (genSlotIdx off)
  if genSlotValid w && genSlotOff w == off then genSlotReg w else 0xFF

private def genSlotKillRegLoop (dst : Reg) : Nat → GenTable → GenTable
  | 0, t => t
  | k + 1, t =>
    let w := t.lookup k
    let t' := if genSlotValid w && genSlotReg w == dst then t.set k 0 else t
    genSlotKillRegLoop dst k t'

@[inline] def genSlotKillReg (t : GenTable) (dst : Reg) : GenTable :=
  if dst == 10 then t.clear else genSlotKillRegLoop dst 16 t

private theorem genTable_set_cap_aux (t : GenTable) (idx : Nat) (val : UInt32) :
    (t.set idx val).cap = t.cap := by
  unfold GenTable.set; split
  · split <;> rfl
  · rfl

private theorem genSlotKillRegLoop_cap (dst : Reg) :
    ∀ k (t : GenTable), (genSlotKillRegLoop dst k t).cap = t.cap
  | 0, _ => rfl
  | k + 1, t => by
    unfold genSlotKillRegLoop; rw [genSlotKillRegLoop_cap]
    split
    · exact genTable_set_cap_aux _ _ _
    · rfl

private theorem genSlotKillRegLoop_lookup (dst : Reg) :
    ∀ k (t : GenTable) (i : Nat), i < 16 → t.cap = 16 →
      let w' := (genSlotKillRegLoop dst k t).lookup i
      if i < k then
        if genSlotValid (t.lookup i) = true ∧ genSlotReg (t.lookup i) = dst
        then w' = 0 else w' = t.lookup i
      else w' = t.lookup i
  | 0, _, _, _, _ => by simp [genSlotKillRegLoop]
  | k + 1, t, i, hi, hcap => by
    unfold genSlotKillRegLoop; dsimp only
    let cond := genSlotValid (t.lookup k) && genSlotReg (t.lookup k) == dst
    let t1 := if cond then t.set k 0 else t
    have hcap1 : t1.cap = 16 := by
      dsimp only [t1]; split
      · rw [genTable_set_cap_aux]; exact hcap
      · exact hcap
    have ih := genSlotKillRegLoop_lookup dst k t1 i hi hcap1
    by_cases hlt : i < k
    · have ht1 : t1.lookup i = t.lookup i := by
        dsimp only [t1]; split
        · exact GenTable.lookup_set_ne t k i 0 (by omega)
        · rfl
      simp only [show i < k + 1 by omega, ↓reduceIte]
      simp only [hlt, ht1, ↓reduceIte] at ih; exact ih
    · by_cases heq : i = k
      · subst i
        simp only [show k < k + 1 by omega, ↓reduceIte]
        simp only [show ¬ (k < k) by omega, ↓reduceIte] at ih
        rw [ih]
        by_cases hc : genSlotValid (t.lookup k) = true ∧ genSlotReg (t.lookup k) = dst
        · have hcB : cond = true := by simp only [cond, Bool.and_eq_true, beq_iff_eq]; exact hc
          simp only [hc, ↓reduceIte, t1, hcB]
          exact GenTable.lookup_set_self t k 0 (by omega)
        · have hcB : cond = false := by
            cases hcb : cond with
            | false => rfl
            | true => simp only [cond, Bool.and_eq_true, beq_iff_eq] at hcb; exact absurd hcb hc
          simp only [hc, ↓reduceIte, t1, hcB, Bool.false_eq_true]
      · have ht1 : t1.lookup i = t.lookup i := by
          dsimp only [t1]; split
          · exact GenTable.lookup_set_ne t k i 0 (by omega)
          · rfl
        simp only [show ¬ (i < k + 1) by omega, ↓reduceIte]
        simp only [hlt, ht1, ↓reduceIte] at ih; exact ih

private def genSlotKillOverlapLoop (storeOff : Int16) (storeBytes : Int) : Nat → GenTable → GenTable
  | 0, t => t
  | k + 1, t =>
    let w := t.lookup k
    let t' :=
      if genSlotValid w then
        let off1 := (genSlotOff w).toInt
        if off1 + 8 ≤ storeOff.toInt || storeOff.toInt + storeBytes ≤ off1 then t
        else t.set k 0
      else t
    genSlotKillOverlapLoop storeOff storeBytes k t'

@[inline] def genSlotKillOverlap (t : GenTable) (storeOff : Int16) (w : MemWidth) : GenTable :=
  genSlotKillOverlapLoop storeOff (w.bytes.toNat : Int) 16 t

private theorem genSlotKillOverlapLoop_cap (storeOff : Int16) (storeBytes : Int) :
    ∀ k (t : GenTable), (genSlotKillOverlapLoop storeOff storeBytes k t).cap = t.cap
  | 0, _ => rfl
  | k + 1, t => by
    unfold genSlotKillOverlapLoop; rw [genSlotKillOverlapLoop_cap]
    dsimp only; split
    · split
      · rfl
      · exact genTable_set_cap_aux _ _ _
    · rfl

private theorem genSlotKillOverlapLoop_lookup (storeOff : Int16) (storeBytes : Int) :
    ∀ k (t : GenTable) (i : Nat), i < 16 → t.cap = 16 →
      let w' := (genSlotKillOverlapLoop storeOff storeBytes k t).lookup i
      if i < k then
        if genSlotValid (t.lookup i) = true ∧
           ¬ ((genSlotOff (t.lookup i)).toInt + 8 ≤ storeOff.toInt ∨
              storeOff.toInt + storeBytes ≤ (genSlotOff (t.lookup i)).toInt)
        then w' = 0 else w' = t.lookup i
      else w' = t.lookup i
  | 0, _, _, _, _ => by simp [genSlotKillOverlapLoop]
  | k + 1, t, i, hi, hcap => by
    unfold genSlotKillOverlapLoop; dsimp only
    let wk := t.lookup k
    let disjK := ((genSlotOff wk).toInt + 8 ≤ storeOff.toInt || storeOff.toInt + storeBytes ≤ (genSlotOff wk).toInt)
    let t1 := if genSlotValid wk then (if disjK then t else t.set k 0) else t
    have hcap1 : t1.cap = 16 := by
      dsimp only [t1]; split
      · split
        · exact hcap
        · rw [genTable_set_cap_aux]; exact hcap
      · exact hcap
    have ih := genSlotKillOverlapLoop_lookup storeOff storeBytes k t1 i hi hcap1
    by_cases hlt : i < k
    · have ht1 : t1.lookup i = t.lookup i := by
        dsimp only [t1]; split
        · split
          · rfl
          · exact GenTable.lookup_set_ne t k i 0 (by omega)
        · rfl
      simp only [show i < k + 1 by omega, ↓reduceIte]
      simp only [hlt, ht1, ↓reduceIte] at ih; exact ih
    · by_cases heq : i = k
      · subst i
        simp only [show k < k + 1 by omega, ↓reduceIte]
        simp only [show ¬ (k < k) by omega, ↓reduceIte] at ih
        rw [ih]
        by_cases hv : genSlotValid (t.lookup k) = true
        · by_cases hd : (genSlotOff (t.lookup k)).toInt + 8 ≤ storeOff.toInt ∨
              storeOff.toInt + storeBytes ≤ (genSlotOff (t.lookup k)).toInt
          · have hdB : disjK = true := by simp only [disjK, wk, Bool.or_eq_true, decide_eq_true_eq]; exact hd
            simp only [hv, hd, not_true_eq_false, and_false, ↓reduceIte, t1, wk, hdB]
          · have hdB : disjK = false := by
              cases hdb : disjK with
              | false => rfl
              | true => simp only [disjK, wk, Bool.or_eq_true, decide_eq_true_eq] at hdb; exact absurd hdb hd
            simp only [hv, hd, not_false_eq_true, and_self, ↓reduceIte, t1, wk, hdB, Bool.false_eq_true]
            exact GenTable.lookup_set_self t k 0 (by omega)
        · simp only [hv, false_and, ↓reduceIte, t1, wk, Bool.false_eq_true]
      · have ht1 : t1.lookup i = t.lookup i := by
          dsimp only [t1]; split
          · split
            · rfl
            · exact GenTable.lookup_set_ne t k i 0 (by omega)
          · rfl
        simp only [show ¬ (i < k + 1) by omega, ↓reduceIte]
        simp only [hlt, ht1, ↓reduceIte] at ih; exact ih

private def genSlotMeetLoop (t1 t2 : GenTable) : Nat → GenTable → GenTable
  | 0, acc => acc
  | k + 1, acc =>
    let w1 := t1.lookup k
    let acc' := if w1 != 0 && w1 == t2.lookup k then acc.set k w1 else acc
    genSlotMeetLoop t1 t2 k acc'

/-- Diamond intersection of two 16-slot `GenTable`s (`predCount == 2`). -/
def genSlotMeet (t1 t2 : GenTable) : GenTable :=
  genSlotMeetLoop t1 t2 16 (GenTable.empty 16)

private theorem genSlotMeetLoop_cap (t1 t2 : GenTable) :
    ∀ k (acc : GenTable), (genSlotMeetLoop t1 t2 k acc).cap = acc.cap
  | 0, _ => rfl
  | k + 1, acc => by
    unfold genSlotMeetLoop; rw [genSlotMeetLoop_cap]
    split
    · exact genTable_set_cap_aux _ _ _
    · rfl

private theorem genSlotMeetLoop_lookup (t1 t2 : GenTable) :
    ∀ k (acc : GenTable) (i : Nat), i < 16 → acc.cap = 16 →
      (i < k → (genSlotMeetLoop t1 t2 k acc).lookup i =
        if t1.lookup i ≠ 0 ∧ t1.lookup i = t2.lookup i then t1.lookup i else acc.lookup i) ∧
      (k ≤ i → (genSlotMeetLoop t1 t2 k acc).lookup i = acc.lookup i)
  | 0, _, _, _, _ => ⟨fun h => by omega, fun _ => rfl⟩
  | k + 1, acc, i, hi, hcap => by
    unfold genSlotMeetLoop; dsimp only
    let cond := t1.lookup k != 0 && t1.lookup k == t2.lookup k
    let acc1 := if cond then acc.set k (t1.lookup k) else acc
    have hcap1 : acc1.cap = 16 := by
      dsimp only [acc1]; split
      · rw [genTable_set_cap_aux]; exact hcap
      · exact hcap
    have ih := genSlotMeetLoop_lookup t1 t2 k acc1 i hi hcap1
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · by_cases hik : i < k
      · rw [ih.1 hik]
        have ha1 : acc1.lookup i = acc.lookup i := by
          dsimp only [acc1]; split
          · exact GenTable.lookup_set_ne acc k i _ (by omega)
          · rfl
        rw [ha1]
      · have heq : i = k := by omega
        subst i
        rw [ih.2 (Nat.le_refl k)]
        dsimp only [acc1]
        by_cases hc : t1.lookup k ≠ 0 ∧ t1.lookup k = t2.lookup k
        · have hcB : cond = true := by simp only [cond, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]; exact hc
          rw [ite_eq_left hc]
          simp only [hcB, ↓reduceIte]
          exact GenTable.lookup_set_self acc k _ (by omega)
        · have hcB : cond = false := by
            cases hcb : cond with
            | false => rfl
            | true => simp only [cond, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcb; exact absurd hcb hc
          rw [ite_eq_right hc]
          simp only [hcB, Bool.false_eq_true, ↓reduceIte]
    · rw [ih.2 (by omega)]
      dsimp only [acc1]; split
      · exact GenTable.lookup_set_ne acc k i _ (by omega)
      · rfl

/-- Exact semantic invariant of a 16-entry `GenTable` spill cache on `(p, vm)`. -/
def genSpillHolds (p : PackedIrProg) (t : GenTable) (vm : VmState) : Prop :=
  t.cap = 16 ∧
  ∀ i < 16,
    let w := t.lookup i
    genSlotValid w = true →
      vm.mem.loadWithCfg p.cfg .b8 (vm.getReg 10 + sextInt64 (genSlotOff w).toInt) =
        some (vm.getReg (genSlotReg w))

private theorem genSpillHolds_empty (p : PackedIrProg) (vm : VmState) :
    genSpillHolds p (GenTable.empty 16) vm :=
  ⟨rfl, fun i _ hv => by rw [GenTable.lookup_empty 16 i, genSlotValid_zero] at hv; cases hv⟩

private theorem genSpillHolds_clear (p : PackedIrProg) (t : GenTable) (hcap : t.cap = 16) (vm : VmState) :
    genSpillHolds p t.clear vm :=
  ⟨by unfold GenTable.clear; split <;> exact hcap,
   fun i _ hv => by rw [GenTable.lookup_clear t i, genSlotValid_zero] at hv; cases hv⟩

private theorem genSpillHolds_sameMemRegs (p : PackedIrProg) (t : GenTable) (vm1 vm2 : VmState)
    (hm : vm2.mem = vm1.mem) (hr : vm2.regs = vm1.regs) (h : genSpillHolds p t vm1) :
    genSpillHolds p t vm2 := by
  refine ⟨h.1, fun i hi hv => ?_⟩
  have hg : ∀ x, vm2.getReg x = vm1.getReg x := fun x => by unfold VmState.getReg; rw [hr]
  rw [hm, hg, hg]; exact h.2 i hi hv

private theorem genSpillHolds_setReg_kill (p : PackedIrProg) (t : GenTable) (vm : VmState)
    (dst : Reg) (v : UInt64) (h : genSpillHolds p t vm) :
    genSpillHolds p (genSlotKillReg t dst) (vm.setReg dst v) := by
  unfold genSlotKillReg
  by_cases h10 : (dst == 10) = true
  · simp only [h10, ↓reduceIte]; exact genSpillHolds_clear p t h.1 _
  · simp only [h10, Bool.false_eq_true, ↓reduceIte]
    have hne10 : dst ≠ 10 := fun hEq => h10 (beq_iff_eq.mpr hEq)
    refine ⟨by rw [genSlotKillRegLoop_cap]; exact h.1, fun i hi hv => ?_⟩
    have hk := genSlotKillRegLoop_lookup dst 16 t i hi h.1
    simp only [hi, ↓reduceIte] at hk
    by_cases hkill : genSlotValid (t.lookup i) = true ∧ genSlotReg (t.lookup i) = dst
    · simp only [hkill] at hk
      rw [hk, genSlotValid_zero] at hv; cases hv
    · simp only [hkill, ↓reduceIte] at hk
      rw [hk] at hv ⊢
      have hneReg : genSlotReg (t.lookup i) ≠ dst := fun heq => hkill ⟨hv, heq⟩
      rw [vmState_getReg_setReg_ne vm dst 10 v hne10.symm, vmState_getReg_setReg_ne vm dst _ v hneReg]
      exact h.2 i hi hv

private theorem genSpillHolds_r10_store_disjoint (p : PackedIrProg) (t : GenTable) (vm : VmState)
    (mem' : GuestMem) (w : MemWidth) (off : Int16) (val : UInt64)
    (hstore : vm.mem.storeWithCfg p.cfg w (vm.getReg 10 + sextInt64 off.toInt) val = some mem')
    (h : genSpillHolds p t vm) :
    genSpillHolds p (genSlotKillOverlap t off w) { vm with mem := mem' } := by
  unfold genSlotKillOverlap
  refine ⟨by rw [genSlotKillOverlapLoop_cap]; exact h.1, fun i hi hv => ?_⟩
  have hk := genSlotKillOverlapLoop_lookup off (w.bytes.toNat : Int) 16 t i hi h.1
  simp only [hi, ↓reduceIte] at hk
  by_cases hov : genSlotValid (t.lookup i) = true ∧
      ¬ ((genSlotOff (t.lookup i)).toInt + 8 ≤ off.toInt ∨
         off.toInt + (w.bytes.toNat : Int) ≤ (genSlotOff (t.lookup i)).toInt)
  · simp only [hov] at hk
    rw [hk, genSlotValid_zero] at hv; cases hv
  · simp only [hov, ↓reduceIte] at hk
    rw [hk] at hv ⊢
    have hdisj : (genSlotOff (t.lookup i)).toInt + 8 ≤ off.toInt ∨
        off.toInt + (w.bytes.toNat : Int) ≤ (genSlotOff (t.lookup i)).toInt :=
      Classical.byContradiction fun hnd => hov ⟨hv, hnd⟩
    exact guestMem_loadWithCfg_storeWithCfg_b8_disjoint_r10 p.cfg vm.mem mem' (vm.getReg 10)
      (genSlotOff (t.lookup i)) off w val _ (h.2 i hi hv) hstore hdisj

/-- Forward abstract transfer over `GenTable` (`O(1)` `curGen + 1` clear on non-`r10` stores & barriers!). -/
def genSpillTransferOp (_ : PackedIrProg) (t : GenTable) (op : IrOpView) : GenTable :=
  match op with
  | .fastFrameStoreReg .b8 src off =>
    let t1 := genSlotKillOverlap t off .b8
    if src.toNat < 11 then t1.set (genSlotIdx off) (genSlotPack off src) else t1
  | .fastFrameStoreReg w _ off | .fastFrameStoreImm w off _ =>
    genSlotKillOverlap t off w
  | .stx w dst src off =>
    if dst == 10 then
      match w with
      | .b8 =>
        let t1 := genSlotKillOverlap t off .b8
        if src.toNat < 11 then t1.set (genSlotIdx off) (genSlotPack off src) else t1
      | _ => genSlotKillOverlap t off w
    else t.clear
  | .stImm w dst off _ =>
    if dst == 10 then genSlotKillOverlap t off w else t.clear
  | .fastFrameLoad .b8 dst off =>
    let t1 := genSlotKillReg t dst
    if dst != 10 && dst.toNat < 11 then t1.set (genSlotIdx off) (genSlotPack off dst) else t1
  | .ldx w dst src off =>
    if w == .b8 && src == 10 then
      let t1 := genSlotKillReg t dst
      if dst != 10 && dst.toNat < 11 then t1.set (genSlotIdx off) (genSlotPack off dst) else t1
    else genSlotKillReg t dst
  | .fastFrameLoad _ dst _ | .fastWinLoad _ _ dst _ _ _
  | .alu64Imm _ dst _ | .alu64Reg _ dst _ | .alu32Imm _ dst _ | .alu32Reg _ dst _
  | .endian _ dst | .lddw dst _ =>
    genSlotKillReg t dst
  | .frameBump _ => t.clear
  | .ja _ | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _
  | .nop _ | .checkedWindow _ _ _ _ _ | .fusedCmpBranch _ _ _ _ _ _ _ _ _ => t
  | _ => t.clear

/-- Single-slot stack spill reload forwarder backed by `GenTable.lookup`. -/
def genSpillRewriteOp (_ : PackedIrProg) (t : GenTable) (op : IrOpView) : IrOpView :=
  match op with
  | .ldx w dst src off =>
    if w == .b8 && src == 10 then
      let reg := genSlotLookup t off
      if reg.toNat < 11 then .alu64Reg .mov dst reg else op
    else op
  | .fastFrameLoad .b8 dst off =>
    let reg := genSlotLookup t off
    if reg.toNat < 11 then .alu64Reg .mov dst reg else op
  | _ => op

private theorem genSpillRewriteOp_wf (p : PackedIrProg) (t : GenTable) (op : IrOpView)
    (hne : genSpillRewriteOp p t op ≠ op) : (genSpillRewriteOp p t op).WellFormed := by
  cases op with
  | ldx w dst src off =>
    dsimp only [genSpillRewriteOp] at hne ⊢
    by_cases hcond : (w == .b8 && src == 10) = true
    · simp only [hcond, ↓reduceIte] at hne ⊢
      by_cases hlt : (genSlotLookup t off).toNat < 11
      · simp only [hlt, ↓reduceIte]; trivial
      · simp only [hlt, ↓reduceIte] at hne; exact absurd rfl hne
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hne; exact absurd rfl hne
  | fastFrameLoad w dst off =>
    cases w with
    | b8 =>
      dsimp only [genSpillRewriteOp] at hne ⊢
      by_cases hlt : (genSlotLookup t off).toNat < 11
      · simp only [hlt, ↓reduceIte]; trivial
      · simp only [hlt, ↓reduceIte] at hne; exact absurd rfl hne
    | _ => exact absurd rfl hne
  | _ => exact absurd rfl hne

private theorem genSpillRewriteOp_emp (p : PackedIrProg) (t : GenTable) (op : IrOpView) :
    (genSpillRewriteOp p t op == .empty) = (op == .empty) := by
  cases op with
  | ldx w dst src off =>
    dsimp only [genSpillRewriteOp]; split; · split <;> rfl
    · rfl
  | fastFrameLoad w dst off =>
    cases w with
    | b8 => dsimp only [genSpillRewriteOp]; split <;> rfl
    | _ => rfl
  | _ => rfl

private theorem genSpillRewriteOp_step (p' p : PackedIrProg) (sys : SyscallHandler)
    (t : GenTable) (st : PackedIrState)
    (hhdr : ProgHeaderEq p' p)
    (hemp : ∀ q, (p'.getSlot q == .empty) = (p.getSlot q == .empty))
    (hmprot : (∃ kind sp ct ca r0 r1 r2 r3 a0 a1, p.getSlot st.vm.pc = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1) →
      p'.getSlot (st.vm.pc + 1) = p.getSlot (st.vm.pc + 1) ∧
      p'.getSlot (st.vm.pc + 3) = p.getSlot (st.vm.pc + 3))
    (_ : RegsWf st.vm) (hholds : genSpillHolds p t st.vm) :
    stepOpView p' sys (genSpillRewriteOp p t (p.getSlot st.vm.pc)) st false =
      stepOpView p sys (p.getSlot st.vm.pc) st false := by
  have hgr : ∀ r, ({ st.vm with cu := st.vm.cu - 1 }).getReg r = st.vm.getReg r := fun _ => rfl
  have hhit : ∀ (off : Int16), (genSlotLookup t off).toNat < 11 →
      st.vm.mem.loadWithCfg p.cfg .b8 (st.vm.getReg 10 + sextInt64 off.toInt) =
        some (st.vm.getReg (genSlotLookup t off)) := fun off hlt => by
    unfold genSlotLookup at hlt ⊢; dsimp only at hlt ⊢
    split at hlt
    · rename_i hc
      simp only [hc, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have hidx : genSlotIdx off < 16 := Nat.mod_lt _ (by decide)
      have h2 := hholds.2 (genSlotIdx off) hidx hc.1
      rwa [hc.2] at h2
    · exact absurd hlt (by decide)
  cases hop : p.getSlot st.vm.pc with
  | ldx w dst src off =>
    dsimp only [genSpillRewriteOp]
    by_cases hcond : (w == .b8 && src == 10) = true
    · simp only [hcond, ↓reduceIte]
      have hw : w = .b8 := by
        have h1 := (Bool.and_eq_true _ _).mp hcond
        cases w with | b8 => rfl | _ => cases h1.1
      have h10 : src = 10 := by simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.2
      subst hw; subst h10
      by_cases hlt : (genSlotLookup t off).toNat < 11
      · simp only [hlt, ↓reduceIte, stepOpView, evalAlu64, IrOpView.slotSpan, hgr, Bool.false_and, hhit off hlt]
      · simp only [hlt, ↓reduceIte]
        exact stepOpView_congr_prog p' p sys (.ldx .b8 dst 10 off) st false hhdr hemp
          (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact stepOpView_congr_prog p' p sys (.ldx w dst src off) st false hhdr hemp
        (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
  | fastFrameLoad w dst off =>
    cases w with
    | b8 =>
      dsimp only [genSpillRewriteOp]
      by_cases hlt : (genSlotLookup t off).toNat < 11
      · simp only [hlt, ↓reduceIte, stepOpView, evalAlu64, IrOpView.slotSpan, hgr, Bool.false_and, hhit off hlt]
      · simp only [hlt, ↓reduceIte]
        exact stepOpView_congr_prog p' p sys (.fastFrameLoad .b8 dst off) st false hhdr hemp
          (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
    | _ =>
      dsimp only [genSpillRewriteOp]
      exact stepOpView_congr_prog p' p sys _ st false hhdr hemp
        (fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => by cases h)
  | _ =>
    dsimp only [genSpillRewriteOp]
    exact stepOpView_congr_prog p' p sys _ st false hhdr hemp (fun hm => hmprot (by rw [hop]; exact hm))

private theorem genTable_set_cap (t : GenTable) (idx : Nat) (val : UInt32) :
    (t.set idx val).cap = t.cap :=
  genTable_set_cap_aux t idx val

private theorem genSpillTransferOp_sound (p : PackedIrProg) (sys : SyscallHandler)
    (t : GenTable) (st st' : PackedIrState) (hwf : RegsWf st.vm) (hholds : genSpillHolds p t st.vm)
    (hni : ∀ tgt, p.getSlot st.vm.pc ≠ .callImm tgt) (hns : ∀ h, p.getSlot st.vm.pc ≠ .callSyscall h)
    (hnr : ∀ r, p.getSlot st.vm.pc ≠ .callReg r) (hnx : p.getSlot st.vm.pc ≠ .exit) :
    (stepOpView p sys (p.getSlot st.vm.pc) st false = .cont st' →
      genSpillHolds p (genSpillTransferOp p t (p.getSlot st.vm.pc)) st'.vm) ∧
    (∀ e sv, stepOpView p sys (p.getSlot st.vm.pc) st false = .contSpan e st' sv →
      genSpillHolds p (genSpillTransferOp p t (p.getSlot st.vm.pc)) st'.vm) := by
  have hgr : ∀ r, ({ st.vm with cu := st.vm.cu - 1 }).getReg r = st.vm.getReg r := fun _ => rfl
  have hstoreB8 : ∀ (src : Reg) (off : Int16) (mem' : GuestMem),
      st.vm.mem.storeWithCfg p.cfg .b8 (st.vm.getReg 10 + sextInt64 off.toInt) (st.vm.getReg src) = some mem' →
      genSpillHolds p (let t1 := genSlotKillOverlap t off .b8;
        if src.toNat < 11 then t1.set (genSlotIdx off) (genSlotPack off src) else t1)
        { st.vm with mem := mem' } := by
    intro src off mem' hst
    have hdisj := genSpillHolds_r10_store_disjoint p t st.vm mem' .b8 off (st.vm.getReg src) hst hholds
    dsimp only; split
    · rename_i hsrcLt
      refine ⟨by rw [genTable_set_cap]; exact hdisj.1, fun i hi hv => ?_⟩
      by_cases heq : i = genSlotIdx off
      · subst heq
        have hidx : genSlotIdx off < (genSlotKillOverlap t off .b8).cap := by
          rw [hdisj.1]; unfold genSlotIdx; exact Nat.mod_lt _ (by decide)
        rw [GenTable.lookup_set_self _ (genSlotIdx off) _ hidx]
        obtain ⟨_, hoff, hreg⟩ := genSlotPack_unpack off src hsrcLt
        rw [hoff, hreg]
        exact guestMem_loadWithCfg_storeWithCfg_b8_self p.cfg st.vm.mem mem' _ (st.vm.getReg src) hst
      · rw [GenTable.lookup_set_ne _ _ i _ (Ne.symm heq)] at hv ⊢
        exact hdisj.2 i hi hv
    · exact hdisj
  have hloadB8 : ∀ (dst : Reg) (off : Int16) (v : UInt64),
      st.vm.mem.loadWithCfg p.cfg .b8 (st.vm.getReg 10 + sextInt64 off.toInt) = some v →
      genSpillHolds p (let t1 := genSlotKillReg t dst;
        if dst != 10 && dst.toNat < 11 then t1.set (genSlotIdx off) (genSlotPack off dst) else t1)
        (st.vm.setReg dst v) := by
    intro dst off v hld
    have hkill := genSpillHolds_setReg_kill p t st.vm dst v hholds
    dsimp only; split
    · rename_i hc
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hc
      refine ⟨by rw [genTable_set_cap]; exact hkill.1, fun i hi hv => ?_⟩
      by_cases heq : i = genSlotIdx off
      · subst heq
        have hidx : genSlotIdx off < (genSlotKillReg t dst).cap := by
          rw [hkill.1]; unfold genSlotIdx; exact Nat.mod_lt _ (by decide)
        rw [GenTable.lookup_set_self _ (genSlotIdx off) _ hidx]
        obtain ⟨_, hoff, hreg⟩ := genSlotPack_unpack off dst hc.2
        rw [hoff, hreg,
            vmState_getReg_setReg_ne st.vm dst 10 v hc.1.symm,
            vmState_getReg_setReg_self st.vm dst v (show dst.toNat < st.vm.regs.size by unfold RegsWf at hwf; omega)]
        exact hld
      · rw [GenTable.lookup_set_ne _ _ i _ (Ne.symm heq)] at hv ⊢
        exact hkill.2 i hi hv
    · exact hkill
  cases hop : p.getSlot st.vm.pc with
  | empty => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
  | callImm tgt => exact absurd hop (hni tgt)
  | callSyscall h => exact absurd hop (hns h)
  | callReg r => exact absurd hop (hnr r)
  | exit => exact absurd hop hnx
  | frameBump _ | macroOp _ _ _ _ _ _ _ _ _ _ | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ =>
    exact ⟨fun _ => genSpillHolds_clear p t hholds.1 _, fun _ _ _ => genSpillHolds_clear p t hholds.1 _⟩
  | fastFrameStoreReg w src off =>
    cases w with
    | b8 =>
      simp only [stepOpView, genSpillTransferOp, hgr]
      cases hst : st.vm.mem.storeWithCfg p.cfg .b8 (st.vm.getReg 10 + sextInt64 off.toInt) (st.vm.getReg src) with
      | none => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      | some mem' =>
        refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        exact genSpillHolds_sameMemRegs p _ _ _ rfl rfl (hstoreB8 src off mem' hst)
    | _ =>
      simp only [stepOpView, genSpillTransferOp, hgr]
      split
      · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      · rename_i mem' hst
        refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        exact genSpillHolds_sameMemRegs p _ _ _ rfl rfl
          (genSpillHolds_r10_store_disjoint p t st.vm mem' _ off (st.vm.getReg src) hst hholds)
  | fastFrameStoreImm w off imm =>
    simp only [stepOpView, genSpillTransferOp, hgr]
    split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · rename_i mem' hst
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      exact genSpillHolds_sameMemRegs p _ _ _ rfl rfl
        (genSpillHolds_r10_store_disjoint p t st.vm mem' w off (sext32To64 imm) hst hholds)
  | stx w dst src off =>
    simp only [stepOpView, genSpillTransferOp, hgr]
    by_cases h10 : (dst == 10) = true
    · have hEq : dst = 10 := beq_iff_eq.mp h10
      subst hEq
      simp only [h10, ↓reduceIte]
      cases w with
      | b8 =>
        cases hst : st.vm.mem.storeWithCfg p.cfg .b8 (st.vm.getReg 10 + sextInt64 off.toInt) (st.vm.getReg src) with
        | none => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
        | some mem' =>
          refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
          injection h with h; subst h
          exact genSpillHolds_sameMemRegs p _ _ _ rfl rfl (hstoreB8 src off mem' hst)
      | _ =>
        split
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
        · rename_i mem' hst
          refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
          injection h with h; subst h
          exact genSpillHolds_sameMemRegs p _ _ _ rfl rfl
            (genSpillHolds_r10_store_disjoint p t st.vm mem' _ off (st.vm.getReg src) hst hholds)
    · simp only [h10, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun _ => genSpillHolds_clear p t hholds.1 _, fun _ _ _ => genSpillHolds_clear p t hholds.1 _⟩
  | stImm w dst off imm =>
    simp only [stepOpView, genSpillTransferOp, hgr]
    by_cases h10 : (dst == 10) = true
    · have hEq : dst = 10 := beq_iff_eq.mp h10
      subst hEq
      simp only [h10, ↓reduceIte]
      split
      · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      · rename_i mem' hst
        refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        exact genSpillHolds_sameMemRegs p _ _ _ rfl rfl
          (genSpillHolds_r10_store_disjoint p t st.vm mem' w off (sext32To64 imm) hst hholds)
    · simp only [h10, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun _ => genSpillHolds_clear p t hholds.1 _, fun _ _ _ => genSpillHolds_clear p t hholds.1 _⟩
  | fastFrameLoad w dst off =>
    cases w with
    | b8 =>
      simp only [stepOpView, genSpillTransferOp, hgr]
      cases hld : st.vm.mem.loadWithCfg p.cfg .b8 (st.vm.getReg 10 + sextInt64 off.toInt) with
      | none => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      | some v =>
        refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        exact genSpillHolds_sameMemRegs p _ _ _ rfl rfl (hloadB8 dst off v hld)
    | _ =>
      simp only [stepOpView, genSpillTransferOp]
      split
      · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        exact genSpillHolds_sameMemRegs p _ _ _ rfl rfl (genSpillHolds_setReg_kill p t st.vm dst _ hholds)
  | ldx w dst src off =>
    simp only [stepOpView, genSpillTransferOp, hgr]
    by_cases hc : (w == .b8 && src == 10) = true
    · have hw : w = .b8 := by
        have h1 := (Bool.and_eq_true _ _).mp hc
        cases w with | b8 => rfl | _ => cases h1.1
      have h10 : src = 10 := by simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.2
      subst hw; subst h10
      simp only [hc, ↓reduceIte]
      cases hld : st.vm.mem.loadWithCfg p.cfg .b8 (st.vm.getReg 10 + sextInt64 off.toInt) with
      | none => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      | some v =>
        refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        exact genSpillHolds_sameMemRegs p _ _ _ rfl rfl (hloadB8 dst off v hld)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      split
      · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        exact genSpillHolds_sameMemRegs p _ _ _ rfl rfl (genSpillHolds_setReg_kill p t st.vm dst _ hholds)
  | fastWinLoad _ _ dst _ _ _ | alu64Imm _ dst _ | alu64Reg _ dst _ | alu32Imm _ dst _ | alu32Reg _ dst _ =>
    simp only [stepOpView, genSpillTransferOp]
    split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      exact genSpillHolds_sameMemRegs p _ _ _ rfl rfl (genSpillHolds_setReg_kill p t st.vm dst _ hholds)
  | endian _ dst | lddw dst _ =>
    simp only [stepOpView, genSpillTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    exact genSpillHolds_sameMemRegs p _ _ _ rfl rfl (genSpillHolds_setReg_kill p t st.vm dst _ hholds)
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    simp only [stepOpView, genSpillTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    exact genSpillHolds_sameMemRegs p t _ _ rfl rfl hholds
  | checkedWindow _ _ _ _ _ =>
    simp only [stepOpView, genSpillTransferOp]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    unfold PackedIrState.setWin; split <;> exact genSpillHolds_sameMemRegs p t _ _ rfl rfl hholds
  | nop _ =>
    simp only [stepOpView, stepMacroFixed, stepMacroCond, genSpillTransferOp]
    split
    · split <;> exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · split
      · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
        injection h with h; subst h
        exact genSpillHolds_sameMemRegs p t _ _ rfl rfl hholds
      · refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
        injection h with _ h _; subst h
        exact genSpillHolds_sameMemRegs p t _ _ rfl rfl hholds
  | fusedCmpBranch _ _ _ _ _ _ _ _ _ =>
    simp only [stepOpView, genSpillTransferOp]
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
    injection h with _ h _; subst h
    exact genSpillHolds_sameMemRegs p t _ _ rfl rfl hholds

/-- `RpoDataflowSpec` backed by generation-stamped `ArenaSlabs.GenTable` (`cap = 16`). -/
def genSpillForwardSpec : RpoDataflowSpec where
  name         := "genSpillForward"
  State        := GenTable
  empty        := GenTable.empty 16
  holds        := genSpillHolds
  holds_empty  := genSpillHolds_empty
  meet         := genSlotMeet
  meet_left    := fun p t1 t2 vm h1 => by
    unfold genSlotMeet
    refine ⟨by rw [genSlotMeetLoop_cap]; rfl, fun i hi hv => ?_⟩
    have hm := (genSlotMeetLoop_lookup t1 t2 16 (GenTable.empty 16) i hi rfl).1 hi
    rw [hm] at hv ⊢
    by_cases hc : t1.lookup i ≠ 0 ∧ t1.lookup i = t2.lookup i
    · rw [ite_eq_left hc] at hv ⊢; exact h1.2 i hi hv
    · rw [ite_eq_right hc, GenTable.lookup_empty, genSlotValid_zero] at hv; cases hv
  meet_right   := fun p t1 t2 vm h2 => by
    unfold genSlotMeet
    refine ⟨by rw [genSlotMeetLoop_cap]; rfl, fun i hi hv => ?_⟩
    have hm := (genSlotMeetLoop_lookup t1 t2 16 (GenTable.empty 16) i hi rfl).1 hi
    rw [hm] at hv ⊢
    by_cases hc : t1.lookup i ≠ 0 ∧ t1.lookup i = t2.lookup i
    · rw [ite_eq_left hc, hc.2] at hv ⊢; exact h2.2 i hi hv
    · rw [ite_eq_right hc, GenTable.lookup_empty, genSlotValid_zero] at hv; cases hv
  rewriteOp      := genSpillRewriteOp
  rewrite_wf     := genSpillRewriteOp_wf
  rewrite_emp    := genSpillRewriteOp_emp
  rewrite_step   := genSpillRewriteOp_step
  transferOp     := genSpillTransferOp
  transfer_sound := genSpillTransferOp_sound

/-- **Verified `GenTable 16` Stack-Spill Forwarding Pass (`genSpillForwardPass`):**
    Clears in **1 CPU add (`curGen + 1`, `0` heap allocations)** on non-`r10` stores & barriers. -/
def genSpillForwardPass : VerifiedPackedPass packedSemantics.runFuel :=
  mkRpoDataflowPass genSpillForwardSpec

theorem genSpillForwardPass_numSlots_eq (p : PackedIrProg) :
    (genSpillForwardPass.run p).numSlots = p.numSlots :=
  mkRpoDataflowPass_numSlots_eq genSpillForwardSpec p

/-! ## 4. Composed Verified Arena Optimization Pipeline (`optimizePackedArena`) -/

/-- Composed universal zero-validator optimization pipeline using `PotentialArena11` and `GenTable 16`:
    `potentialAffineOriginsPass >>> genSpillForwardPass >>> frameAndWindowRcePass`. -/
def optimizePackedArena : VerifiedPackedPass packedSemantics.runFuel :=
  VerifiedPackedPass.compose potentialAffineOriginsPass
    (VerifiedPackedPass.compose genSpillForwardPass frameAndWindowRcePass)

theorem optimizePackedArena_numSlots_eq (p : PackedIrProg) :
    (optimizePackedArena.run p).numSlots = p.numSlots := by
  unfold optimizePackedArena VerifiedPackedPass.compose
  dsimp only
  rw [frameAndWindowRcePass_numSlots_eq, genSpillForwardPass_numSlots_eq,
      potentialAffineOriginsPass_numSlots_eq]

#trjitt_verify_axioms potentialAffineOriginsPass
#trjitt_verify_axioms potentialAffineOriginsPass_numSlots_eq
#trjitt_verify_axioms genSpillForwardPass
#trjitt_verify_axioms genSpillForwardPass_numSlots_eq
#trjitt_verify_axioms optimizePackedArena
#trjitt_verify_axioms optimizePackedArena_numSlots_eq

end Trjitt.Ir.ArenaPasses
