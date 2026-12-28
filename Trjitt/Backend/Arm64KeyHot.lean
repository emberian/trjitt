-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64KeyWords

/-!
# A comparison of two keys behind its window checks

`At.key`: the words of the macro and the branch behind them. The host is at the block the guest goes to, or behind the slot.
-/

namespace Trjitt.Backend.Arm64ProgramSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64ExtStepper Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64Rel Trjitt.Backend.Arm64Relocation Trjitt.Backend.Arm64Walk Trjitt.Backend.Arm64BranchHost
open Trjitt.Backend.Arm64OpSimAlu (Here)
open Trjitt.Backend.PlanFlow
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.X64ColdMacro (Cacheless keyAddr)
open Trjitt.Backend.X64OpSimWinMacro (pkAddr pkTarget)
open Trjitt.Backend.X64BlockRun (Took)
open Trjitt.Backend.X64OpSimMem (WinPtr)
open Trjitt.Backend.KeyStep
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xWin0 xWin1)

set_option autoImplicit false
set_option maxHeartbeats 400000

variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {H : HostCallContract ir.version env sys} {base sp ra fb : BitVec 64}
  {isl : Arm64Island} {i si n : Nat} {t : HotSt} {u : SlotSt} {st : PackedIrState} {s : ArmState}

theorem pick4 {α : Type} [Inhabited α] {P : Nat → α → Prop} (h : ∀ k, k < 4 → ∃ v, P k v) : ∃ v : Nat → α, ∀ k, k < 4 → P k (v k) :=
  ⟨fun k => if hk : k < 4 then (h k hk).choose else default, fun k hk => by dsimp only; rw [dite_eq_left hk]; exact (h k hk).choose_spec⟩

/-- A word of a key, in the guest and behind the window of its check. -/
theorem key_word (hg : ir.cfg.enableStackFrameGaps = false) {L : HostLayout} {m : GuestMem} {va δ k span : Nat} {wr : Bool} {p : BitVec 64} (W : WinPtr L m va span wr p) (hm : GuestMapped ir.version env L m s)
    {x : UInt64} {e lo : Int} (hva : (x + sextInt64 lo).toNat = va) (hnw : va + span ≤ 2 ^ 64) (hs : δ + 32 ≤ span) (he : lo + (δ : Int) = e) (hk : k < 4) :
    ∃ v, m.loadWithCfg ir.cfg .b8 (x + sextInt64 e + UInt64.ofNat (8 * k)) = some v ∧ read_mem_bytes 8 (p + BitVec.ofNat 64 (δ + 8 * k)) s = v.toBitVec := by
  have ea : x + sextInt64 e + UInt64.ofNat (8 * k) = x + sextInt64 (e + (8 * k : Nat)) := by rw [sextInt64_add_nat, UInt64.add_assoc]
  obtain ⟨v, h1, h2⟩ := winPtr_load (cfg := ir.cfg) (w := .b8) (δ := δ + 8 * k) (addr := x + sextInt64 (e + (8 * k : Nat))) W hm hg (show δ + 8 * k + 8 ≤ span by omega)
    ((win_at (δ := δ + 8 * k) (span := span) (by rw [hva]; exact hnw) (by omega) (by omega)).trans (by rw [hva]))
  exact ⟨v, by rw [ea]; exact h1, (BitVec.setWidth_eq _).symm.trans h2⟩

/-- **A comparison of two keys behind the checks of its slice**: the host is at the block of the taken branch, or behind the slot. -/
theorem At.key (X : Setting ir plan H base fb) (A : At ir plan env base sp ra fb isl i t si u st s n) (g : HostSide) {gs : List WindowGuardPlan} (hca : Cacheless ir st) (W : Held ir.version env gs st s)
    (h : KeyIn ir gs u.pc) : ∃ c st' k t' taken, Took ir sys c st st' ∧ StepN (oracleMachine H) k (s, g) (t', g) ∧ st'.vm.mem = st.vm.mem ∧
      (st'.vm.pc = ir.numSlots ∨ st'.vm.pc < ir.numSlots ∧ hotLeader ir st'.vm.pc) ∧ (taken = false → st'.vm.pc = u.pc + (ir.getSlot u.pc).slotSpan) ∧
      Live ir plan env base sp ra fb st' n (if taken = true then wordOf (fin ir plan).2 (pcToBlk ir plan st'.vm.pc) else word (after ir plan isl i si u)) t' := by
  obtain ⟨r2, r3, a0, a1, w3, t3, oa, da, w1, t1, ob, db, g0, g1, hop, h3, h1, rfl, ⟨o0, s0⟩, ⟨o1, s1⟩⟩ := h
  have H' := A.blk.here X.cov.fits A.inS A.one
  have L := A.live
  have hcu16 : (ir.getSlot u.pc).maxCu = 16 := by rw [hop]; rfl
  have fund := A.fund
  rw [hcu16] at fund
  obtain ⟨M, hm, hW0⟩ := W g0 List.mem_cons_self
  obtain ⟨M', hm', hW1⟩ := W g1 (List.mem_cons_of_mem _ List.mem_cons_self)
  have B := X.cov.leads A.blk.lt
  have lands := key_lands X.cov.wf B X.cov.heads A.blk.strides A.lt hop
  -- the words of the keys
  have word0 := fun k (hk : k < 4) => key_word (e := oa.toInt - 8) X.cov.wf.noGaps hW0.2 hm rfl hW0.1 s0 o0 hk
  have word1 := fun k (hk : k < 4) => key_word (e := ob.toInt) X.cov.wf.noGaps hW1.2 hm' rfl hW1.1 s1 o1 hk
  -- the host
  have ext := H'.ext
  have hnext := H'.next
  rw [hop] at ext hnext
  generalize hE : slotEnv ir plan isl.islandId i (slotTraps ir plan plan.blocks[i]!.blockMaxCu.toNat u).1 (slotMc ir plan i u).1 = E at ext hnext
  have eT : ∀ q, E.pcToBlockId q = pcToBlk ir plan q := fun q => by rw [← hE]; rfl
  generalize hnear : E.isNearBlock (E.pcToBlockId (pubkeyTargetPcOf u.pc 16 a1)) = near at *
  have ext : CodeBufExtends (emitMacroToBuf u.buf .pubkeyEqBranch 0 0 g0.winSlot g1.winSlot r2 r3 a0 a1 (pcToBlk ir plan (pkTarget u.pc 16 a1)) near) (fin ir plan).1 := by
    rw [show pcToBlk ir plan (pkTarget u.pc 16 a1) = E.pcToBlockId (pubkeyTargetPcOf u.pc 16 a1) from (eT _).symm, ← hnear]; exact ext
  have hnext : word (after ir plan isl i si u) = word u + measureMacroWords .pubkeyEqBranch 0 0 g0.winSlot g1.winSlot r2 r3 a0 a1 near := by rw [hnext, ← hnear]; rfl
  obtain ⟨x, hx⟩ := pick4 word0
  obtain ⟨y, hy⟩ := pick4 word1
  have small : (fin ir plan).1.bytes.size < 2 ^ 32 := by have := X.cov.fits.code; omega
  obtain ⟨b', j', v, R, hz, xz, hlen⟩ := key_words (x := fun k => (x k).toBitVec) (y := fun k => (y k).toBitVec) ⟨L.rel.1, A.blk.wf, H'.size, L.at'⟩ small ext (fun k hk => (hx k hk).2) (fun k hk => (hy k hk).2)
  -- the branch
  obtain ⟨b0, w, kind, e, hk⟩ := endsIn_zero b' false (r2 != 0) xTmp1 (pcToBlk ir plan (pkTarget u.pc 16 a1)) near
  have hsz := emitZeroBranch_size b' false (r2 != 0) xTmp1 (pcToBlk ir plan (pkTarget u.pc 16 a1)) near
  have xe := xz
  rw [e] at xe hsz
  rw [emitFixupWord_size, R.here.pos] at hsz
  have hn := near_le near
  have link := relocOk_link (i := j') (len := measureBcondWords near) (q := j' + measureBcondWords near - 1) X.cov.reloc xe hk (by omega) (by omega) (by omega) (by unfold slack; omega)
    (fun h => absurd h (by cases near <;> decide))
  obtain ⟨k2, t', run2, f2, at2⟩ := run_zero (by decide) false (r2 != 0) near R.here xz link
  obtain ⟨k1, run1⟩ := R.run
  -- the guest
  obtain ⟨eq, heq⟩ : ∃ eq : Bool, eq = true ↔ ∀ k, k < 4 → x k = y k := by
    by_cases h : ∀ k, k < 4 → x k = y k
    · exact ⟨true, fun _ => h, fun _ => rfl⟩
    · exact ⟨false, fun e => absurd e Bool.false_ne_true, fun e => absurd e h⟩
  have hz' : zeroHolds false (r2 != 0) (r (.GPR xTmp1) v) = if r2 != 0 then !eq else eq := by
    have : (r (.GPR xTmp1) v = 0#64) ↔ eq = true := by
      rw [hz, heq]
      exact ⟨fun h k hk => UInt64.toBitVec_inj.mp (h k hk), fun h k hk => congrArg UInt64.toBitVec (h k hk)⟩
    unfold zeroHolds
    rw [ite_eq_right (by decide)]
    cases r2 != 0 <;> cases eq <;> simp_all
  rw [hz'] at at2
  have first : ∀ k, k < 4 → keyAddr st.vm g0.baseReg g1.baseReg (oa.toInt - 8) ob.toInt (2 * k) = st.vm.getReg g0.baseReg + sextInt64 (oa.toInt - 8) + UInt64.ofNat (8 * k) := fun k _ => by
    unfold keyAddr pkAddr; rw [ite_eq_left (by omega), show 2 * k / 2 = k by omega]
  have second : ∀ k, k < 4 → keyAddr st.vm g0.baseReg g1.baseReg (oa.toInt - 8) ob.toInt (2 * k + 1) = st.vm.getReg g1.baseReg + sextInt64 ob.toInt + UInt64.ofNat (8 * k) := fun k _ => by
    unfold keyAddr pkAddr; rw [ite_eq_right (by omega), show (2 * k + 1) / 2 = k by omega]
  have took := key_took (sys := sys) X.cov.wf.noGaps (st := st) (by rw [A.pc]; exact hop) (by rw [A.pc]; exact h3) (by rw [A.pc]; exact h1) (A.num X) L.cold (hca (X64ColdMacro.windowless X.cov.wf)) (by omega)
    (fun j hj => by
      rcases Nat.mod_two_eq_zero_or_one j with h | h
      · obtain ⟨k, rfl⟩ : ∃ k, j = 2 * k := ⟨j / 2, by omega⟩
        rw [first _ (by omega), (hx _ (by omega)).1]; simp
      · obtain ⟨k, rfl⟩ : ∃ k, j = 2 * k + 1 := ⟨j / 2, by omega⟩
        rw [second _ (by omega), (hy _ (by omega)).1]; simp)
    (eq := eq) (by
      rw [heq]
      refine forall_congr' fun k => forall_congr' fun hk => ?_
      rw [first _ hk, second _ hk, (hx _ hk).1, (hy _ hk).1, Option.some.injEq])
  generalize (if r2 != 0 then !eq else eq) = taken at at2 took
  have fr : Arm64Frame defaultZoneMap keyMask 0 s t' := (R.frame.trans f2).weaken (by decide) (by decide)
  have L' : ∀ {j : Nat}, AtWord base (image ir plan) j t' → Live ir plan env base sp ra fb { st with vm := { st.vm with cu := st.vm.cu - 16, pc := keyDest st.vm.pc a1 taken } } n j t' := fun ha => by
    refine L.quiet ⟨quietFrame fr keys_key.2.2 rfl, rfl, rfl, rfl⟩ ⟨fr.err, (fr.gpr _ keys_key.1).trans (L.rel.2.1.trans ?_), fun k => (fr.gpr _ (keys_key.2.1 k.val k.isLt trivial)).trans (L.rel.2.2 k)⟩ ha rfl L.cold
    rw [hcu16]
    apply BitVec.eq_of_toNat_eq
    show _ = (st.vm.cu.toBitVec - 16#64 - BitVec.ofNat 64 n).toNat
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have run := stepN_oracle H g (run1.trans run2)
  have hpcs : keyDest st.vm.pc a1 taken = keyDest u.pc a1 taken := by rw [A.pc]
  refine ⟨_, _, _, t', taken, took, run, rfl, by show keyDest st.vm.pc a1 taken = _ ∨ keyDest st.vm.pc a1 taken < _ ∧ hotLeader ir (keyDest st.vm.pc a1 taken); rw [hpcs]; exact (lands taken).1, fun h => ?_, L' ?_⟩
  · subst h; show keyDest st.vm.pc a1 false = _; rw [hpcs, hop]; rfl
  · cases taken with
    | true => show AtWord _ _ (wordOf (fin ir plan).2 (pcToBlk ir plan (keyDest st.vm.pc a1 true))) _; rw [hpcs]; exact at2
    | false => rw [ite_eq_right (by decide), hnext, ← hlen]; exact at2

#trjitt_verify_axioms At.key

end Trjitt.Backend.Arm64ProgramSim
