import Trjitt.Backend.Arm64WinHead
import Trjitt.Backend.Arm64ColdSlice
import Trjitt.Backend.Arm64LastSlot
import Trjitt.Backend.X64ColdSliceGuest

/-!
# In front of a slice with window checks

`headed`: the host runs the checks of a slice, without a step of the guest. If every window is found, inline or by the resolver, it stands in front of the first slot
with the windows held. If one is not, it leaves for the slice's cold replay (`replay_slice`), which comes back behind the slice or meets the
guest's halt.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.ColdOp Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64Relocation
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64ProgramSim
open Trjitt.Backend.Arm64MemCallProofs (AtWord Boundary)
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64Driver hiding set_size set_get set_get_ne
open Trjitt.Backend.Arm64FaultPath
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.X64ColdSim (Sits Issued.streamed regOf regOf_num runToks ColdTok)
open Trjitt.Backend.X64ColdBroke (coldTakes takes_any)
open Trjitt.Backend.X64ColdSlice (RunOver run_of_success run_toks run_sum over_of_run Over Whole)
open Trjitt.Backend.X64BlockRun (GPath Took)
open Trjitt.Backend.Reach (Strides)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xWin0 xWin1 xCallDepth xFrameTop sbpfGpr)

set_option maxHeartbeats 400000
set_option autoImplicit false

section
variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {base sp ra fb : BitVec 64} {H : HostCallContract ir.version env sys}

/-- What stands behind a check does not end its block, or it compares two keys. -/
theorem held_inner {gs : List WindowGuardPlan} {q stop : Nat} (h : HeldOk ir gs q stop (ir.getSlot q)) :
    ((ir.getSlot q).isKey = false ∧ leavesBlock (ir.getSlot q) = false) ∨ ∃ gs, KeyIn ir gs q := by
  refine h.slot.imp (fun h => ?_) fun h => ⟨_, h⟩
  rcases h with h | h
  · refine ⟨heldSlot_not_key h, ?_⟩
    have ht := (heldSlot_meta h).2
    generalize ir.getSlot q = op at h ht
    cases op <;> first
      | rfl
      | (cases ht; done)
      | (exfalso; revert h; simp [heldSlot, Arm64OpSimAlu.aluSlot, Arm64OpSimDiv.divSlot, loadSlot, Arm64OpSimFrame.frameSlot, Arm64OpSimMacro.macroSlot, Arm64OpSimMacro.condSlot, winB])
  · refine ⟨pairHeld_not_key h, ?_⟩
    unfold pairHeld at h
    split at h
    · rename_i e; rw [e]; rfl
    · rename_i e; rw [e]; rfl
    · cases h

/-- **The cold replay of a slice**, from its stub to the word behind the slice, to the block a comparison of two keys sends the guest to, or to the guest's halt. -/
theorem replay_slice (X : Setting ir plan H base fb) {i k out : Nat} {isl : UInt32} (hi : i < plan.blocks.size) (hk : k < plan.blocks[i]!.slices.size) (hc : checks ir plan i k ≠ []) {st : PackedIrState} {g : HostSide}
    {s : ArmState} (Gu : Guest ir sys st g) (hpc : st.vm.pc = startAt ir plan i k) (fund : (left ir plan i (startAt ir plan i k) : Int) ≤ st.vm.cu.toInt) {x : QueuedDeoptSlice} (hx : DeoptAt ir plan isl x)
    (x1 : x.slice = sliceAt ir plan i k) (x2 : x.blockMaxCu = plan.blocks[i]!.blockMaxCu.toNat) (hr : wordOf (fin ir plan).2 x.resumeTarget = out)
    (L : Live ir plan env base sp ra fb st (left ir plan i (startAt ir plan i k)) (wordOf (fin ir plan).2 x.targetId) s) :
    OGo H g s (fun u => (∃ c st1, GPath ir sys c st st1 ∧ Guest ir sys st1 g ∧ st1.vm.pc = stopAt ir plan i k ∧ (left ir plan i (stopAt ir plan i k) : Int) ≤ st1.vm.cu.toInt ∧
        Live ir plan env base sp ra fb st1 (left ir plan i (stopAt ir plan i k)) out u) ∨
        (∃ c st1 c' st2, GPath ir sys c st st1 ∧ Took ir sys c' st1 st2 ∧ Guest ir sys st2 g ∧ Arrived ir plan env base sp ra fb st2 u) ∨ ∃ code vm, Fated ir sys code vm st ∧ Failed env sp ra code vm u) := by
  have S := X.cov.shape hi hk
  have hbd := X.cov.bounds hi
  have hM := plan.blocks[i]!.blockMaxCu.toNat_lt
  have hlt := S.lt
  have hle := S.le
  have hcu := S.cu
  have F := X.cov.fits
  have hN : left ir plan i (startAt ir plan i k) = blockCuSum ir (startAt ir plan i k) (stopAt ir plan i k) + left ir plan i (stopAt ir plan i k) :=
    X64BlockRun.blockCuSum_split (S.lead.tail (X.cov.strides hi) (by omega)) S.run hle
  have held := (X.cov.slices i hi k hk).held hc
  obtain ⟨cs, Gd, o1, y1, -, -, -, pl, ps⟩ := hx
  have eo : x.blockMaxCu - x.slice.cuConsumedBefore.toNat = left ir plan i (startAt ir plan i k) := by rw [x1, x2]; unfold left; omega
  have In : ChainIn ir plan true (chainReplay ir (coldEnv ir plan isl) (fid plan 23) x.resumeTarget (stopAt ir plan i k) (stopAt ir plan i k - startAt ir plan i k + 1) (startAt ir plan i k)
      (left ir plan i (startAt ir plan i k)) ⟨cs.buf, cs.pool, cs.deopt, cs.deoptN⟩) := by
    have h : ChainIn ir plan true (chainReplay ir (coldEnv ir plan isl) (fid plan 23) x.resumeTarget x.slice.endPc.toNat (x.slice.endPc.toNat - x.slice.startPc.toNat + 1) x.slice.startPc.toNat
      (x.blockMaxCu - x.slice.cuConsumedBefore.toNat) ⟨cs.buf, cs.pool, cs.deopt, cs.deoptN⟩) := ⟨y1, ps, pl⟩
    rw [eo, x1] at h; exact h
  have ch := chains_replay ir (coldEnv ir plan isl) (fid plan 23) x.resumeTarget (stopAt ir plan i k) (stopAt ir plan i k - startAt ir plan i k + 1) (startAt ir plan i k)
    (left ir plan i (startAt ir plan i k)) ⟨cs.buf, cs.pool, cs.deopt, cs.deoptN⟩
  have Ok : ChainOk ⟨cs.buf, cs.pool, cs.deopt, cs.deoptN⟩ := ⟨Gd.wf, Gd.al, Gd.replays, by have := Gd.room; dsimp only; omega, Gd.dict⟩
  have hqz : cs.buf.bytes.size = 4 * wordOf (fin ir plan).2 x.targetId := word_of_offset Gd.al o1 (Nat.le_trans ch.buf.le In.code.bytesPrefix.1) F.code
  have hw : wordOf (fin ir plan).2 x.targetId = chainWord ⟨cs.buf, cs.pool, cs.deopt, cs.deoptN⟩ := by show _ = cs.buf.bytes.size / 4; omega
  have go := replay_chain (sys := sys) X (M := left ir plan i (stopAt ir plan i k)) (by omega) (X.cov.leads hi) (by have := S.le; omega) _ (by omega) Ok In Gu hpc S.run S.lead (fun q a b => held_inner (held q a b)) hN fund (by unfold left; omega) (hw ▸ L)
  rw [← hr]
  exact go

/-! ## The checks -/

/-- A window check of the driver leaves for its miss stub, and that is where it goes on from. -/
def missOf (D : UInt32) (d : SlotSt) (w : WindowGuardPlan) : QueuedWinMiss :=
  { targetId := d.offs.size.toUInt32, deoptTarget := D, resumeAfterGuard := (d.offs.push 0).size.toUInt32, guard := w }

/-- **One check of a slice**: behind it with the window held, or at the slice's replay. -/
theorem guard_step (X : Setting ir plan H base fb) {d : SlotSt} {D : UInt32} {w : WindowGuardPlan} (W : GuardWf w) {st : PackedIrState} {n : Nat} {s : ArmState} {gs : List WindowGuardPlan}
    (hw : CodeBufFixupsWf d.buf) (al : d.buf.bytes.size % 4 = 0) (ext : CodeBufExtends (guardNext D d w).buf (fin ir plan).1) (hm : MissAt ir plan (missOf D d w))
    (hl : (fin ir plan).2[(missOf D d w).resumeAfterGuard.toNat]! = (guardNext D d w).buf.bytes.size.toUInt32) (use : (if w.writable then (cold ir plan).wr else (cold ir plan).ld) = true)
    (L : Live ir plan env base sp ra fb st n (word d) s) (hgs : Arm64SlowMem.Held ir.version env gs st s) (hd : ∀ g' ∈ gs, winRegOf g'.winSlot ≠ winRegOf w.winSlot) :
    ∃ k t, StepN arm64HostMachine k s t ∧ Arm64SlowMem.Held ir.version env gs st t ∧
      ((Live ir plan env base sp ra fb st n (word (guardNext D d w)) t ∧ Arm64SlowMem.Held ir.version env [w] st t) ∨ Live ir plan env base sp ra fb st n (wordOf (fin ir plan).2 D) t) := by
  have F := X.cov.fits
  have hz : d.buf.bytes.size = 4 * word d := by unfold word; omega
  have code := F.code
  have hle := ext.bytesPrefix.1
  have en : word (guardNext D d w) = word d + measureArm64IndexedWinGuardWords w true := by
    unfold word
    show (emitArm64IndexedWinGuard d.buf w _ d.offs.size.toUInt32 true).bytes.size / 4 = _
    rw [emitArm64IndexedWinGuard_size, hz]; unfold word; omega
  obtain ⟨k1, t1, r1, h1, ⟨L1, q1⟩ | ⟨L1, v1⟩⟩ := check_run (gs := gs) X L W hw hz (miss := d.offs.size.toUInt32) ext hgs hd
  · exact ⟨k1, t1, r1, h1, .inl ⟨en ▸ L1, q1⟩⟩
  obtain ⟨cs, Gd, o1, x1, -⟩ := hm
  dsimp only at x1
  rw [miss_code] at x1
  have hq : cs.buf.bytes.size = 4 * wordOf (fin ir plan).2 d.offs.size.toUInt32 := word_of_offset Gd.al o1 (Nat.le_trans (grew_emitL _ _ (_, _)).le x1.bytesPrefix.1) code
  have C := placed_plain (base := base) X.cov.reloc F.ids (miss_plain _ _ _ _ _ _) Gd.wf hq x1
  obtain ⟨k2, t2, r2, h2, ⟨L2, q2⟩ | L2⟩ := miss_run (gs := gs) X L1 W rfl _ C use v1 h1 hd
  · refine ⟨_, t2, r1.trans r2, h2, .inl ⟨?_, q2⟩⟩
    have e : wordOf (fin ir plan).2 (missOf D d w).resumeAfterGuard = word (guardNext D d w) := by
      unfold wordOf word
      rw [hl, Arm64Driver.small_id (by omega)]
    exact e ▸ L2
  · exact ⟨_, t2, r1.trans r2, h2, .inr L2⟩

theorem guards_kept (d : UInt32) : ∀ (l : List WindowGuardPlan) (t : SlotSt), (l.foldl (guardNext d) t).ld = t.ld ∧ (l.foldl (guardNext d) t).wr = t.wr ∧ (l.foldl (guardNext d) t).deopts = t.deopts
  | [], _ => ⟨rfl, rfl, rfl⟩
  | g :: l, t => guards_kept d l (guardNext d t g)

/-- **What the host does in front of a slice with checks.** -/
theorem headed (X : Setting ir plan H base fb) {isl : Arm64Island} {i : Nat} {t : HotSt} {k : Nat} {st : PackedIrState} {m : ArmState × HostSide} (G : Guest ir sys st m.2)
    (A : AtSlice ir plan env base sp ra fb isl i t k st m.1) (hc : checks ir plan i k ≠ []) : Headed (Seen (Failed env sp ra)) ir plan H base sp ra fb isl i t k st m := by
  have F := X.cov.fits
  have S := X.cov.shape A.lt A.idx
  have fit := X.cov.slices i A.lt k A.idx
  have I := inBlock_head X.cov A.lt A.block A.pick A.idx
  have B := A.block
  have L := A.live
  have e0 := sliceHead_checks (ir := ir) (plan := plan) (bi := i) (k := k) (u := sliceIn ir plan isl.islandId i t k) rfl (by
    revert hc; show guardsOf _ ≠ [] → _; cases guardsOf (sliceAt ir plan i k).kind <;> simp)
  -- what the slots behind the checks keep
  have run := I.run
  have tail := fun Y => (slice_rest (ir := ir) (plan := plan) isl.islandId i t (k := k + 1) A.idx Y (fun h => absurd h (Nat.succ_ne_zero _))).1
  have ids : (blockSlots ir plan isl.islandId i t).offs.size < 2 ^ 32 := by have := B.ids; rwa [block_offs_size] at this
  have ext := ((((run.keeps 0).buf).trans (grew_tail isl t A.idx)).ext (Nat.lt_of_le_of_lt B.ext.bytesPrefix.1 F.code)).trans B.ext
  have code := ext.bytesPrefix.1
  obtain ⟨qm, qd, ql, qw⟩ := Arm64Driver.slots_rest (ir := ir) (plan := plan) isl.islandId i (sliceAt ir plan i k).endPc.toNat ((sliceAt ir plan i k).endPc.toNat - (sliceAt ir plan i k).startPc.toNat - 0) 0
    (sliceHead ir plan i k (sliceIn ir plan isl.islandId i t k))
  obtain ⟨-, -, sm, sd⟩ := Arm64ProgramSim.slots_rest (ir := ir) (plan := plan) isl.islandId i t A.idx
  have uld : (sliceHead ir plan i k (sliceIn ir plan isl.islandId i t k)).ld = true → (cold ir plan).ld = true := fun h => by
    refine B.uses.1 ?_
    have e : blockSlots ir plan isl.islandId i t = loop (sliceNext ir plan isl.islandId i) (k + 1) (plan.blocks[i]!.slices.size - (k + 1)) (sliceIn ir plan isl.islandId i t (k + 1)) := by
      unfold blockSlots sliceIn
      have := A.idx
      rw [show plan.blocks[i]!.slices.size - 0 = (k + 1) + (plan.blocks[i]!.slices.size - (k + 1)) by omega, loop_split, Nat.zero_add]
    rw [e]
    exact (slices_uses ir plan isl.islandId i _ _ _).1 (by rw [sliceIn_succ]; exact (edge_rest ir plan isl.islandId i k _).2.2.2.2.2.1.trans (ql.trans h))
  have uwr : (sliceHead ir plan i k (sliceIn ir plan isl.islandId i t k)).wr = true → (cold ir plan).wr = true := fun h => by
    refine B.uses.2 ?_
    have e : blockSlots ir plan isl.islandId i t = loop (sliceNext ir plan isl.islandId i) (k + 1) (plan.blocks[i]!.slices.size - (k + 1)) (sliceIn ir plan isl.islandId i t (k + 1)) := by
      unfold blockSlots sliceIn
      have := A.idx
      rw [show plan.blocks[i]!.slices.size - 0 = (k + 1) + (plan.blocks[i]!.slices.size - (k + 1)) by omega, loop_split, Nat.zero_add]
    rw [e]
    exact (slices_uses ir plan isl.islandId i _ _ _).2 (by rw [sliceIn_succ]; exact (edge_rest ir plan isl.islandId i k _).2.2.2.2.2.2.trans (qw.trans h))
  -- a label bound at or in front of the head keeps its offset
  have hzh : (sliceHead ir plan i k (sliceIn ir plan isl.islandId i t k)).offs.size ≤ (sliceOut ir plan isl.islandId i t k).offs.size := (run.keeps 0).offs.size
  have hzo : (sliceOut ir plan isl.islandId i t k).offs.size ≤ (blockSlots ir plan isl.islandId i t).offs.size := by
    have h := (tail 0).offs.size
    rw [sliceIn_succ] at h
    refine Nat.le_trans (Nat.le_of_eq ?_) h
    unfold sliceNext; dsimp only; rw [bindBody_size, Arm64Driver.set_size]
  have hz0 : (sliceIn ir plan isl.islandId i t k).offs.size + 2 ≤ (sliceHead ir plan i k (sliceIn ir plan isl.islandId i t k)).offs.size := by
    rw [e0]
    refine Nat.le_trans ?_ (keeps_guards 0 _ _ (checksFrom plan i (sliceAt ir plan i k) (sliceIn ir plan isl.islandId i t k))).offs.size
    show _ ≤ (((sliceIn ir plan isl.islandId i t k).offs.push 0).push 0).size
    rw [Array.size_push, Array.size_push]; exact Nat.le_refl _
  have low : bodyAt plan i < (sliceIn ir plan isl.islandId i t k).offs.size := by
    have h1 := B.room
    have h2 : t.offs.size ≤ (blockHead plan i t).offs.size := by unfold blockHead; dsimp only; rw [Array.size_push, Arm64Driver.set_size]; omega
    have h3 : (blockHead plan i t).offs.size ≤ (sliceIn ir plan isl.islandId i t k).offs.size := (keeps_slices ir plan (X := 0) isl.islandId i k 0 (blockHead plan i t) (fun _ => by unfold bodyAt; omega)).offs.size
    have := A.lt
    unfold bodyAt; omega
  have label : ∀ Y, (sliceIn ir plan isl.islandId i t k).offs.size < Y → Y < (sliceHead ir plan i k (sliceIn ir plan isl.islandId i t k)).offs.size → (blockSlots ir plan isl.islandId i t).offs[Y]! = (sliceHead ir plan i k (sliceIn ir plan isl.islandId i t k)).offs[Y]! := fun Y h1 h2 => by
    have h3 := (run.keeps 0).offs.size
    have t1 := (tail Y).offs.keep ids (by rw [sliceIn_succ]; unfold sliceNext; dsimp only; rw [bindBody_size, Arm64Driver.set_size]; exact Nat.lt_of_lt_of_le h2 h3)
    refine t1.trans ?_
    have e : (sliceIn ir plan isl.islandId i t (k + 1)).offs[Y]! = (sliceSlots ir plan isl.islandId i k (sliceIn ir plan isl.islandId i t k)).offs[Y]! := by
      rw [sliceIn_succ]
      unfold sliceNext bindBody
      dsimp only
      split
      · rw [Arm64Driver.set_get_ne _ (by omega), Arm64Driver.set_get_ne _ (by rw [Arm64Driver.small_id (by omega)]; omega)]
      · rw [Arm64Driver.set_get_ne _ (by rw [Arm64Driver.small_id (by omega)]; omega)]
    exact e.trans ((run.keeps Y).offs.keep (Nat.lt_of_le_of_lt hzo ids) h2)
  -- the word behind the slice
  have back : wordOf (fin ir plan).2 (sliceIn ir plan isl.islandId i t k).offs.size.toUInt32 = word (sliceIn ir plan isl.islandId i t (k + 1)) := by
    have hlt : (sliceIn ir plan isl.islandId i t k).offs.size < (sliceSlots ir plan isl.islandId i k (sliceIn ir plan isl.islandId i t k)).offs.size :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) (Nat.le_trans hz0 hzh)
    have hx := (B.deopts _ (sd { targetId := ((sliceIn ir plan isl.islandId i t k).offs.push 0).size.toUInt32, slice := sliceAt ir plan i k, resumeTarget := (sliceIn ir plan isl.islandId i t k).offs.size.toUInt32, blockMaxCu := plan.blocks[i]!.blockMaxCu.toNat } (by
      unfold sliceOut; rw [show (sliceSlots ir plan isl.islandId i k (sliceIn ir plan isl.islandId i t k)).deopts = _ from qd, e0, (guards_kept _ _ _).2.2]
      exact Array.mem_toList_iff.mpr Array.mem_push_self))).2
    dsimp only at hx
    unfold wordOf word
    rw [hx, Arm64Driver.small_id (by omega)]
    have hsz : (sliceIn ir plan isl.islandId i t (k + 1)).offs.size = (sliceSlots ir plan isl.islandId i k (sliceIn ir plan isl.islandId i t k)).offs.size := by
      rw [sliceIn_succ]; unfold sliceNext; dsimp only; rw [bindBody_size, Arm64Driver.set_size]
    have t1 := (tail (sliceIn ir plan isl.islandId i t k).offs.size).offs.keep ids (by dsimp only; omega)
    rw [show (blockSlots ir plan isl.islandId i t).offs[(sliceIn ir plan isl.islandId i t k).offs.size]! = _ from t1]
    have h2 : (sliceIn ir plan isl.islandId i t (k + 1)).buf.bytes.size < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_trans ((tail 0).buf.trans (show Grew _ (blockNext ir plan isl.islandId isl.endBlk i t).buf by
      show Grew _ (islandJump _ _ _ _ _); unfold islandJump; infer_instance)).le B.ext.bytesPrefix.1) F.code
    have e : (sliceIn ir plan isl.islandId i t (k + 1)).offs[(sliceIn ir plan isl.islandId i t k).offs.size]! = (sliceIn ir plan isl.islandId i t (k + 1)).buf.bytes.size.toUInt32 := by
      rw [sliceIn_succ]
      unfold sliceNext bindBody
      dsimp only
      split
      · rw [Arm64Driver.set_get_ne _ (Nat.ne_of_lt low), Arm64Driver.small_id (by omega), Arm64Driver.set_get _ hlt]
      · rw [Arm64Driver.small_id (by omega), Arm64Driver.set_get _ hlt]
    dsimp only
    rw [e, Arm64Driver.small_id h2]
  -- the replay, from its stub
  have replay : ∀ {n : Nat} {s : ArmState}, StepN (oracleMachine H) n m (s, m.2) → Live ir plan env base sp ra fb st (left ir plan i (startAt ir plan i k)) (wordOf (fin ir plan).2 ((sliceIn ir plan isl.islandId i t k).offs.push 0).size.toUInt32) s →
      Headed (Seen (Failed env sp ra)) ir plan H base sp ra fb isl i t k st m := fun {n s} r0 L0 => by
    have hd := (B.deopts _ (sd { targetId := ((sliceIn ir plan isl.islandId i t k).offs.push 0).size.toUInt32, slice := sliceAt ir plan i k, resumeTarget := (sliceIn ir plan isl.islandId i t k).offs.size.toUInt32, blockMaxCu := plan.blocks[i]!.blockMaxCu.toNat } (by
      unfold sliceOut; rw [show (sliceSlots ir plan isl.islandId i k (sliceIn ir plan isl.islandId i t k)).deopts = _ from qd, e0, (guards_kept _ _ _).2.2]
      exact Array.mem_toList_iff.mpr Array.mem_push_self))).1
    obtain ⟨n', u, r1, ⟨c, st1, p, G1, q1, q2, L1⟩ | ⟨c, st1, c', st2, p, took, G1, h1⟩ | ⟨code, vm, hf, ho⟩⟩ := replay_slice (H := H) X A.lt A.idx hc G A.pc A.fund hd rfl rfl back L0
    · exact ⟨_, u, r0.trans r1, .inr (.inl ⟨c, st1, p, G1, q1, q2, L1⟩)⟩
    · exact ⟨_, u, r0.trans r1, .inr (.inr (.inl ⟨c, st1, c', st2, p, took, G1, h1⟩))⟩
    · refine ⟨0, m.1, .zero _, .inr (.inr (.inr ⟨code, vm, hf, n + n', (u, m.2), ?_, r0.trans r1, ho⟩))⟩
      rcases Nat.eq_zero_or_pos (n + n') with h0 | h0
      · have h := r0.trans r1
        rw [h0] at h
        have z : ∀ {a b : ArmState × HostSide}, StepN (oracleMachine H) 0 a b → b = a := fun h => by cases h; rfl
        have em := z h
        exact absurd ho.2 (live_not_halted (by rw [show u = m.1 from congrArg Prod.fst em]; exact A.live))
      · exact h0
  have missed : ∀ x ∈ (sliceHead ir plan i k (sliceIn ir plan isl.islandId i t k)).misses.toList, (sliceIn ir plan isl.islandId i t k).offs.size < x.resumeAfterGuard.toNat → x.resumeAfterGuard.toNat < (sliceHead ir plan i k (sliceIn ir plan isl.islandId i t k)).offs.size →
      MissAt ir plan x ∧ (fin ir plan).2[x.resumeAfterGuard.toNat]! = (sliceHead ir plan i k (sliceIn ir plan isl.islandId i t k)).offs[x.resumeAfterGuard.toNat]! := fun x hx h1 h2 => by
    obtain ⟨a, b⟩ := B.misses x (sm x (by unfold sliceOut; rw [show (sliceSlots ir plan isl.islandId i k (sliceIn ir plan isl.islandId i t k)).misses = _ from qm]; exact hx))
    exact ⟨a, b.trans (label _ h1 h2)⟩
  have small := Nat.lt_of_le_of_lt hzh (Nat.lt_of_le_of_lt hzo ids)
  have wfc : CodeBufFixupsWf (sliceIn ir plan isl.islandId i t k).buf ∧ (sliceIn ir plan isl.islandId i t k).buf.bytes.size % 4 = 0 := by
    have g0 : Grew t.buf (blockHead plan i t).buf := by unfold blockHead; infer_instance
    have g := g0.trans (grew_in (ir := ir) isl.islandId i t k)
    exact ⟨g.wf (Nat.lt_of_le_of_lt (Nat.le_trans (head_grew (ir := ir) (plan := plan) i k (sliceIn ir plan isl.islandId i t k)).le code) F.code) B.wf, g.al B.al⟩
  have flags := guards_kept ((sliceIn ir plan isl.islandId i t k).offs.push 0).size.toUInt32 (guardsOf (sliceAt ir plan i k).kind) (checksFrom plan i (sliceAt ir plan i k) (sliceIn ir plan isl.islandId i t k))
  rw [← e0] at flags
  have use : ∀ w ∈ guardsOf (sliceAt ir plan i k).kind, (if w.writable then (cold ir plan).wr else (cold ir plan).ld) = true := fun w hw => by
    cases hwr : w.writable
    · rw [ite_eq_right (by decide)]
      refine uld (flags.1.trans ?_)
      show ((sliceIn ir plan isl.islandId i t k).ld || _) = true
      rw [List.any_eq_true.mpr ⟨w, hw, by rw [hwr]; rfl⟩, Bool.or_true]
    · rw [ite_eq_left rfl]
      refine uwr (flags.2.1.trans ?_)
      show ((sliceIn ir plan isl.islandId i t k).wr || _) = true
      rw [List.any_eq_true.mpr ⟨w, hw, hwr⟩, Bool.or_true]
  have gwf : ∀ w ∈ guardsOf (sliceAt ir plan i k).kind, GuardWf w := fun w hw => ⟨(fit.wf w hw).1, (fit.wf w hw).2⟩
  have none' : ∀ {s : ArmState}, Arm64SlowMem.Held ir.version env [] st s := fun _ h => absurd h List.not_mem_nil
  have apart := fit.apart
  have rz : ∀ (d : SlotSt) (D : UInt32) (w : WindowGuardPlan), (guardNext D d w).offs.size = d.offs.size + 2 := fun d D w => by
    show (((d.offs.push 0).push 0).set! _ _).size = _
    rw [Arm64Driver.set_size, Array.size_push, Array.size_push]
  have rs : ∀ {d : SlotSt} {D : UInt32} {w : WindowGuardPlan}, d.offs.size + 2 < 2 ^ 32 → (missOf D d w).resumeAfterGuard.toNat = d.offs.size + 1 ∧
      (guardNext D d w).offs[d.offs.size + 1]! = (guardNext D d w).buf.bytes.size.toUInt32 := fun {d D w} h => by
    have e : ((d.offs.push 0).size.toUInt32).toNat = d.offs.size + 1 := by rw [Array.size_push, Arm64Driver.small_id (by omega)]
    refine ⟨e, ?_⟩
    · show (((d.offs.push 0).push 0).set! ((d.offs.push 0).size.toUInt32).toNat _)[_]! = _
      rw [e]
      exact Arm64Driver.set_get _ (by rw [Array.size_push, Array.size_push]; omega)
  have c0s : (checksFrom plan i (sliceAt ir plan i k) (sliceIn ir plan isl.islandId i t k)).offs.size = (sliceIn ir plan isl.islandId i t k).offs.size + 2 := by
    show (((sliceIn ir plan isl.islandId i t k).offs.push 0).push 0).size = _
    rw [Array.size_push, Array.size_push]
  revert hc
  have eh : checks ir plan i k = guardsOf (sliceAt ir plan i k).kind := rfl
  show guardsOf (sliceAt ir plan i k).kind ≠ [] → _
  rw [eh] at apart
  cases hk : (sliceAt ir plan i k).kind with
  | plain => exact fun h => absurd rfl h
  | guarded1 w =>
    intro _
    rw [hk] at e0 use gwf
    have e0 : sliceHead ir plan i k (sliceIn ir plan isl.islandId i t k) = guardNext ((sliceIn ir plan isl.islandId i t k).offs.push 0).size.toUInt32 (checksFrom plan i (sliceAt ir plan i k) (sliceIn ir plan isl.islandId i t k)) w := e0
    have z2 := rz (checksFrom plan i (sliceAt ir plan i k) (sliceIn ir plan isl.islandId i t k)) ((sliceIn ir plan isl.islandId i t k).offs.push 0).size.toUInt32 w
    obtain ⟨z1, z3⟩ := rs (d := checksFrom plan i (sliceAt ir plan i k) (sliceIn ir plan isl.islandId i t k)) (D := ((sliceIn ir plan isl.islandId i t k).offs.push 0).size.toUInt32) (w := w) (by rw [← z2, ← e0]; exact small)
    obtain ⟨hm, hl⟩ := missed (missOf ((sliceIn ir plan isl.islandId i t k).offs.push 0).size.toUInt32 (checksFrom plan i (sliceAt ir plan i k) (sliceIn ir plan isl.islandId i t k)) w) (by rw [e0]; exact Array.mem_toList_iff.mpr Array.mem_push_self) (by rw [z1]; omega) (by rw [z1, e0, z2]; omega)
    obtain ⟨n, u, r1, -, ⟨L1, q1⟩ | L1⟩ := guard_step (gs := []) X (gwf w List.mem_cons_self) (d := checksFrom plan i (sliceAt ir plan i k) (sliceIn ir plan isl.islandId i t k)) wfc.1 wfc.2 (by rw [← e0]; exact ext) hm
      (by rw [hl, z1, e0, z3]) (use w List.mem_cons_self) L none' (fun _ h => absurd h List.not_mem_nil)
    · exact ⟨n, u, stepN_oracle H m.2 r1, .inl ⟨by rw [e0]; exact L1, by rw [eh, hk]; exact q1⟩⟩
    · exact replay (stepN_oracle H m.2 r1) L1
  | guarded2 w v =>
    intro _
    rw [hk] at e0 use gwf apart
    generalize hD : ((sliceIn ir plan isl.islandId i t k).offs.push 0).size.toUInt32 = D at *
    generalize hd0 : checksFrom plan i (sliceAt ir plan i k) (sliceIn ir plan isl.islandId i t k) = d0 at *
    have e0 : sliceHead ir plan i k (sliceIn ir plan isl.islandId i t k) = guardNext D (guardNext D d0 w) v := e0
    have y1 := rz d0 D w
    have y2 := rz (guardNext D d0 w) D v
    have hs2 : (guardNext D (guardNext D d0 w) v).offs.size < 2 ^ 32 := by rw [← e0]; exact small
    have K := fun Y => keeps_guard Y (if v.writable then arm64WrWinTblOff else arm64RoWinTblOff) D (guardNext D d0 w) v
    have g2 : Grew (guardNext D d0 w).buf (guardNext D (guardNext D d0 w) v).buf := (K 0).buf
    have g1 : Grew d0.buf (guardNext D d0 w).buf := (keeps_guard 0 (if w.writable then arm64WrWinTblOff else arm64RoWinTblOff) D d0 w).buf
    rw [e0] at ext code
    have ext1 := (g2.ext (Nat.lt_of_le_of_lt code F.code)).trans ext
    have wf0 : CodeBufFixupsWf d0.buf ∧ d0.buf.bytes.size % 4 = 0 := by rw [← hd0]; exact wfc
    obtain ⟨z1, z3⟩ := rs (d := d0) (D := D) (w := w) (by omega)
    obtain ⟨x1, x3⟩ := rs (d := guardNext D d0 w) (D := D) (w := v) (by omega)
    obtain ⟨hm, hl⟩ := missed (missOf D d0 w) (by rw [e0]; exact Array.mem_toList_iff.mpr (Array.mem_push_of_mem _ Array.mem_push_self)) (by rw [z1]; omega) (by rw [z1, e0]; omega)
    obtain ⟨hm', hl'⟩ := missed (missOf D (guardNext D d0 w) v) (by rw [e0]; exact Array.mem_toList_iff.mpr Array.mem_push_self) (by rw [x1]; omega) (by rw [x1, e0]; omega)
    obtain ⟨n, u, r1, -, ⟨L1, q1⟩ | L1⟩ := guard_step (gs := []) X (gwf w List.mem_cons_self) (d := d0) wf0.1 wf0.2 ext1 hm
      (by rw [hl, z1, e0, ← z3]; exact (K _).offs.keep hs2 (by show _ < (guardNext D d0 w).offs.size; omega)) (use w List.mem_cons_self) (by rw [← hd0]; exact L) none' (fun _ h => absurd h List.not_mem_nil)
    · obtain ⟨n', u', r2, q1', ⟨L2, q2⟩ | L2⟩ := guard_step (gs := [w]) X (gwf v (List.mem_cons_of_mem _ List.mem_cons_self)) (d := guardNext D d0 w) (g1.wf (Nat.lt_of_le_of_lt ext1.bytesPrefix.1 F.code) wf0.1) (g1.al wf0.2) ext hm'
        (by rw [hl', x1, e0, x3]) (use v (List.mem_cons_of_mem _ List.mem_cons_self)) L1 q1 (fun g' hg => by rw [List.mem_singleton.mp hg]; exact apart w v rfl)
      · refine ⟨_, u', (stepN_oracle H m.2 r1).trans (stepN_oracle H m.2 r2), .inl ⟨by rw [e0]; exact L2, ?_⟩⟩
        rw [eh, hk]
        intro g' hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact q1' _ List.mem_cons_self
        · exact q2 _ hg
      · exact replay ((stepN_oracle H m.2 r1).trans (stepN_oracle H m.2 r2)) L2
    · exact replay (stepN_oracle H m.2 r1) L1

end

#trjitt_verify_axioms replay_slice
#trjitt_verify_axioms guard_step
#trjitt_verify_axioms headed

end Trjitt.Backend.Arm64Cold
