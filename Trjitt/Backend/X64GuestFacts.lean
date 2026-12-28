import Trjitt.Backend.X64ShortRun
import Trjitt.Backend.X64ColdBlockRun
import Trjitt.Backend.X64CertRun
import Trjitt.Ir.MacroTails

/-!
# What the guest does, for both backends

`windowless`: no window is cached in a program a backend gets. `cond_short`: a macro its units do not cover. `fated_of_replay`: the words of a block, replayed until the units end, say how the
guest's run ends.
-/

namespace Trjitt.Backend.X64ColdMacro
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86 Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Stepper
open Trjitt.Backend Trjitt.Backend.ColdOp
open Trjitt.Backend.X64Emit Trjitt.Backend.X64EmitOps Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64MemBetween Trjitt.Backend.X64Rel
open Trjitt.Backend.X64OpSimCall (oracleEnv)
open Trjitt.Backend.X64Adequacy hiding HostEnv
open Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ColdOoc Trjitt.Backend.X64ColdCompiled Trjitt.Backend.X64ProgramSim
open Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.X64ColdMacro Trjitt.Backend.X64ColdSim Trjitt.Backend.X64BlockRun


set_option maxHeartbeats 1000000

variable {ir : PackedIrProg} {plan : MachPlan} {sys : SyscallHandler} {st : PackedIrState}

/-- A backend compiles only programs that check no window. -/
theorem windowless {ir : PackedIrProg} (h : TargetIrWf ir) : X64ColdMacro.Windowless ir := fun q a b c d e hq => by
  by_cases hlt : q < ir.numSlots
  · have := h.fits q hlt
    rw [hq] at this; cases this
  · rw [getSlot_out h.slotsSize (by omega)] at hq; cases hq

/-- The slots of a macro, as its word and as the operation count them. -/
theorem span_eq (k : MacroKind) (sp ct ca r0 r1 r2 r3 : UInt8) (a0 a1 : UInt32) :
    (if sp.toNat == 0 then 1 else sp.toNat) = (IrOpView.macroOp k sp ct ca r0 r1 r2 r3 a0 a1).slotSpan := by
  show _ = if sp == 0 then 1 else sp.toNat
  by_cases h0 : sp = 0
  · subst h0; rfl
  · have h1 : sp.toNat ≠ 0 := fun e => h0 (UInt8.toNat_inj.mp e)
    rw [ite_eq_right (by simpa using h1), ite_eq_right (by simpa using h0)]

/-- A macro of cost `cost` with `i` units left. -/
theorem cond_short {cost i : Nat} {f : Nat → Nat} {next : PackedIrState} (h1 : 1 ≤ i) (h2 : i < cost) (h3 : st.vm.cu.toInt = i)
    (hg : stepPackedIr ir sys st = stepMacroCond { st with coldMidBlock := false } cost f next) :
    HaltsAt ir sys .outOfCompute { st.vm with cu := 0, pc := f i } st := by
  unfold stepMacroCond at hg
  dsimp only at hg
  have hm : Nat.max 1 cost = cost := Nat.max_eq_right (by omega)
  rw [hm, ite_eq_left (by omega), h3, Int.toNat_natCast] at hg
  split at hg
  · exact .now hg
  · exact .span _ _ hg

/-- **A guest that runs over words it cannot pay for halts** where the run over the words does, as far as the C caller can tell. -/
theorem fated_of_replay (hop : OperandWf ir) (hgap : ir.cfg.enableStackFrameGaps = false) {last : Nat} : ∀ (n : Nat) {pc : Nat} {toks : List Token},
    toks.length ≤ n → ColdPath ir last pc toks → (∀ q, pc ≤ q → q < last → ColdSlot ir q) → ∀ {s t : PackedIrState} {code : ExitCode} {vm : VmState},
    SameVm s t → t.vm.pc = pc → t.vm.cu.toInt ≤ toks.length → 11 ≤ t.vm.regs.size → PackedIrStateValid t → Cacheless ir t →
    replay ir sys toks s = .halt code vm → ∃ vm', Fated ir sys code vm' t ∧ Alike code vm vm' := by
  intro n
  induction n with
  | zero =>
    intro pc toks hn hl _ s t code vm hsm _ hcu _ _ _ hr
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hn)
    cases hr
    exact ⟨t.vm, .now (.now (stepPackedIr_cu_le_zero ir sys t (by rw [Int64.le_iff_toInt_le]; simpa using hcu))), by rw [hsm.1]; exact .refl _ _⟩
  | succ n ih =>
    intro pc toks hn hl hs s t code vm hsm hpc hcu hsz hv hca hr
    cases hl with
    | stop =>
      cases hr
      exact ⟨t.vm, .now (.now (stepPackedIr_cu_le_zero ir sys t (by rw [Int64.le_iff_toInt_le]; simpa using hcu))), by rw [hsm.1]; exact .refl _ _⟩
    | @next _ stride tok rest lt hlt dec tail =>
      have hval := fun (t' : PackedIrState) => (stepPackedIr_preserves_valid ir sys (st' := t') hv).1
      rcases hs pc (Nat.le_refl _) hlt with hu | ⟨E, hM⟩ | ⟨tk, hF⟩
      · -- one instruction
        have hsame := slot_same sys hop hgap lt hu dec hsm hpc fun _ => hv
        have hm := slot_moved sys hop lt hu dec (by rw [hsm.1]; exact hpc) hsm.2.1
        have hg := (cold_tok hop lt (.inl hu) dec).step sys s
        rw [replay] at hr
        revert hsame hm hr hg
        cases stepToken ir sys tok s false with
        | cont s1 =>
          cases ht : stepPackedIr ir sys t with
          | cont t1 =>
            intro hr hs1 hm hg
            obtain ⟨hz, g⟩ : _ ∧ Straightened s s1 := hg
            have T : Took ir sys 1 t t1 := .inl ⟨ht, rfl⟩
            obtain ⟨vm', f, a⟩ := ih (by rw [List.length_cons] at hn; omega) tail (fun q h1 h2 => hs q (by omega) h2) hs1 (by rw [← hs1.1]; exact hm.2.1)
              (by rw [← hs1.1, g.cu, (cu_step hz).1, hsm.1]; rw [List.length_cons] at hcu; omega) (by rw [← hs1.1, g.size, hsm.1]; exact hsz) (hval t1 ht)
              (hca.took T) hr
            exact ⟨vm', .later T f, a⟩
          | halt => intro _ hs1; exact hs1.elim
          | contSpan => intro _ hs1; exact hs1.elim
          | haltSpan => intro _ hs1; exact hs1.elim
        | halt c v =>
          cases ht : stepPackedIr ir sys t with
          | halt c' v' =>
            intro hr hs1 _ _
            obtain ⟨rfl, rfl⟩ : c = c' ∧ v = v' := hs1
            cases hr
            exact ⟨_, .now (.now ht), .refl _ _⟩
          | cont => intro _ hs1; exact hs1.elim
          | contSpan => intro _ hs1; exact hs1.elim
          | haltSpan => intro _ hs1; exact hs1.elim
        | contSpan => intro _ _ hm; exact hm.elim
        | haltSpan => intro _ _ hm; exact hm.elim
      · -- a macro, all of its words or some of them
        have hpos := hM.pos
        have sem := hM.sem sys hsm hpc hsz hca
        rcases path_split E hM.words (.next lt hlt dec tail) with ⟨rest', e, tl⟩ | ⟨rest', hne, e⟩
        · rw [e, replay_append sys E rest' s hM.valid] at hr
          revert hr sem
          cases hq : runToks ir sys E s with
          | cont s1 =>
            rintro ⟨t1, T, hs1, hp1⟩ hr
            have R := runToks_ran sys hM.valid hq
            have hcu1 := R.cu
            rw [e, List.length_append] at hcu hn
            rw [hsm.1] at hcu1
            have hv1 : PackedIrStateValid t1 := valid_took hv T
            obtain ⟨vm', f, a⟩ := ih (by omega) tl (fun q h1 h2 => hs q (by omega) h2) hs1 (by rw [← hs1.1, hp1, hpc])
              (by rw [← hs1.1]; omega) (by rw [← hs1.1, R.size, hsm.1]; exact hsz) hv1 (hca.took T) hr
            exact ⟨vm', .later T f, a⟩
          | halt c v =>
            rintro ⟨vm', h1, h2⟩ hr
            cases hr
            exact ⟨vm', .now h1, h2⟩
          | contSpan => exact fun h => h.elim
          | haltSpan => exact fun h => h.elim
        · have hr' := replay_cut sys (tok :: rest) rest' s hne (fun t ht => hM.valid t (by rw [e]; exact List.mem_append_left _ ht)) (by rw [hsm.1]; exact hcu) hr
          rw [← e] at hr'
          rw [hr'] at sem
          obtain ⟨vm', h1, h2⟩ := sem
          exact ⟨vm', .now h1, h2⟩
      · -- the words of a macro that ends in a branch end the path
        obtain ⟨r, e⟩ := branch_path hF (.next lt hlt dec tail)
        obtain ⟨vm', h1, h2⟩ := hF.sem sys e hsm hpc hsz hca hcu hr
        exact ⟨vm', .now h1, h2⟩

#trjitt_verify_axioms fated_of_replay

end Trjitt.Backend.X64ColdMacro
