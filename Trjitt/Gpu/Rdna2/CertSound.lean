import Trjitt.Gpu.Rdna2.Cert

namespace Trjitt.Gpu.Rdna2
open Sbpf Term

def vmInput (p : VerifiedProgram) (xy : UInt64 × UInt64) : VmState where
  regs := Array.ofFn (fun j : Fin 11 => if j.val == 1 then xy.1 else if j.val == 2 then xy.2 else 0)
  pc := p.entryPc
  cu := p.numSlots.toInt64
  frames := #[]
  mem := default

structure Represents (env : WaveState) (i : Lane) (vm : VmState) (rs : RegFile) : Prop where
  size : 11 ≤ vm.regs.size
  top : vm.frames.size = 0
  reg : ∀ r : Reg, r.toNat < 11 → vm.getReg r = val env i (rs r)

theorem inputs_rep (p : VerifiedProgram) (l : Layout) (b : Batch) (raw : Scratch) (i : Lane) :
    Represents (initial l b raw) i (vmInput p (b i)) inputs := by
  refine ⟨by simp [vmInput], rfl, ?_⟩
  intro r hr
  simp only [VmState.getReg, vmInput]
  rw [getElem!_pos _ _ (by simpa using hr), Array.getElem_ofFn]
  by_cases h1 : r = 1
  · subst r; change (b i).1 = join64 (lo (b i).1) (hi (b i).1); rw [join_split]
  by_cases h2 : r = 2
  · subst r; change (b i).2 = join64 (lo (b i).2) (hi (b i).2); rw [join_split]
  have n1 : r.toNat ≠ 1 := fun h => h1 (UInt8.toNat_inj.mp h)
  have n2 : r.toNat ≠ 2 := fun h => h2 (UInt8.toNat_inj.mp h)
  simp [inputs, h1, h2, n1, n2]
  rfl

theorem Represents.move {env i vm rs} (h : Represents env i vm rs) (pc : Nat) :
    Represents env i {vm with pc, cu := vm.cu - 1} rs := ⟨h.size, h.top, h.reg⟩

theorem Represents.set {env i vm rs} (h : Represents env i vm rs) (pc : Nat)
    (d : Reg) (hd : d.toNat < 11) (z : Pair) :
    Represents env i {({vm with cu := vm.cu - 1} : VmState).setReg d (val env i z)
      with pc} (assign rs d z) := by
  refine ⟨by simpa [VmState.setReg, array_set_bang_size] using h.size, h.top, ?_⟩
  intro r hr
  change (vm.setReg d (val env i z)).getReg r = _
  by_cases he : r = d
  · subst r; rw [vmState_getReg_setReg_self _ _ _ (Nat.lt_of_lt_of_le hd h.size)]
    simp [assign]
  · rw [vmState_getReg_setReg_ne _ _ _ _ he, h.reg _ hr]; simp [assign, he]

def Stored (out : WaveState) (i : Lane) (result : UInt64) : Prop :=
  out (.written 0) i = 1 ∧ out (.written 1) i = 1 ∧
  out (.mem 0) i = lo result ∧ out (.mem 1) i = hi result

theorem exit_sound {env i ps out r} (hp : Holds env i ps) (h : matchesExit out ps r) :
    denote env out .ok i = 1 ∧ Stored (denote env out) i (val env i r) := by
  simp only [matchesExit, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hok, hw0⟩, hw1⟩, hx⟩, hy⟩ := h
  simp only [denote, Stored, val, hi_join, lo_join]
  rw [← norm_sound hp (out .ok), hok, ← norm_sound hp (out (.written 0)), hw0,
      ← norm_sound hp (out (.written 1)), hw1, ← norm_sound hp (out (.mem 0)), hx,
      ← norm_sound hp (out (.mem 1)), hy]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Holds.push {env i ps} (hp : Holds env i ps) (p : Term) (b : Bool)
    (he : p.eval env i = flag b) : Holds env i ((p,b)::ps) := by
  intro q c h
  simp only [List.mem_cons, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | h
  · exact he
  · exact hp _ _ h

def LaneCorrect (p : VerifiedProgram) (out : WaveState) (i : Lane) (fuel : Nat) (vm : VmState) :=
  out .ok i = 1 ∧ ∃ final, runFuel p defaultSyscallHandler fuel vm = .halt .ok final ∧
    Stored out i (final.getReg 0)

set_option maxHeartbeats 1000000 in
theorem checkPaths_sound (p : VerifiedProgram) (out : SymWave) (env : WaveState) (i : Lane)
    (fuel : Nat) (vm : VmState) (rs : RegFile) (ps : Facts)
    (hr : Represents env i vm rs) (hp : Holds env i ps)
    (h : checkPaths p out fuel vm.pc vm.cu rs ps) :
    LaneCorrect p (denote env out) i fuel vm := by
  induction fuel generalizing vm rs ps with
  | zero => contradiction
  | succ f ih =>
    rw [checkPaths] at h
    split at h
    · contradiction
    rename_i hok
    simp only [not_or] at hok
    unfold LaneCorrect
    rw [runFuel, stepInsn, ite_eq_right hok.1, ite_eq_right hok.2.1]
    split at h
    · rename_i he
      have hx := exit_sound hp h
      rw [he]
      simp only [hr.top, gt_iff_lt, Nat.lt_irrefl, ↓reduceIte]
      refine ⟨hx.1, _, rfl, ?_⟩
      change Stored _ _ (vm.getReg 0)
      rw [hr.reg 0 (by decide)]
      exact hx.2
    · rename_i op d r he
      split at h
      · contradiction
      rename_i hb
      simp only [not_or, Nat.not_le] at hb
      split at h
      · contradiction
      rename_i z hz
      have ha := lowerAlu_sound env i p.version _ _ _ _ hz
      rw [← hr.reg d hb.1, ← hr.reg r hb.2] at ha
      rw [he]
      simp only [show ∀ r, ({vm with cu := vm.cu - 1} : VmState).getReg r = vm.getReg r from fun _ => rfl, ha]
      exact ih _ _ _ (hr.set (vm.pc+1) d hb.1 z) hp h
    · rename_i c d r off he
      split at h
      · contradiction
      rename_i hb
      simp only [not_or, Nat.not_le] at hb
      split at h
      · contradiction
      rename_i t ht
      have ha := lowerCmp_sound env i _ _ _ _ ht
      rw [← hr.reg d hb.1, ← hr.reg r hb.2] at ha
      rw [he]
      simp only [show ∀ r, ({vm with cu := vm.cu - 1} : VmState).getReg r = vm.getReg r from fun _ => rfl]
      simp only [Bool.and_eq_true] at h
      obtain ⟨yes,no⟩ := h
      cases hc : evalJcc64 c (vm.getReg d) (vm.getReg r) <;> rw [hc] at ha
      · exact ih _ _ _ (hr.move (vm.pc+1)) (hp.push t false ha) no
      · exact ih _ _ _ (hr.move (jumpTargetPc vm.pc off)) (hp.push t true ha) yes
    · rename_i off he
      rw [he]
      exact ih _ _ _ (hr.move (jumpTargetPc vm.pc off)) hp h
    · contradiction

/-- A successful check yields decoded, hazard-checked code and simultaneous
agreement with all 64 sBPF executions, including exit status and both writes. -/
theorem certifySbpfRdna2Dump_sound (p : VerifiedProgram) (words : List UInt32) (l : Layout)
    (h : certifySbpfRdna2Dump p words l = true) :
    l.valid = true ∧ ∃ code, decode words = some code ∧ checkWaitcnt code = true ∧
      ∀ (batch : Batch) (raw : Scratch), let out := Semantics.run l code (initial l batch raw)
        out.err = none ∧ ∀ i : Lane, ∃ final,
          runFuel p defaultSyscallHandler p.numSlots (vmInput p (batch i)) = .halt .ok final ∧
          Stored out i (final.getReg 0) := by
  unfold certifySbpfRdna2Dump at h
  split at h
  · contradiction
  rename_i code hd
  simp only [Bool.and_eq_true] at h
  refine ⟨h.1.1, code, hd, h.1.2, ?_⟩
  intro b raw
  have lanes (i : Lane) := checkPaths_sound p (srun l code (start l)) (initial l b raw) i
    p.numSlots _ _ [] (inputs_rep p l b raw i) (by intro _ _ hm; cases hm) h.2
  simp only [srun_sound, denote_start] at lanes
  refine ⟨?_, fun i => (lanes i).2⟩
  unfold WaveState.err
  rw [ite_eq_left (List.all_eq_true.mpr (fun i _ => beq_iff_eq.mpr (lanes i).1))]

#trjitt_verify_axioms certifySbpfRdna2Dump_sound

end Trjitt.Gpu.Rdna2
