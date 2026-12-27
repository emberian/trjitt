-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindReentry

namespace Trjitt.Decompile.Kind
open Sbpf

/-! ## A checked post launch

The loop may have dirtied even a stack location unused in training.
Only start the code on a checkpoint satisfying its scratch contract.
Otherwise the original program continues at the checkpoint. -/

def Lay.freeAt (Y : Lay) (m : GuestMem) : Bool :=
  ((Y.jnl.toNat, Y.jEnd) :: Y.own).all fun (lo, hi) =>
    decide (0x200000000 ≤ lo ∧ hi ≤ 0x200000000 + m.stack.data.size) &&
    (List.range (hi - lo)).all fun i => m.stack.data.get! (lo + i - 0x200000000) == 0

theorem Lay.freeAt_zero {Y : Lay} {L : Lims} {m : GuestMem} (hw : World L m)
    (h : Y.freeAt m = true) {a : Nat} (ha : InStale ((Y.jnl.toNat, Y.jEnd) :: Y.own) a) :
    ZeroAt m a := by
  obtain ⟨⟨lo,hi⟩, mem, low, high⟩ := ha
  have hs := List.all_eq_true.mp h (lo,hi) mem
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hs
  simp only at low high
  obtain ⟨⟨hlo, hhi⟩, hz⟩ := hs
  have he : (regionAt m (.flat .stack)).vaddr.toNat + (a - 0x200000000) = a := by
    change m.stack.vaddr.toNat + _ = _
    rw [hw.stack.1]
    change 0x200000000 + _ = _
    omega
  intro ix j hj hj'
  by_cases eq : ix = .flat .stack
  · subst ix
    have e : j = a - 0x200000000 := Nat.add_left_cancel (hj'.trans he.symm)
    have z := hz (a-lo) (List.mem_range.mpr (by omega))
    rw [show lo + (a-lo) = a by omega] at z
    rw [e]
    exact z
  · exact absurd (hj'.trans he.symm) (hw.apart ix (.flat .stack) j _ eq hj
      (by change a - 0x200000000 < m.stack.data.size; omega))

/-- The entry ABI uses one spare register for the original compute meter.
    The code's own instruction budget is independent. -/
def Midway.launch (E : Midway) (Q : VerifiedProgram) (Y : Lay) (fuel : Nat) (q : VmState) : VmState :=
  { q with pc := Q.entryPc, frames := #[], cu := fuel.toUInt64.toInt64
           regs := Array.ofFn (n := 11) fun i =>
             if i.val = 10 then Y.fp else if i.val = E.spare then q.cu.toUInt64 else q.regs[i.val]! }

namespace KeptSandwich
variable {P : Loaded} {W : Changes} (K : KeptSandwich P W)

def postStart (fuel : Nat) (q : VmState) : Option VmState :=
  let E := K.post.entry
  let A := K.post.lims
  let Y := K.post.kind.synth.lay
  if E.holds q && A.facts.isEmpty && decide (A.stack ≤ K.lims.stack ∧ A.heap ≤ K.lims.heap) &&
      (A.solid == K.lims.solid) && (codeCells A Y).isEmpty && Y.freeAt q.mem then
    some (E.launch K.post.kind.synth.code Y fuel q)
  else none

theorem postStart_ok {fuel : Nat} {q r : VmState}
    (size : q.regs.size = 11) (world : World K.lims q.mem) (h : K.postStart fuel q = some r) :
    BeginsAt P.prog K.post.lims q ∧
    CodeBegins K.post.kind.synth.code K.post.lims K.post.kind.synth.lay q r := by
  unfold postStart at h
  dsimp only at h
  split at h
  · rename_i test
    simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq, beq_iff_eq] at test
    obtain ⟨⟨⟨⟨⟨he, hf⟩, ⟨hs, hh⟩⟩, hd⟩, hc⟩, hz⟩ := test
    cases h
    have none : ∀ a n, K.post.lims.given a n = false := by simp [Lims.given, hf]
    constructor
    · unfold BeginsAt
      rw [K.post.begins]
      exact ⟨he, size, ⟨world.apart, world.fits,
        ⟨world.stack.1, Nat.le_trans hs world.stack.2.1, world.stack.2.2⟩,
        ⟨world.heap.1, Nat.le_trans hh world.heap.2.1, world.heap.2.2⟩, world.image,
        (fun w a hg => by rw [none] at hg; cases hg), fun h => world.solid (hd.symm.trans h)⟩,
        fun a hg => by rw [none] at hg; cases hg⟩
    · refine ⟨rfl, by simp [Midway.launch], ?_, ?_, rfl, .refl _ _, ?_, ⟨rfl,rfl⟩,
        fun _ ha => Lay.freeAt_zero world hz ha⟩
      · rw [K.post.begins]
        intro i hi
        simp [Midway.launch, getElem!_pos, show i < 11 by omega, Nat.ne_of_lt hi]
      · simp [Midway.launch, getElem!_pos]
      · intro c hmem
        rw [hc] at hmem
        cases hmem
  · cases h

/-- Concrete launch with no caller-supplied postcondition. -/
def execute (sys : SyscallHandler) (fuel : Nat) (p : VmState) : Option SandwichOut :=
  K.run sys (K.postStart fuel) fuel p

theorem execute_sound {sys : SyscallHandler} (hS : Obeys sys (runtimeSpec W)) (hf : FaultsKept sys)
    (hg : P.prog.cfg.enableStackFrameGaps = false)
    {p : VmState} (hp : Starts P.prog K.lims p) (hu : 0 ≤ p.cu.toInt)
    {fuel : Nat} (hn : (fuel + 1) * nodeFuel < 2 ^ 62) {out : SandwichOut}
    (h : K.execute sys fuel p = some out) :
    ∃ k c y, (∀ e, runFuel P.prog sys (k + e) p = .halt c y) ∧ out.Is c y := by
  refine K.run_sound hS hf hg hp hu ?_ hn h
  rintro q r ⟨j, reach⟩ _ _ hr
  have keeps := steps_keep hg hS hp.world.apart hp.world.fits reach ⟨hp.size, hu, .refl _⟩
  exact K.postStart_ok keeps.size (hp.world.same keeps.lay) hr


/-- If the machine terminates within the bound, fallback cannot turn a
    timeout, fault or failed CPI into a missing result. A fault returns the
    entire VM state, including the original fault address, length and kind. -/
theorem execute_exact {sys : SyscallHandler} (hS : Obeys sys (runtimeSpec W)) (hf : FaultsKept sys)
    (hg : P.prog.cfg.enableStackFrameGaps = false)
    {p : VmState} (hp : Starts P.prog K.lims p) (hu : 0 ≤ p.cu.toInt)
    {fuel : Nat} (hn : (fuel + 1) * nodeFuel < 2 ^ 62)
    {k : Nat} {c : ExitCode} {z : VmState}
    (ends : EndsAt P.prog sys p k c z) (bound : k < fuel) :
    ∃ out, K.execute sys fuel p = some out ∧ out.Is c z ∧ (c ≠ .ok → out = .vm c z) := by
  have total : (K.execute sys fuel p).isSome = true := by
    unfold execute run
    split
    · exact Sandwich.rest_some ends bound
    rename_i v a
    split
    · rename_i magic
      have start : CodeStarts K.pre.code K.pre.lay p (K.launch fuel p) :=
        ⟨rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
      obtain ⟨ha, ra⟩ := hit_some a
      obtain ⟨undo, passed⟩ := K.pre.sound hS hp.begins hu (start.begins K.pre.layOk hp) hn ha
      rcases passed rfl ra with ⟨zero,_⟩ | ⟨j,y,pre,pc,atCut⟩
      · rw [zero] at magic; contradiction
      rw [atCut.resume_eq K.pre.layOk K.pre.aboveOk K.stack undo.1 hf pre pc]
      obtain ⟨_,rest⟩ := EndsAt.rest pre ends
      have enough := rest.seg (stop := fun x => decide (x.pc = K.post.entry.pc) && x.frames.isEmpty)
        (n := fuel) (by omega)
      split
      · rename_i empty
        rw [empty] at enough
        cases enough
      · rfl
      · rename_i q seg
        obtain ⟨_,i,_,steps⟩ := runSeg_at seg
        unfold finish
        dsimp only
        split
        · rfl
        · exact Sandwich.rest_some (EndsAt.rest steps rest).2 (by omega)
    · rfl
  obtain ⟨out,h⟩ := Option.isSome_iff_exists.mp total
  obtain ⟨n,d,y,run,matchOut⟩ := K.execute_sound hS hf hg hp hu hn h
  have e := ends.run n
  rw [Nat.add_comm, run] at e
  cases e
  refine ⟨out,h,matchOut,?_⟩
  cases out with
  | graph o => exact fun ne => absurd matchOut.1 ne
  | vm c' z' => exact fun _ => by rw [matchOut.1, matchOut.2]

/-- Exhaustion at entry rules out both a successful graph and a skipped
    result. Even an already populated fault report stays untouched. -/
theorem exhausted_entry {sys : SyscallHandler} (hS : Obeys sys (runtimeSpec W)) (hf : FaultsKept sys)
    (hg : P.prog.cfg.enableStackFrameGaps = false)
    {p : VmState} (hp : Starts P.prog K.lims p) (hu : p.cu = 0) :
    K.execute sys 1 p = some (.vm .outOfCompute p) := by
  have stop : EndsAt P.prog sys p 0 .outOfCompute p :=
    ⟨p, .nil p, by unfold stepInsn; rw [ite_eq_left (by rw [hu]; decide)]⟩
  obtain ⟨_, h, _, no⟩ := K.execute_exact hS hf hg hp (by rw [hu]; decide)
    (fuel := 1) (by decide) stop (by decide)
  exact h.trans (congrArg some (no (by decide)))

end KeptSandwich
end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.Lay.freeAt_zero
#trjitt_verify_axioms Trjitt.Decompile.Kind.KeptSandwich.postStart_ok
#trjitt_verify_axioms Trjitt.Decompile.Kind.KeptSandwich.execute_sound
#trjitt_verify_axioms Trjitt.Decompile.Kind.KeptSandwich.execute_exact
#trjitt_verify_axioms Trjitt.Decompile.Kind.KeptSandwich.exhausted_entry
