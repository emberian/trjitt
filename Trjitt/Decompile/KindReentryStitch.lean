-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindReentryRun

/-!
# Accounting for the three runs

Both sides of the stitched path are the emitted programs. The base image
is entered with the recovered state and leaves the *whole* state at the
first settlement checkpoint. Exact equality for every remaining fuel
also covers budgets that end in the middle of the walk.
-/

namespace Trjitt.Decompile.Kind
open Sbpf Ir Ir.SlotSpecialize SkewSpan
open SkewSpan.KindHandoverStitch (steps_to_iter)

theorem ends_ok {P : VerifiedProgram} {sys : SyscallHandler} {z : VmState} :
    ∀ {k : Nat} {p : VmState}, runFuel P sys k p = .halt .ok z → ∃ n, EndsAt P sys p n .ok z
  | 0, _, h => by cases h
  | k+1, p, h => by
    rw [runFuel] at h
    cases e : stepInsn P sys p with
    | halt c q => rw [e] at h; cases h; exact ⟨0,p,.nil p,e⟩
    | cont q =>
      rw [e] at h
      obtain ⟨n,t,steps,stop⟩ := ends_ok (k := k) (p := q) h
      exact ⟨n+1,t,.cons e steps,stop⟩

/-- The base segment accounts for exactly its own steps. This compares
    even the registers, return data and fault fields at the checkpoint.
    At a bound of zero the VM reports outOfCompute on the unmodified state. -/
theorem packed_middle {P : VerifiedProgram} {sys : SyscallHandler} {s q : VmState}
    {stop : VmState → Bool} {fuel : Nat} (hl : LiftExact P)
    (seg : runSeg P sys stop fuel s = some (.inl q)) :
    ∃ j, j ≤ fuel ∧ Steps P sys j s q ∧
      packedSemantics.runFuel (liftVerifiedProgram P) sys j s = .halt .outOfCompute q ∧
      ∀ e, OutcomeObsEq
        (packedSemantics.runFuel (resumeBase (liftVerifiedProgram P) s.pc) sys (j+e) s)
        (runFuel P sys e q) := by
  obtain ⟨_, j, bound, steps⟩ := runSeg_at seg
  refine ⟨j,bound,steps,?_,fun e => ?_⟩
  · rw [runPackedIrFuel_lift_eq_sbpf P hl]
    exact steps.run (n := 0)
  · have ha : ∀ i, i < (liftVerifiedProgram P).numSlots →
        DirectEntries.agrees (liftVerifiedProgram P) i = true := by
      intro i hi
      unfold DirectEntries.agrees
      rw [liftVerifiedProgram_getSlot P i hi]
      cases h : P.insns[i]! with
      | none => rfl
      | some insn =>
        dsimp only
        split
        · rfl
        · have hd : DirectEntries.decoded (liftVerifiedProgram P) i = .ok insn := hl.rawMatches i insn hi h
          rw [hd]
          exact decide_eq_true rfl
    have h := resumeBase_run (liftVerifiedProgram P) s.pc ha sys (j+e) s
    rw [runPackedIrFuel_lift_eq_sbpf P hl, steps.run] at h
    exact h

namespace KeptSandwich
variable {P : Loaded} {W : Changes} (K : KeptSandwich P W) (sys : SyscallHandler) (fuel : Nat)

def spill (s : VmState) : HandoverState :=
  ⟨s.pc, s.regs, s.cu.toUInt64, s.mem, s.returnData, s.returnProgramId⟩

def beforeCode (p : VmState) : Option HOutcome := do
  let z ← hit sys W K.pre.code K.pre.lay fuel (K.launch fuel p)
  guard (z.mem.load .b8 K.cut.sentinelAddr == some handoverMagic)
  return .handover (spill (K.cut.resume K.pre.lay p z))

def afterCode (q : VmState) : Option HOutcome := do
  let r ← K.postStart fuel q
  let A := K.post.kind.synth
  let z ← hit sys W A.code A.lay fuel r
  return .done ⟨(z.mem.load .b8 A.lay.ret).getD 0, (z.mem.load .b8 A.lay.units).getD 0,
    z.mem, z.returnData, z.returnProgramId⟩

def canEnter (q : VmState) := (K.postStart fuel q).isSome = true

abbrev compiledSkew := sandwichSkew P.prog sys (K.beforeCode sys fuel)
  (Sandwich.AtStart P.prog K.lims) (K.afterCode sys fuel) (K.canEnter fuel)

/-- On a double hit, both crossings are present in the witness. In
    particular one cannot discharge this statement by running the base
    image from the beginning, or by skipping the post. -/
theorem stitched (hS : Obeys sys (runtimeSpec W)) (hf : FaultsKept sys)
    (hg : P.prog.cfg.enableStackFrameGaps = false) (hl : LiftExact P.prog)
    (hn : (fuel + 1) * nodeFuel < 2 ^ 62) (hc : K.cut.frames = []) (hb : K.cut.pc < P.prog.numSlots)
    {p z q r t : VmState} (hp : Sandwich.AtStart P.prog K.lims p)
    (a : hit sys W K.pre.code K.pre.lay fuel (K.launch fuel p) = some z)
    (magic : z.mem.load .b8 K.cut.sentinelAddr = some handoverMagic)
    (b : runSeg P.prog sys (fun x => decide (x.pc = K.post.entry.pc) && x.frames.isEmpty)
      fuel (K.cut.resume K.pre.lay p z) = some (.inl q))
    (launchPost : K.postStart fuel q = some r)
    (d : hit sys W K.post.kind.synth.code K.post.kind.synth.lay fuel r = some t) :
    let out := result K.post.kind.synth.lay t
    K.execute sys fuel p = some out ∧
    Tells (K.compiledSkew sys fuel) sandwichShows (.inl (.start p hp)) out ∧
    ∃ pre walk tail u, walk ≤ fuel ∧
      Steps P.prog sys pre p (K.cut.resume K.pre.lay p z) ∧
      Steps P.prog sys walk (K.cut.resume K.pre.lay p z) q ∧
      EndsAt P.prog sys q tail .ok u ∧ out.Is .ok u ∧
      pre < pre + (tail + 1) ∧
      packedSemantics.runFuel (liftVerifiedProgram P.prog) sys walk (K.cut.resume K.pre.lay p z) =
        .halt .outOfCompute q ∧
      ∀ e, OutcomeObsEq
        (packedSemantics.runFuel (resumeBase (liftVerifiedProgram P.prog) K.cut.pc)
          sys (walk + e) (K.cut.resume K.pre.lay p z)) (runFuel P.prog sys e q) := by
  intro out
  refine ⟨by simp only [execute, run, a, magic, ↓reduceIte, b, finish, launchPost,
    Option.bind_some, d, out], ?_⟩
  have start : CodeStarts K.pre.code K.pre.lay p (K.launch fuel p) :=
    ⟨rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
  obtain ⟨ha, ra⟩ := hit_some a
  obtain ⟨undo, passed⟩ := K.pre.sound hS hp.1.begins hp.2 (start.begins K.pre.layOk hp.1) hn ha
  rcases passed rfl ra with ⟨zero,_⟩ | ⟨j,y,pre,pc,atCut⟩
  · rw [zero] at magic; contradiction
  have resume := atCut.resume_eq K.pre.layOk K.pre.aboveOk K.stack undo.1 hf pre pc
  have first : K.beforeCode sys fuel p = some (.handover (spill y)) := by
    unfold beforeCode
    rw [a]
    simp [magic, resume, guard]
  have over : (spill y).pc < P.prog.numSlots ∧ MatchesHandover y (spill y) := by
    have len := atCut.flen
    rw [hc] at len
    exact ⟨by change y.pc < _; rw [pc]; exact hb, rfl,rfl,(int64_toUInt64_toInt64 _).symm,
      Array.eq_empty_of_size_eq_zero len,rfl,rfl,rfl⟩
  rw [resume] at b
  obtain ⟨k,bound,middle,base,cont⟩ := packed_middle hl b
  have kept := steps_keep hg hS hp.1.world.apart hp.1.world.fits (pre.trans middle)
    ⟨hp.1.size, hp.2, .refl _⟩
  obtain ⟨hq, hr⟩ := K.postStart_ok kept.size (hp.1.world.same kept.lay) launchPost
  obtain ⟨hd, rd⟩ := hit_some d
  obtain ⟨n,u,ends,eq⟩ := (K.post.kind.synth.sound hS hq kept.paid hr hn hd).2 rfl rd
  obtain ⟨m,hm⟩ := ends_ok (ends 0)
  let Y := K.post.kind.synth.lay
  let o : Outcome := ⟨(t.mem.load .b8 Y.ret).getD 0, (t.mem.load .b8 Y.units).getD 0,
    t.mem, t.returnData, t.returnProgramId⟩
  have last : K.afterCode sys fuel q = some (.done o) := by simp [afterCode, launchPost, d, o, Y]
  have met : (HOutcome.done o).Meets P.prog sys q :=
    ⟨m,u,hm,by simp [o,Y,eq.ret],by simp [o,Y,eq.units],eq.data.1.symm,eq.data.2.symm,eq.accounts⟩
  refine ⟨?_, ?_⟩
  · refine Tells.cross (H := preSeam P.prog sys (K.beforeCode sys fuel)
      (Sandwich.AtStart P.prog K.lims) (K.afterCode sys fuel) (K.canEnter fuel))
      ⟨(p,y,spill y),over⟩ (overRun hp first over pre) ?_
    have enter : K.canEnter fuel q := by simp [canEnter, launchPost]
    refine Tells.cross (H := loopSeam P.prog sys (K.afterCode sys fuel) (K.canEnter fuel))
      (.inl ⟨q,enter⟩) ⟨k,steps_to_iter middle⟩ ?_
    exact Tells.left (graph_tells enter last met)
  · rw [resume]
    refine ⟨j,k,m,u,bound,pre,middle,hm,?_,by omega,base,?_⟩
    · exact ⟨rfl,by simp [out,result,eq.ret],by simp [out,result,eq.units],
        eq.data.1.symm,eq.data.2.symm,eq.accounts⟩
    · rw [pc] at cont
      exact cont

end KeptSandwich
end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.packed_middle
#trjitt_verify_axioms Trjitt.Decompile.Kind.KeptSandwich.stitched
