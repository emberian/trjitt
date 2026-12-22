import Trjitt.Backend.Arm64LoadHelper

/-!
# Entering a lookup helper through its fast path

The driver puts `emitArm64ExtFast` in front of both region lookup helpers, and a slot's `BL` goes to
that prefix. With an empty ext-region table the prefix is one load of the count and a branch over
itself. `HelperAt` says that a call target holds either the helper or, for a program without ext
regions, the prefix and then the helper; `HelperAt.through` brings the host to the helper.
-/

namespace Trjitt.Backend.Arm64SlowMem

open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64ColdStepper (emitArm64ExtFast measureArm64ExtFastWords)

/-- The first two words of `emitArm64ExtFast`: the number of ext regions, and the exit when there
    are none. -/
def fastHead (writable : Bool) : List (BitVec 32) :=
  [encodeLdr64 xTmp3 xCtx 34#12, encodeCbz64 xTmp3 (BitVec.ofNat 19 (measureArm64ExtFastWords writable - 1))]

/-- They are the words the emitter writes first. -/
theorem fastHead_emitted (b : CodeBuf) (writable : Bool) :
    TargetCfgSim.CodeBufExtends (b.emitArm64Words (fastHead writable)) (emitArm64ExtFast b writable) := by
  have w : ∀ {x y : CodeBuf} (op : BitVec 32), TargetCfgSim.CodeBufExtends x y →
      TargetCfgSim.CodeBufExtends x (y.emitArm64Word op) := fun op h => h.trans (.emitArm64Word _ op)
  cases writable <;> unfold emitArm64ExtFast <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    repeat (first | exact .refl _ | apply w)

/-- Word `J` starts the helper `words`, or, when there are no ext regions, the fast path in front of it. -/
def HelperAt (writable : Bool) (base : BitVec 64) (J : Nat) (s : ArmState) (words : List (BitVec 32)) (regions : Nat) : Prop :=
  HasWords base J s words ∨ (regions = 0 ∧ HasWords base J s (fastHead writable) ∧
    HasWords base (J + measureArm64ExtFastWords writable) s words)

theorem HelperAt.of_program {writable : Bool} {base : BitVec 64} {J : Nat} {s t : ArmState} {words : List (BitVec 32)}
    {regions : Nat} (h : HelperAt writable base J s words regions) (hp : t.program = s.program) :
    HelperAt writable base J t words regions := by
  have key : ∀ {i : Nat} {ws : List (BitVec 32)}, HasWords base i s ws → HasWords base i t ws := fun h k hk => by
    have := h k hk
    unfold fetch_inst at this ⊢
    rw [hp]; exact this
  exact h.imp key (fun ⟨a, b, c⟩ => ⟨a, key b, key c⟩)

/-- From the call's target to the helper's first word, changing at most `xTmp3`. -/
theorem HelperAt.through {writable : Bool} {base : BitVec 64} {J : Nat} {s : ArmState} {words : List (BitVec 32)}
    {regions : Nat} (h : HelperAt writable base J s words regions) (hpc : r .PC s = wordAddr base J)
    (herr : r .ERR s = .None)
    (hcount : read_mem_bytes 8 (r (.GPR xCtx) s + 0x110#64) s = BitVec.ofNat 64 regions) :
    ∃ J' t, Cur base (regBit 15) s J' t ∧ HasWords base J' t words := by
  rcases h with h | ⟨h0, hh, hw⟩
  · have c := (Cur.start hpc herr).widen (m' := regBit 15) (by decide)
    exact ⟨J, s, c, h⟩
  · subst h0
    obtain ⟨t1, c1, g1, _, e1⟩ := (Cur.start hpc herr).step (j := J + 1)
      (stepSpec_ldr64 _ (wordAddr base J) xTmp3 xCtx 34#12 (by decide) (by decide))
      ⟨hpc, hh 0 (by simp [fastHead])⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    have z : r (.GPR xTmp3) t1 = 0#64 := e1.trans (hcount.trans rfl)
    obtain ⟨t2, c2, _, _⟩ := c1.step (j := J + measureArm64ExtFastWords writable)
      (stepSpec_cbz64 _ (wordAddr base (J + 1)) xTmp3 (BitVec.ofNat 19 (measureArm64ExtFastWords writable - 1)) (by decide))
      ⟨c1.pc, c1.fetch (hh 1 (by simp [fastHead]))⟩ (fun u hu => by
        rw [hu, ite_eq_left z, branch19 base (J + 1) _ (by cases writable <;> decide)]
        congr 1
        cases writable <;> simp [measureArm64ExtFastWords] <;> omega)
    have c := c2.widen (m' := regBit 15) (by decide)
    exact ⟨_, t2, c, hw.keep c⟩

/-- **The load helper from a slot's call target.** -/
theorem loadHelperAt (ver : Version) (base : BitVec 64) (j : Nat) (s : ArmState) {regions : Nat}
    (hpc : r .PC s = wordAddr base j) (herr : r .ERR s = .None) (hsp : CheckSPAlignment s)
    (room : 32 ≤ (r (.GPR 31#5) s).toNat) (hw : HelperAt false base j s (loadHelperWords ver) regions)
    (hcount : read_mem_bytes 8 (r (.GPR xCtx) s + 0x110#64) s = BitVec.ofNat 64 regions)
    {st inp hp ro : Entry} {tab : BitVec 64} {es : List Entry}
    (ht : ∀ t : ArmState, (∀ a, ¬ Below (r (.GPR 31#5) s) a → t.mem a = s.mem a) →
      r (.GPR xCtx) t = r (.GPR xCtx) s → Tables ver t st inp hp ro tab es) :
    let v := r (.GPR xTmp1) s
    let n := r (.GPR xTmp2) s
    ∃ k t, StepN arm64HostMachine k s t ∧ Returned s t ∧
      r (.GPR xTmp1) t = answer v (if 2 ^ 64 ≤ v.toNat + (n - 1#64).toNat then none
        else serve (st :: inp :: hp :: ro :: es) v n) := by
  obtain ⟨J, u, c, w⟩ := hw.through hpc herr hcount
  have hm : u.mem = s.mem := c.frame.mem_eq_of_pure
  have sp : r (.GPR 31#5) u = r (.GPR 31#5) s := c.frame.sp
  obtain ⟨k, t, hk, ret, ans⟩ := loadHelper ver base J u c.pc c.frame.err (CheckSPAlignment_of_r_sp_eq sp hsp)
    (by rw [sp]; exact room) w (st := st) (inp := inp) (hp := hp) (ro := ro) (tab := tab) (es := es)
    (fun t h1 h2 => ht t (fun a ha => (h1 a (by rw [sp]; exact ha)).trans (congrFun hm a))
      (h2.trans (c.frame.gpr _ (by decide))))
  obtain ⟨k0, r0⟩ := c.run
  refine ⟨_, t, r0.trans hk, ⟨ret.pc.trans (c.frame.gpr _ (by decide)), ret.err, ret.program.trans c.frame.prog,
    fun rn h1 h2 h3 => (ret.gpr rn h1 h2 h3).trans (c.frame.gpr rn (regBit_disj_of_ne (a := xTmp3) (b := rn) (Ne.symm h3))),
    fun a ha => (ret.mem a (by rw [sp]; exact ha)).trans (congrFun hm a)⟩, ?_⟩
  rw [c.frame.gpr xTmp1 (by decide), c.frame.gpr xTmp2 (by decide)] at ans
  exact ans

#trjitt_verify_axioms fastHead_emitted
#trjitt_verify_axioms HelperAt.through
#trjitt_verify_axioms loadHelperAt

end Trjitt.Backend.Arm64SlowMem
