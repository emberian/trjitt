import Trjitt.Backend.Arm64ColdProg
import Trjitt.Backend.Arm64CallSlot

/-!
# Running listed code symbolically

`Sy` is what the processor holds: registers, the conditions a comparison settled, memory. `On i z t` says the host is at
word `i` and holds `z`. An `I` is an instruction with its effect on `Sy`, so that a straight run of code is `exec`, a
function to compute with; the branch lemmas take a run from one label to the next.
-/

namespace Trjitt.Backend.Arm64Cold

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64OpSimAlu Trjitt.Backend.Arm64OpSim
open Trjitt.Backend.Arm64Relocation Trjitt.Backend.Arm64BranchHost Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64Walk
open Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64ExtStepper Trjitt.Backend.BitVecBridges Trjitt.Backend.Arm64OpSimDiv Trjitt.Backend.Arm64CoreSpecs
open Trjitt.Backend.Arm64FaultPath (word_load)
open Trjitt.Backend.Arm64ProgramSim (conditionHolds_congr flags_word word_cselRight0)

abbrev Regs := BitVec 5 → BitVec 64

/-- What the processor holds. `F c` is known when a comparison settled condition `c`. -/
structure Sy where
  G : Regs
  F : BitVec 4 → Option Bool
  M : Memory

def noF : BitVec 4 → Option Bool := fun _ => none

def up (G : Regs) (rd : BitVec 5) (v : BitVec 64) : Regs := fun rn => if rn = rd then v else G rn

@[simp] theorem up_self (G : Regs) (rd : BitVec 5) (v : BitVec 64) : up G rd v rd = v := by simp [up]
theorem up_ne (G : Regs) {rd rn : BitVec 5} (v : BitVec 64) (h : rn ≠ rd) : up G rd v rn = G rn := by simp [up, h]

/-- The host is at word `i` and holds `z`. -/
structure On (base : BitVec 64) (img : ByteArray) (i : Nat) (z : Sy) (t : ArmState) : Prop where
  err : r .ERR t = .None
  at' : AtWord base img i t
  gpr : ∀ rn, r (.GPR rn) t = z.G rn
  flg : ∀ c b, z.F c = some b → ConditionHolds c t = b
  mem : t.mem = z.M

/-- The state as it stands. -/
def here (t : ArmState) : Sy := ⟨fun rn => r (.GPR rn) t, noF, t.mem⟩

variable {base : BitVec 64} {img : ByteArray} {i : Nat} {z : Sy} {s t : ArmState}

theorem On.start (he : r .ERR t = .None) (h : AtWord base img i t) : On base img i (here t) t :=
  ⟨he, h, fun _ => rfl, fun _ _ h => (by cases h), rfl⟩

theorem On.weak (h : On base img i z t) {z' : Sy} (hG : ∀ rn, z.G rn = z'.G rn) (hM : z.M = z'.M)
    (hF : ∀ c b, z'.F c = some b → z.F c = some b) : On base img i z' t :=
  ⟨h.err, h.at', fun rn => (h.gpr rn).trans (hG rn), fun c b hc => h.flg c b (hF c b hc), h.mem.trans hM⟩

theorem On.forget (h : On base img i z t) : On base img i ⟨z.G, noF, z.M⟩ t :=
  h.weak (fun _ => rfl) rfl fun _ _ h => (by cases h)

/-! ## Runs -/

/-- Processor steps from `s` to a state of `Q`. -/
def Go (s : ArmState) (Q : ArmState → Prop) : Prop := ∃ k t, StepN arm64HostMachine k s t ∧ Q t

theorem Go.refl {Q : ArmState → Prop} (h : Q s) : Go s Q := ⟨0, s, .zero _, h⟩
theorem Go.mono {Q Q' : ArmState → Prop} (h : Go s Q) (h' : ∀ t, Q t → Q' t) : Go s Q' := by
  obtain ⟨k, t, r, q⟩ := h; exact ⟨k, t, r, h' t q⟩
theorem Go.trans {Q Q' : ArmState → Prop} (h : Go s Q) (h' : ∀ t, Q t → Go t Q') : Go s Q' := by
  obtain ⟨k, t, r, q⟩ := h
  obtain ⟨k', t', r', q'⟩ := h' t q
  exact ⟨k + k', t', r.trans r', q'⟩
theorem Go.one {Q : ArmState → Prop} (h : Q (stepi_arm64_ext s)) : Go s Q := ⟨1, _, .succ rfl (.zero _), h⟩

/-! ## Instructions -/

/-- An instruction: its word, what it does, and what it needs. -/
structure I where
  op : BitVec 32
  f  : Sy → Sy
  P  : Sy → Prop
  ok : ∀ {base : BitVec 64} {img : ByteArray} {i : Nat} {z : Sy} {t : ArmState}, On base img i z t → fetch_inst (wordAddr base i) t = some op → P z →
    On base img (i + 1) (f z) (stepi_arm64_ext t)

def exec : List I → Sy → Sy
  | [], z => z
  | x :: r, z => exec r (x.f z)

def pre : List I → Sy → Prop
  | [], _ => True
  | x :: r, z => x.P z ∧ pre r (x.f z)

abbrev ws (l : List I) : List L := l.map fun x => .w x.op

theorem ws_len (l : List I) : len (ws l) = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, len, L.len, List.length_cons, ih]; omega

/-- **A straight run.** -/
theorem On.run {T : UInt32 → Nat} {n : Nat} (l : List I) : ∀ {i : Nat} {z : Sy} {t : ArmState}, On base img i z t → LAt base img T n i (ws l) → pre l z →
    Go t (On base img (i + l.length) (exec l z)) := by
  induction l with
  | nil => intro i z t h _ _; exact .refl h
  | cons x l ih =>
    intro i z t h hl hp
    refine Go.trans (.one (x.ok h (hl.1 t h.at'.1) hp.1)) fun u hu => ?_
    have := ih hu hl.2 hp.2
    rwa [show i + 1 + l.length = i + (x :: l).length by simp only [List.length_cons]; omega] at this

theorem atWord_next {t' : ArmState} {j : Nat} (h : AtWord base img i t) (hp : t'.program = t.program) (hpc : r .PC t' = wordAddr base j) : AtWord base img j t' :=
  Arm64ProgramSim.atWord_kept h hp hpc

/-- An instruction that writes one register. -/
theorem ok_reg {op : BitVec 32} {rd : BitVec 5} {f : ArmState → BitVec 64} {f' : Sy → BitVec 64} (spec : WordSpec op rd f) (hrd : rd ≠ 31#5)
    (hf : ∀ {base : BitVec 64} {img : ByteArray} {i : Nat} {z : Sy} {t : ArmState}, On base img i z t → f t = f' z)
    (h : On base img i z t) (hw : fetch_inst (wordAddr base i) t = some op) : On base img (i + 1) ⟨up z.G rd (f' z), z.F, z.M⟩ (stepi_arm64_ext t) := by
  obtain ⟨a, b, c⟩ := spec _ t h.err h.at'.2 hw
  refine ⟨a.err, atWord_next h.at' a.prog (b.trans (wordAddr_succ _ _)), fun rn => ?_, fun cc b' hc => ?_, a.mem_eq_of_pure.trans h.mem⟩
  · show _ = up z.G rd (f' z) rn
    by_cases e : rn = rd
    · subst e; rw [c, up_self]; exact hf h
    · rw [up_ne _ _ e, a.gpr rn (regBit_disj_of_ne (Ne.symm e))]; exact h.gpr rn
  · rw [flags_word hrd a]; exact h.flg cc b' hc

/-- `ok_reg` for a specification that reads registers only. -/
def I.reg (op : BitVec 32) (rd : BitVec 5) (g : Regs → BitVec 64) (hrd : rd ≠ 31#5) (spec : WordSpec op rd (fun s => g fun rn => r (.GPR rn) s)) : I where
  op := op
  f z := ⟨up z.G rd (g z.G), z.F, z.M⟩
  P _ := True
  ok h hw _ := ok_reg (f' := fun z => g z.G) spec hrd (fun h => congrArg g (funext h.gpr)) h hw

section Table
variable (d n m a : BitVec 5)

abbrev R1 : Prop := d ≠ 31#5 ∧ n ≠ 31#5
abbrev R2 : Prop := d ≠ 31#5 ∧ n ≠ 31#5 ∧ m ≠ 31#5
abbrev R3 : Prop := d ≠ 31#5 ∧ n ≠ 31#5 ∧ m ≠ 31#5 ∧ a ≠ 31#5

def addR (h : R2 d n m := by decide) : I := .reg (encodeAddReg64 d n m) d (fun G => G n + G m) h.1 (.of_step fun _ => stepSpec_addReg64 _ _ d n m h.1 h.2.1 h.2.2)
def subR (h : R2 d n m := by decide) : I := .reg (encodeSubReg64 d n m) d (fun G => G n - G m) h.1 (.of_step fun _ => stepSpec_subReg64 _ _ d n m h.1 h.2.1 h.2.2)
def mulR (h : R2 d n m := by decide) : I := .reg (encodeMul64 d n m) d (fun G => G n * G m) h.1 (word_mul64 h.1 h.2.1 h.2.2)
def udivR (h : R2 d n m := by decide) : I := .reg (encodeUdiv64 d n m) d (fun G => if G m = 0#64 then 0#64 else G n / G m) h.1 (word_udiv64 h.1 h.2.1 h.2.2)
def sdivR (h : R2 d n m := by decide) : I := .reg (encodeSdiv64 d n m) d (fun G => if G m = 0#64 then 0#64 else BitVec.sdiv (G n) (G m)) h.1 (word_sdiv64 h.1 h.2.1 h.2.2)
def orrR (h : R2 d n m := by decide) : I := .reg (encodeOrrReg64 d n m) d (fun G => G n ||| G m) h.1 (.of_step fun _ => stepSpec_orrReg64 _ _ d n m h.1 h.2.1 h.2.2)
def andR (h : R2 d n m := by decide) : I := .reg (encodeAndReg64 d n m) d (fun G => G n &&& G m) h.1 (word_and64 h.1 h.2.1 h.2.2)
def eorR (h : R2 d n m := by decide) : I := .reg (encodeEorReg64 d n m) d (fun G => G n ^^^ G m) h.1 (.of_step fun _ => stepSpec_eorReg64 _ _ d n m h.1 h.2.1 h.2.2)
def lslR (h : R2 d n m := by decide) : I := .reg (encodeLslv64 d n m) d (fun G => G n <<< ((G m).toNat % 64)) h.1 (word_lslv64 h.1 h.2.1 h.2.2)
def lsrR (h : R2 d n m := by decide) : I := .reg (encodeLsrv64 d n m) d (fun G => G n >>> ((G m).toNat % 64)) h.1 (word_lsrv64 h.1 h.2.1 h.2.2)
def asrR (h : R2 d n m := by decide) : I := .reg (encodeAsrv64 d n m) d (fun G => BitVec.sshiftRight (G n) ((G m).toNat % 64)) h.1 (word_asrv64 h.1 h.2.1 h.2.2)
def negR (h : R1 d m := by decide) : I := .reg (encodeNeg64 d m) d (fun G => 0#64 - G m) h.1 (word_neg64 h.1 h.2)
def msubR (h : R3 d n m a := by decide) : I := .reg (encodeMsub64 d n m a) d (fun G => G a - G n * G m) h.1 (word_msub64 h.1 h.2.1 h.2.2.1 h.2.2.2)
def umulhR (h : R2 d n m := by decide) : I :=
  .reg (encodeUmulh64 d n m) d (fun G => BitVec.ofNat 64 ((G n).toNat * (G m).toNat / 2 ^ 64)) h.1 (word_umulh64 h.1 h.2.1 h.2.2)
def smulhR (h : R2 d n m := by decide) : I :=
  .reg (encodeSmulh64 d n m) d (fun G => BitVec.ofInt 64 ((G n).toInt * (G m).toInt / (2 ^ 64 : Int))) h.1 (word_smulh64 h.1 h.2.1 h.2.2)
def movR (h : R1 d n := by decide) : I := .reg (encodeMovReg64 d n) d (fun G => G n) h.1 (.of_step fun _ => stepSpec_movReg64 _ _ d n h.1 h.2)
def movW (h : R1 d n := by decide) : I := .reg (encodeMovReg32 d n) d (fun G => setWidth 64 (setWidth 32 (G n))) h.1 (.of_step fun _ => stepSpec_movReg32 _ _ d n h.1 h.2)
def uxthR (h : R1 d n := by decide) : I := .reg (encodeUxth64 d n) d (fun G => setWidth 64 (setWidth 16 (G n))) h.1 (.of_step fun _ => stepSpec_uxth64 _ _ d n h.1 h.2)
def sxthR (h : R1 d n := by decide) : I := .reg (encodeSxth64 d n) d (fun G => signExtend 64 (setWidth 16 (G n))) h.1 (.of_step fun _ => stepSpec_sxth64 _ _ d n h.1 h.2)
def sxtwR (h : R1 d n := by decide) : I := .reg (encodeSxtw d n) d (fun G => signExtend 64 (setWidth 32 (G n))) h.1 (.of_step fun _ => stepSpec_sxtw _ _ d n h.1 h.2)
def addLsl (sh : BitVec 6) (h : R2 d n m := by decide) : I :=
  .reg (encodeAddReg64 d n m 0#2 sh) d (fun G => G n + (G m <<< sh.toNat)) h.1 (.of_step fun a => Arm64SlowMem.stepSpec_addReg64Lsl _ a d n m sh h.1 h.2.1 h.2.2)
def ubfx (lsb width : Nat) (h : R1 d n ∧ 1 ≤ width ∧ width < 64 ∧ lsb + width ≤ 64 := by decide) : I :=
  .reg (encodeUbfx64 d n lsb width) d (fun G => (evalUbfx64 (UInt64.ofBitVec (G n)) lsb width).toBitVec) h.1.1
    (.of_step fun a => stepSpec_ubfx64 _ a d n lsb width h.2.1 h.2.2.1 h.2.2.2 h.1.1 h.1.2)
def lslI (sh : Nat) (h : R1 d n ∧ 1 ≤ sh ∧ sh < 64 := by decide) : I := .reg (encodeLslImm64 d n sh) d (fun G => G n <<< sh) h.1.1 (word_lslImm64 sh h.2.1 h.2.2 h.1.1 h.1.2)
def lsrI (sh : BitVec 6) (h : R1 d n := by decide) : I := .reg (encodeLsrImm64 d n sh) d (fun G => G n >>> sh.toNat) h.1 (word_lsrImm64 sh h.1 h.2)
def addI (imm : BitVec 12) (h : d ≠ 31#5 := by decide) : I := .reg (encodeAddImm64 d n imm) d (fun G => G n + zeroExtend 64 imm) h (.of_step fun a => stepSpec_addImm64 _ a d n imm h)
def subI (imm : BitVec 12) (h : d ≠ 31#5 := by decide) : I := .reg (encodeSubImm64 d n imm) d (fun G => G n - zeroExtend 64 imm) h (.of_step fun a => stepSpec_subImm64 _ a d n imm h)
def movz (imm : BitVec 16) (hw : BitVec 2) (h : d ≠ 31#5 := by decide) : I :=
  .reg (encodeMovz64 d imm hw) d (fun _ => BitVec.partInstall (hw ++ 0b0000#4).toNat 16 imm 0#64) h (word_movz64 h imm hw)
def movzW (h : d ≠ 31#5 := by decide) : I := .reg (encodeMovz32 d 0x8000#16 1#2) d (fun _ => 0x80000000#64) h (word_movz32 h)

def addW (h : R2 d n m := by decide) : I := .reg (encodeAddReg32 d n m) d (fun G => setWidth 64 (setWidth 32 (G n) + setWidth 32 (G m))) h.1 (word_addReg32 h.1 h.2.1 h.2.2)
def subW (h : R2 d n m := by decide) : I := .reg (encodeSubReg32 d n m) d (fun G => setWidth 64 (setWidth 32 (G n) - setWidth 32 (G m))) h.1 (word_subReg32 h.1 h.2.1 h.2.2)
def negW (h : R1 d m := by decide) : I := .reg (encodeSubReg32 d 31#5 m) d (fun G => setWidth 64 (0#32 - setWidth 32 (G m))) h.1 (word_neg32 h.1 h.2)
def mulW (h : R2 d n m := by decide) : I := .reg (encodeMul32 d n m) d (fun G => setWidth 64 (setWidth 32 (G n) * setWidth 32 (G m))) h.1 (word_mul32 h.1 h.2.1 h.2.2)
def andW (h : R2 d n m := by decide) : I := .reg (encodeAndReg32 d n m) d (fun G => setWidth 64 (setWidth 32 (G n) &&& setWidth 32 (G m))) h.1 (word_and32 h.1 h.2.1 h.2.2)
def orrW (h : R2 d n m := by decide) : I := .reg (encodeOrrReg32 d n m) d (fun G => setWidth 64 (setWidth 32 (G n) ||| setWidth 32 (G m))) h.1 (word_orr32 h.1 h.2.1 h.2.2)
def eorW (h : R2 d n m := by decide) : I := .reg (encodeEorReg32 d n m) d (fun G => setWidth 64 (setWidth 32 (G n) ^^^ setWidth 32 (G m))) h.1 (word_eor32 h.1 h.2.1 h.2.2)
def lslW (h : R2 d n m := by decide) : I :=
  .reg (encodeLslv32 d n m) d (fun G => setWidth 64 (setWidth 32 (G n) <<< ((setWidth 32 (G m)).toNat % 32))) h.1 (word_lslv32 h.1 h.2.1 h.2.2)
def lsrW (h : R2 d n m := by decide) : I :=
  .reg (encodeLsrv32 d n m) d (fun G => setWidth 64 (setWidth 32 (G n) >>> ((setWidth 32 (G m)).toNat % 32))) h.1 (word_lsrv32 h.1 h.2.1 h.2.2)
def asrW (h : R2 d n m := by decide) : I :=
  .reg (encodeAsrv32 d n m) d (fun G => setWidth 64 (BitVec.sshiftRight (setWidth 32 (G n)) ((setWidth 32 (G m)).toNat % 32))) h.1 (word_asrv32 h.1 h.2.1 h.2.2)
def udivW (h : R2 d n m := by decide) : I :=
  .reg (encodeUdiv32 d n m) d (fun G => setWidth 64 (if setWidth 32 (G m) = 0#32 then 0#32 else setWidth 32 (G n) / setWidth 32 (G m))) h.1 (word_udiv32 h.1 h.2.1 h.2.2)
def sdivW (h : R2 d n m := by decide) : I :=
  .reg (encodeSdiv32 d n m) d (fun G => setWidth 64 (if setWidth 32 (G m) = 0#32 then 0#32 else BitVec.sdiv (setWidth 32 (G n)) (setWidth 32 (G m)))) h.1 (word_sdiv32 h.1 h.2.1 h.2.2)
def msubW (h : R3 d n m a := by decide) : I :=
  .reg (encodeMsub32 d n m a) d (fun G => setWidth 64 (setWidth 32 (G a) - setWidth 32 (G n) * setWidth 32 (G m))) h.1 (word_msub32 h.1 h.2.1 h.2.2.1 h.2.2.2)
def rev16 (h : R1 d n := by decide) : I :=
  .reg (encodeRev16_32 d n) d (fun G => setWidth 64 (rev_vector 32 16 8 (setWidth 32 (G n)) (by decide) (by decide) (by decide) (by decide) (by decide))) h.1 (word_rev16 h.1 h.2)
def rev32 (h : R1 d n := by decide) : I :=
  .reg (encodeRev32 d n) d (fun G => setWidth 64 (rev_vector 32 32 8 (setWidth 32 (G n)) (by decide) (by decide) (by decide) (by decide) (by decide))) h.1 (word_rev32 h.1 h.2)
def rev64 (h : R1 d n := by decide) : I :=
  .reg (encodeRev64 d n) d (fun G => rev_vector 64 64 8 (G n) (by decide) (by decide) (by decide) (by decide) (by decide)) h.1 (word_rev64 h.1 h.2)

/-- `CSEL` on a condition the last comparison settled. -/
def csel (c : BitVec 4) (h : R2 d n m := by decide) : I where
  op := encodeCsel64 d n m c
  f z := ⟨up z.G d (if z.F c = some true then z.G n else z.G m), z.F, z.M⟩
  P z := (z.F c).isSome = true
  ok {base img i z t} o hw hp := by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hp
    obtain ⟨a, p, v⟩ := (stepSpec_csel64 defaultZoneMap (wordAddr base i) d n m c h.1 h.2.1 h.2.2).sound t o.err ⟨o.at'.2, hw⟩
    refine ⟨a.err, atWord_next o.at' a.prog (p.trans (wordAddr_succ _ _)), fun rn => ?_, fun cc b' hc => ?_, a.mem_eq_of_pure.trans o.mem⟩
    · show r (.GPR rn) (runSteps stepi_arm64_ext 1 t) = up z.G d _ rn
      by_cases e : rn = d
      · subst e
        rw [v, up_self, o.flg c b hb, hb, o.gpr, o.gpr]
        cases b <;> rfl
      · rw [up_ne _ _ e]; exact (a.gpr rn (regBit_disj_of_ne (Ne.symm e))).trans (o.gpr rn)
    · exact (flags_word h.1 a cc).trans (o.flg cc b' hc)

/-! ### Loads and stores -/

/-- The scale of an access. -/
def lg : MemWidth → Nat | .b1 => 0 | .b2 => 1 | .b4 => 2 | .b8 => 3

/-- `LDR` of width `w`. -/
def ldr (w : MemWidth) (imm : BitVec 12) (h : R1 d n := by decide) : I where
  op := encodeLoadWidth w d n imm
  f z := ⟨up z.G d (setWidth 64 (Memory.read_bytes w.bytes.toNat (z.G n + zeroExtend 64 imm <<< lg w) z.M)), z.F, z.M⟩
  P _ := True
  ok o hw _ := ok_reg (f' := fun z => setWidth 64 (Memory.read_bytes w.bytes.toNat (z.G n + zeroExtend 64 imm <<< lg w) z.M)) (word_load w h.1 h.2 imm) h.1
    (fun o => by rw [read_state, o.gpr, o.mem]; cases w <;> rfl) o hw

theorem ok_store {n : Nat} {a : BitVec 64} {v : BitVec (n * 8)} (h : On base img i z t) (hw : ∃ u, Wrote base i t a n v u) :
    On base img (i + 1) ⟨z.G, noF, Memory.write_bytes n a v z.M⟩ (stepi_arm64_ext t) := by
  obtain ⟨u, k⟩ := hw
  have e : stepi_arm64_ext t = u := Eq.symm k.step
  rw [e]
  exact ⟨k.err, atWord_next h.at' k.program k.pc, fun rn => (k.gpr rn).trans (h.gpr rn), fun _ _ h => (by cases h),
    by rw [k.mem, Memory.write_mem_bytes_eq_mem_write_bytes, h.mem]⟩

def str64I (imm : BitVec 12) (h : R1 d n := by decide) : I where
  op := encodeStr64 d n imm
  f z := ⟨z.G, noF, Memory.write_bytes 8 (z.G n + zeroExtend 64 imm <<< 3) (z.G d) z.M⟩
  P _ := True
  ok o hw _ := by rw [← o.gpr, ← o.gpr]; exact ok_store (n := 8) o (str64 imm h.1 h.2 o.at'.2 o.err hw)

def str32I (imm : BitVec 12) (h : R1 d n := by decide) : I where
  op := encodeStr32 d n imm
  f z := ⟨z.G, noF, Memory.write_bytes 4 (z.G n + zeroExtend 64 imm <<< 2) (setWidth 32 (z.G d)) z.M⟩
  P _ := True
  ok o hw _ := by rw [← o.gpr, ← o.gpr]; exact ok_store (n := 4) o (str32 imm h.1 h.2 o.at'.2 o.err hw)

def strZ (imm : BitVec 12) (h : n ≠ 31#5 := by decide) : I where
  op := encodeStr32 31#5 n imm
  f z := ⟨z.G, noF, Memory.write_bytes 4 (z.G n + zeroExtend 64 imm <<< 2) 0#32 z.M⟩
  P _ := True
  ok o hw _ := by rw [← o.gpr]; exact ok_store (n := 4) o (str32zr imm h o.at'.2 o.err hw)

/-- A pair of registers as `STP` stores it. -/
def two (x y : BitVec 64) : BitVec (16 * 8) := (y ++ x).cast (by decide)

/-- `STP d, m, [n, #8*imm]`. -/
def stp (imm : BitVec 7) (h : R2 d m n := by decide) : I where
  op := encodeStp64Signed d m n imm
  f z := ⟨z.G, noF, Memory.write_bytes 16 (z.G n + signExtend 64 imm <<< 3) (two (z.G d) (z.G m)) z.M⟩
  P _ := True
  ok o hw _ := by
    rw [← o.gpr, ← o.gpr, ← o.gpr]
    exact ok_store (n := 16) o (stpAt imm h.1 h.2.1 h.2.2 o.at'.2 o.err hw)

/-- `LDP d, m, [n, #8*imm]`. -/
def ldp (imm : BitVec 7) (h : R2 d m n ∧ d ≠ m := by decide) : I where
  op := encodeLdp64Signed d m n imm
  f z := ⟨up (up z.G d (extractLsb' 0 64 (Memory.read_bytes 16 (z.G n + signExtend 64 imm <<< 3) z.M))) m
    (extractLsb' 64 64 (Memory.read_bytes 16 (z.G n + signExtend 64 imm <<< 3) z.M)), noF, z.M⟩
  P _ := True
  ok {base img i z t} o hw _ := by
    obtain ⟨a, p, v1, v2⟩ := (stepSpec_ldp64Signed defaultZoneMap (wordAddr base i) d m n imm h.1.1 h.1.2.1 h.2).sound t o.err
      ⟨o.at'.2, hw, fun e => absurd e h.1.2.2⟩
    refine ⟨a.err, atWord_next o.at' a.prog (p.trans (wordAddr_succ _ _)), fun rn => ?_, fun _ _ h => (by cases h), a.mem_eq_of_pure.trans o.mem⟩
    show r (.GPR rn) (runSteps stepi_arm64_ext 1 t) = up (up _ _ _) _ _ rn
    rw [read_state, o.gpr, o.mem] at v1 v2
    by_cases e : rn = m
    · subst e; rw [up_self]; exact v2
    by_cases e' : rn = d
    · subst e'; rw [up_ne _ _ e, up_self]; exact v1
    · rw [up_ne _ _ e, up_ne _ _ e']
      exact (a.gpr rn (spares_or (spares_regBit (Ne.symm e')) (spares_regBit (Ne.symm e)))).trans (o.gpr rn)

/-! ### The native stack -/

theorem align_of (h : On base img i z t) (ha : Aligned (z.G 31#5) 4) : CheckSPAlignment t := by
  unfold CheckSPAlignment
  simp only [read_gpr, BitVec.setWidth_eq]
  rw [h.gpr]; exact ha

/-- `STP d, m, [SP, #8*imm]!`. -/
def push' (imm : BitVec 7) (h : R1 d m := by decide) : I where
  op := encodeStp64Pre d m 31#5 imm
  f z := ⟨up z.G 31#5 (z.G 31#5 + signExtend 64 imm <<< 3), noF, Memory.write_bytes 16 (z.G 31#5 + signExtend 64 imm <<< 3) (two (z.G d) (z.G m)) z.M⟩
  P z := Aligned (z.G 31#5) 4
  ok {base img i z t} o hw hp := by
    obtain ⟨u, st, p, e, pr, sp, g, m'⟩ := stpPre imm h.1 h.2 (align_of o hp) o.at'.2 o.err hw rfl
    have st : stepi_arm64_ext t = u := Eq.symm st
    rw [st]
    refine ⟨e, atWord_next o.at' pr p, fun rn => ?_, fun _ _ h => (by cases h), ?_⟩
    · show _ = up z.G _ _ rn
      by_cases e : rn = 31#5
      · subst e; rw [up_self, sp, o.gpr]
      · rw [up_ne _ _ e, g rn e, o.gpr]
    · rw [m', Memory.write_mem_bytes_eq_mem_write_bytes, o.mem, o.gpr, o.gpr, o.gpr]; rfl

theorem stepi_pushZ {addr : BitVec 64} {d : BitVec 5} {imm7 : BitVec 7} (h_rt : d ≠ 31#5) (h_sp : CheckSPAlignment t)
    (h_err : r .ERR t = .None) (h_pc : r .PC t = addr) (h_fetch : fetch_inst addr t = some (encodeStp64Pre d 31#5 31#5 imm7)) :
    stepi_arm64_ext t = w .PC (addr + 4#64) (w (.GPR 31#5) (r (.GPR 31#5) t + ((BitVec.signExtend 64 imm7) <<< 3))
      (write_mem_bytes 16 (r (.GPR 31#5) t + ((BitVec.signExtend 64 imm7) <<< 3)) ((0#64 ++ r (.GPR d) t).cast (by decide)) t)) := by
  rw [stepi_ext_eq_stepi_of_decode h_err h_pc h_fetch (decode_encodeStp64Pre d 31#5 31#5 imm7)
    ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h),
    stepi_eq_of_fetch_inst_of_decode_raw_inst t addr _ _ h_err h_pc h_fetch (decode_encodeStp64Pre d 31#5 31#5 imm7)]
  let raw : Reg_pair_pre_indexed_cls := { opc := 0b10#2, V := 0#1, L := 0#1, imm7, Rt2 := 31#5, Rn := 31#5, Rt := d }
  let cls : LDST.Reg_pair_cls := { opc := 0b10#2, SIMD? := false, L? := false, wback := true, postindex := false, imm7, Rt2 := 31#5, Rn := 31#5, Rt := d }
  have h0 : decide ((0#1 : BitVec 1) = 1#1) = false := by decide
  have hlsb0 : lsb 0b10#2 0 = 0#1 := by decide
  have hlsb1 : (lsb 0b10#2 1).toNat = 1 := by decide
  have hne01 : ¬ ((0#1 : BitVec 1) = 1#1) := by decide
  have hne23 : ¬ ((0b10#2 : BitVec 2) = 0b11#2) := by decide
  have hstep : exec_inst (ArmInst.LDST (LDSTInst.Reg_pair_pre_indexed raw)) t =
      write_pc (read_pc t + 4#64) (LDST.reg_pair_operation cls (toString raw) false 64 ((BitVec.signExtend 64 imm7) <<< 3) t (by decide)) := by
    dsimp only [raw, exec_inst, LDST.exec_reg_pair_pre_indexed, LDST.exec_reg_pair_common, LDST.reg_pair_constrain_unpredictable]
    simp only [h0, hlsb0, hlsb1, hne01, hne23, decide_false, Bool.false_eq_true, Bool.not_false, Bool.not_true,
               ne_eq, not_true_eq_false, and_false, false_and, _root_.or_self, false_or, ↓reduceIte]
    rfl
  rw [hstep]
  dsimp only [cls, LDST.reg_pair_operation, ldst_read]
  have hsp' : ¬ (True ∧ ¬ CheckSPAlignment t) := fun h => h.2 h_sp
  simp only [hsp', h_rt, ne_eq, not_false_eq_true, not_true_eq_false, Bool.false_eq_true, ↓reduceIte,
             read_gpr, read_gpr_zr, write_gpr, read_pc, write_pc, h_pc, BitVec.setWidth_eq]

/-- `STP d, XZR, [SP, #-16]!`. -/
def pushZ (h : d ≠ 31#5 := by decide) : I where
  op := encodeStp64Pre d 31#5 31#5 (BitVec.ofInt 7 (-2))
  f z := ⟨up z.G 31#5 (z.G 31#5 - 16#64), noF, Memory.write_bytes 16 (z.G 31#5 - 16#64) (two (z.G d) 0#64) z.M⟩
  P z := Aligned (z.G 31#5) 4
  ok {base img i z t} o hw hp := by
    rw [stepi_pushZ h (align_of o hp) o.err o.at'.2 hw, show (BitVec.signExtend 64 (BitVec.ofInt 7 (-2)) <<< 3 : BitVec 64) = -16#64 by decide,
      ← BitVec.sub_eq_add_neg]
    refine ⟨?_, atWord_next o.at' ?_ (r_of_w_same.trans (wordAddr_succ _ _)), fun rn => ?_, fun _ _ h => (by cases h), ?_⟩
    · simp [r_of_w_different, r_of_write_mem_bytes, o.err]
    · simp only [w_program, write_mem_bytes_program]
    · show _ = up z.G _ _ rn
      by_cases e : rn = 31#5
      · subst e; rw [up_self, r_of_w_different (by decide), r_of_w_same, o.gpr]
      · rw [up_ne _ _ e, r_of_w_different (by simp), r_of_w_different (by simp [e]), r_of_write_mem_bytes, o.gpr]
    · rw [ArmState.mem_w_eq_mem, ArmState.mem_w_eq_mem, Memory.write_mem_bytes_eq_mem_write_bytes, o.mem, o.gpr, o.gpr]; rfl

/-- `LDP d, m, [SP], #8*imm`. -/
def pop' (imm : BitVec 7) (h : R1 d m ∧ d ≠ m := by decide) : I where
  op := encodeLdp64Post d m 31#5 imm
  f z := ⟨up (up (up z.G d (extractLsb' 0 64 (Memory.read_bytes 16 (z.G 31#5) z.M))) m (extractLsb' 64 64 (Memory.read_bytes 16 (z.G 31#5) z.M))) 31#5
    (z.G 31#5 + signExtend 64 imm <<< 3), noF, z.M⟩
  P z := Aligned (z.G 31#5) 4
  ok {base img i z t} o hw hp := by
    have hs := stepi_ext_encodeLdp64Post_sp t _ d m imm h.1.1 h.1.2 h.2 (align_of o hp) o.err o.at'.2 hw
    dsimp only at hs
    rw [hs, read_state, o.gpr, o.mem]
    refine ⟨?_, atWord_next o.at' ?_ (r_of_w_same.trans (wordAddr_succ _ _)), fun rn => ?_, fun _ _ h => (by cases h), ?_⟩
    · simp [r_of_w_different, o.err]
    · simp only [w_program]
    · show _ = up (up (up _ _ _) _ _) _ _ rn
      rw [r_of_w_different (by simp)]
      by_cases e : rn = 31#5
      · subst e; rw [up_self, r_of_w_same]
      rw [up_ne _ _ e, r_of_w_different (by simp [e])]
      by_cases e1 : rn = m
      · subst e1; rw [up_self, r_of_w_same]
      rw [up_ne _ _ e1, r_of_w_different (by simp [e1])]
      by_cases e2 : rn = d
      · subst e2; rw [up_self, r_of_w_same]
      · rw [up_ne _ _ e2, r_of_w_different (by simp [e2]), o.gpr]
    · simp only [ArmState.mem_w_eq_mem]; exact o.mem

theorem stepi_popZ {addr : BitVec 64} {d : BitVec 5} {imm7 : BitVec 7} (h_rt : d ≠ 31#5) (h_sp : CheckSPAlignment t)
    (h_err : r .ERR t = .None) (h_pc : r .PC t = addr) (h_fetch : fetch_inst addr t = some (encodeLdp64Post d 31#5 31#5 imm7)) :
    stepi_arm64_ext t = w .PC (addr + 4#64) (w (.GPR 31#5) (r (.GPR 31#5) t + ((BitVec.signExtend 64 imm7) <<< 3))
      (w (.GPR d) (BitVec.extractLsb' 0 64 (read_mem_bytes 16 (r (.GPR 31#5) t) t)) t)) := by
  rw [stepi_ext_eq_stepi_of_decode h_err h_pc h_fetch (decode_encodeLdp64Post d 31#5 31#5 imm7)
    ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h),
    stepi_eq_of_fetch_inst_of_decode_raw_inst t addr _ _ h_err h_pc h_fetch (decode_encodeLdp64Post d 31#5 31#5 imm7)]
  let raw : Reg_pair_post_indexed_cls := { opc := 0b10#2, V := 0#1, L := 1#1, imm7, Rt2 := 31#5, Rn := 31#5, Rt := d }
  let cls : LDST.Reg_pair_cls := { opc := 0b10#2, SIMD? := false, L? := true, wback := true, postindex := true, imm7, Rt2 := 31#5, Rn := 31#5, Rt := d }
  have h0 : decide ((0#1 : BitVec 1) = 1#1) = false := by decide
  have h1 : decide ((1#1 : BitVec 1) = 1#1) = true := by decide
  have hlsb0 : lsb 0b10#2 0 = 0#1 := by decide
  have hlsb1 : (lsb 0b10#2 1).toNat = 1 := by decide
  have hne23 : ¬ ((0b10#2 : BitVec 2) = 0b11#2) := by decide
  have hne_dec : decide (d = 31#5) = false := decide_eq_false h_rt
  have hstep : exec_inst (ArmInst.LDST (LDSTInst.Reg_pair_post_indexed raw)) t =
      write_pc (read_pc t + 4#64) (LDST.reg_pair_operation cls (toString raw) false 64 ((BitVec.signExtend 64 imm7) <<< 3) t (by decide)) := by
    dsimp only [raw, exec_inst, LDST.exec_reg_pair_post_indexed, LDST.exec_reg_pair_common, LDST.reg_pair_constrain_unpredictable]
    simp only [h0, h1, hlsb0, hlsb1, hne23, hne_dec, h_rt, decide_false, decide_true, Bool.false_eq_true, Bool.not_false, Bool.not_true,
               ne_eq, not_true_eq_false, and_false, false_and, _root_.or_self, false_or, or_false, ↓reduceIte]
    rfl
  rw [hstep]
  dsimp only [cls, LDST.reg_pair_operation, ldst_write]
  have hsp' : ¬ (True ∧ ¬ CheckSPAlignment t) := fun h => h.2 h_sp
  simp only [hsp', h_rt, ne_eq, not_false_eq_true, not_true_eq_false, Bool.false_eq_true, ↓reduceIte,
             read_gpr, read_gpr_zr, write_gpr, write_gpr_zr, read_pc, write_pc, h_pc, BitVec.setWidth_eq, read_mem_bytes_of_w,
             r_of_w_different (show (StateField.GPR 31#5) ≠ .GPR d by simp [Ne.symm h_rt])]
  rfl

/-- `LDP d, XZR, [SP], #16`. -/
def popZ (h : d ≠ 31#5 := by decide) : I where
  op := encodeLdp64Post d 31#5 31#5 2#7
  f z := ⟨up (up z.G d (extractLsb' 0 64 (Memory.read_bytes 16 (z.G 31#5) z.M))) 31#5 (z.G 31#5 + 16#64), noF, z.M⟩
  P z := Aligned (z.G 31#5) 4
  ok {base img i z t} o hw hp := by
    rw [stepi_popZ h (align_of o hp) o.err o.at'.2 hw, read_state, o.gpr, o.mem, show (BitVec.signExtend 64 2#7 <<< 3 : BitVec 64) = 16#64 by decide]
    refine ⟨?_, atWord_next o.at' ?_ (r_of_w_same.trans (wordAddr_succ _ _)), fun rn => ?_, fun _ _ h => (by cases h), ?_⟩
    · simp [r_of_w_different, o.err]
    · simp only [w_program]
    · show _ = up (up _ _ _) _ _ rn
      rw [r_of_w_different (by simp)]
      by_cases e : rn = 31#5
      · subst e; rw [up_self, r_of_w_same]
      rw [up_ne _ _ e, r_of_w_different (by simp [e])]
      by_cases e2 : rn = d
      · subst e2; rw [up_self, r_of_w_same]
      · rw [up_ne _ _ e2, r_of_w_different (by simp [e2]), o.gpr]
    · simp only [ArmState.mem_w_eq_mem]; exact o.mem

/-! ### Comparisons -/

/-- The conditions a comparison settles, by the guest's name for each. -/
def flagsOf (ev : JmpCond → Bool) : BitVec 4 → Option Bool := fun c =>
  if c = Cond.eq then some (ev .eq) else if c = Cond.ne then some (ev .ne) else if c = Cond.hi then some (ev .gt)
  else if c = Cond.cs then some (ev .ge) else if c = Cond.cc then some (ev .lt) else if c = Cond.ls then some (ev .le)
  else if c = Cond.gt then some (ev .sgt) else if c = Cond.ge then some (ev .sge) else if c = Cond.lt then some (ev .slt)
  else if c = Cond.le then some (ev .sle) else none

theorem flagsOf_jmp (ev : JmpCond → Bool) {c : JmpCond} (h : c ≠ .set) : flagsOf ev (jmpCondToArmCond c) = some (ev c) := by
  cases c <;> first | exact absurd rfl h | rfl

theorem flagsOf_inv {ev : JmpCond → Bool} {c : BitVec 4} {b : Bool} (h : flagsOf ev c = some b) : ∃ j : JmpCond, j ≠ .set ∧ jmpCondToArmCond j = c ∧ ev j = b := by
  unfold flagsOf at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (rename_i e; subst e; injection h with h
       first
       | exact ⟨.eq, by decide, rfl, h⟩ | exact ⟨.ne, by decide, rfl, h⟩ | exact ⟨.gt, by decide, rfl, h⟩ | exact ⟨.ge, by decide, rfl, h⟩
       | exact ⟨.lt, by decide, rfl, h⟩ | exact ⟨.le, by decide, rfl, h⟩ | exact ⟨.sgt, by decide, rfl, h⟩ | exact ⟨.sge, by decide, rfl, h⟩
       | exact ⟨.slt, by decide, rfl, h⟩ | exact ⟨.sle, by decide, rfl, h⟩)

theorem ok_flags {op : BitVec 32} {ev : JmpCond → Regs → Bool} (spec : ∀ c, c ≠ .set → FlagSpec op (jmpCondToArmCond c) (fun s => ev c fun rn => r (.GPR rn) s))
    (o : On base img i z t) (hw : fetch_inst (wordAddr base i) t = some op) :
    On base img (i + 1) ⟨z.G, flagsOf fun c => ev c z.G, z.M⟩ (stepi_arm64_ext t) := by
  obtain ⟨a, p, -⟩ := spec .eq (by decide) _ t o.err o.at'.2 hw
  have hG : (fun rn => r (.GPR rn) t) = z.G := funext o.gpr
  refine ⟨a.err, atWord_next o.at' a.prog (p.trans (wordAddr_succ _ _)), fun rn => ?_, fun c b hc => ?_, a.mem_eq_of_pure.trans o.mem⟩
  · by_cases e : rn = 31#5
    · subst e; exact a.sp.trans (o.gpr _)
    · exact (a.gpr rn (spares_flags e)).trans (o.gpr rn)
  · obtain ⟨j, hj, rfl, e⟩ := flagsOf_inv (ev := fun c => ev c z.G) hc
    rw [(spec j hj _ t o.err o.at'.2 hw).2.2]; dsimp only; rw [hG]; exact e

def cmpI (imm : BitVec 12) : I where
  op := Arm64Emit.encodeCmpImm64 n imm
  f z := ⟨z.G, flagsOf fun c => evalJcc64 c (.ofBitVec (z.G n)) (.ofBitVec (zeroExtend 64 imm)), z.M⟩
  P _ := True
  ok o hw _ := ok_flags (ev := fun c G => evalJcc64 c (.ofBitVec (G n)) (.ofBitVec (zeroExtend 64 imm))) (fun _ hc => flag_cmpImm64 imm hc) o hw

def cmpR (h : R1 n m := by decide) : I where
  op := encodeCmpReg64 n m
  f z := ⟨z.G, flagsOf fun c => evalJcc64 c (.ofBitVec (z.G n)) (.ofBitVec (z.G m)), z.M⟩
  P _ := True
  ok o hw _ := ok_flags (ev := fun c G => evalJcc64 c (.ofBitVec (G n)) (.ofBitVec (G m))) (fun _ hc => flag_cmp64 h.1 h.2 hc) o hw

def cmpW (h : R1 n m := by decide) : I where
  op := encodeCmpReg32 n m
  f z := ⟨z.G, flagsOf fun c => evalJcc32 c (.ofBitVec (z.G n)) (.ofBitVec (z.G m)), z.M⟩
  P _ := True
  ok o hw _ := ok_flags (ev := fun c G => evalJcc32 c (.ofBitVec (G n)) (.ofBitVec (G m))) (fun _ hc => flag_cmp32 h.1 h.2 hc) o hw

/-- A flag instruction of which only `NE` is used. -/
theorem ok_ne {op : BitVec 32} {ev : Regs → Bool} (spec : FlagSpec op Cond.ne (fun s => ev fun rn => r (.GPR rn) s))
    (o : On base img i z t) (hw : fetch_inst (wordAddr base i) t = some op) :
    On base img (i + 1) ⟨z.G, fun c => if c = Cond.ne then some (ev z.G) else none, z.M⟩ (stepi_arm64_ext t) := by
  obtain ⟨a, p, q⟩ := spec _ t o.err o.at'.2 hw
  have hG : (fun rn => r (.GPR rn) t) = z.G := funext o.gpr
  refine ⟨a.err, atWord_next o.at' a.prog (p.trans (wordAddr_succ _ _)), fun rn => ?_, fun c b hc => ?_, a.mem_eq_of_pure.trans o.mem⟩
  · by_cases e : rn = 31#5
    · subst e; exact a.sp.trans (o.gpr _)
    · exact (a.gpr rn (spares_flags e)).trans (o.gpr rn)
  · dsimp only at hc
    split at hc
    · rename_i e; subst e; injection hc with hc; rw [q]; dsimp only; rw [hG]; exact hc
    · cases hc

def cmn : I where
  op := encodeAddsImm64 31#5 n 1#12
  f z := ⟨z.G, fun c => if c = Cond.ne then some (!decide (z.G n = -1#64)) else none, z.M⟩
  P _ := True
  ok o hw _ := ok_ne (ev := fun G => !decide (G n = -1#64)) flag_cmn64 o hw

def cmnW : I where
  op := encodeAddsImm32 31#5 n 1#12
  f z := ⟨z.G, fun c => if c = Cond.ne then some (!decide (setWidth 32 (z.G n) = -1#32)) else none, z.M⟩
  P _ := True
  ok o hw _ := ok_ne (ev := fun G => !decide (setWidth 32 (G n) = -1#32)) flag_cmn32 o hw

def tstR (h : R1 n m := by decide) : I where
  op := encodeTstReg64 n m
  f z := ⟨z.G, fun c => if c = Cond.ne then some (evalJcc64 .set (.ofBitVec (z.G n)) (.ofBitVec (z.G m))) else none, z.M⟩
  P _ := True
  ok o hw _ := ok_ne (ev := fun G => evalJcc64 .set (.ofBitVec (G n)) (.ofBitVec (G m))) (flag_tst64 h.1 h.2) o hw

def tstW (h : R1 n m := by decide) : I where
  op := encodeTstReg32 n m
  f z := ⟨z.G, fun c => if c = Cond.ne then some (evalJcc32 .set (.ofBitVec (z.G n)) (.ofBitVec (z.G m))) else none, z.M⟩
  P _ := True
  ok o hw _ := ok_ne (ev := fun G => evalJcc32 .set (.ofBitVec (G n)) (.ofBitVec (G m))) (flag_tst32 h.1 h.2) o hw

end Table

/-! ## Branches -/

theorem stepi_adr {rd : BitVec 5} (hrd : rd ≠ 31#5) {j : Nat} (herr : r .ERR s = .None) (hpc : r .PC s = wordAddr base i)
    (hf : fetch_inst (wordAddr base i) s = some (Arm64Emit.encodeAdr rd (BitVec.ofInt 21 (((4 * j : Nat) : Int) - ((4 * i : Nat) : Int)))))
    (h1 : -(2 ^ 18 : Int) ≤ (j : Int) - i) (h2 : (j : Int) - i < 2 ^ 18) :
    stepi_arm64_ext s = w .PC (wordAddr base i + 4#64) (w (.GPR rd) (wordAddr base j) s) := by
  rw [stepi_ext_eq_stepi_of_decode herr hpc hf (Arm64ExtStepper.decode_encodeAdr rd _) ⟨trivial, trivial⟩
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h),
    Arm64ExtStepper.stepi_encodeAdr s _ rd _ hrd herr hpc hf]
  have e : wordAddr base i + BitVec.signExtend 64 (BitVec.ofInt 21 (((4 * j : Nat) : Int) - ((4 * i : Nat) : Int))) =
      wordAddr base j := by
    have e1 : BitVec.signExtend 64 (BitVec.ofInt 21 (((4 * j : Nat) : Int) - ((4 * i : Nat) : Int))) =
        BitVec.ofInt 64 (((4 * j : Nat) : Int) - ((4 * i : Nat) : Int)) := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt, BitVec.toInt_ofInt]
      rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]
    rw [e1]
    unfold wordAddr
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    omega
  rw [e]


theorem On.jump (o : On base img i z t) {m : UInt32} {j : Nat} {k : Nat} {P : ArmState → Prop} {f : ArmState → Nat}
    (h : Arm64StepSpec stepi_arm64_ext defaultZoneMap k m 0 P (fun s t => r .PC t = wordAddr base (f s))) (hm : m = 0) (hp : P t) (hj : f t = j) :
    Go t (On base img j z) := by
  subst hm hj
  obtain ⟨a, p⟩ := h.sound t o.err hp
  refine ⟨k, _, stepN_arm64HostMachine_of_runSteps k t, a.err, atWord_next o.at' a.prog p, fun rn => (a.gpr rn (by simp)).trans (o.gpr rn), fun c b hc => ?_, a.mem_eq_of_pure.trans o.mem⟩
  obtain ⟨h1, h2, h3, h4⟩ := a.flags (by simp)
  exact (conditionHolds_congr (fun f => by cases f <;> assumption) c).trans (o.flg c b hc)

theorem On.b (o : On base img i z t) {j : Nat} (h : FixIs base img i (encodeB 0#26) fixupB26 j) : Go t (On base img j z) :=
  o.jump (stepSpec_b_patched defaultZoneMap base _ i j h.lo h.hi) rfl ⟨o.at'.2, h.word t o.at'.1⟩ rfl

theorem On.bcond (o : On base img i z t) {j : Nat} {c : BitVec 4} (h : FixIs base img i (encodeBcond c 0#19) fixupBcond19 j) {b : Bool} (hb : z.F c = some b) :
    Go t (On base img (if b then j else i + 1) z) :=
  o.jump (f := fun s => if ConditionHolds c s then j else i + 1) (stepSpec_bcond_patched defaultZoneMap base c i j h.lo h.hi |>.conseq (fun _ h => h)
    (fun s t _ _ _ h => by rw [h]; split <;> first | rfl | exact wordAddr_succ _ _)) rfl ⟨o.at'.2, h.word t o.at'.1⟩ (by rw [o.flg c b hb])

theorem On.cbz (o : On base img i z t) {j : Nat} {d : BitVec 5} (hd : d ≠ 31#5) (h : FixIs base img i (encodeCbz64 d 0#19) fixupCbz64 j) :
    Go t (On base img (if z.G d = 0#64 then j else i + 1) z) :=
  o.jump (f := fun s => if r (.GPR d) s = 0#64 then j else i + 1) (stepSpec_cbz64_patched defaultZoneMap base d hd i j h.lo h.hi |>.conseq (fun _ h => h)
    (fun s t _ _ _ h => by rw [h]; split <;> first | rfl | exact wordAddr_succ _ _)) rfl ⟨o.at'.2, h.word t o.at'.1⟩ (by rw [o.gpr])

theorem On.cbnz (o : On base img i z t) {j : Nat} {d : BitVec 5} (hd : d ≠ 31#5) (h : FixIs base img i (encodeCbnz64 d 0#19) fixupCbnz64 j) :
    Go t (On base img (if z.G d ≠ 0#64 then j else i + 1) z) :=
  o.jump (f := fun s => if r (.GPR d) s ≠ 0#64 then j else i + 1) (stepSpec_cbnz64_patched defaultZoneMap base d hd i j h.lo h.hi |>.conseq (fun _ h => h)
    (fun s t _ _ _ h => by rw [h]; split <;> first | rfl | exact wordAddr_succ _ _)) rfl ⟨o.at'.2, h.word t o.at'.1⟩ (by rw [o.gpr])

/-- `B.c` over the next `n - 1` words. -/
theorem On.skip (o : On base img i z t) {c : BitVec 4} {n : Nat} (hn : n < 2 ^ 18) (h : WordIs base img i (encodeBcond c (BitVec.ofNat 19 n))) {b : Bool}
    (hb : z.F c = some b) : Go t (On base img (if b then i + n else i + 1) z) :=
  o.jump (f := fun s => if ConditionHolds c s then i + n else i + 1) (stepSpec_bcond defaultZoneMap (wordAddr base i) c (BitVec.ofNat 19 n) |>.conseq (fun _ h => h)
    (fun s t _ _ _ h => by rw [h]; split <;> first | exact branch19 base i n hn | exact wordAddr_succ _ _)) rfl ⟨o.at'.2, h t o.at'.1⟩ (by rw [o.flg c b hb])

/-- `CBZ` over the next `n - 1` words. -/
theorem On.skipz (o : On base img i z t) {d : BitVec 5} (hd : d ≠ 31#5) {n : Nat} (hn : n < 2 ^ 18) (h : WordIs base img i (encodeCbz64 d (BitVec.ofNat 19 n))) :
    Go t (On base img (if z.G d = 0#64 then i + n else i + 1) z) :=
  o.jump (f := fun s => if r (.GPR d) s = 0#64 then i + n else i + 1) (stepSpec_cbz64 defaultZoneMap (wordAddr base i) d (BitVec.ofNat 19 n) hd |>.conseq (fun _ h => h)
    (fun s t _ _ _ h => by rw [h]; split <;> first | exact branch19 base i n hn | exact wordAddr_succ _ _)) rfl ⟨o.at'.2, h t o.at'.1⟩ (by rw [o.gpr])

/-- A step that writes `rd` and goes to `j`. -/
theorem On.wrote (o : On base img i z t) {rd : BitVec 5} {v : BitVec 64} {j k : Nat} {u : ArmState} (hrd : rd ≠ 31#5) (run : StepN arm64HostMachine k t u)
    (f : Arm64Frame defaultZoneMap (regBit rd.toNat) 0 t u) (p : r .PC u = wordAddr base j) (hv : r (.GPR rd) u = v) :
    Go t (On base img j ⟨up z.G rd v, z.F, z.M⟩) := by
  refine ⟨k, u, run, f.err, atWord_next o.at' f.prog p, fun rn => ?_, fun c b hc => (flags_word hrd f c).trans (o.flg c b hc), f.mem_eq_of_pure.trans o.mem⟩
  show _ = up z.G rd v rn
  by_cases e : rn = rd
  · subst e; rw [up_self]; exact hv
  · rw [up_ne _ _ e]; exact (f.gpr rn (regBit_disj_of_ne (Ne.symm e))).trans (o.gpr rn)

theorem On.bl (o : On base img i z t) {j : Nat} (h : FixIs base img i (encodeBl 0#26) fixupBl26 j) :
    Go t (On base img j ⟨up z.G 30#5 (wordAddr base (i + 1)), z.F, z.M⟩) := by
  obtain ⟨a, p, v⟩ := (stepSpec_bl_patched defaultZoneMap base _ i j h.lo h.hi).sound t o.err ⟨o.at'.2, h.word t o.at'.1⟩
  exact o.wrote (by decide) (stepN_arm64HostMachine_of_runSteps 1 t) a p v

theorem On.mov (o : On base img i z t) {d : BitVec 5} {u : UInt64} (hd : d ≠ 31#5) (h : MovIs base img i d u) :
    Go t (On base img (i + measureMovImm64Words u) ⟨up z.G d u.toBitVec, z.F, z.M⟩) := by
  obtain ⟨k, u, run, f, a, v⟩ := h hd t o.err o.at'
  exact o.wrote hd run f a.2 v

theorem On.adr (o : On base img i z t) {j : Nat} {d : BitVec 5} (hd : d ≠ 31#5) (h : FixIs base img i (Arm64Emit.encodeAdr d 0#21) fixupAdr21 j) :
    Go t (On base img (i + 1) ⟨up z.G d (wordAddr base j), z.F, z.M⟩) := by
  have hf := h.word t o.at'.1
  rw [patchArm64Word_Adr_eq] at hf
  have h1 := h.lo
  have h2 := h.hi
  rw [show bitsOf fixupAdr21 = 18 by decide] at h1 h2
  have hs := stepi_adr hd o.err o.at'.2 hf h1 h2
  refine o.wrote hd (.succ rfl (.zero _)) ?_ (j := i + 1) ?_ ?_
  · rw [hs]; exact arm64Frame_w_pc_w_gpr _ d hd _ _ o.err
  · rw [hs, r_of_w_same]; exact wordAddr_succ _ _
  · rw [hs, r_of_w_different (by simp), r_of_w_same]

theorem On.ret (o : On base img i z t) (h : WordIs base img i (encodeRet 30#5)) {j : Nat} (hj : z.G 30#5 = wordAddr base j) : Go t (On base img j z) :=
  o.jump (f := fun _ => j) (P := fun s => (r .PC s = wordAddr base i ∧ fetch_inst (wordAddr base i) s = some (encodeRet 30#5)) ∧ r (.GPR 30#5) s = wordAddr base j)
    (stepSpec_ret defaultZoneMap (wordAddr base i) 30#5 |>.conseq (fun _ h => h.1) (fun s t _ h _ e => e.trans h.2)) rfl
    ⟨⟨o.at'.2, h t o.at'.1⟩, (o.gpr _).trans hj⟩ rfl

/-! ### One way at a time -/

theorem On.yes (o : On base img i z t) {j : Nat} {c : BitVec 4} (h : FixIs base img i (encodeBcond c 0#19) fixupBcond19 j) (hb : z.F c = some true) : Go t (On base img j z) :=
  o.bcond h hb

theorem On.no (o : On base img i z t) {j : Nat} {c : BitVec 4} (h : FixIs base img i (encodeBcond c 0#19) fixupBcond19 j) (hb : z.F c = some false) : Go t (On base img (i + 1) z) :=
  o.bcond h hb

theorem On.zero (o : On base img i z t) {j : Nat} {d : BitVec 5} (h : FixIs base img i (encodeCbz64 d 0#19) fixupCbz64 j) (hz : z.G d = 0#64) (hd : d ≠ 31#5 := by decide) : Go t (On base img j z) := by
  have := o.cbz hd h; rwa [ite_eq_left hz] at this

theorem On.nonzero (o : On base img i z t) {j : Nat} {d : BitVec 5} (h : FixIs base img i (encodeCbz64 d 0#19) fixupCbz64 j) (hz : z.G d ≠ 0#64) (hd : d ≠ 31#5 := by decide) :
    Go t (On base img (i + 1) z) := by
  have := o.cbz hd h; rwa [ite_eq_right hz] at this

theorem On.nzero (o : On base img i z t) {j : Nat} {d : BitVec 5} (h : FixIs base img i (encodeCbnz64 d 0#19) fixupCbnz64 j) (hz : z.G d = 0#64) (hd : d ≠ 31#5 := by decide) :
    Go t (On base img (i + 1) z) := by
  have := o.cbnz hd h; rwa [ite_eq_right (fun h => h hz)] at this

theorem On.nnonzero (o : On base img i z t) {j : Nat} {d : BitVec 5} (h : FixIs base img i (encodeCbnz64 d 0#19) fixupCbnz64 j) (hz : z.G d ≠ 0#64) (hd : d ≠ 31#5 := by decide) :
    Go t (On base img j z) := by
  have := o.cbnz hd h; rwa [ite_eq_left hz] at this

#trjitt_verify_axioms On.run
#trjitt_verify_axioms On.adr
#trjitt_verify_axioms On.bcond

end Trjitt.Backend.Arm64Cold
