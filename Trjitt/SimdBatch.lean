import Trjitt.SbpfSem
import Trjitt.AxiomGate

/-!
Four independent sBPF machines with register-major storage. Each tick
gathers the current operations, computes ALU results and branch predicates
over columns, and commits the live lanes. Memory, calls and traps use the
scalar semantics at the same tick. No equal-PC or equal-CU assumption.
-/
namespace Trjitt.SimdBatch
open Sbpf

abbrev Lane := Fin 4
abbrev Vec4 (α : Type) := Lane → α
abbrev Vec4U64 := Vec4 UInt64
abbrev Vec4I64 := Vec4 Int64

/-- Materialize four values before passing them to a consumer. This avoids
    re-executing earlier ticks when the compiler expands a function-valued column. -/
private def materialize {α : Type} (f : Vec4 α) : Vector α 4 := Vector.ofFn f

@[simp] private theorem materialize_get {α : Type} (f : Vec4 α) (i : Lane) :
    (materialize f).get i = f i := by simp [materialize, Vector.get]; rfl

def mask (p : Vec4 Bool) : BitVec 4 :=
  (BitVec.ofBoolListLE (List.ofFn p)).setWidth 4

@[simp] theorem mask_bit (p : Vec4 Bool) (i : Lane) : (mask p).getLsbD i.val = p i := by
  rw [mask, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn]
  simp [i.isLt]

def gammaMux4 {α : Type} (m : BitVec 4) (t f : Vec4 α) : Vec4 α :=
  fun i => if m.getLsbD i.val then t i else f i

structure SimdState4 where
  regs : Fin 11 → Vec4U64
  cu : Vec4I64
  pc : Vec4 Nat
  active : BitVec 4
  exit : Vec4 Sbpf.ExitCode
  mem : Vec4 GuestMem
  frames : Vec4 (Array CallFrame)
  faultVaddr : Vec4U64
  faultLen : Vec4 UInt32
  faultKind : Vec4 UInt8
  returnData : Vec4 ByteArray
  returnProgramId : Vec4 ByteArray
  /-- Only used for non-ABI arrays returned by an unrestricted SyscallHandler. -/
  irregular : Vec4 (Option (Array UInt64))

def SimdState4.vm (s : SimdState4) (i : Lane) : VmState :=
  { regs := (s.irregular i).getD (Array.ofFn fun r => s.regs r i)
    cu := s.cu i, pc := s.pc i, mem := s.mem i, frames := s.frames i
    faultVaddr := s.faultVaddr i, faultLen := s.faultLen i, faultKind := s.faultKind i
    returnData := s.returnData i, returnProgramId := s.returnProgramId i }

def project (s : SimdState4) (i : Lane) : StepOutcome :=
  if s.active.getLsbD i.val then .cont (s.vm i) else .halt (s.exit i) (s.vm i)

@[noinline] private def pack4 (outs : Vector StepOutcome 4) : SimdState4 :=
  let o := outs.get
  let v : Vec4 VmState := fun i => match o i with | .cont x | .halt _ x => x
  { regs := fun r i => (v i).regs[r.val]?.getD 0
    cu := fun i => (v i).cu, pc := fun i => (v i).pc
    active := mask fun i => match o i with | .cont _ => true | _ => false
    exit := fun i => match o i with | .halt c _ => c | _ => .ok
    mem := fun i => (v i).mem, frames := fun i => (v i).frames
    faultVaddr := fun i => (v i).faultVaddr, faultLen := fun i => (v i).faultLen
    faultKind := fun i => (v i).faultKind, returnData := fun i => (v i).returnData
    returnProgramId := fun i => (v i).returnProgramId
    irregular := fun i => if (v i).regs.size = 11 then none else some (v i).regs }

def pack (out : Vec4 StepOutcome) : SimdState4 :=
  pack4 (materialize out)

private theorem transpose (a : Array UInt64) :
    (if a.size = 11 then none else some a).getD
      (Array.ofFn fun r : Fin 11 => a[r.val]?.getD 0) = a := by
  split
  · rename_i h
    simp only [Option.getD_none]
    apply Array.ext (by simp [h])
    intro j _ hj
    simp [Array.getElem?_eq_getElem hj]
  · rfl

@[simp] theorem project_pack (out : Vec4 StepOutcome) (i : Lane) :
    project (pack out) i = out i := by
  cases h : out i <;> simp only [project, SimdState4.vm, pack, pack4, materialize_get,
    mask_bit, h, transpose, Bool.false_eq_true, ↓reduceIte]

/-- Read one register column without materializing four VM register files. -/
def read4 (s : SimdState4) (r : Reg) : Vec4U64 :=
  fun i => match s.irregular i with
  | some a => a[r.toNat]!
  | none => if h : r.toNat < 11 then s.regs ⟨r.toNat,h⟩ i else (s.vm i).getReg r

@[simp] theorem read4_lane (s : SimdState4) (r : Reg) (i : Lane) :
    read4 s r i = (s.vm i).getReg r := by
  unfold read4
  cases h : s.irregular i with
  | some a => simp [VmState.getReg, SimdState4.vm, h]
  | none =>
    by_cases hr : r.toNat < 11
    · simp [hr, VmState.getReg, SimdState4.vm, h]
    · simp [hr]

/-- A destination column update. Non-ABI states take the same set! as the spec. -/
def write4 (s : SimdState4) (dst : Reg) (val : Vec4U64) (i : Lane) : Array UInt64 :=
  match s.irregular i with
  | some a => a.set! dst.toNat (val i)
  | none => Array.ofFn fun r : Fin 11 => if dst.toNat = r.val then val i else s.regs r i

@[simp] theorem write4_lane (s : SimdState4) (dst : Reg) (val : Vec4U64) (i : Lane) :
    write4 s dst val i = (s.vm i).regs.set! dst.toNat (val i) := by
  unfold write4 SimdState4.vm
  cases h : s.irregular i with
  | some a => rfl
  | none =>
    simp only [Option.getD_none, Array.set!_eq_setIfInBounds]
    apply Array.ext (by simp)
    intro j hj hj'
    have hj₁ : j < (Array.ofFn fun r => s.regs r i).size := by simpa using hj
    rw [Array.getElem_setIfInBounds (hj := hj₁)]
    simp [eq_comm]

def alu4 (ver : Version) (s : SimdState4) (op : AluOp) (dst : Reg)
    (imm : Bool) (rhs : Vec4U64) : Vec4 StepOutcome :=
  let lhs := read4 s dst
  let values := fun i => evalAlu64 ver op imm (lhs i) (rhs i)
  let result := write4 s dst (fun i => (values i).getD 0)
  fun i =>
    let st := { s.vm i with cu := s.cu i - 1 }
    match values i with
    | none => .halt .divByZeroOrOverflow { st with faultKind := divFaultKind64 op (lhs i) (rhs i) }
    | some _ => .cont { st with regs := result i, pc := s.pc i + 1 }

def branch4 (s : SimdState4) (cond : JmpCond) (dst : Reg) (rhs : Vec4U64)
    (off : Int16) : Vec4 StepOutcome :=
  let taken := mask fun i => evalJcc64 cond (read4 s dst i) (rhs i)
  let pcs := gammaMux4 taken (fun i => jumpTargetPc (s.pc i) off) (fun i => s.pc i + 1)
  fun i => .cont { s.vm i with cu := s.cu i - 1, pc := pcs i }

private def issue (p : VerifiedProgram) (sys : SyscallHandler) (s : SimdState4) (i : Lane) :
    StepOutcome :=
  if s.cu i ≤ 0 then .halt .outOfCompute (s.vm i)
  else if s.pc i ≥ p.numSlots then .halt .executionOverrun { s.vm i with cu := s.cu i - 1 }
  else match p.insns[s.pc i]! with
    | some (.alu64Reg op d r) => alu4 p.version s op d false (read4 s r) i
    | some (.alu64Imm op d k) => alu4 p.version s op d true (fun _ => sext32To64 k) i
    | some (.jcc64Reg c d r off) => branch4 s c d (read4 s r) off i
    | some (.jcc64Imm c d off k) => branch4 s c d (fun _ => sext32To64 k) off i
    | _ => stepInsn p sys (s.vm i)

private theorem issue_lane (p : VerifiedProgram) (sys : SyscallHandler) (s : SimdState4) (i : Lane) :
    issue p sys s i = stepInsn p sys (s.vm i) := by
  unfold issue
  split
  · rename_i h
    exact (ite_eq_left (show (s.vm i).cu ≤ 0 from h) : stepInsn p sys (s.vm i) = _).symm
  rename_i hcu
  split
  · rename_i hpc
    unfold stepInsn
    rw [ite_eq_right (show ¬ (s.vm i).cu ≤ 0 from hcu), ite_eq_left (show (s.vm i).pc ≥ _ from hpc)]
    rfl
  rename_i hpc
  split
  all_goals try rfl
  all_goals
    rename_i he
    unfold stepInsn
    rw [ite_eq_right (show ¬ (s.vm i).cu ≤ 0 from hcu), ite_eq_right (show ¬ (s.vm i).pc ≥ _ from hpc)]
    change p.insns[(s.vm i).pc]! = _ at he
    rw [he]
    simp only [alu4, branch4, gammaMux4, mask_bit, read4_lane, write4_lane, VmState.setReg, Insn.slots]
    simp only [VmState.getReg, SimdState4.vm]
    first | rfl | split <;> rename_i hv <;> rw [hv] <;> rfl

@[noinline] private def retire4 (s : SimdState4) (d : Reg)
    (dst : Vector UInt64 4) (cu : Vector Int64 4) (pc : Vector Nat 4) : SimdState4 :=
  { s with regs := fun r i => if d.toNat = r.val then dst.get i else s.regs r i
           cu := cu.get, pc := pc.get }

/-- Retire a common ALU instruction directly into the destination column.
    Neither the memory nor the other register columns need transposing. -/
def retire (s : SimdState4) (d : Reg) (v : Vec4U64) : SimdState4 :=
  retire4 s d (materialize (gammaMux4 s.active v (read4 s d)))
    (materialize (gammaMux4 s.active (fun i => s.cu i - 1) s.cu))
    (materialize (gammaMux4 s.active (fun i => s.pc i + 1) s.pc))

private theorem retire_active (s : SimdState4) (d : Reg) (v : Vec4U64) (i : Lane)
    (ha : s.active.getLsbD i.val = true) (hr : s.irregular i = none) :
    project (retire s d v) i =
      .cont { s.vm i with regs := write4 s d v i, pc := s.pc i + 1, cu := s.cu i - 1 } := by
  simp only [project, retire, retire4, SimdState4.vm, materialize_get, gammaMux4, ha, hr, write4,
    Option.getD_none, ↓reduceIte]

private theorem retire_frozen (s : SimdState4) (d : Reg) (v : Vec4U64) (i : Lane)
    (ha : s.active.getLsbD i.val = false) :
    project (retire s d v) i = project s i := by
  simp only [project, retire, retire4, SimdState4.vm, materialize_get, gammaMux4, ha, Bool.false_eq_true,
    ↓reduceIte]
  cases hr : s.irregular i with
  | some a => rfl
  | none =>
    have he : (fun r : Fin 11 => if d.toNat = r.val then read4 s d i else s.regs r i) =
        (fun r => s.regs r i) := by
      funext r
      split
      · rename_i e
        simp [read4, hr, e]
      · rfl
    rw [he]

private def joined (p : VerifiedProgram) (s : SimdState4) (op : AluOp) (d r : Reg)
    (vals : Vec4 (Option UInt64)) : Prop :=
  ∀ i : Lane, s.active.getLsbD i.val = true →
    ¬ s.cu i ≤ 0 ∧ ¬ s.pc i ≥ p.numSlots ∧ s.irregular i = none ∧
    p.insns[s.pc i]? = some (some (.alu64Reg op d r)) ∧ (vals i).isSome = true

private instance (p : VerifiedProgram) (s : SimdState4) (op : AluOp) (d r : Reg)
    (vals : Vec4 (Option UInt64)) : Decidable (joined p s op d r vals) := by
  unfold joined
  infer_instance

private def results (p : VerifiedProgram) (s : SimdState4) (op : AluOp) (d r : Reg) :=
  fun i => if s.active.getLsbD i.val then
    evalAlu64 p.version op false (read4 s d i) (read4 s r i) else none

private def common (p : VerifiedProgram) (s : SimdState4) : Option SimdState4 :=
  match p.insns[s.pc 0]? with
  | some (some (.alu64Reg op d r)) =>
    let vals := results p s op d r
    if joined p s op d r vals then some (retire s d (fun i => (vals i).getD 0)) else none
  | _ => none

private theorem common_lane (p : VerifiedProgram) (sys : SyscallHandler)
    (s t : SimdState4) (h : common p s = some t) (i : Lane) :
    project t i = gammaMux4 s.active (issue p sys s) (project s) i := by
  unfold common at h
  split at h <;> try contradiction
  rename_i op d r _
  dsimp only at h
  split at h <;> try contradiction
  rename_i hj
  cases h
  cases ha : s.active.getLsbD i.val with
  | false =>
    rw [retire_frozen _ _ _ _ ha]
    simp only [gammaMux4, ha, Bool.false_eq_true, ↓reduceIte]
  | true =>
    obtain ⟨hc,hp,hr,he,hv⟩ := hj i ha
    have hi : p.insns[s.pc i]! = some (.alu64Reg op d r) := by
      have hlt := Array.getElem?_eq_some_iff.mp he
      rw [getElem!_pos p.insns (s.pc i) hlt.choose]
      exact hlt.choose_spec
    rw [retire_active _ _ _ _ ha hr]
    simp only [results, ha, ↓reduceIte] at hv
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hv
    simp only [gammaMux4, ha, issue, hc, hp, hi, alu4, results, ↓reduceIte,
      write4_lane, hx]

/-- One predicated tick. Inactive lanes retain their precise halt record. -/
def stepSimdAluBlock4 (p : VerifiedProgram) (sys : SyscallHandler) (s : SimdState4) : SimdState4 :=
  match common p s with
  | some t => t
  | none => pack (gammaMux4 s.active (issue p sys s) (project s))

theorem step_lane (p : VerifiedProgram) (sys : SyscallHandler) (s : SimdState4) (i : Lane) :
    project (stepSimdAluBlock4 p sys s) i =
      match project s i with
      | .cont v => stepInsn p sys v
      | .halt c v => .halt c v := by
  have he : project (stepSimdAluBlock4 p sys s) i =
      gammaMux4 s.active (issue p sys s) (project s) i := by
    unfold stepSimdAluBlock4
    split
    · exact common_lane _ _ _ _ (by assumption) _
    · exact project_pack _ _
  rw [he]
  cases h : s.active.getLsbD i.val <;> simp only [gammaMux4, project, h, issue_lane, Bool.false_eq_true, ↓reduceIte]

def runSimd4 (p : VerifiedProgram) (sys : SyscallHandler) : Nat → SimdState4 → SimdState4
  | 0, s => pack (gammaMux4 s.active (fun i => .halt .outOfCompute (s.vm i)) (project s))
  | n+1, s => runSimd4 p sys n (stepSimdAluBlock4 p sys s)

theorem run_lane (p : VerifiedProgram) (sys : SyscallHandler) (n : Nat) (s : SimdState4) (i : Lane) :
    project (runSimd4 p sys n s) i =
      match project s i with
      | .cont v => runFuel p sys n v
      | .halt c v => .halt c v := by
  induction n generalizing s with
  | zero =>
    rw [runSimd4, project_pack]
    cases h : s.active.getLsbD i.val <;> simp only [gammaMux4, project, h, runFuel, Bool.false_eq_true, ↓reduceIte]
  | succ n ih =>
    rw [runSimd4, ih, step_lane]
    cases project s i with
    | halt => rfl
    | cont v => simp only [runFuel]; cases stepInsn p sys v <;> rfl

theorem lane_projection (p : VerifiedProgram) (sys : SyscallHandler) (n : Nat)
    (initial : Vec4 VmState) (i : Lane) :
    project (runSimd4 p sys n (pack fun j => .cont (initial j))) i =
      runFuel p sys n (initial i) := by
  rw [run_lane, project_pack]

#trjitt_verify_axioms step_lane
#trjitt_verify_axioms lane_projection
end Trjitt.SimdBatch
