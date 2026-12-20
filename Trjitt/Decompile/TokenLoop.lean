import Trjitt.Decompile.Token2022Routes
import Trjitt.Decompile.TlvAlgebra
import Trjitt.Decompile.Multi3
import Trjitt.Decompile.HigherOrderCF
import Trjitt.Decompile.Generate
import Trjitt.Decompile.SymPlan
import Trjitt.Decompile.AutoLift

-- Version.v0 entry 54409, 1/367 static blocks, 5/1472 instructions, 5/66455 image slots, 1 segments, 1 cyclic components, 1 procedures
namespace «TokenLoop54409»
open Trjitt.Sbpf Trjitt.Decompile.AutoLift Trjitt.Decompile.HigherOrderCF
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

-- PC 54409, static successors [54409, 54414], cyclic true, join true, call or exit false
def rows_54409 : Block := [
  ⟨54409, 4294969095, none, some (Insn.alu64Imm (AluOp.add) 7 1)⟩,
  ⟨54410, 42949675303, none, some (Insn.alu64Imm (AluOp.mul) 9 10)⟩,
  ⟨54411, 37823, none, some (Insn.alu64Reg (AluOp.mov) 3 9)⟩,
  ⟨54412, 9087, none, some (Insn.alu64Reg (AluOp.rsh) 3 2)⟩,
  ⟨54413, 4294640405, none, some (Insn.jcc64Imm (JmpCond.eq) 3 (-5) 0)⟩]


def graph : Chart := (.leaf 54409 rows_54409)

abbrev ImageCert (elf : ByteArray) := Cert elf Version.v0 39404 graph
def checkElf (elf : ByteArray) := certify elf Version.v0 39404 graph
#trjitt_verify_axioms checkElf

def block_54409 (p : VerifiedProgram) (sys : SyscallHandler) (K : VmState → Prop) (Φ : Post) :=
  pre p sys K Φ rows_54409

theorem block_54409_wp {elf : ByteArray} (c : ImageCert elf) (sys : SyscallHandler)
    (K : VmState → Prop) (Φ : Post) (s : VmState)
    (h : block_54409 c.prog sys K Φ s) : WPK c.prog sys K Φ rows_54409.length s :=
  block_sound (text := c.image.text) (rs := rows_54409) c.blocks h

theorem block_54409_wpn {elf : ByteArray} (c : ImageCert elf) (sys : SyscallHandler)
    (K : VmState → Prop) (Φ : Post) (s : VmState) (fuel : Nat)
    (h : block_54409 c.prog sys K Φ s) (k : ∀ t, K t → WPn c.prog sys fuel Φ t) :
    WPn c.prog sys (rows_54409.length + fuel) Φ s := (block_54409_wp c sys K Φ s h).toWPn k

theorem arms_54413 (p : VerifiedProgram) (sys : SyscallHandler)
    (K : VmState → Prop) (Φ : Post) (s : VmState) :
    transition p sys (some (Insn.jcc64Imm (JmpCond.eq) 3 (-5) 0)) K Φ s ↔
    if s.cu ≤ 0 then Φ .outOfCompute s else
      (evalJcc64 JmpCond.eq (s.getReg 3) (sext32To64 (0)) = true → K { s with pc := jumpTargetPc s.pc (-5), cu := s.cu - 1 }) ∧
      (evalJcc64 JmpCond.eq (s.getReg 3) (sext32To64 (0)) = false → K { s with pc := s.pc + 1, cu := s.cu - 1 }) := Iff.rfl

def segment_54409 (p : VerifiedProgram) (sys : SyscallHandler) (K : VmState → Prop) (Φ : Post) :=
  walk p sys graph K Φ (fun pc => ([54409] : List Nat).contains pc) 1

theorem segment_54409_wp {elf : ByteArray} (c : ImageCert elf) (sys : SyscallHandler)
    (K : VmState → Prop) (Φ : Post) (s : VmState)
    (h : segment_54409 c.prog sys K Φ s) (k : ∀ t, K t → WP c.prog sys Φ t) :
    WP c.prog sys Φ s := walk_wp c.blocks h k


open Trjitt.Decompile
def loop_54409 : Region := ⟨[54409], [54409]⟩
def loop_54409_run (p : VerifiedProgram) := loop_54409.segment graph p
#trjitt_verify_axioms loop_54409_run
theorem loop_54409_wp {elf : ByteArray} (c : ImageCert elf) {sys : SyscallHandler} (B : Bank c.prog sys)
    (Φ : Post) (Inv : VmState → Prop) (s : VmState)
    (rank : VmState → Nat := fun u => u.cu.toInt.toNat)
    (body : cycle graph B loop_54409 Φ Inv rank) (hp : s.pc = 54409) (hi : Inv s) :
    WP c.prog sys Φ s := cycle_wp c.blocks body s (by rw [hp]; decide) hi
#trjitt_verify_axioms loop_54409_wp
def proc_54409 : Region := ⟨[54409], [54409]⟩
def proc_54409_summary {elf : ByteArray} (c : ImageCert elf) {sys : SyscallHandler} (B : Bank c.prog sys)
    {bound : Nat} {P : VmState → Prop} {Q : VmState → VmState → Prop} {I : VmState → Cont}
    (body : Procedure graph B proc_54409 54409 bound P Q I) :
    { S : Summary c.prog sys // S.entry = 54409 } := ⟨summarize c.blocks body, rfl⟩
#trjitt_verify_axioms proc_54409_summary
theorem whole_wp {elf : ByteArray} (c : ImageCert elf) {sys : SyscallHandler} (B : Bank c.prog sys)
    (Φ : Post) (Inv : VmState → Prop) (s : VmState)
    (rank : VmState → Nat := fun u => u.cu.toInt.toNat)
    (body : cycle graph B proc_54409 Φ Inv rank) (hp : s.pc = 54409) (hi : Inv s) :
    WP c.prog sys Φ s := cycle_wp c.blocks body s (by rw [hp]; decide) hi
#trjitt_verify_axioms whole_wp
def entry (p : VerifiedProgram) (sys : SyscallHandler) (K : VmState → Prop) (Φ : Post)
    (visits : Nat) := block_54409 p sys (walk p sys graph K Φ (fun _ => true) visits) Φ

theorem entry_wp {elf : ByteArray} (c : ImageCert elf) (sys : SyscallHandler)
    (K : VmState → Prop) (Φ : Post) (visits : Nat) (s : VmState)
    (h : entry c.prog sys K Φ visits s) (k : ∀ t, K t → WP c.prog sys Φ t) :
    WP c.prog sys Φ s :=
  (block_54409_wp c sys (walk c.prog sys graph K Φ (fun _ => true) visits) Φ s h).toWP (fun _ ht => walk_wp c.blocks ht k)
#trjitt_verify_axioms entry_wp

def proofs_0 : Array Claim := #[
  ⟨_, @block_54409_wp⟩,
  ⟨_, @block_54409_wpn⟩,
  ⟨_, @arms_54413⟩,
  ⟨_, @segment_54409_wp⟩]
def proofs := #[proofs_0]
#trjitt_verify_axioms proofs
end «TokenLoop54409»

namespace TokenLoop54409
open Trjitt.Sbpf Trjitt.Decompile Trjitt.Decompile.AutoLift Trjitt.Decompile.HigherOrderCF

#trjitt_verify_axioms block_54409_wp
#trjitt_verify_axioms block_54409_wpn
#trjitt_verify_axioms arms_54413
#trjitt_verify_axioms segment_54409_wp

theorem last_slot {elf : ByteArray} (c : ImageCert elf) : 54413 < c.prog.numSlots := by
  have h : rows_54409.all (Row.check c.image.text c.prog) := c.blocks
  simp only [rows_54409,List.all_cons,Bool.and_eq_true] at h
  exact (Row.fetch h.2.2.2.2.1).1

theorem tick (z : Int64) (hp : 0 < z.toInt) :
    ¬z ≤ 0 ∧ (z-1).toInt = z.toInt - 1 := by
  have := z.toInt_lt
  rw [Int64.le_iff_toInt_le, Int64.toInt_sub, show (1 : Int64).toInt = 1 from rfl,
    Int.bmod_eq_of_le (by omega) (by omega)]
  change (¬z.toInt ≤ 0) ∧ _
  omega

#trjitt_verify_axioms last_slot
#trjitt_verify_axioms tick

/-- On this slice, a zero multiplicand is a fixed point. Each back edge
increments r7 and charges exactly five units, including the taken jump.
This is an interior-PC theorem, with no claim of reachability from ELF entry. -/
def countState (base : VmState) (a : UInt64) (cu : Int64) : VmState :=
  { base with pc := 54409, regs := #[0,0,0,0,0,0,0,a,0,0,0], cu }

set_option maxHeartbeats 2400000 in
theorem count {elf : ByteArray} (c : ImageCert elf) (sys : SyscallHandler)
    (base : VmState) (a : UInt64) (n : Nat) (cu : Int64) (enough : cu.toInt = 5 * (n : Int)) :
    WP c.prog sys (fun code t => code = .outOfCompute ∧ t.pc = 54409 ∧ t.cu.toInt = 0 ∧
      t.getReg 7 = a + n.toUInt64 ∧ t.frames = base.frames ∧ t.mem = base.mem)
      (countState base a cu) := by
  let Inv := fun s => ∃ (k : Nat) (v : UInt64) (u : Int64),
    s = countState base v u ∧ u.toInt = 5 * (k : Int) ∧ v + k.toUInt64 = a + n.toUInt64
  have last := last_slot c
  refine loop_54409_wp c (sys := sys) (fun _ => none) _ Inv _ (fun s => s.cu.toInt.toNat)
    ?_ rfl ⟨n,a,cu,rfl,enough,rfl⟩
  rintro s _ ⟨k,v,u,rfl,hcu,ha⟩
  cases k with
  | zero =>
    have hz : u ≤ 0 := Int64.le_iff_toInt_le.mpr (by change u.toInt ≤ 0; omega)
    simp only [visit, graph, Chart.find, countState, rows_54409, loop_54409, List.length,
      chunk, direct, transition, lower, hz, ↓reduceIte, beq_self_eq_true]
    simp only [true_and, and_true]
    exact ⟨by omega, show v = _ by simpa using ha⟩
  | succ k =>
    obtain ⟨h0,e0⟩ := tick u (by omega)
    obtain ⟨h1,e1⟩ := tick (u-1) (by omega)
    obtain ⟨h2,e2⟩ := tick (u-1-1) (by omega)
    obtain ⟨h3,e3⟩ := tick (u-1-1-1) (by omega)
    obtain ⟨h4,e4⟩ := tick (u-1-1-1-1) (by omega)
    have a0 : ¬54409 ≥ c.prog.numSlots := by omega
    have a1 : ¬54410 ≥ c.prog.numSlots := by omega
    have a2 : ¬54411 ≥ c.prog.numSlots := by omega
    have a3 : ¬54412 ≥ c.prog.numSlots := by omega
    simp only [visit, graph, Chart.find, countState, rows_54409, loop_54409, List.length,
      chunk, direct, transition, branch, lower, h0,h1,h2,h3,h4,a0,a1,a2,a3,
      ↓reduceIte, beq_self_eq_true, VmState.setReg, evalAlu64, Insn.slots, Nat.reduceAdd,
      true_and]
    refine ⟨fun _ => ?_, fun h => False.elim ?_⟩
    case refine_2 =>
      simp [evalJcc64, VmState.getReg, Array.set!, sext32To64] at h
      exact h rfl
    simp only [show jumpTargetPc 54413 (-5) = 54409 from rfl,
      List.contains_cons, List.mem_singleton, beq_self_eq_true, Bool.true_or, ↓reduceIte]
    refine ⟨?_,k,v+1,u-1-1-1-1-1,?_,by omega,?_⟩
    · change (u-1-1-1-1-1).toInt.toNat < u.toInt.toNat
      omega
    · simp [countState, VmState.getReg, Array.set!, sext32To64]
      <;> rfl
    · rw [← ha]
      change v + 1 + UInt64.ofNat k = v + UInt64.ofNat (k+1)
      rw [UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_comm 1]
      <;> rfl

#trjitt_verify_axioms count

/-- Stopping the generated segment at any intermediate instruction
and resuming with the residual fuel gives the same count. -/
theorem resume_count {elf : ByteArray} (c : ImageCert elf) (sys : SyscallHandler)
    (base : VmState) (a : UInt64) (n : Nat) (cu : Int64) (enough : cu.toInt = 5 * (n : Int)) :
    ∃ (k : Nat) (t : VmState), t.getReg 7 = a + n.toUInt64 ∧ ∀ fuel, k ≤ fuel → ∀ stop,
      ((loop_54409_run c.prog).run sys stop fuel (countState base a cu)).resume c.prog sys =
        .halt .outOfCompute t := by
  obtain ⟨k,code,t,⟨rfl,_,_,reg,_,_⟩,run⟩ :=
    Region.resume (reg := loop_54409) (g := graph) (count c sys base a n cu enough)
  exact ⟨k,t,reg,run⟩

#trjitt_verify_axioms resume_count
/-- Each iteration multiplies by ten, extracts the high bits, and
increments r7. A zero high part causes the jump back to PC 54409. -/
def high (shift x : UInt64) := (x*10) >>> (shift &&& 63)

def backEdges (shift : UInt64) : Nat → UInt64 → Prop
  | 0, x => high shift x ≠ 0
  | k+1, x => high shift x = 0 ∧ backEdges shift k (x*10)

def digitState (base : VmState) (shift x a : UInt64) (u : Int64) : VmState :=
  { base with pc := 54409, regs := #[0,0,shift,0,0,0,0,a,0,x,0], cu := u }

theorem three_back_edges : backEdges 10 3 1 := by
  simp only [backEdges]
  decide +kernel

set_option maxHeartbeats 2400000 in
/-- The fall-through continuation sees the final counter and exact
remaining CU. The number of trips comes from the data, with no unrolling
limit. The memory and caller stack of the interior state are arbitrary. -/
theorem exit_after {elf : ByteArray} (c : ImageCert elf) (sys : SyscallHandler)
    (base : VmState) (shift x a : UInt64) (n : Nat) (cu : Int64)
    (steps : backEdges shift n x) (enough : 5 * ((n : Int)+1) ≤ cu.toInt) (Φ : Post)
    (exit : ∀ t : VmState, t.pc = 54414 → t.frames = base.frames → t.mem = base.mem →
      t.cu.toInt = cu.toInt - 5 * ((n : Int)+1) → t.getReg 7 = a + n.toUInt64 + 1 →
      t.getReg 3 ≠ 0 → WP c.prog sys Φ t) :
    WP c.prog sys Φ (digitState base shift x a cu) := by
  let Inv := fun s => ∃ (k : Nat) (y v : UInt64) (u : Int64),
    s = digitState base shift y v u ∧ backEdges shift k y ∧
    u.toInt - 5 * ((k : Int)+1) = cu.toInt - 5 * ((n : Int)+1) ∧
    v + k.toUInt64 = a + n.toUInt64
  refine loop_54409_wp c (sys := sys) (fun _ => none) Φ Inv _ (fun s => s.cu.toInt.toNat)
    ?_ rfl ⟨n,x,a,cu,rfl,steps,rfl,rfl⟩
  rintro s _ ⟨k,y,v,u,rfl,hy,hcu,ha⟩
  have last := last_slot c
  obtain ⟨h0,e0⟩ := tick u (by omega)
  obtain ⟨h1,e1⟩ := tick (u-1) (by omega)
  obtain ⟨h2,e2⟩ := tick (u-1-1) (by omega)
  obtain ⟨h3,e3⟩ := tick (u-1-1-1) (by omega)
  obtain ⟨h4,e4⟩ := tick (u-1-1-1-1) (by omega)
  have a0 : ¬54409 ≥ c.prog.numSlots := by omega
  have a1 : ¬54410 ≥ c.prog.numSlots := by omega
  have a2 : ¬54411 ≥ c.prog.numSlots := by omega
  have a3 : ¬54412 ≥ c.prog.numSlots := by omega
  simp only [visit, graph, Chart.find, digitState, rows_54409, loop_54409, List.length,
    chunk, direct, transition, branch, lower, h0,h1,h2,h3,h4,a0,a1,a2,a3,
    ↓reduceIte, beq_self_eq_true, VmState.setReg, evalAlu64, Insn.slots, Nat.reduceAdd,
    show sext32To64 1 = 1 from rfl, show sext32To64 10 = 10 from rfl,
    show sext32To64 0 = 0 from rfl, true_and]
  constructor
  · intro test
    have hz : high shift y = 0 := by
      simpa [evalJcc64,VmState.getReg,Array.set!,high] using test
    cases k with
    | zero => exact False.elim (hy hz)
    | succ k =>
      simp only [show jumpTargetPc 54413 (-5) = 54409 from rfl, List.contains_cons,
        List.mem_singleton, beq_self_eq_true, Bool.true_or, ↓reduceIte]
      refine ⟨?_,k,y*10,v+1,u-1-1-1-1-1,?_,hy.2,by omega,?_⟩
      · change (u-1-1-1-1-1).toInt.toNat < u.toInt.toNat
        omega
      · unfold high at hz
        simp [digitState,VmState.getReg,Array.set!,hz]
        <;> rfl
      · rw [← ha]
        change v + 1 + UInt64.ofNat k = v + UInt64.ofNat (k+1)
        rw [UInt64.ofNat_add,UInt64.add_assoc,UInt64.add_comm 1]
        <;> rfl
  · intro test
    have hn : high shift y ≠ 0 := by
      simpa [evalJcc64,VmState.getReg,Array.set!,high] using test
    cases k with
    | succ k => exact False.elim (hn hy.1)
    | zero =>
      simp only [List.contains_cons,List.contains_nil,
        show (54414 == 54409) = false from rfl, Bool.false_or,Bool.not_false,Bool.true_or,
        List.mem_singleton,show (54414 = 54409) = False by decide, ↓reduceIte]
      refine exit _ rfl rfl rfl ?_ ?_ ?_
      · change (u-1-1-1-1-1).toInt = _
        omega
      · simp [VmState.getReg,Array.set!,← ha]
      · simpa [VmState.getReg,Array.set!,high] using hn

#trjitt_verify_axioms three_back_edges
#trjitt_verify_axioms exit_after

end TokenLoop54409

/-! The radix loop above does not access TLVs. The destination's type-2
search is a different loop, with a call to the saturating header parser. -/
namespace Trjitt.Decompile.Token2022FullSpec.Scan
open Sbpf MemFrame Summary TlvAlgebra
set_option maxHeartbeats 260000
set_option maxRecDepth 32000
variable {elf : ByteArray} {p : VerifiedProgram} {sys : SyscallHandler}
  {s : VmState} {pc k : Nat} {R : Regs} {m : GuestMem}

def table : List (Nat × Insn) := [
  (3680, .jcc64Reg .ge 2 7 36),
  (3681, .alu64Reg .mov 1 10),
  (3682, .alu64Imm .add 1 (-24)),
  (3683, .callImm 46586),
  (3684, .ldx .b8 2 10 (-8)),
  (3685, .jcc64Reg .lt 7 2 31),
  (3686, .ldx .b8 3 10 (-16)),
  (3687, .ldx .b8 1 10 (-24)),
  (3688, .jcc64Reg .lt 3 1 47),
  (3689, .jcc64Reg .gt 3 7 50),
  (3690, .alu64Reg .mov 4 3),
  (3691, .alu64Reg .sub 4 1),
  (3692, .jcc64Imm .ne 4 24 2),
  (3693, .alu64Reg .mov 4 9),
  (3694, .alu64Reg .add 4 1),
  (3695, .ldx .b2 1 4 0),
  (3696, .jcc64Imm .eq 1 24 0),
  (3697, .jcc64Imm .eq 1 24 2),
  (3698, .jcc64Reg .lt 2 3 46),
  (3699, .alu64Reg .mov 1 2),
  (3700, .alu64Reg .sub 1 3),
  (3701, .jcc64Imm .ne 1 28 2),
  (3702, .alu64Reg .mov 1 9),
  (3703, .alu64Reg .add 1 3),
  (3704, .ldx .b2 3 1 0),
  (3705, .alu64Reg .mov 1 2),
  (3706, .alu64Reg .add 1 3),
  (3707, .alu64Imm .mov 3 1),
  (3708, .jcc64Reg .ge 1 2 3),
  (3712, .alu64Imm .mov 3 0),
  (3713, .alu64Imm .mov 2 (-1)),
  (3714, .jcc64Imm .ne 3 (-35) 0),
  (3715, .alu64Reg .mov 2 1),
  (3716, .ja (-37)),
  (46586, .alu64Reg .mov 0 2),
  (46587, .alu64Imm .add 0 (2)),
  (46588, .alu64Imm .mov 3 (1)),
  (46589, .alu64Imm .mov 6 (1)),
  (46590, .jcc64Reg .ge 0 2 (12)),
  (46598, .alu64Reg .mov 5 0),
  (46599, .stx .b8 1 2 (0)),
  (46600, .stx .b8 1 5 (16)),
  (46601, .stx .b8 1 4 (8)),
  (46602, .exit),
  (46603, .alu64Imm .mov 6 (0)),
  (46604, .alu64Imm .mov 5 (-1)),
  (46605, .alu64Imm .mov 4 (-1)),
  (46606, .jcc64Imm .ne 6 (-13) (0)),
  (46607, .alu64Reg .mov 4 0),
  (46608, .alu64Reg .mov 0 2),
  (46609, .alu64Imm .add 0 (4)),
  (46610, .jcc64Reg .lt 0 2 (-14)),
  (46611, .alu64Imm .mov 3 (0)),
  (46612, .jcc64Imm .eq 3 (-15) (0))]

def Code (p : VerifiedProgram) := ∀ pc op, List.lookup pc table = some op → Fetch p pc op

theorem code (c : Cert elf) : Code c.prog := by
  have ok : table.all (fun x => decide
      (Sym.Code.fetch (Token2022Static.codeTable ++ extra) x.1 = some x.2)) = true := by
    decide +kernel
  intro pc op h
  exact fetchRows c.rows (of_decide_eq_true (List.all_eq_true.mp ok (pc,op) (Multi3.lookup_mem h)))

private theorem brI {c : JmpCond} {d : Reg} {off : Int16} {v : Int32} {t : Bool}
    (hf : Fetch p pc (.jcc64Imm c d off v)) (hl : ¬(s.cu - Int64.ofInt k) ≤ 0)
    (ht : evalJcc64 c (R.get d.toNat) (sext32To64 v) = t) :
    stepInsn p sys (St s pc k R m) =
      .cont (St s (if t then jumpTargetPc pc off else pc+1) (k+1) R m) := by
  unfold St
  rw [stepInsn, ite_eq_right hl, ite_eq_right (Nat.not_le.mpr hf.1), hf.2]
  simp only [VmState.getReg, Regs.arr_get, ht, tick, Insn.slots]

private theorem brR {c : JmpCond} {d a : Reg} {off : Int16} {t : Bool}
    (hf : Fetch p pc (.jcc64Reg c d a off)) (hl : ¬(s.cu - Int64.ofInt k) ≤ 0)
    (ht : evalJcc64 c (R.get d.toNat) (R.get a.toNat) = t) :
    stepInsn p sys (St s pc k R m) =
      .cont (St s (if t then jumpTargetPc pc off else pc+1) (k+1) R m) := by
  rw [Summary.branchR hf hl,ht]

private theorem go {off : Int16} (hf : Fetch p pc (.ja off))
    (hl : ¬(s.cu - Int64.ofInt k) ≤ 0) :
    stepInsn p sys (St s pc k R m) = .cont (St s (jumpTargetPc pc off) (k+1) R m) := by
  unfold St
  rw [stepInsn, ite_eq_right hl, ite_eq_right (Nat.not_le.mpr hf.1), hf.2]
  simp only [tick]

local macro "opStep" hp:ident hb:ident : tactic => `(tactic| ((first
  | refine Runs.step (Summary.aluR ($hp _ _ rfl) (live $hb (by decide)) rfl) ?_
  | refine Runs.step (Summary.aluI ($hp _ _ rfl) (live $hb (by decide)) rfl) ?_) <;> try regs_norm))

def ptr (i : Nat) := base + i.toUInt64

/-- The three scratch cells end at the caller's frame pointer. -/
structure Memory (p : VerifiedProgram) (b : ByteArray) (limit : Nat) (sp : UInt64)
    (m : GuestMem) : Prop where
  ext : m.extRegions = #[]
  range : 24 ≤ sp.toNat ∧ sp.toNat ≤ base.toNat
  slots : ∀ j : UInt64, j = 0 ∨ j = 8 ∨ j = 16 → Writable p.cfg m (sp-24+j) 8
  bytes : ∀ i, i+2 ≤ limit → m.loadWithCfg p.cfg .b2 (ptr i) = some (readU16LE b i).toUInt64
  fits : base.toNat + limit < 2^64

variable {b : ByteArray} {limit start i : Nat} {sp : UInt64}

private theorem Memory.write {j v : UInt64} {m' : GuestMem}
    (h : Memory p b limit sp m) (hj : j = 0 ∨ j = 8 ∨ j = 16)
    (hw : m.storeWithCfg p.cfg .b8 (sp-24+j) v = some m') : Memory p b limit sp m' where
  ext := (store_layout h.ext hw).2
  range := h.range
  slots := fun a ha => Writable.store h.ext hw (h.slots a ha)
  fits := h.fits
  bytes := by
    intro a ha
    rw [load_store_apart h.ext hw, h.bytes a ha]
    left
    have ra := h.range
    have ft := h.fits
    simp [base] at ra ft
    change (sp-24+j).toNat + 8 ≤ (base + a.toUInt64).toNat
    rw [UInt64.toNat_add,UInt64.toNat_add,UInt64.toNat_sub_of_le _ _ (by simp [UInt64.le_iff_toNat_le]; omega)]
    rcases hj with rfl|rfl|rfl <;> simp [base,Nat.toUInt64,UInt64.toNat_ofNat'] <;> omega

private def frame (R : Regs) : CallFrame := ⟨R.r6,R.r7,R.r8,R.r9,R.r10,3684⟩

private theorem parser (hp : Code p) (hb : Budget s 23)
    (h : Memory p b limit R.r10 m) (hi : R.r2.toNat + 4 < 2^64)
    (arg : R.r1 = R.r10-24) (depth : s.frames.size + 1 < p.cfg.maxCallDepth) :
    Runs p sys (St s 3683 2 R m) fun n t => n = 21 ∧
      ∃ m', Memory p b limit R.r10 m' ∧
        m'.loadWithCfg p.cfg .b8 (ea R.r10 (-24)) = some R.r2 ∧
        m'.loadWithCfg p.cfg .b8 (ea R.r10 (-16)) = some (R.r2+2) ∧
        m'.loadWithCfg p.cfg .b8 (ea R.r10 (-8)) = some (R.r2+4) ∧
        t = St s 3684 23 {R with r0 := R.r2+4, r3 := 0, r4 := R.r2+2, r5 := R.r2+4} m' := by
  have target := hp 46586 (.alu64Reg .mov 0 2) rfl
  have ok : CallOk p (St s 3683 2 R m) 46586 :=
    ⟨⟨target.1,by rw [target.2]; rfl⟩,depth⟩
  let u := {s with frames := s.frames.push (frame R)}
  have bu : Budget u 23 := hb
  have call : stepInsn p sys (St s 3683 2 R m) = .cont
      (St u 46586 3 { R with r10 := R.r10 + callFrameBump p.version p.cfg } m) := by
    rw [step_call (c := St s 3683 2 R m) (hp 3683 (.callImm 46586) rfl) (live (k := 2) hb (by decide)) ok]
    simp only [enterCall,St,VmState.getReg,Regs.arr_get,Regs.arr_set,tick,u,frame]
    rfl
  refine Runs.step call ?_
  iterate 4 opStep hp bu
  have g2 : evalJcc64 .ge (R.r2+2) R.r2 = true := by
    simp only [evalJcc64,decide_eq_true_eq,ge_iff_le,UInt64.le_iff_toNat_le,UInt64.toNat_add]
    simp
    omega
  refine Runs.step (brR (hp _ _ rfl) (live bu (by decide)) g2) ?_
  iterate 3 opStep hp bu
  refine Runs.step (brI (hp _ _ rfl) (live bu (by decide)) (t := false) rfl) ?_
  iterate 3 opStep hp bu
  have g4 : evalJcc64 .lt (R.r2+4) R.r2 = false := by
    simp only [evalJcc64,decide_eq_false_iff_not,UInt64.lt_iff_toNat_lt,UInt64.toNat_add]
    simp
    omega
  refine Runs.step (brR (hp _ _ rfl) (live bu (by decide)) g4) ?_
  opStep hp bu
  refine Runs.step (brI (hp _ _ rfl) (live bu (by decide)) (t := true) rfl) ?_
  opStep hp bu
  obtain ⟨m1,w1⟩ := store_some (w := .b8) R.r2 (h.slots 0 (.inl rfl))
  have h1 := h.write (.inl rfl) w1
  obtain ⟨m2,w2⟩ := store_some (w := .b8) (R.r2+4) (h1.slots 16 (.inr (.inr rfl)))
  have h2 := h1.write (.inr (.inr rfl)) w2
  obtain ⟨m3,w3⟩ := store_some (w := .b8) (R.r2+2) (h2.slots 8 (.inr (.inl rfl)))
  have h3 := h2.write (.inr (.inl rfl)) w3
  refine Runs.step (Summary.store (hp _ _ rfl) (live bu (by decide)) (by rw [← arg] at w1; exact w1)) ?_
  refine Runs.step (Summary.store (hp _ _ rfl) (live bu (by decide)) (by rw [← arg] at w2; exact w2)) ?_
  refine Runs.step (Summary.store (hp _ _ rfl) (live bu (by decide)) (by rw [← arg] at w3; exact w3)) ?_
  refine Runs.step (Summary.exit (hp _ _ rfl) (live bu (by decide)) (by simp [u])) ?_
  refine Runs.done ⟨rfl,m3,h3,?_,?_,?_,?_⟩
  · change m3.loadWithCfg p.cfg .b8 (R.r10 + sext32To64 (-24)) = _
    rw [show R.r10 + sext32To64 (-24) = R.r10-24+0 by rw [UInt64.add_zero,UInt64.sub_eq_add_neg]; rfl,
      load_store_apart h2.ext w3,load_store_apart h1.ext w2,
      Ir.guestMem_loadWithCfg_storeWithCfg_b8_self _ _ _ _ _ w1]
    all_goals have := h.range; unfold Apart; simp [UInt64.toNat_add,UInt64.toNat_sub]; omega
  · rw [show ea R.r10 (-16) = R.r10-24+8 by rw [UInt64.sub_eq_add_neg,UInt64.add_assoc]; rfl,
      Ir.guestMem_loadWithCfg_storeWithCfg_b8_self _ _ _ _ _ w3]
  · rw [show ea R.r10 (-8) = R.r10-24+16 by rw [UInt64.sub_eq_add_neg,UInt64.add_assoc]; rfl,
      load_store_apart h2.ext w3, Ir.guestMem_loadWithCfg_storeWithCfg_b8_self _ _ _ _ _ w2]
    have := h.range
    unfold Apart
    simp [UInt64.toNat_add,UInt64.toNat_sub]
    omega
  · simp only [leave,u,Array.back!_push,Array.pop_push,St,frame]
    rfl

structure At (p : VerifiedProgram) (b : ByteArray) (start limit i : Nat)
    (s : VmState) : Prop where
  pc : s.pc = 3681
  size : s.regs.size = 11
  index : start + (s.getReg 2).toNat = i
  len : start + (s.getReg 7).toNat = limit
  input : s.getReg 9 = ptr start
  mem : Memory p b limit (s.getReg 10) s.mem
  depth : s.frames.size + 1 < p.cfg.maxCallDepth

private theorem addr {x : UInt64} (h : start + x.toNat = i) :
    ea (ptr start + x) 0 = ptr i := by
  subst i
  unfold ptr
  rw [Multi3.ea_0]
  change _ = base + UInt64.ofNat _
  rw [UInt64.ofNat_add,UInt64.ofNat_toNat,UInt64.add_assoc]

private theorem iteration (hp : Code p) (h : At p b start limit i s)
    (hfit : i+4+(readU16LE b (i+2)).toNat ≤ limit) (more : readU16LE b i ≠ 2 → i+4+(readU16LE b (i+2)).toNat < limit)
    (nz : readU16LE b i ≠ 0) (hb : Budget s (if readU16LE b i = 2 then 37 else 54)) :
    Runs p sys s fun n t => t.frames = s.frames ∧ t.cu.toInt = s.cu.toInt - n ∧
      if readU16LE b i = 2 then n = 37 ∧ t.pc = 3722 ∧ t.getReg 4 = ptr i
      else n = 54 ∧ At p b start limit (i+4+(readU16LE b (i+2)).toNat) t := by
  let r := Regs.ofArray s.regs
  have eq : St s 3681 0 r s.mem = s := by
    unfold St r
    rw [Regs.ofArray_arr h.size,← h.pc]
    simp
  have hi : start + r.r2.toNat = i := h.index
  have hl : start + r.r7.toNat = limit := h.len
  have inp : r.r9 = ptr start := h.input
  have hm : Memory p b limit r.r10 s.mem := h.mem
  have bound := hm.fits
  have bu : Budget s 37 := by unfold Budget at *; split at hb <;> omega
  have bp : Budget s 23 := by unfold Budget at *; omega
  conv => arg 3; rw [← eq]
  iterate 2 opStep hp bu
  have hr := parser (sys := sys) (R := {r with r1 := r.r10-24}) hp bp hm
    (show r.r2.toNat+4 < 2^64 by omega) rfl h.depth
  obtain ⟨_,_,hr,rfl,m',hm',l1,l2,l4,rfl⟩ := hr
  rw [UInt64.sub_eq_add_neg] at hr
  refine Runs.seq hr ?_
  dsimp only at l1 l2 l4 hm'
  refine Runs.step (Summary.load (hp _ _ rfl) (live bu (by decide)) l4) ?_
  have e4 : (r.r2+4).toNat = r.r2.toNat+4 := by rw [UInt64.toNat_add]; simp; omega
  have e2 : (r.r2+2).toNat = r.r2.toNat+2 := by rw [UInt64.toNat_add]; simp; omega
  have a : evalJcc64 .lt r.r7 (r.r2+4) = false := by
    simp [evalJcc64,UInt64.lt_iff_toNat_lt,e4]; omega
  refine Runs.step (brR (hp _ _ rfl) (live bu (by decide)) a) ?_
  refine Runs.step (Summary.load (hp _ _ rfl) (live bu (by decide)) l2) ?_
  refine Runs.step (Summary.load (hp _ _ rfl) (live bu (by decide)) l1) ?_
  have a : evalJcc64 .lt (r.r2+2) r.r2 = false := by
    simp [evalJcc64,UInt64.lt_iff_toNat_lt,e2]
  refine Runs.step (brR (hp _ _ rfl) (live bu (by decide)) a) ?_
  have a : evalJcc64 .gt (r.r2+2) r.r7 = false := by
    simp [evalJcc64,UInt64.lt_iff_toNat_lt,e2]; omega
  refine Runs.step (brR (hp _ _ rfl) (live bu (by decide)) a) ?_
  iterate 2 opStep hp bu
  have a : evalJcc64 .ne (r.r2+2-r.r2) 2 = false := by
    rw [UInt64.add_comm,UInt64.add_sub_cancel]; rfl
  refine Runs.step (brI (hp _ _ rfl) (live bu (by decide)) a) ?_
  iterate 2 opStep hp bu
  have ltag := hm'.bytes i (by omega)
  rw [← addr hi,← inp] at ltag
  refine Runs.step (Summary.load (hp _ _ rfl) (live bu (by decide)) ltag) ?_
  have a : evalJcc64 .eq (readU16LE b i).toUInt64 0 = false := by
    simp [evalJcc64]
    intro e
    exact nz (UInt16.toNat_inj.mp (by simpa using congrArg UInt64.toNat e))
  refine Runs.step (brI (hp _ _ rfl) (live bu (by decide)) a) ?_
  by_cases hit : readU16LE b i = 2
  · have a : evalJcc64 .eq (readU16LE b i).toUInt64 2 = true := by rw [hit]; rfl
    refine Runs.step (brI (hp _ _ rfl) (live bu (by decide)) a) ?_
    simp only [ite_eq_left hit]
    refine Runs.done ⟨rfl,spent bu (by decide),rfl,rfl,?_⟩
    change r.r9 + r.r2 = ptr i
    rw [inp,← addr hi,Multi3.ea_0]
  · rw [ite_eq_right hit] at hb
    have := more hit
    have a : evalJcc64 .eq (readU16LE b i).toUInt64 2 = false := by
      simp [evalJcc64]
      intro e
      exact hit (UInt16.toNat_inj.mp (by simpa using congrArg UInt64.toNat e))
    refine Runs.step (brI (hp _ _ rfl) (live hb (by decide)) a) ?_
    have a : evalJcc64 .lt (r.r2+4) (r.r2+2) = false := by
      simp [evalJcc64,UInt64.lt_iff_toNat_lt,e2,e4]
    refine Runs.step (brR (hp _ _ rfl) (live hb (by decide)) a) ?_
    iterate 2 opStep hp hb
    have a : evalJcc64 .ne (r.r2+4-(r.r2+2)) 2 = false := by
      rw [show r.r2 + 4 = 2 + (r.r2 + 2) by rw [UInt64.add_comm 2,UInt64.add_assoc]; rfl,
        UInt64.add_sub_cancel]; rfl
    refine Runs.step (brI (hp _ _ rfl) (live hb (by decide)) a) ?_
    iterate 2 opStep hp hb
    have llen := hm'.bytes (i+2) (by omega)
    rw [← addr (x := r.r2+2) (start := start) (i := i+2) (by omega),← inp] at llen
    refine Runs.step (Summary.load (hp _ _ rfl) (live hb (by decide)) llen) ?_
    iterate 3 opStep hp hb
    let x := r.r2+4+(readU16LE b (i+2)).toUInt64
    have hx : x.toNat = r.r2.toNat+4+(readU16LE b (i+2)).toNat := by
      unfold x
      rw [UInt64.toNat_add,e4]
      simp; omega
    have a : evalJcc64 .ge x (r.r2+4) = true := by
      simp [evalJcc64,UInt64.le_iff_toNat_le,hx,e4]
    refine Runs.step (brR (hp _ _ rfl) (live hb (by decide)) a) ?_
    iterate 2 opStep hp hb
    refine Runs.step (brI (hp _ _ rfl) (live hb (by decide)) (t := false) rfl) ?_
    opStep hp hb
    refine Runs.step (go (hp _ _ rfl) (live hb (by decide))) ?_
    have a : evalJcc64 .ge x r.r7 = false := by
      simp [evalJcc64,UInt64.le_iff_toNat_le,hx]; omega
    refine Runs.step (brR (hp _ _ rfl) (live hb (by decide)) a) ?_
    simp only [ite_eq_right hit]
    refine Runs.done ⟨rfl,spent hb (by decide),rfl,rfl,rfl,?_,hl,inp,hm',h.depth⟩
    change start + x.toNat = _
    omega

def cost (n : Nat) := 54*n + 37

private theorem room {pre rest : List TlvSpan} {fee : TlvSpan}
    (well : TlvRegion b limit i (pre ++ fee :: rest)) : i < limit := by
  cases pre <;> cases well <;> omega

theorem lookup (hp : Code p) (h : At p b start limit i s)
    (exts : List TlvRecord) {pre rest : List TlvSpan} {fee : TlvSpan}
    (well : TlvRegion b limit i (pre ++ fee :: rest))
    (records : pre.map TlvSpan.toRecord = exts)
    (skip : ∀ e ∈ exts, e.ty ≠ 2) (tag : fee.ty = 2) (len : fee.len = 8)
    (hb : Budget s (cost exts.length)) :
    ∃ t, Reaches p sys s (cost exts.length) t ∧ t.pc = 3722 ∧
      t.getReg 4 = ptr fee.off ∧ t.frames = s.frames ∧
      t.cu.toInt = s.cu.toInt - cost exts.length := by
  subst exts
  rw [List.length_map] at hb ⊢
  induction pre generalizing i s with
  | nil =>
    cases well with
    | cons _ nz fit _ =>
      change readU16LE b i = 2 at tag
      have bud : Budget s (if readU16LE b i = 2 then 37 else 54) := by rw [ite_eq_left tag]; exact hb
      obtain ⟨n,t,run,fr,cu,post⟩ := iteration (sys := sys) hp h fit
        (fun ne => (ne tag).elim) nz bud
      rw [ite_eq_left tag] at post
      obtain ⟨rfl,pc,pt⟩ := post
      exact ⟨t,run,pc,pt,fr,cu⟩
  | cons a pre ih =>
    cases well with
    | cons _ nz fit tail =>
      have ne : readU16LE b i ≠ 2 := skip _ (List.mem_cons_self)
      have bud : Budget s (if readU16LE b i = 2 then 37 else 54) := by
        rw [ite_eq_right ne]
        simp only [Budget,cost,List.length_cons] at hb ⊢
        omega
      obtain ⟨n,t,run,fr,cu,post⟩ := iteration (sys := sys) hp h fit (fun _ => room tail) nz bud
      rw [ite_eq_right ne] at post
      obtain ⟨rfl,ht⟩ := post
      have add : cost (pre.length+1) = 54 + cost pre.length := by unfold cost; omega
      rw [List.length_cons,add] at hb ⊢
      obtain ⟨u,restRun,pc,pt,fr',cu'⟩ := ih ht tail
        (fun e he => skip e (List.mem_cons_of_mem _ he))
        (by unfold Budget at hb ⊢; omega)
      exact ⟨u,run.trans restRun,pc,pt,fr'.trans fr,by omega⟩

#trjitt_verify_axioms code
#trjitt_verify_axioms lookup
end Trjitt.Decompile.Token2022FullSpec.Scan
