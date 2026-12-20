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
