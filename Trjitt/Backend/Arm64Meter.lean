/- SPDX-License-Identifier: Apache-2.0 -/
import Trjitt.Backend.Arm64EmitCore
import Trjitt.Backend.MachPlanBounds
import Trjitt.Backend.X64DirectPro
import Trjitt.Backend.X64MeterCheck

/-!
# Spanning-tree metering for ARM64

The shared checker sees only packed IR, headers and a direct-callee predicate.
Labels have xCu = guest CU + phi. Just after the header the debit is paid,
and a local successor has phi = cost - paid. Indirect arrivals carry exact CU
and use a separate entry adding phi. No assumption about the planner is needed.

At a test, split the charge if the guest could fault before paying it. SUBS
takes only the safe part, B.LT goes to an island-local OOC target, and the
fallthrough pays the balance. Even a zero test charge must set NZCV.
-/

set_option autoImplicit false

namespace Trjitt.Backend.Arm64Meter

open Trjitt.Ir Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Emit.Arm64Encoder
open Arm64Emit Arm64IsaLemmas X64Emit.Meter X64MeterCheck

def headers (p : MachPlan) : Array ColdOocBlockDesc := p.blocks.map X64Stream.header

def flags (ir : PackedIrProg) : ByteArray :=
  X64DirectPro.collectDirectCallees ir ir.numSlots (zeroByteArray ir.numSlots)

def callee (ir : PackedIrProg) (pc : Nat) : Bool :=
  let entries := flags ir
  decide (pc < entries.size) && (entries[pc]! == 1)

def plan (ir : PackedIrProg) (p : MachPlan) : Array At :=
  -- Close over the array. Passing a partially applied callee can rescan the IR at each lookup.
  let entries := flags ir
  checked ir (headers p) fun pc => decide (pc < entries.size) && (entries[pc]! == 1)

theorem header_eq {p : MachPlan} {i : Nat} (hi : i < p.blocks.size) :
    (headers p)[i]! = X64Stream.header p.blocks[i]! := by
  unfold headers
  rw [getElem!_pos _ i (by simp [hi]), Array.getElem_map, getElem!_pos _ i hi]

theorem callee_of_call {ir : PackedIrProg} {pc : Nat} {t : UInt32}
    (hp : pc < ir.numSlots) (op : ir.getSlot pc = .callImm t)
    (ht : t.toNat < ir.numSlots) (hne : (ir.getSlot t.toNat == .empty) = false) :
    callee ir t.toNat = true := by
  let a := zeroByteArray ir.numSlots
  have h := X64DirectPro.collectDirectCallees_mem ir ir.numSlots a hp op
    (by rw [zeroByteArray_size]; exact ht) ht hne
  have hlt : t.toNat < (X64DirectPro.collectDirectCallees ir ir.numSlots a).size := by
    rw [X64DirectPro.collectDirectCallees_size, zeroByteArray_size]; exact ht
  rw [getElem!_pos (X64DirectPro.collectDirectCallees ir ir.numSlots a) t.toNat hlt] at h
  unfold callee flags
  dsimp only
  simp [a, hlt, h]

def Positive (p : MachPlan) : Prop := ∀ i, i < p.blocks.size → 0 < p.blocks[i]!.blockMaxCu.toNat

theorem adequate (ir : PackedIrProg) (p : MachPlan) (hp : Positive p) :
    MeterOk ir (headers p) (callee ir) (plan ir p) := by
  apply checked_ok
  intro i hi
  have lt : i < p.blocks.size := by simpa [headers] using hi
  rw [header_eq lt]
  exact hp i lt

theorem block_ok (ir : PackedIrProg) {p : MachPlan} (hp : Positive p)
    {i : Nat} (hi : i < p.blocks.size) :
    BlockMeterOk ir (headers p) (callee ir) (plan ir p) i :=
  (adequate ir p hp).block i (by simpa [headers])

theorem entry_exact (ir : PackedIrProg) {p : MachPlan} (hp : Positive p) {i : Nat}
    (hi : i < p.blocks.size)
    (h : callee ir p.blocks[i]!.startPc.toNat = true ∨ p.blocks[i]!.startPc.toNat = ir.entryPc) :
    (plan ir p)[i]!.phi = 0 := by
  apply (block_ok ir hp hi).entry_phi
  rw [header_eq hi]
  exact h

/-- Local successors reached by a jump, either outcome of a conditional or fallthrough. -/
def Local (e : End) (pc : Nat) : Prop :=
  match e with
  | .jump t => pc = t
  | .cond t f => pc = t ∨ pc = f
  | _ => False

theorem local_edge {ir : PackedIrProg} {p : MachPlan} (hp : Positive p) {i j : Nat}
    (hi : i < p.blocks.size) (hj : j < p.blocks.size)
    (h : Local (scanOf ir (headers p)[i]!).1 p.blocks[j]!.startPc.toNat) :
    let a := (plan ir p)[i]!
    let b := (plan ir p)[j]!
    b.phi = (p.blocks[i]!.blockMaxCu.toNat : Int) - a.paid ∧
    (a.test = false → b.test = false → ∀ stack, stackRank b stack < stackRank a stack) := by
  have ok := block_ok ir hp hi
  have e := ok.end_ok
  dsimp only at e ⊢
  have r : EdgeOk (headers p) (plan ir p) (plan ir p)[i]!
      ((plan ir p)[i]!.phi - (plan ir p)[i]!.charge + (headers p)[i]!.blockMaxCu.toNat)
      ((if (plan ir p)[i]!.test then 0 else (plan ir p)[i]!.run) + (headers p)[i]!.blockMaxCu.toNat)
      p.blocks[j]!.startPc.toNat := by
    cases he : (scanOf ir (headers p)[i]!).1 <;> rw [he] at h e
    · rw [show p.blocks[j]!.startPc.toNat = _ from h]; exact e
    · rcases h with h | h
      · rw [h]; exact e.1
      · rw [h]; exact e.2
    all_goals exact False.elim h
  obtain ⟨hφ, hr⟩ := r.1 j (by simpa [headers]) (by rw [header_eq hj]; rfl)
  constructor
  · rw [header_eq hi] at hφ
    unfold X64Stream.header at hφ
    dsimp only at hφ
    unfold At.paid
    omega
  · intro ha hb stack
    rw [ha, hb] at hr
    simp only [Bool.false_eq_true, false_or, ↓reduceIte] at hr
    exact stackRank_local_lt ok ha hb ⟨hr.1, hr.2.2⟩ stack

/-- The first debit of a testing header. -/
def cut (m : At) : Int := min m.charge (m.phi + m.sure)

theorem cut_lt (m : At) (cu : Int) :
    cu + m.phi < cut m ↔ cu < m.paid ∧ cu < m.sure := by
  unfold cut At.paid; omega

theorem tested_low {ir : PackedIrProg} {p : MachPlan} (hp : Positive p) {i : Nat}
    (hi : i < p.blocks.size) {cu : Int} (h : cu < -(2 * (reach : Int))) :
    cu + (plan ir p)[i]!.phi < cut (plan ir p)[i]! := by
  rw [cut_lt]
  obtain ⟨a, b⟩ := (block_ok ir hp hi).tested_fails_of_cu_low (by omega) h
  exact ⟨by omega, b⟩

theorem cut_fits {ir : PackedIrProg} {p : MachPlan} (hp : Positive p) {i : Nat}
    (hi : i < p.blocks.size) :
    -(2^63 : Int) ≤ cut (plan ir p)[i]! ∧ cut (plan ir p)[i]! < 2^63 := by
  have ok := block_ok ir hp hi
  have a := ok.charge_bound
  have b := ok.phi_bound
  have c := (headers p)[i]!.blockMaxCu.toNat_lt
  unfold reach at a b
  unfold cut
  omega

/-- Prepare a wide or negative operand in xTmp1. -/
def imm (d : Int) : Bool := decide (0 ≤ d ∧ d < 4096)

def prepare (b : CodeBuf) (d : Int) : CodeBuf :=
  if imm d then b else emitMovImm64ToBuf b xTmp1 (UInt64.ofInt d)

def loadWords (d : Int) : Nat :=
  if imm d then 0 else measureMovImm64Words (UInt64.ofInt d)

def subs (b : CodeBuf) (d : Int) : CodeBuf :=
  (prepare b d).emitArm64Word (if imm d then encodeSubsImm64 xCu xCu (BitVec.ofNat 12 d.toNat)
    else encodeSubsReg64 xCu xCu xTmp1)

/-- Signed, branch-free adjustment. Zero costs no instruction. -/
def debit (b : CodeBuf) (d : Int) : CodeBuf :=
  if d = 0 then b else if -4096 < d ∧ d < 0 then
    b.emitArm64Word (encodeAddImm64 xCu xCu (BitVec.ofNat 12 d.natAbs))
  else subs b d

def debitWords (d : Int) : Nat :=
  if d = 0 then 0 else if -4096 < d ∧ d < 0 then 1 else loadWords d + 1

def emit (b : CodeBuf) (m : At) (ooc : UInt32) : CodeBuf :=
  if m.test then
    debit (emitBcondToTarget (subs b (cut m)) Cond.lt ooc true) (m.charge - cut m)
  else debit b m.charge

def words (m : At) : Nat :=
  if m.test then loadWords (cut m) + 2 + debitWords (m.charge - cut m)
  else debitWords m.charge

@[simp] theorem subs_size (b : CodeBuf) (d : Int) :
    (subs b d).bytes.size = b.bytes.size + 4 * (loadWords d + 1) := by
  unfold subs prepare loadWords
  split <;> simp <;> omega

@[simp] theorem debit_size (b : CodeBuf) (d : Int) :
    (debit b d).bytes.size = b.bytes.size + 4 * debitWords d := by
  unfold debit debitWords
  split
  · simp
  · split <;> simp

@[simp] theorem emit_size (b : CodeBuf) (m : At) (ooc : UInt32) :
    (emit b m ooc).bytes.size = b.bytes.size + 4 * words m := by
  unfold emit words
  split <;> simp [measureBcondWords] <;> omega

theorem interior (b : CodeBuf) (m : At) (ooc : UInt32) (ht : m.test = false) (hz : m.charge = 0) :
    emit b m ooc = b := by simp [emit, debit, ht, hz]


/-- The actual ARM64 planner supplies positive, signed-32-bit costs for
    any layout hint. No header positivity premise for clients of buildMachPlan. -/
theorem costs {ir : PackedIrProg} (small : ir.numSlots < 2^23) (cfg : CfgSummary) :
    let p := buildMachPlan ir cfg
    Positive p ∧ ∀ i, i < p.blocks.size → p.blocks[i]!.blockMaxCu.toNat < 2^31 := by
  let p := buildMachPlan ir cfg
  have both : ∀ i, i < p.blocks.size →
      0 < p.blocks[i]!.blockMaxCu.toNat ∧ p.blocks[i]!.blockMaxCu.toNat < 2^31 := by
    intro i hi
    have mem : p.blocks[i]! ∈ p.blocks.toList := by
      rw [getElem!_pos _ i hi]
      exact Array.getElem_mem_toList hi
    have lt := (buildMachPlan_blockCuSum_le ir cfg _ mem).1
    obtain ⟨eq, ub, _⟩ := buildMachPlan_cu_lt ir cfg (cu_size_of_lt_two_pow_23 small) _ mem
    refine ⟨?_, ub⟩
    rw [eq, blockCuSum_of_lt ir lt]
    have pos := Nat.le_trans (minCuOf_pos (ir.getSlot p.blocks[i]!.startPc.toNat))
      (minCuOf_le_maxCu _)
    exact Nat.le_trans pos (Nat.le_add_right _ _)
  exact ⟨fun i hi => (both i hi).1, fun i hi => (both i hi).2⟩

theorem adequate_built {ir : PackedIrProg} (small : ir.numSlots < 2^23) (cfg : CfgSummary) :
    let p := buildMachPlan ir cfg
    MeterOk ir (headers p) (callee ir) (plan ir p) :=
  adequate ir _ (costs small cfg).1

/-- Direct and indirect calls, syscalls and exits all see the exact meter. -/
theorem transfer_exact {ir : PackedIrProg} {p : MachPlan} (hp : Positive p)
    {i : Nat} (hi : i < p.blocks.size)
    (e : match (scanOf ir (headers p)[i]!).1 with
      | .call .. | .callx .. | .host .. | .exit => True
      | _ => False) :
    (plan ir p)[i]!.paid = (p.blocks[i]!.blockMaxCu.toNat : Int) := by
  have h := (block_ok ir hp hi).end_ok
  dsimp only at h
  unfold At.paid
  cases he : (scanOf ir (headers p)[i]!).1 <;> rw [he] at h e
  all_goals first | contradiction | (rw [header_eq hi] at h; dsimp only [X64Stream.header] at h; omega)

private theorem load_le {d : Int} (lo : -(2^32 : Int) ≤ d) (hi : d < 2^32) :
    loadWords d ≤ 2 := by
  unfold loadWords
  split
  · decide
  let n := (UInt64.ofInt d).toNat
  have hn : n = (d % 2^64).toNat % 2^64 := UInt64.toNat_ofNat'
  unfold measureMovImm64Words
  dsimp only
  by_cases h : d < 0
  · have a : (UInt64.ofInt d).toNat / 4294967296 = 4294967295 := by change n / _ = _; omega
    have b : (UInt64.ofInt d).toNat / 281474976710656 = 65535 := by change n / _ = _; omega
    rw [a, b]
    split
    · decide
    · rw [ite_eq_left (by decide)]; decide
  · have a : (UInt64.ofInt d).toNat / 4294967296 = 0 := by change n / _ = _; omega
    have b : (UInt64.ofInt d).toNat / 281474976710656 = 0 := by change n / _ = _; omega
    rw [a, b]
    simp only [Nat.zero_mod, beq_self_eq_true, ite_true]
    (repeat' split) <;> first | decide | contradiction

/-- At most seven words per header. Two headers (one on a shared edge),
    a seven-word conditional and a jump fit in the driver's 24-word reserve. -/
theorem words_le {ir : PackedIrProg} (small : ir.numSlots < 2^23) (cfg : CfgSummary)
    {i : Nat} (hi : i < (buildMachPlan ir cfg).blocks.size) :
    words (plan ir (buildMachPlan ir cfg))[i]! ≤ 7 := by
  obtain ⟨hp, ub⟩ := costs small cfg
  have ok := block_ok ir hp hi
  have a := ok.charge_bound
  rw [header_eq hi] at a
  dsimp only [X64Stream.header] at a
  have b := ok.phi_bound
  unfold reach at a b
  have k := ub i hi
  let m := (plan ir (buildMachPlan ir cfg))[i]!
  have u : -(2^31 : Int) ≤ m.charge ∧ m.charge < 2^31 := by unfold m; omega
  have v : -(2^31 : Int) ≤ cut m ∧ cut m < 2^31 := by unfold cut m; omega
  have h := load_le (d := cut m) (by omega) (by omega)
  have r := load_le (d := m.charge - cut m) (by omega) (by omega)
  have s := load_le (d := m.charge) (by omega) (by omega)
  change words m ≤ 7
  unfold words debitWords
  (repeat' split) <;> omega

/-- On a tested label a positive potential may wrap an input close to
    INT64_MAX. Remove it before the signed comparison. An untested label
    only performs modular arithmetic and needs no such adjustment. -/
def trim (m : At) : Int := if m.test then max m.phi 0 else 0

def trimmed (m : At) : At :=
  { m with phi := m.phi - trim m, charge := m.charge - trim m }

def emitLive (b : CodeBuf) (m : At) (ooc : UInt32) : CodeBuf :=
  emit (debit b (trim m)) (trimmed m) ooc

def liveWords (m : At) : Nat := debitWords (trim m) + words (trimmed m)

@[simp] theorem trimmed_paid (m : At) : (trimmed m).paid = m.paid := by
  simp only [At.paid, trimmed]
  omega

@[simp] theorem emitLive_size (b : CodeBuf) (m : At) (ooc : UInt32) :
    (emitLive b m ooc).bytes.size = b.bytes.size + 4 * liveWords m := by
  simp only [emitLive, emit_size, debit_size, liveWords]
  omega

theorem live_interior (b : CodeBuf) (m : At) (ooc : UInt32) (ht : m.test = false) (hz : m.charge = 0) :
    emitLive b m ooc = b := by
  simp [emitLive, trim, trimmed, emit, debit, ht, hz]

#trjitt_verify_axioms trimmed_paid
#trjitt_verify_axioms emitLive_size
#trjitt_verify_axioms live_interior

#trjitt_verify_axioms adequate_built
#trjitt_verify_axioms costs
#trjitt_verify_axioms transfer_exact
#trjitt_verify_axioms words_le
#trjitt_verify_axioms adequate
#trjitt_verify_axioms entry_exact
#trjitt_verify_axioms callee_of_call
#trjitt_verify_axioms local_edge
#trjitt_verify_axioms cut_fits
#trjitt_verify_axioms tested_low
#trjitt_verify_axioms emit_size
#trjitt_verify_axioms interior

end Trjitt.Backend.Arm64Meter
