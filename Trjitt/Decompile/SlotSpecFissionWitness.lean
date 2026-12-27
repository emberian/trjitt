-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.SlotSpecFissionBridge

/-!
# A pool of four regions: two leaves and a handover

The program checks a tag, loads a reserve and an amount, and then has four ends: the amount is above 100 (nobody recorded that), it is above the
reserve (an abort), or the reserve goes down by it. Tag, reserve, amount and a recipient's balance lie in four direct-mapped regions. The prefix is
the tag's check and the loads; the tree holds the two paths below 100.
-/

namespace Trjitt.Decompile.SlotSpecFission.Witness
open Sbpf SvmSyscalls Trjitt.Ir
open Trjitt.Ir.SlotSpec Trjitt.Ir.SlotSpecialize Trjitt.Ir.SlotSpecFast
open Trjitt.Decompile.FissionCert (FissionOp BinOp FissionTape Tree)
open Trjitt.Decompile.PoolFission.Slice (memKeys)

def insns : Array (Option Insn) := #[
  some (.ldx .b8 2 1 0),         -- 0: the tag
  some (.jcc64Imm .ne 2 17 7),   -- 1: another tag: go to 19
  some (.ldx .b8 3 1 16),        -- 2: the reserve
  some (.ldx .b8 4 1 32),        -- 3: the amount
  some (.jcc64Imm .gt 4 10 100), -- 4: a large amount: go to 15
  some (.jcc64Reg .gt 4 3 7),    -- 5: more than the reserve: go to 13
  some (.alu64Reg .sub 3 4),     -- 6
  some (.stx .b8 1 3 16),        -- 7: the reserve goes down
  some (.ldx .b8 5 1 48),        -- 8: the recipient's balance
  some (.alu64Reg .add 5 4),     -- 9
  some (.stx .b8 1 5 48),        -- 10: goes up
  some (.alu64Imm .mov 0 0),     -- 11
  some .exit,                    -- 12
  some (.alu64Imm .mov 0 1),     -- 13: too little in the pool
  some .exit,                    -- 14
  some (.alu64Reg .sub 3 4),     -- 15: the end nobody recorded
  some (.stx .b8 1 3 16),        -- 16
  some (.alu64Imm .mov 0 2),     -- 17
  some .exit,                    -- 18
  some (.alu64Imm .mov 0 9),     -- 19: another tag
  some .exit ]                   -- 20

def prog : VerifiedProgram :=
  { version := .v0, entryPc := 0, numSlots := 21, insns := insns, isLeader := Array.replicate 21 true, blocks := #[], pcToBlock := #[] }

def word (v : UInt8) : ByteArray := ⟨#[v, 0, 0, 0, 0, 0, 0, 0]⟩

/-- A call: the tag, the reserve, the amount and the balance. -/
def call (tag x a b : UInt8) (cu : Int64) : VmState :=
  { regs := #[0, 0x400000000, 0, 0, 0, 0, 0, 0, 0, 0, 0x200001000], pc := 0, cu := cu, frames := #[]
    mem := { rodata := ⟨0x100000000, ByteArray.empty, false⟩, stack := ⟨0x200000000, ByteArray.empty, true⟩
             heap := ⟨0x300000000, ByteArray.empty, true⟩, input := ⟨0x400000000, ByteArray.empty, true⟩
             extRegions := #[⟨0x400000000, word tag, false⟩, ⟨0x400000010, word x, true⟩, ⟨0x400000020, word a, false⟩,
               ⟨0x400000030, word b, true⟩] } }

def zeros (n : Nat) : ByteArray := zeroByteArray n
def ones : ByteArray := ⟨Array.replicate 8 1⟩

/-- The tag is fixed; the other three words vary. -/
def env : SlotEnv :=
  { template := call 7 90 10 5 1000, maxSteps := 16
    marks := { regs := zeros 16, stack := zeros 0, heap := zeros 0, input := zeros 0, ext := #[zeros 8, ones, ones, ones] } }

/-- The prefix: four instructions, and the reserve and the amount copied into `r3` and `r4`. -/
def pre : SparseFastPlan :=
  { steps := 4, resumePc := 4, cuCost := 4, baseRegs := #[0, 0x400000000, 7, 0, 0, 0, 0, 0, 0, 0, 0x200001000]
    regPatches := (Array.range 8).map (fun i => ⟨3, i.toUInt8, .ext 1, i⟩) ++ (Array.range 8).map fun i => ⟨4, i.toUInt8, .ext 2, i⟩
    stackPatches := #[], heapPatches := #[], inputPatches := #[], extPatches := #[#[], #[], #[], #[]] }

/-- `liftVerifiedProgram prog`, written out: the kernel would make it anew at every slot it looks at. A line is a slot. -/
def packed : PackedIrProg :=
  { version := .v0, cfg := prog.cfg, entryPc := 0, numSlots := 21
    slots := ⟨#[
      7, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      11, 4, 2, 0, 17, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0,
      7, 3, 3, 1, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      7, 3, 4, 1, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      11, 1, 4, 0, 10, 0, 0, 0, 100, 0, 0, 0, 0, 0, 0, 0,
      12, 1, 4, 3, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      2, 1, 3, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      8, 3, 1, 3, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      7, 3, 5, 1, 48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      2, 0, 5, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      8, 3, 1, 5, 48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      1, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      1, 11, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
      18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      2, 1, 3, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      8, 3, 1, 3, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      1, 11, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0,
      18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      1, 11, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0,
      18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
    leaders := ⟨21, ⟨#[255, 255, 31]⟩⟩
    rawText := ⟨#[
      121, 18, 0, 0, 0, 0, 0, 0, 85, 2, 17, 0, 7, 0, 0, 0, 121, 19, 16, 0, 0, 0, 0, 0,
      121, 20, 32, 0, 0, 0, 0, 0, 37, 4, 10, 0, 100, 0, 0, 0, 45, 52, 7, 0, 0, 0, 0, 0,
      31, 67, 0, 0, 0, 0, 0, 0, 123, 49, 16, 0, 0, 0, 0, 0, 121, 21, 48, 0, 0, 0, 0, 0,
      15, 69, 0, 0, 0, 0, 0, 0, 123, 81, 48, 0, 0, 0, 0, 0, 183, 0, 0, 0, 0, 0, 0, 0,
      149, 0, 0, 0, 0, 0, 0, 0, 183, 0, 0, 0, 1, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0,
      31, 67, 0, 0, 0, 0, 0, 0, 123, 49, 16, 0, 0, 0, 0, 0, 183, 0, 0, 0, 2, 0, 0, 0,
      149, 0, 0, 0, 0, 0, 0, 0, 183, 0, 0, 0, 9, 0, 0, 0, 149, 0, 0, 0, 0, 0, 0, 0]⟩ }

theorem packed_ext {P : PackedIrProg} (a : P.version = .v0) (b : P.cfg = prog.cfg) (c : P.entryPc = 0) (d : P.numSlots = 21)
    (h1 : P.slots.data.toList = packed.slots.data.toList) (h2 : P.leaders.numBits = 21) (h3 : P.leaders.bytes.data = packed.leaders.bytes.data)
    (h4 : P.rawText.data.toList = packed.rawText.data.toList) : P = packed := by
  replace h1 := Array.toList_inj.mp h1
  replace h4 := Array.toList_inj.mp h4
  obtain ⟨_, _, _, _, ⟨_⟩, ⟨_, ⟨_⟩⟩, ⟨_⟩⟩ := P
  simp only at a b c d h1 h2 h3 h4
  subst a b c d h1 h2 h3 h4
  rfl

theorem slots_eq : (liftVerifiedProgram prog).slots.data.toList = packed.slots.data.toList := by decide +kernel
theorem leaders_eq : (liftVerifiedProgram prog).leaders.bytes.data = packed.leaders.bytes.data := by decide +kernel
theorem raw_eq : (liftVerifiedProgram prog).rawText.data.toList = packed.rawText.data.toList := by decide +kernel

theorem packed_eq : liftVerifiedProgram prog = packed := packed_ext rfl rfl rfl rfl slots_eq (by decide +kernel) leaders_eq raw_eq

/-- What the symbolic executor finds on the path with these directions. -/
def leafOf (hints : List Bool) : Leaf :=
  match Sym.run (ctxOf env prog) none (fun _ => false) 100 32 (entryOf env []) hints [] with
  | .ok (.exit σ, _, cs) => { hints := hints, fuel := 32, conds := cs, final := σ }
  | _ => default

/-- The tree: `100 < amount` is a miss; `reserve < amount` is the abort, and else the pool pays. -/
def tree : Tree :=
  .op (.load .b8 32) (.op (.bin .ltu 0 1) (.branch 2 .miss
    (.op (.load .b8 16) (.op (.bin .ltu 4 1) (.branch 5 (.leaf 1) (.leaf 0))))))

def plan : HybridPlan :=
  { env := env, pre := pre, tape := { consts := #[100], ops := #[], calls := #[], ros := #[] }, tree := tree
    leaves := #[leafOf [false, false], leafOf [false, true]] }

def host : SyscallCfg := { vm := prog.cfg }

theorem plan_ok : plan.check host (fun h => memKeys.contains h) (memModel host) packed prog = true := by decide +kernel

/-- Three calls, three ends: a leaf, the other leaf, and the pruned program behind the prefix. -/
theorem hits : plan.hit #[] (call 7 90 10 5 1000) = some 0 ∧ plan.hit #[] (call 7 9 10 5 1000) = some 1 ∧
    plan.hit #[] (call 7 200 150 5 1000) = none := by decide +kernel

/-- Without the units for the leaf a call is no hit, though its bytes are the leaf's. -/
theorem no_units : plan.hit #[] (call 7 90 10 5 11) = none := by decide +kernel

/-- Another tag fails the guards of the prefix. -/
theorem guarded : guards env (call 7 200 150 5 1000) = true ∧ guards env (call 8 90 10 5 1000) = false := by decide +kernel

/-! ## What the program does with them -/

abbrev sys : SyscallHandler := solanaBuiltinSyscallHandler host

def isCall : Option Insn → Bool
  | some (.callImm _) | some (.callReg _) => true
  | _ => false

theorem no_calls : ∀ pc, pc < 21 → isCall prog.insns[pc]! = false := by decide

theorem refines : Refines packed prog sys := fun f s => by
  rw [← packed_eq]
  exact .of_eq (runPackedIrFuel_lift_eq_sbpf_noCallReg prog
    (fun pc tgt hp h => by have := no_calls pc hp; rw [h] at this; cases this)
    (fun pc r hp h => by have := no_calls pc hp; rw [h] at this; cases this) sys f s)

theorem steps_eq : plan.pre.steps + 28 = 32 := rfl

theorem fuel_ok : plan.fuel ≤ plan.pre.steps + 28 := by decide +kernel

/-- **Every call to this program**, whatever its four words, its units and its other bytes: the plan ends it as the program does. -/
theorem any_call (st : VmState) : OutcomeObsEq (plan.run packed prog #[] sys 28 st) (runFuel prog sys 32 st) := by
  have h := hybridSemisym_run_sound plan_ok (hostOk_builtin host rfl rfl rfl rfl) refines #[] st fuel_ok
  rwa [steps_eq] at h

/-- What the program answers, and the reserve and the balance it leaves. -/
def answer : StepOutcome → Option (UInt64 × UInt8 × UInt8 × Int)
  | .halt .ok s => some (s.getReg 0, (s.mem.extRegions[1]!).data.get! 0, (s.mem.extRegions[3]!).data.get! 0, s.cu.toInt)
  | _ => none

/-- The three ends are three different answers. -/
theorem answers : answer (runFuel prog sys 32 (call 7 90 10 5 1000)) = some (0, 80, 15, 987) ∧
    answer (runFuel prog sys 32 (call 7 9 10 5 1000)) = some (1, 9, 5, 992) ∧
    answer (runFuel prog sys 32 (call 7 200 150 5 1000)) = some (2, 50, 5, 991) := by decide +kernel

/-! ## A batch on one pool -/

open Trjitt.Decompile.FastLane Trjitt.Decompile.PoolFission

/-- An amount, and the account that gets it. -/
structure Tx where
  amount : UInt8
  who : Pubkey

def pool : Pubkey := ⟨#[0]⟩

def enter (t : Tx) (b : BankState) : VmState :=
  let c := call 7 0 t.amount 0 1000
  { c with mem := { c.mem with extRegions := #[⟨0x400000000, word 7, false⟩, ⟨0x400000010, (b pool).data, true⟩,
      ⟨0x400000020, word t.amount, false⟩, ⟨0x400000030, (b t.who).data, true⟩] } }

/-- The two accounts take the regions' bytes; a run that fails changes nothing. -/
def leave (t : Tx) (b : BankState) : StepOutcome → BankState × Option UInt64
  | .halt .ok s =>
    (fun k => if k = pool then { b k with data := (s.mem.extRegions[1]!).data }
      else if k = t.who then { b k with data := (s.mem.extRegions[3]!).data } else b k, some (s.getReg 0))
  | _ => (b, none)

def marshal : Marshal Tx (Option UInt64) where
  enter := enter
  leave := leave
  leave_obs t b o o' h := by
    cases o <;> cases o' <;> try exact h.elim
    · rfl
    · rename_i c s c' s'
      obtain ⟨rfl, -, -, -, hm, hr⟩ := h
      cases c <;> simp only [leave]
      rw [hm, hr rfl]

theorem enter_local {t : Tx} {b b' : BankState} (h : ∀ k, (k == pool || k == t.who) = true → b k = b' k) : enter t b = enter t b' := by
  unfold enter
  rw [h pool (by simp), h t.who (by simp)]

def sem : Sem Tx (Option UInt64) where
  step b t := leave t b (runFuel prog sys 32 (enter t b))
  reads t k := k == pool || k == t.who
  writes t k := k == pool || k == t.who
  writes_reads _ _ h := h
  frame b t k h := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    unfold leave
    split
    · simp only [h.1, h.2, ↓reduceIte]
    · rfl
  outcome_local b b' t h := by
    rw [enter_local h]
    unfold leave
    split <;> rfl
  post_local b b' t h k hk := by
    rw [enter_local h]
    unfold leave
    split
    · simp only [hk]
    · exact hk

theorem step_eq (b : BankState) (t : Tx) : sem.step b t = marshal.leave t b (runFuel prog sys (plan.pre.steps + 28) (marshal.enter t b)) := by
  rw [steps_eq]; rfl

/-- The pool's bytes, the shared value. -/
def reserve : Acc ByteArray where
  keys k := k == pool
  wf _ := True
  get b := (b pool).data
  set b a := fun k => if k = pool then { b k with data := a } else b k
  wf_congr _ _ _ h := h
  wf_set _ _ h := h
  set_congr b b' a k h := by simp only [h]
  set_frame b a k h := ite_eq_right (by simpa using h)
  set_get b _ := by funext k; split <;> simp_all
  get_set b a _ := by simp
  set_set b a a' _ := by funext k; split <;> simp_all

theorem keys_eq (k : Pubkey) (h : reserve.keys k = true) : k ∈ [pool] := List.mem_singleton.mpr (beq_iff_eq.mp h)

/-- **Any batch on this pool**, each transaction with an account of its own: the plan's three phases give what the program gives, one
transaction after another. -/
theorem any_batch (bank0 : BankState) (txs : List Tx) (h : txs.Pairwise fun a b => a.who ≠ b.who ∧ b.who ≠ pool ∧ a.who ≠ pool) :
    seqExec sem bank0 txs =
      fissionBatchExec sem reserve Acc.none DeltaAlg.none
        (closureFission reserve (fun t b => some (marshal.leave t b (plan.run packed prog #[] sys 28 (marshal.enter t b)))) (·.isNone) [pool])
        (onLensB reserve (fun _ => true) [pool] bank0) (fun _ _ => true) bank0 txs := by
  refine hybridSemisym_batch_fission_sound (H := plan) (P := packed) (p := prog) (sys := sys) (f := 28) plan_ok (hostOk_builtin host rfl rfl rfl rfl)
    refines #[] fuel_ok sem marshal step_eq reserve (·.isNone) [pool] (fun _ => true) bank0 txs (fun _ _ => trivial) keys_eq
    (h.imp fun {a b} hab k hw hr => ?_)
  simp only [sem, reserve, Bool.or_eq_true, beq_iff_eq] at hw hr ⊢
  rcases hw with rfl | rfl
  · rfl
  · rcases hr with e | e
    · exact e
    · exact absurd e hab.1

def bank : BankState := fun k => ⟨0, word (if k = pool then 200 else 5), ⟨#[]⟩, false⟩
def txs : List Tx := [⟨10, ⟨#[1]⟩⟩, ⟨150, ⟨#[2]⟩⟩, ⟨95, ⟨#[3]⟩⟩]

/-- Outcomes and final reserve of the three-transaction batch. The intermediate
    reserves and dispatch decisions appear in `batch_routes`. -/
theorem batch_ends : (seqExec sem bank txs).2 = [some 0, some 2, some 1] ∧ ((seqExec sem bank txs).1 pool).data = word 40 ∧
    txs.Pairwise (fun a b => a.who ≠ b.who ∧ b.who ≠ pool ∧ a.who ≠ pool) := by decide +kernel

/-- Use each preceding transaction's actual output bank for the next lookup.
    The middle amount exceeds the tree limit. The last exceeds the new reserve. -/
theorem batch_routes :
    let a : Tx := ⟨10, ⟨#[1]⟩⟩
    let b : Tx := ⟨150, ⟨#[2]⟩⟩
    let c : Tx := ⟨95, ⟨#[3]⟩⟩
    let afterA := (sem.step bank a).1
    let afterB := (sem.step afterA b).1
    txs = [a, b, c] ∧
      plan.hit #[] (enter a bank) = some 0 ∧ (afterA pool).data = word 190 ∧
      plan.hit #[] (enter b afterA) = none ∧ (afterB pool).data = word 40 ∧
      plan.hit #[] (enter c afterB) = some 1 ∧
      ((sem.step afterB c).1 pool).data = word 40 := by
  refine ⟨rfl, ?_⟩
  decide +kernel

#trjitt_verify_axioms batch_routes

end Trjitt.Decompile.SlotSpecFission.Witness

#trjitt_verify_axioms Trjitt.Decompile.SlotSpecFission.Witness.plan_ok
#trjitt_verify_axioms Trjitt.Decompile.SlotSpecFission.Witness.hits
#trjitt_verify_axioms Trjitt.Decompile.SlotSpecFission.Witness.no_units
#trjitt_verify_axioms Trjitt.Decompile.SlotSpecFission.Witness.guarded
#trjitt_verify_axioms Trjitt.Decompile.SlotSpecFission.Witness.any_call
#trjitt_verify_axioms Trjitt.Decompile.SlotSpecFission.Witness.answers
#trjitt_verify_axioms Trjitt.Decompile.SlotSpecFission.Witness.any_batch
#trjitt_verify_axioms Trjitt.Decompile.SlotSpecFission.Witness.batch_ends
