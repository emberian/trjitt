-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.SkewReadTrace
import Trjitt.RunReads

/-! Relate the guest interpreter's byte reads to physical indices in the
initial account table. An opaque syscall may read every account and change
its layout. The trace stops at that boundary and marks all remaining rows. -/

namespace Trjitt.Backend.SkewReadTrace
open Sbpf X64HostOracle RunReads
open Analysis (sextOff)

structure Prefix where
  loads : List Access
  allRows : Bool
  deriving DecidableEq

inductive Observation where
  | skip
  | load (x : Access)
  | opaqueCall

def observe (prog : VerifiedProgram) (s : VmState) : Observation :=
  if s.cu ≤ 0 ∨ s.pc ≥ prog.numSlots then .skip else
  match prog.insns[s.pc]! with
  | some (.ldx w _ src off) =>
    let v := s.getReg src + sextOff off
    match spotOf prog.cfg s.mem w.bytes v with
    | some (.ext i _) => .load ⟨i, v, w.bytes.toNat⟩
    | _ => .skip
  | some (.callSyscall _) => .opaqueCall
  | _ => .skip

def Prefix.prepend (m : GuestMem) (obs : Observation) (rest : Prefix) : Prefix :=
  match obs with
  | .skip => rest
  | .load x => if x.Valid m then ⟨x :: rest.loads, rest.allRows⟩ else ⟨[], true⟩
  | .opaqueCall => ⟨[], true⟩

/-- Replay with the actual step function and the same stopping rule as runFuel.
The layout check is against the initial table, including after a store. -/
def trace (m : GuestMem) (prog : VerifiedProgram) (sys : SyscallHandler) : Nat → VmState → Prefix
  | 0, _ => ⟨[], false⟩
  | fuel + 1, s =>
    Prefix.prepend m (observe prog s) (match stepInsn prog sys s with
      | .cont t => trace m prog sys fuel t
      | .halt _ _ => ⟨[], false⟩)

def Prefix.Contains (p : Prefix) (i : Nat) : Prop :=
  p.allRows = true ∨ ∃ x ∈ p.loads, x.account = i

variable {m : GuestMem} {prog : VerifiedProgram} {sys : SyscallHandler}
  {V : SysView} {s : VmState} {fuel i o : Nat} {p : Prefix}

theorem observe_read (h : stepReads prog V s (.ext i o)) :
    observe prog s = .opaqueCall ∨ ∃ x, observe prog s = .load x ∧ x.account = i := by
  obtain ⟨hc, hp, h⟩ := h
  unfold observe
  rw [ite_eq_right (show ¬ (s.cu ≤ 0 ∨ s.pc ≥ prog.numSlots) from fun h => h.elim hc hp)]
  cases hi : prog.insns[s.pc]! with
  | none => rw [hi] at h; exact False.elim h
  | some insn =>
    rw [hi] at h
    cases insn <;> first | exact False.elim h | exact Or.inl rfl | skip
    case ldx w dst src off =>
      obtain ⟨q, spot, j, _, eq⟩ := h
      cases q with
      | flat => cases eq
      | ext a b =>
        have ai : a = i := (Spot.ext.inj eq).1.symm
        exact .inr ⟨⟨a, s.getReg src + sextOff off, w.bytes.toNat⟩, by simp only [spot], ai⟩

theorem Prefix.valid (m : GuestMem) (obs : Observation) (p : Prefix)
    (h : ∀ x ∈ p.loads, x.Valid m) : ∀ x ∈ (prepend m obs p).loads, x.Valid m := by
  cases obs with
  | skip => exact h
  | opaqueCall => simp [prepend]
  | load x =>
    simp only [prepend]
    split
    · next hx =>
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact h y hy
    · simp

theorem trace_valid (m : GuestMem) (prog : VerifiedProgram) (sys : SyscallHandler)
    (fuel : Nat) (s : VmState) : ∀ x ∈ (trace m prog sys fuel s).loads, x.Valid m := by
  induction fuel generalizing s with
  | zero => simp [trace]
  | succ fuel ih =>
    rw [trace]
    apply Prefix.valid
    cases stepInsn prog sys s with
    | halt => simp
    | cont t => exact ih t

theorem trace_reads (m : GuestMem) (h : runReads prog V sys fuel s (.ext i o)) :
    (trace m prog sys fuel s).Contains i := by
  induction fuel generalizing s with
  | zero => simp [runReads] at h
  | succ fuel ih =>
    rw [runReads] at h
    rw [trace]
    rcases h with h | h
    · rcases observe_read h with e | ⟨x, e, a⟩
      · rw [e]; exact .inl rfl
      · rw [e]
        simp only [Prefix.prepend]
        split
        · exact .inr ⟨x, List.mem_cons_self .., a⟩
        · exact .inl rfl
    · cases ht : stepInsn prog sys s with
      | halt => rw [ht] at h; exact False.elim h
      | cont t =>
        rw [ht] at h
        have hc := ih h
        cases observe prog s with
        | skip => exact hc
        | opaqueCall => exact .inl rfl
        | load x =>
          simp only [Prefix.prepend]
          split
          · exact hc.imp_right fun ⟨y, hy, a⟩ => ⟨y, List.mem_cons_of_mem _ hy, a⟩
          · exact .inl rfl

variable {L K : HostLayout} {C : Capacity} {log : List Nat}

/-- Already visible rows must be treated as read on entry. In an all-shut
table with no opaque call this reduces to membership in the fault log. -/
def readTouched (L : HostLayout) (allRows : Bool) (log : List Nat) (j : Nat) : Bool :=
  decide (j < L.count) && (allRows || decide ((L.ext j).len ≠ 0) || decide (j ∈ log))

theorem coverage (t : SkewTableOk C L m) (r : Regions m)
    (h : Run C m L (trace m prog sys fuel s).loads K log)
    (hi : i < m.extRegions.size) (read : runReads prog V sys fuel s (.ext i o)) :
    ∃ j, j < L.count ∧ L.home j = .ext i ∧
      readTouched L (trace m prog sys fuel s).allRows log j = true := by
  have valid := trace_valid m prog sys fuel s
  rcases trace_reads m read with every | ⟨x, hx, eq⟩
  · obtain ⟨j, hj, home⟩ := t.logical.seen i hi
    change j < L.count at hj
    exact ⟨j, hj, home, by simp [readTouched, hj, every]⟩
  obtain ⟨j, req, home⟩ := (valid x hx).row t
  have hj := req.cand.lt
  refine ⟨j, hj, home.trans (congrArg Owner.ext eq), ?_⟩
  by_cases zero : (L.ext j).len = 0
  · have short : Short L x j := by
      have := (valid x hx).1
      unfold Short
      rw [zero]
      change 0 < _
      omega
    have mem := ((h.cost r t valid).2 j).mpr ⟨x, hx, req.cand, short⟩
    simp [readTouched, hj, mem]
  · unfold readTouched
    rw [decide_eq_true hj, decide_eq_true (show (L.ext j).len ≠ 0 from zero)]
    simp

/-- A receipt for all guest reads, including the prefix of a faulting run.
The scalar callback count is exact even when the read set is conservative. -/
theorem guest_reads (t : SkewTableOk C L s.mem) (r : Regions s.mem)
    (prog : VerifiedProgram) (sys : SyscallHandler) (fuel : Nat) :
    let p := trace s.mem prog sys fuel s
    ∃ K log, Run C s.mem L p.loads K log ∧ K.reveal C = L.reveal C ∧
      log.Nodup ∧ (∀ j, j ∈ log ↔ Demand L p.loads j) ∧
      ∀ V i o, i < s.mem.extRegions.size → runReads prog V sys fuel s (.ext i o) →
        ∃ j, j < L.count ∧ L.home j = .ext i ∧ readTouched L p.allRows log j = true := by
  have valid := trace_valid s.mem prog sys fuel s
  obtain ⟨K, log, h⟩ := run t valid
  obtain ⟨nd, exactCost⟩ := h.cost r t valid
  exact ⟨K, log, h, h.rows.1, nd, exactCost, fun _ _ _ hi rd => coverage t r h hi rd⟩

#trjitt_verify_axioms observe_read
#trjitt_verify_axioms Prefix.valid
#trjitt_verify_axioms trace_valid
#trjitt_verify_axioms trace_reads
#trjitt_verify_axioms coverage
#trjitt_verify_axioms guest_reads

end Trjitt.Backend.SkewReadTrace

namespace Trjitt.ExportsProved
open Sbpf Backend Backend.X64HostOracle Backend.SkewReadTrace RunReads

/-- The caller compares flat regions and accounts named by the read log.
One matching row suffices to put its entire account in the comparison. -/
structure CheckedRows (L : HostLayout) (allRows : Bool) (log : List Nat)
    (s t : VmState) : Prop where
  alike : Alike s t
  flat : ∀ rid o, byteAt s.mem (.flat rid o) = byteAt t.mem (.flat rid o)
  account : ∀ j i, L.home j = .ext i → readTouched L allRows log j = true →
    ∀ o, byteAt s.mem (.ext i o) = byteAt t.mem (.ext i o)

theorem replay_rows {prog : VerifiedProgram} {fuel : Nat} {sys : SyscallHandler}
    {s t v : VmState} {code : ExitCode} {C : Capacity} {L K : HostLayout} {log : List Nat}
    (table : SkewTableOk C L s.mem) (r : Regions s.mem)
    (h : Run C s.mem L (trace s.mem prog sys fuel s).loads K log)
    (check : CheckedRows L (trace s.mem prog sys fuel s).allRows log s t)
    (early : runFuel prog sys fuel s = .halt code v) :
    ∃ w, runFuel prog sys fuel t = .halt code w ∧ w = withMem v w.mem ∧
      Follow (runWrites prog .all sys fuel s) s.mem t.mem v.mem w.mem := by
  have same : ∀ p, runReads prog .all sys fuel s p → byteAt s.mem p = byteAt t.mem p := by
    intro p hp
    cases p with
    | flat rid o => exact check.flat rid o
    | ext i o =>
      by_cases hi : i < s.mem.extRegions.size
      · obtain ⟨j, _, home, marked⟩ := coverage table r h hi hp
        exact check.account j i home marked o
      · have hi' : ¬ i < t.mem.extRegions.size := by rw [← check.alike.layout.ext.1]; exact hi
        change (s.mem.extRegions[i]!).data.get! o = (t.mem.extRegions[i]!).data.get! o
        rw [getElem!_neg s.mem.extRegions i hi, getElem!_neg t.mem.extRegions i hi']
  have out := run_reads (prog := prog) (coarse_like sys) fuel check.alike same
  rw [early] at out
  cases hr : runFuel prog sys fuel t with
  | cont => rw [hr] at out; exact False.elim out
  | halt c w =>
    rw [hr] at out
    obtain ⟨rfl, rest, follow⟩ := out
    exact ⟨w, rfl, rest, follow⟩

#trjitt_verify_axioms replay_rows
end Trjitt.ExportsProved
