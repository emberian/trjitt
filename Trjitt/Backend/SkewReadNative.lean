-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.SkewGuestReads
import Trjitt.Backend.X64SkewFull
import Trjitt.Backend.Arm64SkewFull
import Trjitt.Backend.Arm64SkewWitness

/-! The callback for each miss in a scalar read trace. The updated layout
is the one used in Run.openOne, down to the index and the row contents.
The hosts here also serve writes and memory syscalls. -/

namespace Trjitt.Backend.SkewReadTrace
open Sbpf X64HostOracle RunReads

/-- A read-only interval has two kinds of transitions. The ordinary ISA
steps have no host action. A load callback is identified by its actual
entry and reply. Its address selects a physical row. -/
structure Reader (S : Type) (C : Capacity) (m : GuestMem) where
  machine : HostMachine S
  isa : HostMachine S
  quiet : ∀ {s t}, isa.step s t → machine.step s t
  mapped : HostLayout → S → Prop
  callback : HostLayout → Access → Nat → S → S → Prop
  sound : ∀ {L x j s t}, callback L x j s t → x.Valid m →
    machine.step s t ∧ ¬ L.LoadHit m x.addr x.width ∧
    Opens C L x.addr x.width j ∧ mapped (L.openRow C j) t

variable {S : Type} {C : Capacity} {m : GuestMem}

/-- A certificate for an interval of the *same* machine execution. A hit
has to reach a mapped state by positive ISA work. A miss names the states
before and after the actual host call. No other callback can be hidden
in the intervening ISA segments. The list records only callback indices. -/
inductive Probes (R : Reader S C m) :
    HostLayout → S → List Access → S → Nat → List Nat → Prop
  | stop (L s) : Probes R L s [] s 0 []
  | hit {L : HostLayout} {s u t : S} {x : Access} {xs n k log}
      (steps : StepN R.isa (n+1) s u) (map : R.mapped L u)
      (fits : L.LoadHit m x.addr x.width)
      (tail : Probes R L u xs t k log) :
      Probes R L s (x :: xs) t (n+1+k) log
  | ask {L : HostLayout} {s u v t : S} {x : Access} {xs j n k log}
      (steps : StepN R.isa n s u) (call : R.callback L x j u v)
      (tail : Probes R (L.openRow C j) v xs t k log) :
      Probes R L s (x :: xs) t (n+(k+1)) (j :: log)

variable {R : Reader S C m} {s t : S} {n : Nat} {L : HostLayout}
  {xs : List Access} {log : List Nat}

theorem Reader.lift (R : Reader S C m) (h : StepN R.isa n s t) :
    StepN R.machine n s t := by
  induction h with
  | zero => exact .zero _
  | succ hs _ ih => exact .succ (R.quiet hs) ih

theorem Probes.project (h : Probes R L s xs t n log)
    (start : R.mapped L s) (valid : ∀ x ∈ xs, x.Valid m) :
    StepN R.machine n s t ∧ log.length ≤ n ∧
    ∃ K, Run C m L xs K log ∧ R.mapped K t := by
  induction h with
  | stop => exact ⟨.zero _, Nat.le_refl _, _, .done _, start⟩
  | hit steps map fits _ ih =>
    obtain ⟨run, bound, K, replay, last⟩ :=
      ih map fun y hy => valid y (List.mem_cons_of_mem _ hy)
    exact ⟨(R.lift steps).trans run, by omega, K, .hit fits replay, last⟩
  | ask steps call _ ih =>
    obtain ⟨step, miss, req, map⟩ := R.sound call (valid _ (List.mem_cons_self ..))
    obtain ⟨run, bound, K, replay, last⟩ :=
      ih map fun y hy => valid y (List.mem_cons_of_mem _ hy)
    exact ⟨(R.lift steps).trans (.succ step run), by rw [List.length_cons]; omega,
      K, .openOne miss req (req.hit m) replay, last⟩

/-- A scalar probe interval matching the guest trace suffices for a receipt.
The interval certificate accounts for each ISA segment and host call.
Relating the probes to a compiled program from its entry is a separate obligation. -/
theorem Probes.receipt {prog : VerifiedProgram} {sys : SyscallHandler}
    {fuel : Nat} {vm : VmState} {R : Reader S C vm.mem}
    (table : SkewTableOk C L vm.mem) (r : Regions vm.mem)
    (start : R.mapped L s)
    (h : Probes R L s (trace vm.mem prog sys fuel vm).loads t n log) :
    let p := trace vm.mem prog sys fuel vm
    StepN R.machine n s t ∧ log.length ≤ n ∧ log.Nodup ∧
    (∀ j, j ∈ log ↔ Demand L p.loads j) ∧
    (∃ K, R.mapped K t ∧ K.reveal C = L.reveal C ∧
      ∀ j, K.ext j = if j ∈ log then (L.ext j).reveal C else L.ext j) ∧
    ∀ V i o, i < vm.mem.extRegions.size → runReads prog V sys fuel vm (.ext i o) →
      ∃ j, j < L.count ∧ L.home j = .ext i ∧ readTouched L p.allRows log j = true := by
  have valid := trace_valid vm.mem prog sys fuel vm
  obtain ⟨steps, bound, K, replay, last⟩ := h.project start valid
  obtain ⟨nd, cost⟩ := replay.cost r table valid
  exact ⟨steps, bound, nd, cost, ⟨K, last, replay.rows⟩,
    fun _ _ _ hi rd => coverage table r replay hi rd⟩

#trjitt_verify_axioms Reader.lift
#trjitt_verify_axioms Probes.project
#trjitt_verify_axioms Probes.receipt
end Trjitt.Backend.SkewReadTrace

namespace Trjitt.Backend.X64ServingHost.LazyReader
open ZellicX86 (State)
open Sbpf Ir X64HostOracle SkewReadTrace

variable {C : Capacity} {L : HostLayout} {m : GuestMem} {ver : Version} {sys : SyscallHandler}
  {env : HostEnv} {a : X64Arch} {cu : BitVec 64} {s : State} {x : Access} {k : Nat}

/-- Observe actual calls of the combined host, keeping the ISA path
separate so an unrecorded callback cannot count as an ordinary step. -/
def probes (C : Capacity) (m : GuestMem) (ver : Version) (a : X64Arch) (env : HostEnv)
    (hsys : MemorySyscalls sys) : SkewReadTrace.Reader X64Arch.HostedState C m where
  machine := a.oracleMachine (full C ver a.profile env hsys)
  isa := ⟨fun s t => a.machine.step s.1 t.1 ∧ t.2 = s.2⟩
  quiet h := Or.inl h
  mapped L s := GuestMapped ver a.profile.feat env L m s.1.1 (ReadMap C)
  callback L x j s t :=
    Candidate L x.addr j ∧ (∃ cu, LoadFaultEntry ver a.profile.feat env L m x.addr x.width cu s.1.1 (ReadMap C)) ∧
    AtCallback env s.1.1 ∧ (full C ver a.profile env hsys).call s.1.1 s.2 t.1.1 t.2 ∧ t.1.2 = s.1.2
  sound := by
    rintro L x k ⟨⟨s, cursor⟩, g⟩ ⟨⟨t, cursor2⟩, g'⟩ ⟨cand, ⟨cu, e⟩, hat, call, pos⟩ valid
    refine ⟨.inr ⟨hat, call, pos⟩, e.missed, ?_⟩
    have reply := (call.2.1 e.kind).1
    rcases reply _ _ _ _ _ e with ⟨j, o, eq⟩ | ⟨no, _⟩
    · change t = _ at eq
      subst t
      have he := o.cand.unique cand
      subst j
      obtain ⟨hq, hm⟩ := patched e.mapped e.env_ok o.cand.lt
      exact ⟨o, finished e.env_ok hq.same hm⟩
    · obtain ⟨j, o⟩ := e.mapped.ext_ok.skew.opens e.missed valid.ok
      exact (no ⟨_, _, _, _, _, j, e, o⟩).elim

#trjitt_verify_axioms probes

theorem read_step (hsys : MemorySyscalls sys) (g : HostSide) (pos : Nat)
    (hat : AtCallback env s)
    (e : LoadFaultEntry ver a.profile.feat env L m x.addr x.width cu s (ReadMap C))
    (valid : x.Valid m) (o : Opens C L x.addr x.width k) :
    ∃ t, StepN (a.oracleMachine (full C ver a.profile env hsys)) 1 ((s, pos), g) ((t, pos), g) ∧
      env.exitCode t.proc.mm.mem = 0 ∧
      GuestMapped ver a.profile.feat env (L.openRow C k) m t (ReadMap C) ∧
      (L.openRow C k).LoadHit m x.addr x.width ∧
      Run C m L [x] (L.openRow C k) [k] ∧
      Probes (probes C m ver a env hsys) L ((s, pos), g) [x] ((t, pos), g) 1 [k] := by
  let H := full C ver a.profile env hsys
  let R := probes C m ver a env hsys
  obtain ⟨t, g', call⟩ := H.returns (g := g) (.inl (.inr ⟨_, _, _, _, _, e⟩))
  obtain ⟨_, hg⟩ := H.load_sound call e
  subst g'
  have cb : R.callback L x k ((s, pos), g) ((t, pos), g) :=
    ⟨o.cand, ⟨cu, e⟩, hat, call, rfl⟩
  have path : Probes R L ((s, pos), g) [x] ((t, pos), g) 1 [k] :=
    .ask (n := 0) (k := 0) (.zero _) cb (.stop _ _)
  obtain ⟨step, _, _, hm⟩ := R.sound cb valid
  exact ⟨t, .succ (ms₁ := ((t, pos), g)) step (.zero _), H.load_live call e valid.ok,
    hm, o.hit m, .openOne e.missed o (o.hit m) (.done _), path⟩

#trjitt_verify_axioms read_step

namespace Witness

def read8 : Access := ⟨0, 0x500000000, 8⟩

set_option maxRecDepth 20000 in
theorem read_step_witness (g : HostSide) (pos : Nat) :
    let K := shut.openRow cap 0
    ∃ t, StepN (X64Target.arch.oracleMachine
      (full cap .v3 X64Target.arch.profile faultEnv Arm64SlowMem.chargeOne_admitted.1.memory))
      1 ((initial, pos), g) ((t, pos), g) ∧ faultEnv.exitCode t.proc.mm.mem = 0 ∧
      GuestMapped .v3 X64Target.arch.profile.feat faultEnv K faultGuest t (ReadMap cap) ∧
      (shut.ext 0).len = 0 ∧ (K.ext 0).len = 8 ∧
      Run cap faultGuest shut [read8, read8] K [0] ∧
      Probes (probes cap faultGuest .v3 X64Target.arch faultEnv Arm64SlowMem.chargeOne_admitted.1.memory)
        shut ((initial, pos), g) [read8] ((t, pos), g) 1 [0] := by
  have hat : AtCallback faultEnv initial := by unfold AtCallback; decide +kernel
  have req : Opens cap shut read8.addr read8.width 0 :=
    ⟨⟨by decide, by decide, fun j h1 h2 => by change j < 1 at h2; omega⟩, by decide⟩
  obtain ⟨t, step, ex, hm, hit, _, path⟩ :=
    read_step (a := X64Target.arch) (x := read8) (s := initial)
      Arm64SlowMem.chargeOne_admitted.1.memory g pos hat entry (by decide +kernel) req
  exact ⟨t, step, ex, hm, rfl, by decide, .openOne entry.missed req hit (.hit hit (.done _)), path⟩

#trjitt_verify_axioms read_step_witness
end Witness
end Trjitt.Backend.X64ServingHost.LazyReader

namespace Trjitt.Backend.Arm64SlowMem.LazyReader
open Sbpf Ir Emit.MemAndCallSim Arm64HostOracle SkewReadTrace
open X64HostOracle (HostLayout HostSide Capacity Candidate SkewTableOk Opens)

variable {C : Capacity} {L : HostLayout} {m : GuestMem} {ver : Version} {sys : SyscallHandler}
  {env : HostEnv} {cu : BitVec 64} {s : ArmState} {x : Access} {k : Nat}

/-- Observe actual calls of the combined host, keeping the ISA path
separate so an unrecorded callback cannot count as an ordinary step. -/
def probes (C : Capacity) (m : GuestMem) (ver : Version) (env : HostEnv)
    (hw : EnvWf env) (hsys : MemorySyscalls sys)
    (hmem : env.answers = true → MemSyscalls.BuiltinMem sys) : SkewReadTrace.Reader HostedState C m where
  machine := oracleMachine (full C ver env hw hsys hmem)
  isa := ⟨fun s t => (t.1 = Arm64ExtStepper.stepi_arm64_ext s.1 ∨ RegBranch s.1 t.1) ∧ t.2 = s.2⟩
  quiet h := Or.inl h
  mapped L s := GuestMapped ver env L m s.1 (SkewTableOk C)
  callback L x j s t :=
    Candidate L x.addr j ∧ (∃ cu, LoadFaultEntry ver env L m x.addr x.width cu s.1 (SkewTableOk C)) ∧
    AtCallback env s.1 ∧ (full C ver env hw hsys hmem).call s.1 s.2 t.1 t.2
  sound := by
    rintro L x k ⟨s, g⟩ ⟨t, g'⟩ ⟨cand, ⟨cu, e⟩, hat, call⟩ valid
    refine ⟨.inr ⟨hat, call⟩, e.missed, ?_⟩
    have reply := (call.2.1 e.kind).1
    rcases reply _ _ _ _ _ e with ⟨j, o, eq⟩ | ⟨no, _⟩
    · change t = _ at eq
      subst t
      have he := o.cand.unique cand
      subst j
      have a := hw.ctx_canon
      have b := e.mapped.owned_canon _ .table
      have d := (e.mapped.owned_sep _ .table).1
      unfold HostSpan.canonicalLa48 la48UserLimit at a b
      unfold HostSpan.disjoint HostEnv.ctxSpan at d
      unfold HostEnv.ctxSpan at a
      dsimp only at a b d
      have lt := o.cand.lt
      obtain ⟨cells, frame⟩ := served_mem (s := s) (env := env) (tab := L.extPtr)
        (c := k) (len := ((L.ext k).reveal C).len) (by omega) (by omega) (by omega)
      have hm := patched (t := servedState env L.extPtr k ((L.ext k).reveal C).len s) hw e.mapped lt
        (cells.get (lo := L.extPtr.toNat + 32*k + 8) (List.mem_cons_self ..)) frame
      exact ⟨o, hm⟩
    · obtain ⟨j, o⟩ := e.mapped.ext_ok.opens e.missed valid.ok
      exact (no ⟨_, _, _, _, _, j, e, o⟩).elim

#trjitt_verify_axioms probes

theorem read_step (hw : EnvWf env) (hsys : MemorySyscalls sys)
    (hmem : env.answers = true → MemSyscalls.BuiltinMem sys) (g : HostSide)
    (hat : AtCallback env s)
    (e : LoadFaultEntry ver env L m x.addr x.width cu s (SkewTableOk C))
    (valid : x.Valid m) (o : Opens C L x.addr x.width k) :
    ∃ t, StepN (oracleMachine (full C ver env hw hsys hmem)) 1 (s, g) (t, g) ∧
      env.exitCode t = 0 ∧
      GuestMapped ver env (L.openRow C k) m t (SkewTableOk C) ∧
      (L.openRow C k).LoadHit m x.addr x.width ∧
      Run C m L [x] (L.openRow C k) [k] ∧
      Probes (probes C m ver env hw hsys hmem) L (s, g) [x] (t, g) 1 [k] := by
  let H := full C ver env hw hsys hmem
  let R := probes C m ver env hw hsys hmem
  obtain ⟨t, g', call⟩ := H.returns (g := g) (.inl (.inr ⟨_, _, _, _, _, e⟩))
  obtain ⟨_, hg⟩ := H.load_sound call e
  subst g'
  have cb : R.callback L x k (s, g) (t, g) :=
    ⟨o.cand, ⟨cu, e⟩, hat, call⟩
  have path : Probes R L (s, g) [x] (t, g) 1 [k] :=
    .ask (n := 0) (k := 0) (.zero _) cb (.stop _ _)
  obtain ⟨step, _, _, hm⟩ := R.sound cb valid
  exact ⟨t, .succ (ms₁ := (t, g)) step (.zero _), H.load_live call e valid.ok,
    hm, o.hit m, .openOne e.missed o (o.hit m) (.done _), path⟩

#trjitt_verify_axioms read_step

namespace Witness
open X64ServingHost (faultGuest)
open X64ServingHost.LazyReader.Witness (cap shut read8)

set_option maxRecDepth 20000 in
theorem read_step_witness (g : HostSide) :
    let K := shut.openRow cap 0
    ∃ t, StepN (oracleMachine
      (full cap .v3 Witness.env wf chargeOne_admitted.1.memory (fun e => absurd e (by decide))))
      1 (initial, g) (t, g) ∧ Witness.env.exitCode t = 0 ∧
      GuestMapped .v3 Witness.env K faultGuest t (SkewTableOk cap) ∧
      (shut.ext 0).len = 0 ∧ (K.ext 0).len = 8 ∧
      Run cap faultGuest shut [read8, read8] K [0] ∧
      Probes (probes cap faultGuest .v3 Witness.env wf chargeOne_admitted.1.memory (fun e => absurd e (by decide)))
        shut (initial, g) [read8] (t, g) 1 [0] := by
  have hat : AtCallback Witness.env initial := by unfold AtCallback; decide +kernel
  have req : Opens cap shut read8.addr read8.width 0 :=
    ⟨⟨by decide, by decide, fun j h1 h2 => by change j < 1 at h2; omega⟩, by decide⟩
  obtain ⟨t, step, ex, hm, hit, _, path⟩ :=
    read_step (s := initial) (x := read8) (env := Witness.env) wf chargeOne_admitted.1.memory
      (fun e => absurd e (by decide)) g hat entry (by decide +kernel) req
  exact ⟨t, step, ex, hm, rfl, by decide, .openOne entry.missed req hit (.hit hit (.done _)), path⟩

#trjitt_verify_axioms read_step_witness
end Witness
end Trjitt.Backend.Arm64SlowMem.LazyReader
