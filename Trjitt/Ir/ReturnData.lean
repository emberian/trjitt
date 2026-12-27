-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.PackedSem
import Trjitt.AxiomGate

/-!
# Return data at the end of a run

An optimizer pass keeps what the C caller sees of a run (`OutcomeObsEq`), and return data is not in that. It is kept all the same: `same_side`.
Only syscalls touch return data, so what counts is that both programs make the same last call. If they did not, some syscall handler would tell
them apart, one that stops the run at the call and shows in `r0` what it was called with. A pass is right for every handler, for this one too.

The meter orders the calls of a run. That needs handlers that give no units back (`SyscallsMetered`).
-/

namespace Trjitt.Ir.ReturnData

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend

set_option autoImplicit false

/-- No syscall gives units back. -/
def _root_.Trjitt.Ir.SyscallsMetered (sys : SyscallHandler) : Prop := ∀ hash vm vm', sys hash vm = .cont vm' → vm'.cu.toInt ≤ vm.cu.toInt

/-- Return data and the program that set it. -/
def side (vm : VmState) : ByteArray × ByteArray := (vm.returnData, vm.returnProgramId)

/-! ## 1. One step -/

/-- The two ends at which a caller asks for return data: `ok`, and out of units. -/
def Asked (code : ExitCode) : Prop := code = .ok ∨ code = .outOfCompute

/-- A step without a syscall leaves return data alone and gives no units back. -/
def Calm (st : PackedIrState) : PackedStepOutcome → Prop
  | .cont st' => side st'.vm = side st.vm ∧ st'.vm.cu.toInt ≤ st.vm.cu.toInt
  | .contSpan _ st' sv => (side st'.vm = side st.vm ∧ st'.vm.cu.toInt ≤ st.vm.cu.toInt) ∧ ∀ i, side (sv i) = side st.vm
  | .halt code vm => Asked code → side vm = side st.vm
  | .haltSpan _ code vm sv => (Asked code → side vm = side st.vm) ∧ ∀ i, side (sv i) = side st.vm

/-- A halt that keeps return data, or one at another end. -/
local macro "calm_halt" : tactic => `(tactic| first
  | exact fun _ => rfl
  | exact fun e => by rcases e with e | e <;> cases e
  | exact ⟨fun _ => rfl, fun _ => rfl⟩
  | exact ⟨fun e => by rcases e with e | e <;> cases e, fun _ => rfl⟩)

/-- What a step makes of a syscall's answer. -/
def after (pc : Nat) (f : VmState → Bool) : StepOutcome → PackedStepOutcome
  | .cont vm => .cont (PackedIrState.clearWins vm (f vm))
  | .halt c vm => .halt c { vm with pc := pc }

/-- A step asks the handler nothing, or it asks once and passes the answer on. -/
inductive Shape (p : PackedIrProg) (st : PackedIrState) : Prop
  | own (o : PackedStepOutcome) (h : ∀ sys, stepPackedIr p sys st = o) (calm : Calm st o)
  | call (hash : UInt32) (vm : VmState) (pc : Nat) (f : VmState → Bool) (cu : vm.cu.toInt < st.vm.cu.toInt) (hs : side vm = side st.vm)
      (h : ∀ sys, stepPackedIr p sys st = after pc f (sys hash vm))

theorem sub_le {cu : Int64} {c : Nat} (h : (c : Int) ≤ cu.toInt) : (cu - Int64.ofInt c).toInt = cu.toInt - c := by
  have h1 := cu.toInt_lt
  have h2 := cu.le_toInt
  rw [Int64.toInt_sub, Int64.toInt_ofInt]
  simp only [Int.bmod_def, show Int64.size = 2 ^ 64 from rfl]
  omega

theorem calm_cond {st next : PackedIrState} {cost : Nat} {f : Nat → Nat} (hs : side next.vm = side st.vm) (hc : next.vm.cu = st.vm.cu - Int64.ofInt cost) :
    Calm st (stepMacroCond st cost f next) := by
  have key : ¬ st.vm.cu.toInt < ((Nat.max 1 cost : Nat) : Int) → side next.vm = side st.vm ∧ next.vm.cu.toInt ≤ st.vm.cu.toInt := fun h => by
    refine ⟨hs, ?_⟩
    have : cost ≤ Nat.max 1 cost := Nat.le_max_right 1 cost
    rw [hc, sub_le (by omega)]; omega
  dsimp only [stepMacroCond]
  split
  · split <;> calm_halt
  · rename_i h
    split
    · exact key h
    · exact ⟨key h, fun _ => rfl⟩

theorem calm_fault {st : PackedIrState} {i : Nat} {code : ExitCode} {v : VmState} {f : Nat → GuestMem} (h : ¬ Asked code) : Calm st (stepMacroFaultAt st i code v f) := by
  dsimp only [stepMacroFaultAt]
  repeat' split
  all_goals first
    | exact fun e => absurd e h
    | exact ⟨fun e => absurd e h, fun _ => rfl⟩
    | calm_halt

theorem calm_cold {p : PackedIrProg} {st : PackedIrState} {r1 r2 : UInt8} {n : Nat} : Calm st (stepWinStorePairCold p st r1 r2 n) := by
  unfold stepWinStorePairCold
  dsimp only
  repeat' split
  all_goals first
    | exact calm_fault (by rintro (e | e) <;> cases e)
    | calm_halt
    | exact ⟨⟨rfl, by
        have := sub_le (cu := st.vm.cu) (c := 2) (by omega)
        show (st.vm.cu - 2).toInt ≤ _
        rw [show (2 : Int64) = Int64.ofInt ((2 : Nat) : Int) from rfl, this]; omega⟩, fun _ => rfl⟩

theorem calm_macro {p : PackedIrProg} {st : PackedIrState} (k : MacroKind) (a b c r0 r1 r2 r3 : UInt8) (x y : UInt32) :
    Calm st (stepMacroOp p st k a b c r0 r1 r2 r3 x y) := by
  have two : ¬ st.vm.cu.toInt < 2 → (st.vm.cu - 2).toInt ≤ st.vm.cu.toInt := fun h => by
    rw [show (2 : Int64) = Int64.ofInt ((2 : Nat) : Int) from rfl, sub_le (by omega)]; omega
  cases k with
  | pubkeyEqBranch =>
    unfold stepMacroOp; dsimp only
    repeat' split
    all_goals first
      | exact calm_cond rfl rfl
      | exact calm_fault (by rintro (e | e) <;> cases e)
      | calm_halt
  | winLoadPair64 =>
    unfold stepMacroOp; dsimp only
    split
    · calm_halt
    · split
      · calm_halt
      · rename_i h
        split
        · exact calm_fault (by rintro (e | e) <;> cases e)
        · exact ⟨⟨rfl, two h⟩, fun _ => rfl⟩
  | winStorePair64 =>
    unfold stepMacroOp; dsimp only
    split
    · split
      · split
        · calm_halt
        · rename_i h; exact ⟨⟨rfl, two h⟩, fun _ => rfl⟩
      · exact calm_cold
    · exact calm_cold
  | constUdiv64 | constUdiv32 =>
    unfold stepMacroOp stepMacroFixed; dsimp only
    repeat' split
    all_goals first
      | exact calm_cond rfl rfl
      | calm_halt
  | rot64Imm | rot32Imm | zextShift64 | sextShift64 | ubfx64 | shiftAdd64 | leaImm64 => unfold stepMacroOp stepMacroFixed; dsimp only; exact calm_cond rfl rfl
  | _ => unfold stepMacroOp; dsimp only; exact calm_cond rfl rfl

theorem shape_op {p : PackedIrProg} {st : PackedIrState} (hc : ¬ st.vm.cu ≤ 0) (op : IrOpView) (b : Bool) :
    (∃ o, (∀ sys, stepOpView p sys op st b = o) ∧ Calm st o) ∨
    ∃ hash vm pc f, vm.cu.toInt < st.vm.cu.toInt ∧ side vm = side st.vm ∧ ∀ sys, stepOpView p sys op st b = after pc f (sys hash vm) := by
  have h0 : 0 < st.vm.cu.toInt := by rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at hc; omega
  have one : (st.vm.cu - 1).toInt = st.vm.cu.toInt - 1 := by
    rw [show (1 : Int64) = Int64.ofInt ((1 : Nat) : Int) from rfl, sub_le (by omega)]; rfl
  have le : (st.vm.cu - 1).toInt ≤ st.vm.cu.toInt := by omega
  have own : (∀ sys, stepOpView p sys op st b = stepOpView p defaultSyscallHandler op st b) → Calm st (stepOpView p defaultSyscallHandler op st b) →
      ∃ o, (∀ sys, stepOpView p sys op st b = o) ∧ Calm st o := fun h1 h2 => ⟨_, h1, h2⟩
  cases op with
  | callSyscall hash =>
    exact .inr ⟨hash, { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 }, st.vm.pc, fun vm' => b && !p.isLeader vm'.pc, by show (st.vm.cu - 1).toInt < _; omega, rfl, fun sys => by
      unfold stepOpView after; rfl⟩
  | macroOp k a c d r0 r1 r2 r3 x y => exact .inl ⟨stepMacroOp p st k a c d r0 r1 r2 r3 x y, fun _ => rfl, calm_macro ..⟩
  | nop c => refine .inl (own (fun _ => rfl) ?_); unfold stepOpView stepMacroFixed; dsimp only; exact calm_cond rfl rfl
  | fusedCmpBranch =>
    refine .inl (own (fun _ => rfl) ?_)
    unfold stepOpView; dsimp only
    split
    · calm_halt
    · split
      · calm_halt
      · rename_i h
        refine ⟨⟨rfl, ?_⟩, fun _ => rfl⟩
        show (st.vm.cu - 1 - 1).toInt ≤ _
        have h : ¬ st.vm.cu - 1 ≤ 0 := h
        rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at h
        rw [show (1 : Int64) = Int64.ofInt ((1 : Nat) : Int) from rfl] at h one ⊢
        rw [sub_le (by omega)]; omega
  | _ =>
    refine .inl (own (fun _ => rfl) ?_)
    unfold stepOpView; dsimp only
    repeat' split
    all_goals first
      | exact ⟨rfl, le⟩
      | exact fun _ => rfl
      | calm_halt
      | exact ⟨by unfold PackedIrState.setWin; split <;> rfl, by unfold PackedIrState.setWin; split <;> exact le⟩

theorem shape (p : PackedIrProg) (st : PackedIrState) : Shape p st := by
  by_cases h1 : st.vm.cu ≤ 0
  · exact .own (.halt .outOfCompute st.vm) (fun sys => stepPackedIr_cu_le_zero p sys st h1) (by calm_halt)
  have go : ∀ (op : IrOpView) (st' : PackedIrState) (b : Bool), st'.vm = st.vm → (∀ sys, stepPackedIr p sys st = stepOpView p sys op st' b) → Shape p st := fun op st' b hv h => by
    rcases shape_op (p := p) (st := st') (by rw [hv]; exact h1) op b with ⟨o, h2, h3⟩ | ⟨hash, vm, pc, f, h2, h3, h4⟩
    · refine .own o (fun sys => (h sys).trans (h2 sys)) ?_
      unfold Calm at h3 ⊢; rw [hv] at h3; exact h3
    · exact .call hash vm pc f (by rw [← hv]; exact h2) (by rw [← hv]; exact h3) fun sys => (h sys).trans (h4 sys)
  by_cases h2 : st.vm.pc ≥ p.numSlots
  · exact .own (.halt .executionOverrun { st.vm with cu := st.vm.cu - 1 }) (fun sys => by unfold stepPackedIr; rw [ite_eq_right h1, ite_eq_left h2]) (by calm_halt)
  cases h3 : (st.coldMidBlock && !p.isLeader st.vm.pc) with
  | false => exact go (p.getSlot st.vm.pc) { st with coldMidBlock := false } false rfl fun sys => by unfold stepPackedIr; rw [ite_eq_right h1, ite_eq_right h2, h3]; rfl
  | true =>
    cases h4 : (p.getSlot st.vm.pc == .empty) with
    | true => exact .own (.halt .invalidCallTarget { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_UNSUPPORTED_INSN }) (fun sys => by unfold stepPackedIr; rw [ite_eq_right h1, ite_eq_right h2, h3, h4]; rfl) (by calm_halt)
    | false =>
      cases h5 : decodeAtWithMode p.version p.rawText st.vm.pc p.version.staticSyscalls with
      | ok i => exact go (.ofInsn i) st true rfl fun sys => by unfold stepPackedIr; rw [ite_eq_right h1, ite_eq_right h2, h3, h4, h5]; rfl
      | error e => exact .own (.halt .invalidCallTarget { st.vm with cu := st.vm.cu - 1, faultKind := FAULT_UNSUPPORTED_INSN }) (fun sys => by unfold stepPackedIr; rw [ite_eq_right h1, ite_eq_right h2, h3, h4, h5]; rfl) (by calm_halt)

/-! ## 2. The calls of a run -/

/-- What a syscall leaves of return data. -/
def left (sys : SyscallHandler) (x : UInt32 × VmState) : ByteArray × ByteArray :=
  match sys x.1 x.2 with
  | .cont vm | .halt _ vm => side vm

/-- The handler that stops a run at the first call with at most `c` units left, and shows `f` of the call in `r0`. -/
def stop (c : Int) (f : UInt32 × VmState → UInt64) (sys : SyscallHandler) : SyscallHandler := fun h vm =>
  if vm.cu.toInt ≤ c then .halt .ok { vm with regs := #[f (h, vm)] } else sys h vm

/-- A witness for reasoning about the last syscall. Units decrease along
    the list. On an `Asked` halt the last event determines the return side,
    or the initial side remains if the list is empty. `quiet` and `stops`
    describe probes with a modified handler. No field requires the list
    to contain every earlier call. -/
structure Ran (p : PackedIrProg) (sys : SyscallHandler) (n : Nat) (st : PackedIrState) (l : List (UInt32 × VmState)) : Prop where
  less  : ∀ x ∈ l, x.2.cu.toInt < st.vm.cu.toInt
  order : l.Pairwise fun x y => y.2.cu.toInt < x.2.cu.toInt
  ends  : ∀ code vm, Asked code → packedSemantics.runState p sys n st = .halt code vm → side vm = (l.getLast?.map (left sys)).getD (side st.vm)
  quiet : ∀ c f, (∀ x ∈ l, c < x.2.cu.toInt) → packedSemantics.runState p (stop c f sys) n st = packedSemantics.runState p sys n st
  stops : ∀ c f x, l.getLast? = some x → c = x.2.cu.toInt → ∃ vm, packedSemantics.runState p (stop c f sys) n st = .halt .ok vm ∧ vm.getReg 0 = f x

theorem run_succ (p : PackedIrProg) (sys : SyscallHandler) (n : Nat) (st : PackedIrState) : packedSemantics.runState p sys (n + 1) st =
    match stepPackedIr p sys st with
    | .halt c vm' => .halt c vm'
    | .cont st' => packedSemantics.runState p sys n st'
    | .contSpan extra st' sv => if extra ≤ n then packedSemantics.runState p sys (n - extra) st' else .halt .outOfCompute (sv (n + 1))
    | .haltSpan extra c vm' sv => if extra ≤ n then .halt c vm' else .halt .outOfCompute (sv (n + 1)) := by
  rw [PackedSemantics.runState]; rfl

/-- A run without calls. -/
theorem Ran.nil {p : PackedIrProg} {sys : SyscallHandler} {n : Nat} {st : PackedIrState} {o : StepOutcome} (h : ∀ sys, packedSemantics.runState p sys n st = o)
    (hs : ∀ code vm, Asked code → o = .halt code vm → side vm = side st.vm) : Ran p sys n st [] :=
  ⟨by simp, .nil, fun code vm k e => hs code vm k ((h sys).symm.trans e), fun _ _ _ => (h _).trans (h _).symm, fun _ _ _ e => by cases e⟩

/-- On from a state with the same return data and no more units. -/
theorem Ran.on {p : PackedIrProg} {sys : SyscallHandler} {n m : Nat} {st st' : PackedIrState} {l : List (UInt32 × VmState)} (R : Ran p sys m st' l)
    (h : ∀ sys, packedSemantics.runState p sys n st = packedSemantics.runState p sys m st') (hs : side st'.vm = side st.vm) (hc : st'.vm.cu.toInt ≤ st.vm.cu.toInt) :
    Ran p sys n st l :=
  ⟨fun x hx => Int.lt_of_lt_of_le (R.less x hx) hc, R.order, fun code vm k e => by rw [← hs]; exact R.ends code vm k ((h sys).symm.trans e),
    fun c f hx => by rw [h, h]; exact R.quiet c f hx, fun c f x e hc => by rw [h]; exact R.stops c f x e hc⟩

theorem ran (p : PackedIrProg) {sys : SyscallHandler} (hq : SyscallsMetered sys) : ∀ (n : Nat) (st : PackedIrState), ∃ l, Ran p sys n st l := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro st
    cases n with
    | zero => exact ⟨[], .nil (fun sys => by rw [PackedSemantics.runState]) fun _ _ _ e => by cases e; rfl⟩
    | succ n =>
      cases shape p st with
      | own o h calm =>
        have hr := fun sys => (run_succ p sys n st).trans (by rw [h sys])
        cases o with
        | halt c vm => exact ⟨[], .nil hr fun _ v k e => by cases e; exact calm k⟩
        | cont st' => obtain ⟨l, R⟩ := ih n (by omega) st'; exact ⟨l, R.on hr calm.1 calm.2⟩
        | contSpan d st' sv =>
          dsimp only at hr
          by_cases hd : d ≤ n
          · obtain ⟨l, R⟩ := ih (n - d) (by omega) st'
            exact ⟨l, R.on (fun sys => (hr sys).trans (ite_eq_left hd)) calm.1.1 calm.1.2⟩
          · exact ⟨[], .nil (fun sys => (hr sys).trans (ite_eq_right hd)) fun _ _ _ e => by cases e; exact calm.2 _⟩
        | haltSpan d c vm sv =>
          dsimp only at hr
          by_cases hd : d ≤ n
          · exact ⟨[], .nil (fun sys => (hr sys).trans (ite_eq_left hd)) fun _ _ k e => by cases e; exact calm.1 k⟩
          · exact ⟨[], .nil (fun sys => (hr sys).trans (ite_eq_right hd)) fun _ _ _ e => by cases e; exact calm.2 _⟩
      | call hash vm pc f cu hs h =>
        have hr := fun sys => (run_succ p sys n st).trans (by rw [h sys])
        have hit : ∀ c g, vm.cu.toInt ≤ c → ∃ v, packedSemantics.runState p (stop c g sys) (n + 1) st = .halt .ok v ∧ v.getReg 0 = g (hash, vm) := fun c g hc =>
          ⟨_, (hr _).trans (by rw [show stop c g sys hash vm = _ from ite_eq_left hc]; rfl), rfl⟩
        have miss : ∀ c g, c < vm.cu.toInt → stop c g sys hash vm = sys hash vm := fun c g hc => ite_eq_right (by omega)
        cases ha : sys hash vm with
        | halt code w =>
          have hr' : packedSemantics.runState p sys (n + 1) st = .halt code { w with pc := pc } := (hr sys).trans (by rw [ha]; rfl)
          refine ⟨[(hash, vm)], by simpa using cu, List.pairwise_singleton _ _, fun _ v _ e => ?_, fun c g hc => ?_, fun c g x e hc => ?_⟩
          · rw [hr'] at e; cases e
            show _ = left sys (hash, vm); unfold left; rw [ha]; rfl
          · rw [hr, miss c g (hc _ (List.mem_singleton.mpr rfl)), ha]; exact hr'.symm
          · cases e; exact hit c g (Int.le_of_eq hc.symm)
        | cont w =>
          have hw := hq _ _ _ ha
          obtain ⟨l, R⟩ := ih n (by omega) (PackedIrState.clearWins w (f w))
          have hr' : ∀ s, s hash vm = sys hash vm → packedSemantics.runState p s (n + 1) st = packedSemantics.runState p s n (PackedIrState.clearWins w (f w)) :=
            fun s e => (hr s).trans (by rw [e, ha]; rfl)
          have hl : ∀ x ∈ l, x.2.cu.toInt < vm.cu.toInt := fun x hx => Int.lt_of_lt_of_le (R.less x hx) hw
          refine ⟨(hash, vm) :: l, ?_, List.pairwise_cons.mpr ⟨fun x hx => hl x hx, R.order⟩, fun code v k e => ?_, fun c g hc => ?_, fun c g x e hc => ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact cu
            · exact Int.lt_trans (hl x hx) cu
          · have := R.ends code v k ((hr' sys rfl).symm.trans e)
            rw [this]
            cases l with
            | nil => show side w = left sys (hash, vm); unfold left; rw [ha]
            | cons y l => rw [List.getLast?_cons_cons]; rw [List.getLast?_eq_some_getLast (List.cons_ne_nil y l)]; rfl
          · have h0 := hc _ List.mem_cons_self
            rw [hr' _ (miss c g h0), hr' _ rfl]
            exact R.quiet c g fun x hx => hc x (List.mem_cons_of_mem _ hx)
          · cases l with
            | nil => cases e; exact hit c g (Int.le_of_eq hc.symm)
            | cons y l =>
              rw [List.getLast?_cons_cons] at e
              rw [hr' _ (miss c g (by rw [hc]; exact hl x (List.mem_of_getLast? e)))]
              exact R.stops c g x e hc

/-! ## 3. Two programs that no handler tells apart -/

theorem least {l : List (UInt32 × VmState)} (h : l.Pairwise fun x y => y.2.cu.toInt < x.2.cu.toInt) {x : UInt32 × VmState} (hx : l.getLast? = some x) :
    ∀ y ∈ l, x.2.cu.toInt ≤ y.2.cu.toInt := by
  obtain ⟨l', rfl⟩ := List.getLast?_eq_some_iff.mp hx
  intro y hy
  rcases List.mem_append.mp hy with hy | hy
  · exact Int.le_of_lt ((List.pairwise_append.mp h).2.2 y hy x (List.mem_singleton.mpr rfl))
  · rw [List.mem_singleton.mp hy]; exact Int.le_refl _

theorem stop_pcWf {sys : SyscallHandler} (h : SyscallPcWf sys) (c : Int) (f : UInt32 × VmState → UInt64) : SyscallPcWf (stop c f sys) := fun hash vm vm' hr e => by
  unfold stop at e
  split at e
  · cases e
  · exact h hash vm vm' hr e

/-- **The same return data.** `p` and `q` end alike from `vm0`, whatever the handler. Then an `ok`, or an end for want of units, finds the return data of `p` in the run
    of `q`. -/
theorem same_side {p q : PackedIrProg} {n : Nat} {vm0 : VmState}
    (E : ∀ sys, SyscallPcWf sys → OutcomeObsEq (packedSemantics.runFuel p sys n vm0) (packedSemantics.runFuel q sys n vm0))
    {sys : SyscallHandler} (hsys : SyscallPcWf sys) (hq : SyscallsMetered sys) {code : ExitCode} (hk : Asked code) {v w : VmState}
    (hv : packedSemantics.runFuel p sys n vm0 = .halt code v) (hw : packedSemantics.runFuel q sys n vm0 = .halt code w) :
    v.returnData = w.returnData ∧ v.returnProgramId = w.returnProgramId := by
  classical
  obtain ⟨l, P⟩ := ran p hq n { vm := vm0 }
  obtain ⟨m, Q⟩ := ran q hq n { vm := vm0 }
  -- a call that one of the two makes after the last call of the other tells them apart
  have alone : ∀ {a b : PackedIrProg} {la lb : List (UInt32 × VmState)} {vb : VmState}, Ran a sys n { vm := vm0 } la → Ran b sys n { vm := vm0 } lb →
      packedSemantics.runFuel b sys n vm0 = .halt code vb →
      (∀ f c, OutcomeObsEq (packedSemantics.runFuel a (stop c f sys) n vm0) (packedSemantics.runFuel b (stop c f sys) n vm0)) →
      ∀ x, la.getLast? = some x → (∀ y ∈ lb, x.2.cu.toInt < y.2.cu.toInt) → False := by
    intro a b la lb vb A B hb e x hx hy
    have e := e (fun _ => vb.getReg 0 + 1) x.2.cu.toInt
    obtain ⟨u, h1, h2⟩ := A.stops _ (fun _ => vb.getReg 0 + 1) x hx rfl
    have h3 := B.quiet _ (fun _ => vb.getReg 0 + 1) hy
    unfold PackedSemantics.runFuel at e hb
    rw [h1, h3, hb] at e
    have := (e.2.2.2.2.2 rfl).symm.trans h2
    have h4 := congrArg UInt64.toBitVec this
    change (vb.getReg 0).toBitVec = (vb.getReg 0).toBitVec + 1#64 at h4
    bv_omega
  have E' := fun f c => E (stop c f sys) (stop_pcWf hsys c f)
  have last : l.getLast? = m.getLast? := by
    cases hl : l.getLast? with
    | none =>
      cases hm : m.getLast? with
      | none => rfl
      | some y => exact (alone Q P hv (fun f c => (E' f c).symm) y hm (by rw [List.getLast?_eq_none_iff.mp hl]; simp)).elim
    | some x =>
      cases hm : m.getLast? with
      | none => exact (alone P Q hw E' x hl (by rw [List.getLast?_eq_none_iff.mp hm]; simp)).elim
      | some y =>
        have hx := least P.order hl
        have hy := least Q.order hm
        have h1 : ¬ x.2.cu.toInt < y.2.cu.toInt := fun h => alone P Q hw E' x hl fun z hz => Int.lt_of_lt_of_le h (hy z hz)
        have h2 : ¬ y.2.cu.toInt < x.2.cu.toInt := fun h => alone Q P hv (fun f c => (E' f c).symm) y hm fun z hz => Int.lt_of_lt_of_le h (hx z hz)
        have hc : x.2.cu.toInt = y.2.cu.toInt := by omega
        obtain ⟨u, a1, a2⟩ := P.stops _ (fun z => if z = x then 1 else 0) x hl rfl
        obtain ⟨u', b1, b2⟩ := Q.stops _ (fun z => if z = x then 1 else 0) y hm hc
        have e := E' (fun z => if z = x then 1 else 0) x.2.cu.toInt
        unfold PackedSemantics.runFuel at e
        rw [a1, b1] at e
        have := a2.symm.trans ((e.2.2.2.2.2 rfl).trans b2)
        rw [ite_eq_left rfl] at this
        by_cases hxy : y = x
        · rw [hxy]
        · rw [ite_eq_right hxy] at this; exact absurd this (by decide)
  have h1 := P.ends code v hk hv
  have h2 := Q.ends code w hk hw
  rw [last] at h1
  have := h1.trans h2.symm
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

#trjitt_verify_axioms shape
#trjitt_verify_axioms ran
#trjitt_verify_axioms same_side

end Trjitt.Ir.ReturnData
