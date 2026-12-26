-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.MemorySyscalls
import Trjitt.Ir.ReturnData
import Trjitt.Ir.OkHalt

/-!
# Programs that call programs

`cpi`: the syscalls of a program whose calls into other programs run, for the reference interpreter. A call hands the caller's state to the runtime
(`Runtime.ask`), which refuses it, answers it by itself (a program that is native to the runtime), or starts another program. That program runs in a state of
its own, with its own registers, stack and heap, and its calls go one level less deep. When it ends with `ok` and `r0 = 0`, the runtime carries what it left
(`Left`: input, accounts, units, return data) back into the caller's state (`Runtime.back`). When it fails, the caller ends there, with the units that were left.

What a program is called with, and what comes back, is the runtime's business: `Runtime` is a parameter, and `γ` is what the runtime knows of an invocation,
such as the chain of callers and the rights of the accounts. `Runtime.Wf` says what native code needs of it. `cpi_targetWf` and `cpi_memory`: with that the
syscalls of every depth are ones that compiled code and its host can live with.

The interpreter gets one step more than the callee has units, which is always enough (`run_enough`), so no step bound shows in the meaning of a call.
-/

namespace Trjitt.Cpi

open Trjitt.Sbpf Trjitt.Ir

set_option autoImplicit false

/-! ## 1. The meaning of a call -/

/-- What a program that ended with `ok` leaves to the runtime. -/
structure Left where
  input    : ByteArray
  accounts : Array ByteArray
  r0       : UInt64
  cu       : Int64
  ret      : ByteArray × ByteArray

def Left.of (vm : VmState) : Left :=
  ⟨vm.mem.input.data, vm.mem.extRegions.map (·.data), vm.getReg 0, vm.cu, (vm.returnData, vm.returnProgramId)⟩

/-- How a program ended, as the runtime sees it: with `ok`, or not and with so many units left. -/
inductive Ended where
  | ok (l : Left)
  | failed (cu : Int64)

def Ended.of : StepOutcome → Ended
  | .halt .ok vm => .ok (.of vm)
  | .halt _ vm | .cont vm => .failed vm.cu

/-- What the runtime makes of a call. -/
inductive Ask (γ : Type) where
  /-- The caller ends here, with so many units left. -/
  | refuse (cu : Int64)
  /-- The runtime does it, and the caller goes on. -/
  | answer (vm : VmState)
  /-- A program runs, in invocation `c` from state `vm` on. -/
  | run (c : γ) (vm : VmState)

/-- **A runtime**, as far as calls between programs go. -/
structure Runtime (γ : Type) where
  /-- The syscalls that call a program. -/
  calls : UInt32 → Bool
  ask   : γ → UInt32 → VmState → Ask γ
  /-- The caller's state after the program of the last argument but one left the last one. `none`: that cannot be carried back. -/
  back  : γ → UInt32 → VmState → γ → Left → Option VmState
  /-- All other syscalls, by how much deeper calls may go and by invocation. -/
  base  : Nat → γ → SyscallHandler

variable {γ : Type}

/-- What the caller gets once the program it called has ended. -/
def Runtime.settle (K : Runtime γ) (c : γ) (h : UInt32) (vm : VmState) (c' : γ) : Ended → StepOutcome
  | .failed cu => .halt .syscallAbort { vm with cu := cu }
  | .ok l =>
    if l.r0 = 0 then
      match K.back c h vm c' l with
      | some vm' => .cont vm'
      | none => .halt .syscallAbort { vm with cu := l.cu }
    else .halt .syscallAbort { vm with cu := l.cu }

/-- One step more than there are units. -/
def enough (vm : VmState) : Nat := vm.cu.toInt.toNat + 1

/-- **The syscalls of invocation `c`, with calls that go at most `d` deep.** `P c` is the program of invocation `c`. -/
def cpi (P : γ → VerifiedProgram) (K : Runtime γ) : Nat → γ → SyscallHandler
  | 0, c => fun h vm => if K.calls h then .halt .syscallAbort vm else K.base 0 c h vm
  | d + 1, c => fun h vm =>
    if K.calls h then
      match K.ask c h vm with
      | .refuse cu => .halt .syscallAbort { vm with cu := cu }
      | .answer vm' => .cont vm'
      | .run c' v => K.settle c h vm c' (.of (runFuel (P c') (cpi P K d c') (enough v) v))
    else K.base (d + 1) c h vm

/-! ## 2. What native code needs of a runtime -/

/-- The caller goes on with other registers, units, return data and contents of what it may write, and everything else as it was. -/
structure Kept (vm vm' : VmState) : Prop where
  size   : vm'.regs.size = vm.regs.size
  fp     : vm'.getReg 10 = vm.getReg 10
  pc     : vm'.pc = vm.pc
  frames : vm'.frames = vm.frames
  mem    : MemWrites vm.mem vm'.mem

/-- The host takes the two states for one. -/
structure Alike (a b : VmState) : Prop where
  guest : SameGuest a b
  data  : a.returnData = b.returnData
  pid   : a.returnProgramId = b.returnProgramId

def AskAlike : Ask γ → Ask γ → Prop
  | .refuse a, .refuse b => a = b
  | .answer a, .answer b => Alike a b
  | .run c v, .run c' v' => c = c' ∧ v = v'
  | _, _ => False

/-- No syscall says that the units are gone while there are some. -/
def SyscallsBroke (sys : SyscallHandler) : Prop := ∀ hash vm vm', sys hash vm = .halt .outOfCompute vm' → vm'.cu.toInt ≤ 0

/-- **What native code needs of a runtime**: calls keep the caller's frame, give no units back, and depend on nothing the host does not see. -/
structure Runtime.Wf (K : Runtime γ) : Prop where
  base      : ∀ d c, TargetSyscallWf (K.base d c)
  baseMem   : ∀ d c, MemorySyscalls (K.base d c)
  baseUnits : ∀ d c, SyscallsMetered (K.base d c)
  baseBroke : ∀ d c, SyscallsBroke (K.base d c)
  answer    : ∀ {c h vm vm'}, K.ask c h vm = .answer vm' → Kept vm vm' ∧ vm'.cu.toInt ≤ vm.cu.toInt ∧ (0 ≤ vm.cu.toInt → 0 ≤ vm'.cu.toInt)
  run       : ∀ {c h vm c' v}, K.ask c h vm = .run c' v → RegsWf v ∧ v.cu.toInt ≤ vm.cu.toInt ∧ (0 ≤ vm.cu.toInt → 0 ≤ v.cu.toInt)
  back      : ∀ {c h vm c' v l vm'}, K.ask c h vm = .run c' v → K.back c h vm c' l = some vm' →
                Kept vm vm' ∧ vm'.cu.toInt ≤ l.cu.toInt ∧ (0 ≤ l.cu.toInt → 0 ≤ vm'.cu.toInt)
  askAlike  : ∀ {c h a b}, RegsWf a → RegsWf b → Alike a b → AskAlike (K.ask c h a) (K.ask c h b)
  backAlike : ∀ {c h a b c' v l}, RegsWf a → RegsWf b → Alike a b → K.ask c h a = .run c' v →
                match K.back c h a c' l, K.back c h b c' l with
                | some x, some y => Alike x y
                | none, none => True
                | _, _ => False

/-! ## 3. Units -/

theorem toInt_pred {cu : Int64} (h : ¬ cu ≤ 0) : (cu - 1).toInt = cu.toInt - 1 := by
  rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at h
  exact ReturnData.sub_le (c := 1) (by omega)

/-- What a step does to the units. Only a syscall can say `ok` and leave more. -/
def Spends (sys : SyscallHandler) (st : VmState) : StepOutcome → Prop
  | .cont st' => ¬ st.cu ≤ 0 ∧ st'.cu.toInt < st.cu.toInt
  | .halt code st' => (code = .outOfCompute → st'.cu.toInt ≤ 0) ∧
      (code = .ok → st'.cu.toInt ≤ st.cu.toInt ∨ ∃ h vm vm', vm.regs = st.regs ∧ sys h vm = .halt .ok vm')

theorem insn_units {p : VerifiedProgram} {sys : SyscallHandler} (hq : SyscallsMetered sys) (hb : SyscallsBroke sys) (st : VmState) : Spends sys st (stepInsn p sys st) := by
  have stop : ∀ {code : ExitCode} {w : VmState}, code ≠ .outOfCompute → code ≠ .ok → Spends sys st (.halt code w) := fun h1 h2 => ⟨fun e => absurd e h1, fun e => absurd e h2⟩
  unfold stepInsn
  by_cases h0 : st.cu ≤ 0
  · rw [ite_eq_left h0]
    exact ⟨fun _ => by rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at h0; exact h0, fun e => by cases e⟩
  rw [ite_eq_right h0]
  have h1 := toInt_pred h0
  have lt : (st.cu - 1).toInt < st.cu.toInt := by omega
  have go : ∀ {w : VmState}, w.cu = st.cu - 1 → Spends sys st (.cont w) := fun e => ⟨h0, by rw [e]; exact lt⟩
  by_cases h2 : st.pc ≥ p.numSlots
  · rw [ite_eq_left h2]; exact stop (by decide) (by decide)
  rw [ite_eq_right h2]
  cases p.insns[st.pc]! with
  | none => exact stop (by decide) (by decide)
  | some insn =>
    cases insn with
    | callSyscall hash =>
      dsimp only
      cases hs : sys hash { st with cu := st.cu - 1, pc := st.pc + Insn.slots (.callSyscall hash) } with
      | cont st' => exact ⟨h0, Int.lt_of_le_of_lt (hq _ _ _ hs) lt⟩
      | halt code st' => exact ⟨fun e => by subst e; exact hb _ _ st' hs, fun e => by subst e; exact .inr ⟨hash, { st with cu := st.cu - 1, pc := st.pc + Insn.slots (.callSyscall hash) }, st', rfl, hs⟩⟩
    | exit =>
      dsimp only
      by_cases hf : st.frames.size > 0
      · rw [ite_eq_left hf]; exact go rfl
      · rw [ite_eq_right hf]; exact ⟨fun e => absurd e (by decide), fun _ => .inl (Int.le_of_lt lt)⟩
    | _ =>
      dsimp only
      repeat' split
      all_goals first
        | exact go rfl
        | exact stop (by decide) (by decide)

/-- A step keeps the registers there. -/
def Regs : StepOutcome → Prop
  | .cont st => RegsWf st
  | .halt _ _ => True

theorem insn_regs {p : VerifiedProgram} {sys : SyscallHandler} (hw : SyscallWf sys) {st : VmState} (hr : RegsWf st) : Regs (stepInsn p sys st) := by
  have hr1 : RegsWf { st with cu := st.cu - 1 } := hr
  have set : ∀ {s : VmState} (r : Reg) (v : UInt64), RegsWf s → RegsWf (s.setReg r v) := fun r v h => setReg_preserves_regsWf _ r v h
  have go : ∀ {s w : VmState}, RegsWf s → w.regs = s.regs → Regs (.cont w) := fun h e => by show 11 ≤ _; rw [e]; exact h
  unfold stepInsn
  by_cases h0 : st.cu ≤ 0
  · rw [ite_eq_left h0]; trivial
  rw [ite_eq_right h0]
  by_cases h2 : st.pc ≥ p.numSlots
  · rw [ite_eq_left h2]; trivial
  rw [ite_eq_right h2]
  cases p.insns[st.pc]! with
  | none => trivial
  | some insn =>
    cases insn with
    | callSyscall hash =>
      dsimp only
      cases hs : sys hash { st with cu := st.cu - 1, pc := st.pc + Insn.slots (.callSyscall hash) } with
      | cont st' => exact hw _ _ _ (show RegsWf { st with cu := st.cu - 1, pc := st.pc + Insn.slots (.callSyscall hash) } from hr) hs
      | halt code st' => trivial
    | exit =>
      dsimp only
      by_cases hf : st.frames.size > 0
      · rw [ite_eq_left hf]; exact go (set _ _ (set _ _ (set _ _ (set _ _ (set _ _ hr1))))) rfl
      · rw [ite_eq_right hf]; trivial
    | _ =>
      dsimp only
      repeat' split
      all_goals first
        | trivial
        | exact go hr1 rfl
        | exact go (set _ _ hr1) rfl

/-- **With more steps than units a run ends by itself.** What says that the units are gone means it. -/
theorem run_enough {p : VerifiedProgram} {sys : SyscallHandler} (hq : SyscallsMetered sys) (hb : SyscallsBroke sys) : ∀ (n : Nat) (st : VmState), st.cu.toInt < n →
    ∃ code w, runFuel p sys n st = .halt code w ∧ (code = .outOfCompute → w.cu.toInt ≤ 0)
  | 0, st, h => ⟨.outOfCompute, st, rfl, fun _ => by omega⟩
  | n + 1, st, h => by
    have u := insn_units (p := p) hq hb st
    unfold runFuel
    cases hs : stepInsn p sys st with
    | halt code w => rw [hs] at u; exact ⟨code, w, rfl, u.1⟩
    | cont st' => rw [hs] at u; exact run_enough hq hb n st' (by have := u.2; omega)

/-- More steps change nothing. -/
theorem run_more {p : VerifiedProgram} {sys : SyscallHandler} (hq : SyscallsMetered sys) (hb : SyscallsBroke sys) : ∀ (n m : Nat) (st : VmState), st.cu.toInt < n → st.cu.toInt < m →
    runFuel p sys n st = runFuel p sys m st
  | 0, 0, _, _, _ => rfl
  | 0, m + 1, st, h, _ => by
    have : st.cu ≤ 0 := by rw [Int64.le_iff_toInt_le, Int64.toInt_zero]; omega
    unfold runFuel stepInsn; rw [ite_eq_left this]
  | n + 1, 0, st, _, h => by
    have : st.cu ≤ 0 := by rw [Int64.le_iff_toInt_le, Int64.toInt_zero]; omega
    unfold runFuel stepInsn; rw [ite_eq_left this]
  | n + 1, m + 1, st, h1, h2 => by
    have u := insn_units (p := p) hq hb st
    unfold runFuel
    cases hs : stepInsn p sys st with
    | halt code w => rfl
    | cont st' => rw [hs] at u; exact run_more hq hb n m st' (by have := u.2; omega) (by have := u.2; omega)

/-- No run that ends with `ok` has more units than it began with. -/
theorem ok_units {p : VerifiedProgram} {sys : SyscallHandler} (hq : SyscallsMetered sys) (hb : SyscallsBroke sys) (hp : SyscallPcWf sys) (hn : SyscallsNotOk sys) :
    ∀ (n : Nat) (st w : VmState), RegsWf st → runFuel p sys n st = .halt .ok w → w.cu.toInt ≤ st.cu.toInt
  | 0, _, _, _, h => by cases h
  | n + 1, st, w, hr, h => by
    have u := insn_units (p := p) hq hb st
    unfold runFuel at h
    cases hs : stepInsn p sys st with
    | halt code v =>
      rw [hs] at u h; cases h
      rcases u.2 rfl with h | ⟨hash, vm, vm', e, h⟩
      · exact h
      · exact absurd h (hn _ _ _ (by rw [e]; exact hr))
    | cont st' =>
      rw [hs] at u h
      have := ok_units hq hb hp hn n st' w (by have := insn_regs (p := p) hp.toSyscallWf hr; rw [hs] at this; exact this) h
      have := u.2; omega

/-- What a step from units in range leaves. Only a syscall can say `ok` and leave fewer than none. -/
def Range (sys : SyscallHandler) (st : VmState) : StepOutcome → Prop
  | .cont st' => UnitsOk st'
  | .halt code w => code = .ok → 0 ≤ w.cu.toInt ∨ ∃ h vm vm', vm.regs = st.regs ∧ sys h vm = .halt .ok vm'

/-- A run that ends with `ok` does not end with fewer units than none. -/
theorem ok_range {p : VerifiedProgram} {sys : SyscallHandler} (hq : ∀ {hash vm vm'}, sys hash vm = .cont vm' → UnitsOk vm → UnitsOk vm') (hp : SyscallPcWf sys)
    (hn : SyscallsNotOk sys) : ∀ (n : Nat) (st w : VmState), RegsWf st → UnitsOk st → runFuel p sys n st = .halt .ok w → 0 ≤ w.cu.toInt
  | 0, _, _, _, _, h => by cases h
  | n + 1, st, w, hr, hu, h => by
    have key : Range sys st (stepInsn p sys st) := by
      have stop : ∀ {code : ExitCode} {w : VmState}, code ≠ .ok → Range sys st (.halt code w) := fun h1 e => absurd e h1
      unfold stepInsn
      by_cases h0 : st.cu ≤ 0
      · rw [ite_eq_left h0]; exact stop (by decide)
      rw [ite_eq_right h0]
      have h1 := toInt_pred h0
      have hpos : 0 < st.cu.toInt := by rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at h0; omega
      have hu1 : 0 ≤ (st.cu - 1).toInt ∧ (st.cu - 1).toInt < 2 ^ 62 := ⟨by omega, by have := hu.2; omega⟩
      have go : ∀ {w : VmState}, w.cu = st.cu - 1 → Range sys st (.cont w) := fun {w} e => by
        show 0 ≤ w.cu.toInt ∧ w.cu.toInt < 2 ^ 62; rw [e]; exact hu1
      by_cases h2 : st.pc ≥ p.numSlots
      · rw [ite_eq_left h2]; exact stop (by decide)
      rw [ite_eq_right h2]
      cases p.insns[st.pc]! with
      | none => exact stop (by decide)
      | some insn =>
        cases insn with
        | callSyscall hash =>
          dsimp only
          cases hs : sys hash { st with cu := st.cu - 1, pc := st.pc + Insn.slots (.callSyscall hash) } with
          | cont st' => exact hq hs hu1
          | halt code st' => exact fun e => by subst e; exact .inr ⟨hash, { st with cu := st.cu - 1, pc := st.pc + Insn.slots (.callSyscall hash) }, st', rfl, hs⟩
        | exit =>
          dsimp only
          by_cases hf : st.frames.size > 0
          · rw [ite_eq_left hf]; exact go rfl
          · rw [ite_eq_right hf]; exact fun _ => .inl hu1.1
        | _ =>
          dsimp only
          repeat' split
          all_goals first
            | exact go rfl
            | exact stop (by decide)
    unfold runFuel at h
    cases hs : stepInsn p sys st with
    | halt code v =>
      rw [hs] at key h; cases h
      rcases key rfl with h | ⟨hash, vm, vm', e, h⟩
      · exact h
      · exact absurd h (hn _ _ _ (by rw [e]; exact hr))
    | cont st' =>
      rw [hs] at key h
      exact ok_range hq hp hn n st' w (by have := insn_regs (p := p) hp.toSyscallWf hr; rw [hs] at this; exact this) key h

/-! ## 4. The syscalls of every depth -/

theorem Alike.withCu {a b : VmState} (h : Alike a b) (cu : Int64) : SameGuest { a with cu := cu } { b with cu := cu } := ⟨h.guest.regs, rfl, h.guest.mem⟩

theorem settle_kept {K : Runtime γ} (W : K.Wf) {c c' : γ} {h : UInt32} {vm v : VmState} (ha : K.ask c h vm = .run c' v) (e : Ended) :
    match K.settle c h vm c' e with
    | .cont vm' => Kept vm vm' ∧ ∃ l, e = .ok l ∧ vm'.cu.toInt ≤ l.cu.toInt ∧ (0 ≤ l.cu.toInt → 0 ≤ vm'.cu.toInt)
    | .halt code vm' => code = .syscallAbort ∧ ∃ cu, vm' = { vm with cu := cu } := by
  unfold Runtime.settle
  cases e with
  | failed cu => exact ⟨rfl, cu, rfl⟩
  | ok l =>
    dsimp only
    by_cases h0 : l.r0 = 0
    · rw [ite_eq_left h0]
      cases hk : K.back c h vm c' l with
      | none => exact ⟨rfl, _, rfl⟩
      | some vm' => obtain ⟨h1, h2⟩ := W.back ha hk; exact ⟨h1, l, rfl, h2⟩
    · rw [ite_eq_right h0]; exact ⟨rfl, _, rfl⟩

/-- **What a call does to its caller**: it goes on with its frame as it was and no more units, or it ends with everything but the units as it was. -/
theorem call_kept {P : γ → VerifiedProgram} {K : Runtime γ} (W : K.Wf) {d : Nat} {c : γ} {h : UInt32} {vm : VmState} (hc : K.calls h = true) :
    match cpi P K d c h vm with
    | .cont vm' => Kept vm vm'
    | .halt code vm' => code = .syscallAbort ∧ ∃ cu, vm' = { vm with cu := cu } := by
  cases d with
  | zero => unfold cpi; rw [ite_eq_left hc]; exact ⟨rfl, vm.cu, rfl⟩
  | succ d =>
    unfold cpi; rw [ite_eq_left hc]
    cases ha : K.ask c h vm with
    | refuse cu => exact ⟨rfl, cu, rfl⟩
    | answer vm' => exact (W.answer ha).1
    | run c' v =>
      dsimp only
      have := settle_kept W ha (.of (runFuel (P c') (cpi P K d c') (enough v) v))
      revert this
      cases K.settle c h vm c' _ with
      | cont => exact fun h => h.1
      | halt => exact id

theorem cpi_base {P : γ → VerifiedProgram} {K : Runtime γ} {d : Nat} {c : γ} {h : UInt32} {vm : VmState} (hc : K.calls h = false) :
    cpi P K d c h vm = K.base d c h vm := by
  cases d <;> (unfold cpi; rw [ite_eq_right (by rw [hc]; decide)])

/-- A program that is called runs in a state of its own, and what is carried back into the caller's leaves the caller's frame pointer, read-only data and
    stack where they are. -/
theorem cpi_leaves {P : γ → VerifiedProgram} {K : Runtime γ} (W : K.Wf) (d : Nat) (c : γ) : SyscallPcWf (cpi P K d c) ∧ (∀ {h vm vm'}, cpi P K d c h vm = .cont vm' → vm'.getReg 10 = vm.getReg 10) ∧
    (∀ {h vm code vm'}, RegsWf vm → cpi P K d c h vm = .halt code vm' → vm'.getReg 10 = vm.getReg 10) ∧
    (∀ {h vm vm'}, RegsWf vm → cpi P K d c h vm = .cont vm' → vm'.mem.rodata.vaddr = vm.mem.rodata.vaddr) ∧
    ∀ {h vm vm'}, cpi P K d c h vm = .cont vm' → vm'.mem.stack.vaddr = vm.mem.stack.vaddr ∧ vm'.mem.stack.data.size = vm.mem.stack.data.size ∧
      vm'.mem.stack.writable = vm.mem.stack.writable := by
  have key : ∀ {h vm}, K.calls h = true → _ := fun {h vm} => call_kept (P := P) W (d := d) (c := c) (h := h) (vm := vm)
  refine ⟨fun h vm vm' hr e => ?_, fun {h vm vm'} e => ?_, fun {h vm code vm'} hr e => ?_, fun {h vm vm'} hr e => ?_, fun {h vm vm'} e => ?_⟩
  all_goals
    cases hc : K.calls h with
    | false => rw [cpi_base hc] at e; first | exact (W.base d c).pcWf _ _ _ hr e | exact (W.base d c).fp e | exact (W.base d c).haltFp hr e | exact (W.base d c).rodata hr e | exact (W.base d c).stack e
    | true =>
      have k := key (vm := vm) hc
      rw [e] at k
      first
        | exact ⟨by unfold RegsWf; rw [k.size]; exact hr, k.pc, k.frames⟩
        | exact k.fp
        | (obtain ⟨-, cu, rfl⟩ := k; rfl)
        | (show vm'.mem.rodata.vaddr = _; rw [k.mem.rodata])
        | exact ⟨(k.mem.flat .stack).vaddr, (k.mem.flat .stack).size, (k.mem.flat .stack).writable⟩

/-- No syscall of any depth halts with `ok`, says wrongly that the units are gone, or gives units back. -/
theorem cpi_units {P : γ → VerifiedProgram} {K : Runtime γ} (W : K.Wf) : ∀ (d : Nat) (c : γ),
    SyscallsMetered (cpi P K d c) ∧ SyscallsBroke (cpi P K d c) ∧ SyscallsNotOk (cpi P K d c) := by
  have rest : ∀ d c, SyscallsBroke (cpi P K d c) ∧ SyscallsNotOk (cpi P K d c) := fun d c => by
    constructor
    · intro h vm vm' e
      cases hc : K.calls h with
      | true => have k := call_kept (P := P) W (d := d) (c := c) (vm := vm) hc; rw [e] at k; cases k.1
      | false => rw [cpi_base hc] at e; exact W.baseBroke d c h vm vm' e
    · intro h vm vm' hr e
      cases hc : K.calls h with
      | true => have k := call_kept (P := P) W (d := d) (c := c) (vm := vm) hc; rw [e] at k; cases k.1
      | false => rw [cpi_base hc] at e; have w := (W.baseMem d c).writes h vm hr; rw [e] at w; exact w.1 rfl
  intro d
  induction d with
  | zero =>
    refine fun c => ⟨fun h vm vm' e => ?_, rest 0 c⟩
    cases hc : K.calls h with
    | true => unfold cpi at e; rw [ite_eq_left hc] at e; cases e
    | false => rw [cpi_base hc] at e; exact W.baseUnits 0 c h vm vm' e
  | succ d ih =>
    refine fun c => ⟨fun h vm vm' e => ?_, rest (d + 1) c⟩
    cases hc : K.calls h with
    | false => rw [cpi_base hc] at e; exact W.baseUnits _ c h vm vm' e
    | true =>
      unfold cpi at e; rw [ite_eq_left hc] at e
      cases ha : K.ask c h vm with
      | refuse => rw [ha] at e; cases e
      | answer => rw [ha] at e; cases e; exact (W.answer ha).2.1
      | run c' v =>
        rw [ha] at e; dsimp only at e
        have k := settle_kept W ha (.of (runFuel (P c') (cpi P K d c') (enough v) v))
        rw [e] at k
        obtain ⟨-, l, hl, h1, -⟩ := k
        obtain ⟨hv, h2, -⟩ := W.run ha
        cases ho : runFuel (P c') (cpi P K d c') (enough v) v with
        | cont => rw [ho] at hl; cases hl
        | halt code w =>
          rw [ho] at hl
          cases code <;> first | (cases hl; done) | skip
          cases hl
          have h3 := ok_units (ih c').1 (ih c').2.1 (cpi_leaves W d c').1 (ih c').2.2 _ _ _ hv ho
          exact Int.le_trans h1 (Int.le_trans h3 h2)

/-- **The units stay in range over the syscalls of every depth.** -/
theorem cpi_range {P : γ → VerifiedProgram} {K : Runtime γ} (W : K.Wf) : ∀ (d : Nat) (c : γ) {h : UInt32} {vm vm' : VmState},
    cpi P K d c h vm = .cont vm' → UnitsOk vm → UnitsOk vm' := by
  intro d
  induction d with
  | zero =>
    intro c h vm vm' e hu
    cases hc : K.calls h with
    | true => unfold cpi at e; rw [ite_eq_left hc] at e; cases e
    | false => rw [cpi_base hc] at e; exact (W.base 0 c).units e hu
  | succ d ih =>
    intro c h vm vm' e hu
    refine ⟨?_, Int.lt_of_le_of_lt ((cpi_units W (d + 1) c).1 _ _ _ e) hu.2⟩
    cases hc : K.calls h with
    | false => rw [cpi_base hc] at e; exact ((W.base _ c).units e hu).1
    | true =>
      unfold cpi at e; rw [ite_eq_left hc] at e
      cases ha : K.ask c h vm with
      | refuse => rw [ha] at e; cases e
      | answer => rw [ha] at e; cases e; exact (W.answer ha).2.2 hu.1
      | run c' v =>
        rw [ha] at e; dsimp only at e
        have k := settle_kept W ha (.of (runFuel (P c') (cpi P K d c') (enough v) v))
        rw [e] at k
        obtain ⟨-, l, hl, -, h1⟩ := k
        obtain ⟨hv, h2, h3⟩ := W.run ha
        cases ho : runFuel (P c') (cpi P K d c') (enough v) v with
        | cont => rw [ho] at hl; cases hl
        | halt code w =>
          rw [ho] at hl
          cases code <;> first | (cases hl; done) | skip
          cases hl
          exact h1 (ok_range (fun e => ih c' e) (cpi_leaves W d c').1 (cpi_units W d c').2.2 _ _ _ hv ⟨h3 hu.1, Int.lt_of_le_of_lt h2 hu.2⟩ ho)

/-- **Compiled code can live with the syscalls of every depth.** -/
theorem cpi_targetWf {P : γ → VerifiedProgram} {K : Runtime γ} (W : K.Wf) (d : Nat) (c : γ) : TargetSyscallWf (cpi P K d c) :=
  let ⟨h1, h2, h3, h4, h5⟩ := cpi_leaves (P := P) W d c
  ⟨h1, h2, h3, h4, h5, cpi_range W d c⟩

/-- **A host can answer the syscalls of every depth** from what compiled code hands it. -/
theorem cpi_memory {P : γ → VerifiedProgram} {K : Runtime γ} (W : K.Wf) (d : Nat) (c : γ) : MemorySyscalls (cpi P K d c) where
  writes := fun h vm hr => by
    cases hc : K.calls h with
    | false => rw [cpi_base hc]; exact (W.baseMem d c).writes h vm hr
    | true =>
      have k := call_kept (P := P) W (d := d) (c := c) (vm := vm) hc
      cases ho : cpi P K d c h vm with
      | cont vm' => rw [ho] at k; exact k.mem
      | halt code vm' => rw [ho] at k; obtain ⟨rfl, cu, rfl⟩ := k; exact ⟨by decide, .refl _⟩
  visible := fun h a b ha hb s h1 h2 => by
    cases hc : K.calls h with
    | false => rw [cpi_base hc, cpi_base hc]; exact (W.baseMem d c).visible h a b ha hb s h1 h2
    | true =>
      have al : Alike a b := ⟨s, h1, h2⟩
      cases d with
      | zero => unfold cpi; rw [ite_eq_left hc, ite_eq_left hc]; exact ⟨rfl, s⟩
      | succ d =>
        unfold cpi; rw [ite_eq_left hc, ite_eq_left hc]
        have k := W.askAlike (c := c) (h := h) ha hb al
        cases hx : K.ask c h a with
        | refuse x =>
          cases hy : K.ask c h b <;> rw [hx, hy] at k <;> first | exact k.elim | (cases k; exact ⟨rfl, al.withCu _⟩)
        | answer x =>
          cases hy : K.ask c h b <;> rw [hx, hy] at k <;> first | exact k.elim | exact ⟨k.guest, k.data, k.pid⟩
        | run c' v =>
          cases hy : K.ask c h b <;> rw [hx, hy] at k <;> first | exact k.elim | skip
          obtain ⟨rfl, rfl⟩ := k
          dsimp only
          generalize Ended.of (runFuel (P c') (cpi P K d c') (enough v) v) = e
          unfold Runtime.settle
          cases e with
          | failed cu => exact ⟨rfl, al.withCu _⟩
          | ok l =>
            dsimp only
            split
            · have k := W.backAlike (l := l) ha hb al hx
              cases h3 : K.back c h a c' l <;> cases h4 : K.back c h b c' l <;> rw [h3, h4] at k <;> first | exact k.elim | exact ⟨rfl, al.withCu _⟩ | exact ⟨k.guest, k.data, k.pid⟩
            · exact ⟨rfl, al.withCu _⟩

#trjitt_verify_axioms run_enough
#trjitt_verify_axioms run_more
#trjitt_verify_axioms cpi_targetWf
#trjitt_verify_axioms cpi_units
#trjitt_verify_axioms cpi_memory

end Trjitt.Cpi
