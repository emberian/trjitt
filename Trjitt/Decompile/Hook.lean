import Trjitt.Decompile.TransferChecked
import Trjitt.Decompile.Contract

/-! A transfer hook is a real sBPF syscall with both return and abort
continuations. Its callee is any handler meeting `Contract.CpiContract`
for a writable footprint `W`. Authority to change account bytes is an
explicit premise of the caller. No loader, CPI meta validation or
transaction rollback is assumed. -/
namespace Trjitt.Decompile.Token2022.Hook
open Sbpf MainnetBench Contract

structure Site (p : VerifiedProgram) (sys : SyscallHandler) (origin : StepOutcome) where
  vm : VmState
  left : Nat
  pc : vm.pc = 44340
  fetch : Fetch p vm.pc (.callSyscall invokeRust)
  budget : ¬vm.cu ≤ 0
  link : origin = runFuel p sys (left + 1) vm

variable {p : VerifiedProgram} {sys : SyscallHandler} {origin : StepOutcome} {elf : ByteArray}

def atCall (x : Cursor p sys origin) : Except String (Site p sys origin) := do
  let s := x.vm
  if h : s.pc = 44340 ∧ s.pc < p.numSlots ∧
      p.insns[s.pc]? = some (some (.callSyscall invokeRust)) ∧ ¬s.cu ≤ 0 then
    match hn : x.left with
    | 0 => throw "no fuel for hook"
    | n+1 =>
      have hf : Fetch p s.pc (.callSyscall invokeRust) := by
        obtain ⟨lt, eq⟩ := getElem?_eq_some_iff.mp h.2.2.1
        exact ⟨h.2.1, (getElem!_pos p.insns s.pc lt).trans eq⟩
      return ⟨s, n, h.1, hf, h.2.2.2, by rw [x.link, hn]⟩
  else throw "expected a metered Rust CPI call at PC 44340"

/-- The state the callee sees: after the instruction's CU charge and PC
increment. -/
abbrev Site.args (x : Site p sys origin) : VmState := Contract.args x.vm

def Site.resume (x : Site p sys origin) : StepOutcome → StepOutcome
  | .cont t => runFuel p sys x.left t
  | .halt c t => .halt c {t with pc := x.vm.pc}

theorem Site.invoke_eq (x : Site p sys origin) :
    origin = x.resume (sys invokeRust x.args) := by
  refine x.link.trans ?_
  rw [run_syscall x.fetch x.budget]
  cases sys invokeRust x.args <;> rfl

/-- Construct a call boundary from the ELF entry, allowing the hook flag
writes made by Token-2022 itself before the CPI. -/
structure Pending (b : ByteArray) (p : VerifiedProgram) (sys : SyscallHandler)
    (origin : StepOutcome) where
  call : Site p sys origin
  paid : Balances b call.args.mem.input.data (fields b) 0

def pending (c : Image elf) (b : ByteArray) (sys : SyscallHandler) (cu : Int64) (n : Nat) :
    Except String (Pending b c.prog sys (execute c b sys cu n)) := do
  unless checkInstruction b do throw "expected TransferChecked"
  let x := Cursor.start c.prog sys n (scenarioVm c.loaded c.prog b cu)
  let y ← pay (← x.seek c.graph 31775) b 0
  let call ← atCall (← y.cursor.seek c.graph 44340)
  if h : SameInputs y.cursor.vm.mem.input.data call.args.mem.input.data (fields b) then
    have paid : Balances b call.args.mem.input.data (fields b) 0 := by
      unfold Balances balance
      rw [h.1, h.2.1, h.2.2.1]
      exact y.accounts
    return ⟨call, paid⟩
  else throw "protected fields changed before invocation"

/-- The footprint misses the two balances and the supply. -/
def Protects (W : Footprint) (f : Fields) :=
  ∀ j, within64 src j ∨ within64 (dst f) j ∨ within64 (supply f) j → ¬W.input j

private theorem preserve {e : Effects} {s t : VmState} (h : Within e s t)
    {i : Nat} (hw : ∀ j, within64 i j → ¬e.writes.input j) :
    readU64LE t.mem.input.data i = readU64LE s.mem.input.data i := by
  unfold readU64LE readU32LE
  unfold within64 at hw
  repeat rw [h.input _ (hw _ (by omega))]

/-- For every callee meeting the CPI contract with footprint `W`, the three
words survive the call when `W` misses them, on the continuing and the
aborting outcome alike. This says nothing about a later instruction. -/
theorem Pending.protected {b : ByteArray} (x : Pending b p sys origin) {W : VmState → Footprint}
    (contract : CpiContract sys invokeRust W) (safe : Protects (W x.call.args) (fields b)) :
    origin = x.call.resume (sys invokeRust x.call.args) ∧
    Balances b (after (sys invokeRust x.call.args)).mem.input.data (fields b) 0 := by
  refine ⟨x.call.invoke_eq, ?_⟩
  have h := contract.within x.call.args (args_cu x.call.budget)
  unfold Balances balance
  rw [preserve h (i := src) (fun j hj => safe j (.inl hj)),
    preserve h (i := dst (fields b)) (fun j hj => safe j (.inr (.inl hj))),
    preserve h (i := supply (fields b)) (fun j hj => safe j (.inr (.inr hj)))]
  exact x.paid

#trjitt_verify_axioms pending
#trjitt_verify_axioms Pending.protected
end Trjitt.Decompile.Token2022.Hook
