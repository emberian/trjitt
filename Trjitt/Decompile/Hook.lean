import Trjitt.Decompile.TransferChecked

/-! A transfer hook is a real sBPF syscall with both return and abort
continuations. Authority to change account bytes is an explicit premise of
the caller. No loader, CPI meta validation or transaction rollback is assumed. -/
namespace Trjitt.Decompile.Token2022.Hook
open Sbpf MainnetBench

abbrev invoke : UInt32 := 0xd7449092

theorem invoke_hash : invoke = ElfReloc.murmur3_32_str "sol_invoke_signed_rust" := by
  decide +kernel

/-- W is a set of physical input offsets, including any writable aliases.
The hook may replace those bytes arbitrarily, change r0, spend CU and set
return data. Everything else is framed, even on the VM's abort path. -/
structure Changes (W : Nat → Prop) (s t : VmState) : Prop where
  shape : ∃ r0, t = { s with regs := s.regs.set! 0 r0, cu := t.cu
                             mem := { s.mem with input := { s.mem.input with data := t.mem.input.data } }
                             returnData := t.returnData, returnProgramId := t.returnProgramId }
  budget : t.cu ≤ s.cu
  size : t.mem.input.data.size = s.mem.input.data.size
  frame : ∀ i, ¬W i → t.mem.input.data.get! i = s.mem.input.data.get! i

def after : StepOutcome → VmState
  | .cont t | .halt _ t => t

/-- The contract is local to this invocation, after the instruction's CU
charge and PC increment. It makes no termination or success promise. -/
def Contract (sys : SyscallHandler) (W : Nat → Prop) (s : VmState) : Prop :=
  Changes W s (after (sys invoke s))

structure Site (p : VerifiedProgram) (sys : SyscallHandler) (origin : StepOutcome) where
  vm : VmState
  left : Nat
  pc : vm.pc = 44340
  fetch : Fetch p vm.pc (.callSyscall invoke)
  budget : ¬vm.cu ≤ 0
  link : origin = runFuel p sys (left + 1) vm

variable {p : VerifiedProgram} {sys : SyscallHandler} {origin : StepOutcome} {elf : ByteArray}

def atCall (x : Cursor p sys origin) : Except String (Site p sys origin) := do
  let s := x.vm
  if h : s.pc = 44340 ∧ s.pc < p.numSlots ∧
      p.insns[s.pc]? = some (some (.callSyscall invoke)) ∧ ¬s.cu ≤ 0 then
    match hn : x.left with
    | 0 => throw "no fuel for hook"
    | n+1 =>
      have hf : Fetch p s.pc (.callSyscall invoke) := by
        obtain ⟨lt, eq⟩ := getElem?_eq_some_iff.mp h.2.2.1
        exact ⟨h.2.1, (getElem!_pos p.insns s.pc lt).trans eq⟩
      return ⟨s, n, h.1, hf, h.2.2.2, by rw [x.link, hn]⟩
  else throw "expected a metered Rust CPI call at PC 44340"

def Site.args (x : Site p sys origin) : VmState :=
  {x.vm with pc := x.vm.pc + 1, cu := x.vm.cu - 1}

def Site.resume (x : Site p sys origin) : StepOutcome → StepOutcome
  | .cont t => runFuel p sys x.left t
  | .halt c t => .halt c {t with pc := x.vm.pc}

theorem Site.invoke_eq (x : Site p sys origin) :
    origin = x.resume (sys invoke x.args) := by
  refine x.link.trans ?_
  rw [runFuel, stepInsn, ite_eq_right x.budget,
    ite_eq_right (Nat.not_le.mpr x.fetch.1), x.fetch.2]
  dsimp only [Insn.slots, args]
  cases sys invoke {x.vm with pc := x.vm.pc + 1, cu := x.vm.cu - 1} <;> rfl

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

def Protects (W : Nat → Prop) (f : Fields) :=
  ∀ j, within64 src j ∨ within64 (dst f) j ∨ within64 (supply f) j → ¬W j

private theorem preserve {W : Nat → Prop} {s t : VmState} (h : Changes W s t)
    {i : Nat} (hw : ∀ j, within64 i j → ¬W j) :
    readU64LE t.mem.input.data i = readU64LE s.mem.input.data i := by
  unfold readU64LE readU32LE
  unfold within64 at hw
  repeat rw [h.frame _ (hw _ (by omega))]

/-- The three words survive the call under this
disjointness contract. This says nothing about a later instruction. -/
theorem Pending.protected {b : ByteArray} (x : Pending b p sys origin) {W : Nat → Prop}
    (contract : Contract sys W x.call.args) (safe : Protects W (fields b)) :
    origin = x.call.resume (sys invoke x.call.args) ∧
    Balances b (after (sys invoke x.call.args)).mem.input.data (fields b) 0 := by
  refine ⟨x.call.invoke_eq, ?_⟩
  unfold Balances balance
  rw [preserve contract (i := src) (fun j hj => safe j (.inl hj)),
    preserve contract (i := dst (fields b)) (fun j hj => safe j (.inr (.inl hj))),
    preserve contract (i := supply (fields b)) (fun j hj => safe j (.inr (.inr hj)))]
  exact x.paid

#trjitt_verify_axioms invoke_hash
#trjitt_verify_axioms pending
#trjitt_verify_axioms Pending.protected
end Trjitt.Decompile.Token2022.Hook
