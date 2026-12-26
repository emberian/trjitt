import Trjitt.Decompile.Token2022Routes
import Trjitt.Decompile.Token2022Model
import Trjitt.Decompile.StepIndexedCpi

/-!
# Payment and CPI boundaries for arbitrary extension layouts

The paid result includes every output byte. The fee position is absolute
in the original serializer buffer. A hook is a suspension before the Rust
CPI, so the postcondition describes the transfer at that point and does
not predict the callee's decision or any transaction rollback.
-/
namespace Trjitt.Decompile.Token2022FullSpec
open Sbpf MainnetBench Layout Sym Token2022 Token2022Static StepIndexedCpi

variable {gaps : Bool} {elf b : ByteArray} {p : VerifiedProgram} {sys : SyscallHandler} {origin : StepOutcome}

def run (c : Cert elf gaps) (b : ByteArray) (sys : SyscallHandler) (cu : Int64) (fuel : Nat) :=
  runFuel c.prog sys fuel (t22Vm gaps c.image c.prog b cu)

def Payment (b out : ByteArray) (fee : Nat) (pos : Option Nat) : Prop :=
  fee.toUInt64.toNat = fee ∧ Balances b out (fields b) fee.toUInt64 ∧
  match pos with
  | none => fee = 0 ∧ out = credited b 0
  | some i => out = withhold i (credited b fee.toUInt64) fee.toUInt64 ∧
              balance out i = balance b i + fee

/-- PC 44340 is checked by Site.fetch and Site.pc, including for the
combined fee and hook case. Hook flags may have been written since payment. -/
structure Invocation (b : ByteArray) (p : VerifiedProgram) (sys : SyscallHandler)
    (origin : StepOutcome) (fee : Nat) (pos : Option Nat) where
  call : Hook.Site p sys origin
  paid : Balances b call.args.mem.input.data (fields b) fee.toUInt64
  withheld : ∀ i, pos = some i → balance call.args.mem.input.data i = balance b i + fee

def SpecOutcome.Matches (b : ByteArray) (p : VerifiedProgram) (sys : SyscallHandler)
    (origin : StepOutcome) : SpecOutcome → Prop
  | .unsupported => False
  | .reject _ => ∃ out, origin = .halt .ok out ∧ out.getReg 0 ≠ 0
  | .self => ∃ out, origin = .halt .ok out ∧ out.getReg 0 = 0 ∧
      readU64LE out.mem.input.data src = readU64LE b src
  | .paid fee pos => ∃ out, origin = .halt .ok out ∧ out.getReg 0 = 0 ∧
      Payment b out.mem.input.data fee pos
  | .hook _ fee pos => Nonempty (Invocation b p sys origin fee pos)

structure Credit (b : ByteArray) (p : VerifiedProgram) (sys : SyscallHandler)
    (origin : StepOutcome) (fee : Nat) (pos : Option Nat) where
  cursor : Cursor p sys origin
  paid : Payment b cursor.vm.mem.input.data fee pos

/-- Specialize the compiled stores at the debit join. The pure TLV fold
supplies the *candidate* fee, which must agree with the program's operands.
The authority may be the owner or a delegate. -/
def credit (x : Cursor p sys origin) (g : Graph p) (b : ByteArray)
    (fee : Nat) (pos : Option Nat) : Except String (Credit b p sys origin fee pos) := do
  let f := fields b
  let v := fee.toUInt64
  let debit ← x.seek g 31775
  let pre := debit.vm.mem.input.data
  if h : v.toNat = fee ∧ pre = stamp b f ∧ Bounds pre f v then
    let y ← postBalances debit f v
    have same : SameInputs b pre f := by rw [h.2.1]; exact stamp_inputs b
    have bal : Balances b y.val.vm.mem.input.data f v := by
      rw [y.property]; exact settle_correct same h.2.2
    have image : y.val.vm.mem.input.data = credited b v :=
      y.property.trans (congrArg (fun d => settle f d v) h.2.1)
    match hp : pos with
    | none =>
      if hz : fee = 0 then
        return ⟨y.val,h.1,bal,by rw [hp]; exact ⟨hz, by subst fee; exact image⟩⟩
      else throw "positive fee without a destination fee record"
    | some i =>
      let w ← y.val.seek g 31807
      let before := w.vm.mem.input.data
      if hw : before = y.val.vm.mem.input.data ∧ readU64LE before i = readU64LE b i ∧
          (src + 8 ≤ supply f ∧ supply f + 8 ≤ dst f ∧ dst f + 8 ≤ i) ∧
          (i+8 ≤ before.size ∧ balance before i + v.toNat < 2^64) then
        let z ← postWithheld w i v
        have law := withhold_correct (show Balances b before f v by rw [hw.1]; exact bal)
          hw.2.2.1 hw.2.2.2 hw.2.1
        return ⟨z.val,h.1,by rw [z.property]; exact law.1,
          by
            rw [hp]
            exact ⟨z.property.trans (congrArg (fun d => withhold i d v) (hw.1.trans image)),
              by rw [z.property]; exact law.2.trans (by rw [h.1])⟩⟩
      else throw "fee amount, frame, or overflow check failed"
  else throw "debit frame, fee width, or balance bounds failed"

def Credit.invoke {fee : Nat} {pos : Option Nat} (y : Credit b p sys origin fee pos)
    (g : Graph p) : Except String (Invocation b p sys origin fee pos) := do
  let call ← Hook.atCall (← y.cursor.seek g 44340)
  let buf := call.args.mem.input.data
  if h : SameInputs y.cursor.vm.mem.input.data buf (fields b) then
    have paid : Balances b buf (fields b) fee.toUInt64 := by
      unfold Balances balance
      rw [h.1,h.2.1,h.2.2.1]
      exact y.paid.2.1
    match hp : pos with
    | none => return ⟨call,paid,by simp [hp]⟩
    | some i =>
      if hi : balance buf i = balance b i + fee then
        return ⟨call,paid,by rw [hp]; exact fun _ e => Option.some.inj e ▸ hi⟩
      else throw "withheld amount changed before invocation"
  else throw "payment changed before invocation"

/-- A proof-producing check for additional successful layouts. The
instruction semantics proves the stores. No output buffer is supplied. -/
def checkPayment (c : Cert elf gaps) (b : ByteArray) (sys : SyscallHandler)
    (cu : Int64) (fuel : Nat) (env : Context) :
    Except String (PLift ((evalTransferCheckedSpec b env).Matches b c.prog sys
      (run c b sys cu fuel))) := do
  let x := Cursor.start c.prog sys fuel (t22Vm gaps c.image c.prog b cu)
  let g := compile c.prog
  match he : evalTransferCheckedSpec b env with
  | .paid fee pos =>
    let y ← credit x g b fee pos
    let t ← finishFramed y.cursor g
    have pay : Payment b t.val.mem.input.data fee pos := by rw [t.property.2.2]; exact y.paid
    return ⟨by rw [he]; exact ⟨t.val,t.property.1,t.property.2.1,pay⟩⟩
  | .hook _ fee pos =>
    let call ← (← credit x g b fee pos).invoke g
    return ⟨by rw [he]; exact ⟨call⟩⟩
  | _ => throw "expected a payment or transfer hook"

theorem payment_sound (c : Cert elf gaps) (b : ByteArray) (sys : SyscallHandler)
    (cu : Int64) (fuel : Nat) (env : Context)
    (ok : (checkPayment c b sys cu fuel env).toOption.isSome) :
    (evalTransferCheckedSpec b env).Matches b c.prog sys (run c b sys cu fuel) := by
  cases h : checkPayment c b sys cu fuel env with
  | error _ => rw [h] at ok; cases ok
  | ok pf => exact pf.down

/-- Derive the indexed contract for all smaller budgets and future
worlds. Writes may touch unrelated account data, but not the stack,
heap, two balance words or mint supply. -/
theorem hook_callee {W : VmState → Contract.Footprint}
    (contract : Contract.CpiContract sys Contract.invokeRust W)
    (safe : ∀ s, Hook.Protects (W s) (fields b))
    (stack : ∀ s i, ¬(W s).stack i) (heap : ∀ s i, ¬(W s).heap i) (k : Nat) :
    SafeCallee (balanceWorld b) k () sys Contract.invokeRust := by
  intro j _ w _ s hb pub
  have hw := contract.within s hb.clean
  let t := Contract.after (sys Contract.invokeRust s)
  have keep (i : Nat) (hi : ∀ j, within64 i j → ¬(W s).input j) :
      readU64LE t.mem.input.data i = readU64LE s.mem.input.data i := by
    unfold t readU64LE readU32LE
    unfold within64 at hi
    repeat rw [hw.input _ (hi _ (by omega))]
  refine ⟨hw.budget,AgavePrivIsland.of_within hw (stack s) (heap s) (safe s),w,rfl,?_⟩
  change Balances b t.mem.input.data (fields b) 0
  unfold Balances balance
  rw [keep src (fun i hi => safe s i (.inl hi)),
    keep (dst (fields b)) (fun i hi => safe s i (.inr (.inl hi))),
    keep (supply (fields b)) (fun i hi => safe s i (.inr (.inr hi)))]
  exact pub

theorem hook_callee_inhabited (sc : SvmSyscalls.SyscallCfg) (b : ByteArray) (k : Nat) :
    ∃ sys, Contract.CpiContract sys Contract.invokeRust (fun _ => {}) ∧
      SafeCallee (balanceWorld b) k () sys Contract.invokeRust := by
  have hc := (Contract.builtin_cpi sc (fun _ => {})).1
  exact ⟨_,hc,hook_callee hc (fun _ _ _ => id) (fun _ _ => id) (fun _ _ => id) k⟩

#trjitt_verify_axioms hook_callee
#trjitt_verify_axioms hook_callee_inhabited

/-- Combine the physical footprint rule with the indexed public invariant,
covering abort as well as a returning hook and the entire residual program. -/
theorem hook_kripke (c : Cert elf gaps) (cu : Int64) (fuel : Nat)
    (x : Invocation b c.prog sys (run c b sys cu fuel) 0 none)
    {W : VmState → Contract.Footprint}
    (contract : Contract.CpiContract sys Contract.invokeRust W)
    (safe : ∀ s, Hook.Protects (W s) (fields b))
    (stack : ∀ s i, ¬(W s).stack i) (heap : ∀ s i, ¬(W s).heap i)
    {k : Nat}
    (budget : x.call.args.cu.toInt ≤ k) (left : cuNat x.call.args.cu + 1 ≤ x.call.left)
    {pre : Unit → VmState → Prop}
    (post : ∀ t, (balanceWorld b).privIsland x.call.args t →
      Balances b t.mem.input.data (fields b) 0 → pre () t)
    (rest : SafeProg (balanceWorld b) k () c.prog sys pre) :
    x.call.vm.pc = 44340 ∧
    run c b sys cu fuel = x.call.resume (sys Contract.invokeRust x.call.args) ∧
    Balances b (Contract.after (sys Contract.invokeRust x.call.args)).mem.input.data (fields b) 0 ∧
    Balances b (Contract.after (run c b sys cu fuel)).mem.input.data (fields b) 0 := by
  let pending : Hook.Pending b c.prog sys (run c b sys cu fuel) := ⟨x.call,x.paid⟩
  have frame := pending.protected contract (safe _)
  have callee := hook_callee contract safe stack heap k
  exact ⟨x.call.pc,frame.1,frame.2,(hook_pending_balances pending callee budget left post rest).2⟩

#trjitt_verify_axioms credit
#trjitt_verify_axioms Credit.invoke
#trjitt_verify_axioms checkPayment
#trjitt_verify_axioms payment_sound
#trjitt_verify_axioms hook_kripke
end Trjitt.Decompile.Token2022FullSpec
