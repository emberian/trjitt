-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.NativeChargeRun

/-!
# Reaching the syscall in a compiled block

A local packed path to a syscall identifies the stopping place uniquely.
The compiler can neither leave the block on a local edge nor report a
trap along this funded path. Extract the native steps to the actual slot
and the simulation that continues from there.
-/
set_option autoImplicit false
namespace Trjitt.Backend.NativeCharge.X86

open Trjitt.Sbpf Trjitt.Ir Trjitt.Ir.SkewMeter Trjitt.SkewSpan
open Trjitt.Tactics.FrameSpec TargetCfgSim X64BlockRun X64ProgramSim
open X64HostOracle (HostCallContract HostSide)
open MachPlanSliceProofs
open X64Emit X64SliceSim X64DriverTotal X64OpSimCall X64ReturnSites
open X64Adequacy X64Rel X64MemBetween X64WholeSim X64EntryLive
open X64ColdMacro (HaltsAt)

variable {ir : PackedIrProg} {sys : SyscallHandler} {p : MachPlan}
  {st x y : PackedIrState} {n k i : Nat} {hash : UInt32}

private theorem unique_next {c d : Nat} (a : Took ir sys c st x) (b : Took ir sys d st y) :
    x = y := by
  rcases a with ⟨a, -⟩ | ⟨_, a, -⟩ <;>
    rcases b with ⟨b, -⟩ | ⟨_, b, -⟩ <;> rw [a] at b <;> injection b <;> assumption

private theorem remaining (path : PPath ir sys n st x) (op : ir.getSlot x.vm.pc = .callSyscall hash)
    (other : PPath ir sys k st y) : ∃ r, PPath ir sys r y x := by
  induction other generalizing n with
  | refl => exact ⟨n, path⟩
  | step P _ h _ ih =>
    cases path with
    | refl => exact False.elim (P.quiet _ op)
    | step _ _ a rest =>
      cases unique_next a h
      exact ih rest

private theorem progress (path : PPath ir sys n st x) (op : ir.getSlot x.vm.pc = .callSyscall hash)
    (other : PPath ir sys k st y) (P : Plain ir y) :
    ¬ Short ir sys 0 y ∧ ∀ code v, ¬ HaltsAt ir sys code v y := by
  obtain ⟨r, tail⟩ := remaining path op other
  cases tail with
  | refl => exact False.elim (P.quiet _ op)
  | @step c _ _ z _ _ _ go _ =>
    have cont : ∀ code v, ¬ HaltsAt ir sys code v y := by
      intro code v halt
      rcases go with ⟨h, -⟩ | ⟨_, h, -⟩ <;>
        rcases halt with e | ⟨_, _, e⟩ <;> rw [h] at e <;> cases e
    obtain ⟨pos, ge, _, used⟩ := Took.exact P go
    refine ⟨?_, cont⟩
    rintro (low | ⟨_, _, b, low⟩ | ⟨_, _, h, _⟩)
    · omega
    · rw [← unique_next go b] at low
      omega
    · exact cont _ _ h

variable {arch : X64Arch} {a : X64Abi} {fast : Bool}
  {H : HostCallContract ir.version arch.profile (oracleEnv a) sys}
  {vm vmE : VmState} {m : X64Arch.MachineState × HostSide}

/-- No initial handoff state or register agreement at the syscall is
assumed. The starting point can be at a door or on a shared window edge. -/
theorem reaches_syscall (X : Setting arch a ir p fast H)
    (G : Guest ir p fast sys vm vmE st m.2)
    (start : Stood arch a ir p ((edges arch ir p) a) i vmE 0 st m.1.1)
    (units : UnitsOk st.vm)
    (funds : (((drvInp p).block i).blockMaxCu.toNat : Int) ≤ st.vm.cu.toInt)
    {ret : Nat} (ends : (Meter.scanOf ir (drvInp p).headers[i]!).1 = .host ret)
    (pre : GPath ir sys k {vm := vm} st)
    (path : PPath ir sys n st x) (op : ir.getSlot x.vm.pc = .callSyscall hash) :
    ∃ j t e cu, StepN (arch.oracleMachine H) j m t ∧
      HandAt ir p i cu e x ∧
      X64At arch.profile.feat a.codeBase (X64Safe.target.compile ⟨arch, a⟩ ir p).code
        (offAt ir p e) t.1.1 ∧
      stepSyscallYield? ir x = some (hash, syscallVm x) ∧
      balance t.1.1 = (syscallVm x).cu.toInt ∧
      balance t.1.1 = st.vm.cu.toInt - (n + 1 : Nat) ∧
      Accounts ir p.blocks (checkedMeter ir p.blocks (drvHasPro ir (drvInp p))) sys vm (n+k)
        (.running x) (balance t.1.1) (-1) ∧
      Moves arch a ir p fast (edges arch ir p) H vm x t := by
  have hi := start.1
  have paid : (meterAt ir p i).paid = (((drvInp p).block i).blockMaxCu.toNat : Int) := by
    have h := transfer (X.meter.block i (by rw [ofPlan_headers_size]; exact hi))
      (by rw [ends]; trivial)
    rw [(X64ProgramSim.header_eq hi).2.2] at h
    exact h
  have pass : ¬ Fails ir p i (st.vm.cu.toInt - 0) := by
    intro bad
    have := bad.2.1
    omega
  have W := ways X
  have R := stood_run X W.1.edge (W.1.ride i hi) (β := 0) (by decide)
    units.2 (by omega) funds G start
  rw [ite_eq_right pass] at R
  rcases R with out | ⟨l, j, last, t, e, cu, other, steps, guest, site, live⟩
  · have stuck : ∀ tgt, ¬ Exits ir p i tgt := by
      rintro tgt ⟨q, hs, lt, eq, way⟩
      rw [X.ends hi hs lt (by rw [(X.strides hi).2 q hs lt]; exact eq)] at ends
      rcases way with h | ⟨⟨_, h⟩, -⟩ | ⟨_, h⟩ <;> rw [h] at ends <;> cases ends
    cases out with
    | goes _ _ _ _ _ _ _ _ _ _ _ way _ => exact False.elim (stuck _ way)
    | next _ _ _ _ _ _ _ _ _ _ _ way _ _ => exact False.elim (stuck _ way)
    | edge _ _ _ _ _ _ _ _ _ _ _ way _ => exact False.elim (stuck _ way)
    | halts _ _ _ _ _ _ _ b P h _ _ _ _ _ _ _ => exact False.elim ((progress path op b P).2 _ _ h)
    | lost _ _ _ _ b P short _ _ _ _ => exact False.elim ((progress path op b P).1 short)
  · have host : ∃ h, ir.getSlot last.vm.pc = .callSyscall h := by
      have endEq := (site.laid X hi).ends.symm.trans ends
      have term := site.op
      generalize ir.getSlot last.vm.pc = b at term endEq ⊢
      rcases term with rfl | tr
      · cases endEq
      cases b <;> first | exact tr.elim | exact ⟨_, rfl⟩ | cases endEq
    obtain ⟨h, hop⟩ := host
    obtain ⟨r, tail⟩ := remaining path op other
    have same : last = x := by
      cases tail with
      | refl => rfl
      | step P _ _ _ => exact False.elim (P.quiet h hop)
    subst last
    obtain ⟨-, read, acc, yieldAt⟩ := hand X hi site live (ticks (pre.trans path.path))
    have call := yieldAt hash op
    refine ⟨j, t, e, cu, steps, site, ?_, call.1, call.2, ?_, acc, ?_⟩
    · rw [image]; exact live.2.1
    · have := path.exact.1
      omega
    · exact syscall_moves X W hi site op (gpath_units X path.path units) guest live

#trjitt_verify_axioms reaches_syscall

end Trjitt.Backend.NativeCharge.X86
