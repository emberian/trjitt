-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64FundedWrapper
import Trjitt.Backend.Arm64FundedDivSim
import Trjitt.Backend.Arm64FundedDivMemory

/-!
# Funded A64 direct calls to unsigned arithmetic helpers

The shared checker identifies the function and computes the depth and CU
bound. A second check fixes just the decoded instructions on the paths we
expand. The target of the internal CALL is read from the verified program.
-/
set_option autoImplicit false
namespace Trjitt.Backend.Arm64FundedUdiv128
open Trjitt.Tactics.FrameSpec Trjitt.Sbpf Trjitt.Ir Trjitt.Decompile Trjitt.Decompile.Summary
open Trjitt.Decompile.Udiv128 hiding Sy
open Arm64Cold hiding Regs
open Arm64Funded Arm64FundedTrace Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64Encoder Arm64Emit Arm64ExtStepper Arm64ProofBase

inductive Helper where
  | division (d : Div) (g : Nat)
  | shift (d : Shift)
  deriving DecidableEq, Repr

def Helper.kind : Helper → Kind
  | .division .div _ => .div
  | .division .rem _ => .rem
  | .division .divmod _ => .divmod
  | .shift .left => .shl
  | .shift .right => .shr

def Helper.depth : Helper → Nat
  | .division d _ => d.depth
  | .shift _ => 0

def Helper.ptr : Helper → Bool
  | .division d _ => d.ptr
  | .shift _ => false

def Helper.accept (h : Helper) (p : VerifiedProgram) (f : Nat) : Bool := match h with
  | .division d g => layout p f d g
  | .shift d => shiftLayout p f d

def Helper.block (h : Helper) (bound off : Nat) := match h with
  | .division d _ => divCode d bound off
  | .shift d => shiftCode d bound

def identify (p : VerifiedProgram) (f : Nat) : Kind → Option Helper
  | .divmod => some (.division .divmod f)
  | .shl => some (.shift .left)
  | .shr => some (.shift .right)
  | .mul => none
  | k => do
    let some (.callImm g) ← p.insns[f+6]? | none
    return .division (if k = .div then .div else .rem) g

def accept (p : VerifiedProgram) (f off : Nat) (s : Spec) (h : Helper) :=
  decide (s.kind = h.kind ∧ s.regs = !h.ptr ∧ s.depth = h.depth ∧ s.bound < 4096 ∧
    (h.ptr = true → off ≤ 508)) && h.accept p f

def select (ir : PackedIrProg) (f off : Nat) : Option Arm64Funded.Block := do
  guard (frameOK ir.version ir.cfg && ir.rawText.size / 8 + 1 < 2^32)
  let .ok p := verifyProgramWithConfig ir.version ir.rawText ir.entryPc ir.cfg | none
  let s ← certifyAt p f
  let h ← identify p f s.kind
  guard (accept p f off s h)
  return h.block s.bound off

def emitCall (ir : PackedIrProg) (f off : Nat) (stub dst : UInt32) (b : CodeBuf) :=
  emit ir.version ir.cfg stub dst (select ir f off) b

variable {p : VerifiedProgram} {r : Regs} {z : Sy} {base : V} {img : ByteArray}
  {i slow off bound : Nat} {t : ArmState}

def Helper.post (h : Helper) (bound off : Nat) (z : Sy) (r : Regs) := match h with
  | .division d _ => DivPost d bound off z r
  | .shift d => ShiftPost d bound z r

theorem execute (h : Helper) (hb : bound < 4096) (ha : matchesArgs z r)
    (hr : (h.block bound off).size + slow < 2^18)
    (atCode : Placed base img i ((h.block bound off).words 0 slow)) (o : On base img i z t) :
    Go t (fun t' => ∃ b u, On base img (i + (h.block bound off).size + if b then slow else 0) u t' ∧
      h.post bound off z r b u) := by
  cases h with
  | division d _ => exact (div_correct d hb ha).run hr atCode o
  | shift d => exact (shift_correct d hb ha).run hr atCode o

def Helper.good (h : Helper) (bound off : Nat) (z : Sy) (r : Regs) := match h with
  | .division d _ => DivGood d bound off z r
  | .shift _ => funded bound 0 false 0 z.G

def Helper.cu (h : Helper) (r : Regs) := match h with
  | .division d _ => d.cu (route (d.n r) (d.den r))
  | .shift d => d.cu (span r.r3)

def Helper.regs (h : Helper) (r : Regs) := match h with
  | .division d _ => returned d (route (d.n r) (d.den r)) r
  | .shift d => shifted d (span r.r3) r

def Helper.memory (h : Helper) (off : Nat) (z : Sy) (r : Regs) := match h with
  | .division d _ => stores d off r (z.G 20) z.M
  | .shift _ => z.M

theorem Helper.paid {h : Helper} (hg : h.good bound off z r) : (bound : Int) ≤ (z.G 12).toInt := by
  cases h with
  | division d g => exact hg.1.1
  | shift d => exact hg.1

theorem Helper.done {h : Helper} {b : Bool} {u : Sy}
    (hg : h.good bound off z r) (hp : h.post bound off z r b u) :
    b = true ∧ view u = tuple (h.regs r) (z.G 12 - BitVec.ofNat 64 (h.cu r))
      (h.memory off z r) ∧ Kept z u := by
  cases h <;> cases b
  all_goals first | exact False.elim (hp.1 hg) | exact ⟨rfl,hp.2⟩

variable {sys : SyscallHandler} {s : Spec} {c : VmState} {f : Nat} {h : Helper}

theorem of_path {raw : ByteArray} {entry : Nat} {ver : Version} {cfg : AgaveConfig}
    (hv : verifyProgramWithConfig ver raw entry cfg = .ok p)
    (hl : raw.size / 8 + 1 < 2^32)
    (cer : certifyAt p f = some s) (chk : accept p f off s h)
    (call : Fetch p c.pc (.callImm f)) (ok : CallOk p c f)
    (sz : (enterCall p c f).regs.size = 11)
    (er : r = regs (enterCall p c f))
    (pre : Pre (vm p sys) s.depth s.len (enterCall p c f) r.r10 r.r1 c.mem)
    (valid : s.ok r)
    (priceIn : (z.G 12).toInt = c.cu.toInt - 1)
    (args : matchesArgs z r) (fund : h.good s.bound off z r)
    (hr : (h.block s.bound off).size + slow < 2^18)
    (atCode : Placed base img i ((h.block s.bound off).words 0 slow)) (start : On base img i z t)
    {R : Regs} {M : GuestMem} (path : Path p f r c.mem (h.cu r) R M)
    (restore : back R r = h.regs r) :
    let n := h.cu r
    let e := enterCall p c f
    let endState := leave e n R M
    let src := liftVerifiedProgramWithRaw p raw
    n = cost s r ∧ n = s.steps r ∧
    (X64FundedUdiv128.compileEffects p f s.bound).eval p.cfg r c.mem = (R,M) ∧
    Reaches p sys c (n+1) endState ∧
    (∀ fuel, packedSemantics.runFuel src sys (fuel+(n+1)) c =
      packedSemantics.runFuel src sys fuel endState) ∧
    Go t (fun u => ∃ y, On base img (i+(h.block s.bound off).size+slow) y u ∧
      view y = tuple (back R r) (z.G 12 - BitVec.ofNat 64 n) (h.memory off z r) ∧ Kept z y) := by
  obtain ⟨ha,_⟩ := Bool.and_eq_true_iff.mp chk
  have hb := (of_decide_eq_true ha).2.2.2.1
  have run := execute h hb args hr atCode start
  obtain ⟨paid,budget⟩ := X64FundedUdiv128.paid (p := p) (c := c) (f := f)
    (r15 := Int64.ofBitVec (z.G 12)) priceIn (Helper.paid fund)
  subst r
  obtain ⟨hn,_,fx,reach,_⟩ := exact_path (p := p) (st := enterCall p c f) (sys := sys)
    cer (by simp [enterCall]) sz pre valid budget path
  have guest := Reaches.cons (step_call call paid ok) reach
  refine ⟨hn,hn.trans (cost_eq _ _),fx,guest,?_,?_⟩
  · intro fuel
    rw [verifyProgramWithConfig_liftWithRaw_eq_sbpf _ _ _ _ _ hv hl,
        verifyProgramWithConfig_liftWithRaw_eq_sbpf _ _ _ _ _ hv hl]
    exact guest fuel
  · refine run.mono fun u ⟨b,y,e,hy⟩ => ?_
    obtain ⟨rfl,res⟩ := Helper.done fund hy
    rw [restore]
    exact ⟨y,e,res⟩

def Helper.final (h : Helper) (r : Regs) : Regs := match h with
  | .division d _ => d.result r
  | .shift d => shifted d (span r.r3) r

def Helper.written (h : Helper) (p : VerifiedProgram) (r : Regs) (m : GuestMem) : GuestMem := match h with
  | .division d _ => Arm64FundedUdiv128.memory p (d.entered p r) m
  | .shift _ => m

theorem restored (h : Helper) (r : Regs) :
    back (h.final r) r = h.regs r := by
  cases h with
  | division d _ => cases d <;> rfl
  | shift d =>
    change back (shifted d (span r.r3) r) r = shifted d (span r.r3) r
    cases d <;> cases span r.r3 <;> rfl

theorem layout_path {st : VmState} {m : GuestMem}
    (chk : accept p f off s h)
    (pre : Pre (vm p sys) s.depth s.len st r.r10 r.r1 m)
    (fund : h.good s.bound off z r) :
    s.ok r ∧ Path p f r m (h.cu r) (h.final r) (h.written p r m) := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp chk
  obtain ⟨hk,hr,hd,_⟩ := of_decide_eq_true ha
  cases h with
  | shift d =>
    constructor
    · intro x
      rw [hk] at x
      cases d <;> contradiction
    · cases d
      · exact left_path hb r m
      · exact right_path hb r m
  | division d g =>
    have hz : zeroHi d r := fund.2
    constructor
    · intro _
      have hn : (d.den r).toNat ≠ 0 := fun e => hz.2.2 (UInt64.toNat_inj.mp e)
      have eq : s.arg r 2 = d.den r := by
        unfold Spec.arg
        rw [hr]
        cases d <;> rfl
      unfold nat2
      rw [eq]
      omega
    · change layout p f d g = true at hb
      by_cases hd' : d.ptr = false
      · have dep : 1 ≤ s.depth := by rw [hd]; change 1 ≤ d.depth; cases d <;> decide
        obtain ⟨hs,hl⟩ := wrapper_reads pre dep
        have result := wrapper d hd' hb hz hs hl
        change Path p f r m _ _ (memory p (d.entered p r) m)
        rw [Div.entered,hd']
        exact result
      · have eq : d = .divmod := by cases d <;> first | rfl | contradiction
        subst d
        have he : accepts p g mRows = true ∧ g = f := by
          simpa only [layout,Div.ptr,decide_true,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] using hb
        exact divmod_path (he.2 ▸ he.1) hz (first_read pre)

theorem direct {raw : ByteArray} {entry : Nat} {ver : Version} {cfg : AgaveConfig}
    (hv : verifyProgramWithConfig ver raw entry cfg = .ok p)
    (hl : raw.size / 8 + 1 < 2^32)
    (cer : certifyAt p f = some s) (chk : accept p f off s h)
    (call : Fetch p c.pc (.callImm f)) (ok : CallOk p c f)
    (sz : (enterCall p c f).regs.size = 11)
    (er : r = regs (enterCall p c f))
    (pre : Pre (vm p sys) s.depth s.len (enterCall p c f) r.r10 r.r1 c.mem)
    (priceIn : (z.G 12).toInt = c.cu.toInt - 1)
    (args : matchesArgs z r) (fund : h.good s.bound off z r)
    (hr : (h.block s.bound off).size + slow < 2^18)
    (atCode : Placed base img i ((h.block s.bound off).words 0 slow)) (start : On base img i z t) :
    let R := h.final r
    let M := h.written p r c.mem
    let n := h.cu r
    let e := enterCall p c f
    let endState := leave e n R M
    let src := liftVerifiedProgramWithRaw p raw
    n = cost s r ∧ n = s.steps r ∧
    (X64FundedUdiv128.compileEffects p f s.bound).eval p.cfg r c.mem = (R,M) ∧
    Reaches p sys c (n+1) endState ∧
    (∀ fuel, packedSemantics.runFuel src sys (fuel+(n+1)) c =
      packedSemantics.runFuel src sys fuel endState) ∧
    Go t (fun u => ∃ y, On base img (i+(h.block s.bound off).size+slow) y u ∧
      view y = tuple (back R r) (z.G 12 - BitVec.ofNat 64 n) (h.memory off z r) ∧ Kept z y) := by
  obtain ⟨valid,path⟩ := layout_path chk pre fund
  exact of_path hv hl cer chk call ok sz er pre valid priceIn args fund hr atCode start path
    (restored h r)

#trjitt_verify_axioms execute
#trjitt_verify_axioms Helper.paid
#trjitt_verify_axioms Helper.done
#trjitt_verify_axioms of_path
#trjitt_verify_axioms restored
#trjitt_verify_axioms layout_path
#trjitt_verify_axioms direct
end Trjitt.Backend.Arm64FundedUdiv128
