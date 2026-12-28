-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64FundedDiv64Host
import Trjitt.Backend.X64FundedDiv64Guards
import Trjitt.Backend.X64FundedSharedStub
import Trjitt.Backend.X64FundedUdiv128
import Trjitt.Backend.X64MemCopy
import Trjitt.Tactics.OpenPrivate

/-!
# A shared division stub is the call

`stub_run`: from the stub's entry the machine reaches the callee's ordinary prologue with nothing changed
but RAX, or it returns to the caller in the state behind the whole guest call. There is no premise about
the code: `site` admits only plans that `select_sound` speaks of, and that check is all the proof uses.
-/

set_option autoImplicit false
namespace Trjitt.Backend.X64FundedDiv64
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86 Trjitt.Sbpf Trjitt.Ir Trjitt.Decompile Trjitt.Decompile.Summary Trjitt.Decompile.Udiv128
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64Proofs Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64Adequacy Trjitt.Backend.X64Rel Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64OpSimMem Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64MemBetween Trjitt.Backend.X64OpSimAlu32
open Trjitt.Backend.X64ConstDivSeq Trjitt.Backend.FrameGuest
open Trjitt.Backend.X64BlockRun (GPath)
open Trjitt.Backend.X64FundedMulti3 (withTail withTail_get backToCaller)
open Trjitt.Backend.X64FundedMulti3.Native (Block Code regsCode Words applyWords translate Fits commitWords ready commit_inv Scratch
  Returned frameView boundary_view scratch_live)
open_private Trjitt.Backend.X64FundedMulti3.withTail_init from Trjitt.Backend.X64FundedMulti3
open_private Trjitt.Backend.X64FundedMulti3.Native.top_eq from Trjitt.Backend.X64FundedMulti3Window

variable {p : Profile} {a : X64Abi} {img : ByteArray} {ir : PackedIrProg}
  {vmE vm0 : VmState} {st : PackedIrState} {bias k kR i : Nat} {β : Int}
  {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop} {sys : SyscallHandler}
  {s t : State} {q : Plan} {d : Int32} {f : UInt32} {off : UInt32 → Nat}

/-! ## Where the frames are -/

/-- The helper runs one frame below the wrapper, and what it calls one frame further. All three are in the stack at this depth. -/
theorem frame_room (hbum : ir.version.manualStackFrameBump = false) (hgap : ir.cfg.enableStackFrameGaps = false)
    (hfs : ir.cfg.stackFrameSize = 4096) (hm : ir.cfg.maxCallDepth = 64)
    (hcov : StackCovers ir.version ir.cfg stackBase.toNat vm0.mem.stack.data.size (vm0.getReg 10))
    (hinv : FrameInv ir.version ir.cfg (vm0.getReg 10) st.vm)
    (hstk : st.vm.mem.stack.data.size = vm0.mem.stack.data.size) (hd : st.vm.frames.size < 61) :
    callFrameBump ir.version ir.cfg = 4096 ∧
    ∃ o, (st.vm.getReg 10).toNat = stackBase.toNat + o ∧ 4096 ≤ o ∧
      o + 12288 ≤ st.vm.mem.stack.data.size ∧ stackBase.toNat + o + 12288 < 2 ^ 64 := by
  have hb : callFrameBump ir.version ir.cfg = 4096 := by simp [callFrameBump, hbum, hgap, hfs]
  have hf : maxFrameIdx ir.cfg = 63 := by rw [maxFrameIdx, hm]
  obtain ⟨lo, hi, adr⟩ := hcov
  rw [hfs] at lo
  rw [hb, hf, show (4096 : UInt64).toNat = 4096 from rfl] at hi
  have hx : (st.vm.getReg 10).toNat = (vm0.getReg 10).toNat + st.vm.frames.size * 4096 := by
    rw [hinv.r10, hb, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', Nat.mod_mul_mod,
      show (4096 : UInt64).toNat = 4096 from rfl, Nat.add_mod_mod]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨hb, (st.vm.getReg 10).toNat - stackBase.toNat, by omega, by omega, by omega, by omega⟩

def placeAt (o : Nat) (d : Int32) : Place := ⟨((o : Int) + d.toInt).toNat, o⟩

/-- The host address of a word. -/
theorem cell_addr {arena : NativeArena} {o : Nat} {fp : UInt64} {g : Gprs} (hb : bias ≤ 3968)
    (hf : fp.toNat = stackBase.toNat + o) (ho : 4096 ≤ o) (hd : -4096 ≤ d.toInt ∧ d.toInt ≤ -16)
    (ht : g.rbp = x64HostFrameTop arena bias fp) {c : Cell} (hc : c.ok) :
    g.rbp + (cellDisp (Int32.ofInt bias) d c).toBitVec.signExtend 64 = Addr.add arena.stackPtr ((placeAt o d).at c) := by
  have key (n : Int) (hn : -4096 ≤ n ∧ n ≤ 12280) :
      g.rbp + (Int32.ofInt bias + Int32.ofInt n).toBitVec.signExtend 64 = Addr.add arena.stackPtr ((o : Int) + n).toNat := by
    rw [ht.trans (top_eq hf), ← Int32.ofInt_add, sext_ofInt _ (by omega), BitVec.ofInt_add, BitVec.ofInt_natCast, ← BitVec.add_assoc,
      BitVec.sub_add_cancel, BitVec.add_assoc]
    unfold Addr.add
    rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_add, ← BitVec.ofInt_natCast, Int.toNat_of_nonneg (by omega)]
  cases c with
  | out i =>
    simp only [Cell.ok] at hc
    have e := key (d.toInt + i) (by omega)
    rw [Int32.ofInt_add, Int32.ofInt_toInt] at e
    refine e.trans ?_
    simp only [placeAt, Place.at]
    congr 1; omega
  | frame i =>
    simp only [Cell.ok] at hc
    have e := key (i : Int) (by omega)
    refine e.trans ?_
    simp only [placeAt, Place.at]
    congr 1

/-! ## The variables of the walk -/

/-- The callee's registers at entry. -/
def inputs (ir : PackedIrProg) (st : PackedIrState) (f : UInt32) : Regs := Regs.ofArray (calledVm ir st f.toNat).regs

theorem input_reg (h : X64SimRel st.vm s) (i : Fin 10) :
    s.cpu.gpr.get (hostReg i) = ((inputs ir st f).get i.val).toBitVec := by
  have e : s.cpu.gpr.get (hostReg i) = ((calledVm ir st f.toNat).getReg i.val.toUInt8).toBitVec := by
    rw [h.2.2]
    exact congrArg UInt64.toBitVec (vmState_getReg_setReg_ne st.vm 10 i.val.toUInt8 _ (by
      intro he
      have e := congrArg UInt8.toNat he
      rw [fin10_toUInt8_toNat] at e
      change i.val = 10 at e; omega)).symm
  rw [e]
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => rfl

def rho (byReg : Bool) (r : Regs) (out x y z : UInt64) : Nat → UInt64
  | 0 => r.r10
  | 1 => out
  | 2 => if byReg then r.r1 else r.r2
  | 4 => if byReg then r.r3 else r.r4
  | 6 => r.r6
  | 7 => r.r7
  | 8 => r.r8
  | 9 => r.r9
  | 10 => r.r0
  | 11 => r.r5
  | 12 => x
  | 13 => y
  | 14 => z
  | _ => 0

theorem start_rel {P : Place} {v : VmState} {byReg : Bool} {r : Regs} {out x y z : UInt64}
    (hn : (if byReg then r.r2 else r.r3) = 0) (hd : (if byReg then r.r4 else r.r5) = 0) (ho : byReg = false → r.r1 = out) :
    Rel P (rho byReg r out x y z) v (start byReg f.toNat) r v.mem v.frames := by
  refine ⟨fun i hi => ?_, rfl, ⟨fun _ h => (by cases h), List.Pairwise.nil⟩, rfl, fun _ h => (by cases h)⟩
  match i, hi with
  | 0, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => rfl
  | 1, _ => cases byReg
            · exact ho rfl
            · rfl
  | 2, _ => cases byReg
            · rfl
            · exact hn
  | 3, _ => cases byReg
            · exact hn
            · rfl
  | 4, _ => cases byReg
            · rfl
            · exact hd
  | 5, _ => cases byReg
            · exact hd
            · rfl

/-- A condition of the operands for each of the two cases. -/
def Fits2 (div : Bool) (n d : UInt64) : Prop := if div then 2 * d.toNat ≤ n.toNat else n < d

def factsOf (div : Bool) : Facts := if div then half else less

theorem facts_hold {ρ : Nat → UInt64} {div : Bool} (hn : ρ 2 ≠ 0) (hd : ρ 4 ≠ 0) (h : Fits2 div (ρ 2) (ρ 4)) : Holds ρ (factsOf div) := by
  cases div
  · exact holds_less hn h
  · exact holds_half hd h

/-! ## What the body starts from -/

/-- The registers behind the load of the caller's `r10` and, with `div`, the DIV. -/
structure Entered (byReg div : Bool) (s : State) (fp : UInt64) (g : Gprs) : Prop where
  keep : ∀ r, r ≠ rax → r ≠ rdx → r ≠ rbx → g.get r = s.cpu.gpr.get r
  fp : g.rbx = fp.toBitVec
  quot : div = true → g.rax = (UInt64.ofBitVec (s.cpu.gpr.get (nReg byReg)) / UInt64.ofBitVec (s.cpu.gpr.get (dReg byReg))).toBitVec
  rem : div = true → g.rdx = (UInt64.ofBitVec (s.cpu.gpr.get (nReg byReg)) % UInt64.ofBitVec (s.cpu.gpr.get (dReg byReg))).toBitVec

theorem divq_zero (n d : UInt64) :
    (X64FundedUdiv128.divq n 0 d).quot = n / d ∧ (X64FundedUdiv128.divq n 0 d).rem = n % d := by
  have e : nat2 n 0 = n.toNat := by simp [nat2]
  have hn := n.toNat_lt
  constructor <;> apply UInt64.toNat_inj.mp
  · change (UInt64.ofNat (nat2 n 0 / d.toNat)).toNat = _
    rw [e, UInt64.toNat_ofNat', UInt64.toNat_div, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn)]
  · change (UInt64.ofNat (nat2 n 0 % d.toNat)).toNat = _
    rw [e, UInt64.toNat_ofNat', UInt64.toNat_mod, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hn)]

theorem enter_run {byReg div : Bool} {fp : UInt64} {sp : HostSpan} {o : Nat}
    (ht : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false) (hr : X86SpanPerm p.feat s sp .read) (hin : o + 48 ≤ sp.len)
    (hea : s.cpu.gpr.get rsp = Addr.add sp.base o) (hx : load64 s.proc.mm.mem (Addr.add sp.base (o + 40)) = fp.toBitVec)
    (hd : UInt64.ofBitVec (s.cpu.gpr.get (dReg byReg)) ≠ 0)
    (code : BytesAt p.feat s s.cpu.rip (fpBytes ++ (if div then divBytes byReg else []))) :
    ExecReach p s fun u => ∃ g, Entered byReg div s fp g ∧
      StateAt s u (s.cpu.rip.add (fpBytes ++ (if div then divBytes byReg else [])).length) g := by
  refine (ExecReach.of_steps (step_mov64rm p s rbx rsp 40 sp (o + 40) ht hac hr (by omega) (by
    rw [hea, ← addr_add_add]; rfl) code.append_left)).trans ?_
  intro u hu
  change StateAt s u _ (s.cpu.gpr.set rbx (load64 s.proc.mm.mem (Addr.add sp.base (o + 40)))) at hu
  rw [hx] at hu
  have k1 (r : X64Reg) (h : r ≠ rbx) : (s.cpu.gpr.set rbx fp.toBitVec).get r = s.cpu.gpr.get r := gprs_get_set_ne _ (Ne.symm h) _
  cases div with
  | false =>
    refine .refl ⟨_, ⟨fun r _ _ h => k1 r h, rfl, by simp, by simp⟩, ?_⟩
    rw [ite_eq_right (by decide), List.append_nil]
    exact hu
  | true =>
    rw [ite_eq_left rfl] at code ⊢
    let n := UInt64.ofBitVec (s.cpu.gpr.get (nReg byReg))
    let dv := UInt64.ofBitVec (s.cpu.gpr.get (dReg byReg))
    have nn : nReg byReg ≠ rbx := by cases byReg <;> decide
    have dn : dReg byReg ≠ rbx := by cases byReg <;> decide
    have dx : dReg byReg ≠ rdx := by cases byReg <;> decide
    have c1 := hu.bytesAt code.append_right
    change BytesAt p.feat u (s.cpu.rip.add fpBytes.length) (mov64rr rax (nReg byReg) ++ mov32ri rdx 0 ++ div64 (dReg byReg)) at c1
    rw [List.append_assoc, show s.cpu.rip.add fpBytes.length = u.cpu.rip from hu.rip_eq.symm] at c1
    let is : List (RegInsn p) := [iMov64rr p rax (nReg byReg), iMov32ri p rdx 0]
    have cb : BytesAt p.feat u u.cpu.rip (RegInsn.bytes is ++ div64 (dReg byReg)) := by
      have e : RegInsn.bytes is ++ div64 (dReg byReg) = mov64rr rax (nReg byReg) ++ (mov32ri rdx 0 ++ div64 (dReg byReg)) := by
        simp only [is, RegInsn.bytes, List.append_nil, List.append_assoc]; rfl
      rw [e]; exact c1
    refine (ExecReach.of_steps (RegInsn.exec is u hu.tf_false ⟨trivial, trivial, trivial⟩ cb.append_left)).trans ?_
    intro v hv
    have hg : v.cpu.gpr = ((s.cpu.gpr.set rbx fp.toBitVec).set rax n.toBitVec).set rdx 0 := by
      rw [hv.gprs_eq, hu.gprs_eq]
      change ((s.cpu.gpr.set rbx fp.toBitVec).set rax ((s.cpu.gpr.set rbx fp.toBitVec).get (nReg byReg))).set rdx _ = _
      rw [k1 _ nn]; rfl
    have c2 := hv.bytesAt cb.append_right
    rw [← hv.rip_eq] at c2
    have rr : dReg byReg = X64FundedUdiv128.divisorReg byReg := rfl
    rw [rr] at c2
    refine (ExecReach.of_steps (X64FundedUdiv128.hardware p v byReg n 0 dv hv.tf_false (by rw [hg]; rfl) (by rw [hg]; rfl)
      (by
        rw [← rr, hg, gprs_get_set_ne _ (Ne.symm dx), gprs_get_set_ne _ (Ne.symm (dReg_ne _)), k1 _ dn]) (UInt64.lt_iff_toNat_lt.mpr
          (Nat.pos_of_ne_zero fun e => hd (UInt64.toNat_inj.mp e))) c2)).mono ?_
    intro w hw
    obtain ⟨e1, e2⟩ := divq_zero n dv
    rw [e1, e2, hg] at hw
    have hh := (hu.trans hv).trans hw
    refine ⟨(((((s.cpu.gpr.set rbx fp.toBitVec).set rax n.toBitVec).set rdx 0).set rax (n / dv).toBitVec).set rdx (n % dv).toBitVec),
      ⟨fun r h1 h2 h3 => ?_, rfl, fun _ => rfl, fun _ => rfl⟩, ?_⟩
    rotate_left
    · rw [hv.rip_eq, hu.rip_eq, addr_add_add, addr_add_add] at hh
      have el : fpBytes.length + (RegInsn.bytes is).length + 3 = (fpBytes ++ divBytes byReg).length := by
        cases byReg <;> rfl
      rw [← el]
      exact hh
    · rw [gprs_get_set_ne _ (Ne.symm h2), gprs_get_set_ne _ (Ne.symm h1), gprs_get_set_ne _ (Ne.symm h2),
        gprs_get_set_ne _ (Ne.symm h1), k1 r h3]

#trjitt_verify_axioms enter_run
#trjitt_verify_axioms facts_hold
#trjitt_verify_axioms cell_addr

/-! ## The caller again -/

def restored (st : PackedIrState) (r : Regs) : Regs :=
  { r with r6 := st.vm.getReg 6, r7 := st.vm.getReg 7, r8 := st.vm.getReg 8, r9 := st.vm.getReg 9, r10 := st.vm.getReg 10 }

/-- The caller behind the call, `n` units having gone to the callee. -/
def resumeVm (ir : PackedIrProg) (st : PackedIrState) (f : UInt32) (n : Nat) (R : Regs) (m : GuestMem) : VmState :=
  { st.vm with
    pc := st.vm.pc + 1, mem := m, regs := withTail (restored st R) (calledVm ir st f.toNat),
    cu := st.vm.cu - Int64.ofInt ((n + 1 : Nat) : Int) }

theorem resume_eq (n : Nat) (R : Regs) (m : GuestMem) : backToCaller (calledVm ir st f.toNat) n R m = resumeVm ir st f n R m := by
  unfold backToCaller leave
  simp only [calledVm, Array.back!_push, Array.pop_push]
  have e : st.vm.cu - 1 - Int64.ofInt (n : Int) = st.vm.cu - Int64.ofInt ((n + 1 : Nat) : Int) := by
    rw [Nat.add_comm]; exact sub_ofInt st.vm.cu 1 n
  rw [e]; rfl

theorem resume_fp (n : Nat) (R : Regs) (m : GuestMem) : (resumeVm ir st f n R m).getReg 10 = st.vm.getReg 10 :=
  withTail_get (restored st R) (calledVm ir st f.toNat) (i := 10) (by decide)

theorem resume_boundary {n : Nat} {R : Regs} {g : Gprs} (m : GuestMem) (h : X64Boundary s st (β + 1)) (ht : t.cpu.rflags.tf = false)
    (hg : t.cpu.gpr = g)
    (h0 : g.rbx = R.r0.toBitVec) (h1 : g.rdi = R.r1.toBitVec) (h2 : g.rsi = R.r2.toBitVec) (h3 : g.r8 = R.r3.toBitVec)
    (h4 : g.r9 = R.r4.toBitVec) (h5 : g.r10 = R.r5.toBitVec) (h6 : g.r11 = s.cpu.gpr.r11) (h7 : g.r12 = s.cpu.gpr.r12)
    (h8 : g.r13 = s.cpu.gpr.r13) (h9 : g.r14 = s.cpu.gpr.r14) (hcu : g.r15 = s.cpu.gpr.r15 - BitVec.ofNat 64 n) :
    X64Boundary t { vm := resumeVm ir st f n R m } β := by
  refine ⟨⟨ht, ?_, fun i => ?_⟩, ?_⟩
  · change 11 ≤ (withTail (restored st R) (calledVm ir st f.toNat)).size
    rw [withTail, Array.size_append]
    exact Nat.le_add_right 11 _
  · rw [hg]
    change g.get (hostReg i) = (withTail (restored st R) (calledVm ir st f.toNat))[i.val.toUInt8.toNat]!.toBitVec
    rw [fin10_toUInt8_toNat, withTail_get _ _ (by omega)]
    match i with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
    | ⟨2, _⟩ => exact h2
    | ⟨3, _⟩ => exact h3
    | ⟨4, _⟩ => exact h4
    | ⟨5, _⟩ => exact h5
    | ⟨6, _⟩ => exact h6.trans (h.1.2.2 6)
    | ⟨7, _⟩ => exact h7.trans (h.1.2.2 7)
    | ⟨8, _⟩ => exact h8.trans (h.1.2.2 8)
    | ⟨9, _⟩ => exact h9.trans (h.1.2.2 9)
  · rw [hg]
    change g.r15 = (st.vm.cu - Int64.ofInt ((n + 1 : Nat) : Int)).toBitVec - BitVec.ofInt 64 β
    have hc : s.cpu.gpr.r15 = st.vm.cu.toBitVec - BitVec.ofInt 64 (β + 1) := h.2
    rw [hcu, hc, ← cu_debit_steps, BitVec.sub_sub, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add,
      show β + 1 + (n : Int) = β + ((n + 1 : Nat) : Int) by omega]

theorem funded {n : Nat} (h : X64Boundary s st (β + 1)) (hf : β = 0 ∨ 1024 ≤ st.vm.cu.toInt) (hn : n ≤ 1000)
    (hcu : (n : Int) ≤ s.cpu.gpr.r15.toInt) : Budget (calledVm ir st f.toNat) n := by
  change (n : Int) ≤ (st.vm.cu - 1).toInt
  rcases hf with e | e
  · subst β
    have hc : s.cpu.gpr.r15 = (st.vm.cu - 1).toBitVec := by
      have x := h.2.trans (cu_debit_step _ _)
      exact x.trans (BitVec.sub_zero _)
    rw [hc] at hcu; exact hcu
  · have hi := st.vm.cu.toInt_lt
    rw [Int64.toInt_sub, show (1 : Int64).toInt = 1 from rfl, Int.bmod_eq_of_le (by omega) (by omega)]
    omega

/-! ## One case -/

theorem host_reads {byReg div : Bool} {fp out : UInt64} {g : Gprs} {r : Regs} (E : Entered byReg div s fp g)
    (hr : ∀ i : Fin 10, s.cpu.gpr.get (hostReg i) = (r.get i.val).toBitVec) (h10 : r.r10 = fp + 4096)
    (hn : s.cpu.gpr.get (nHigh byReg) = 0) (hd : s.cpu.gpr.get (dHigh byReg) = 0) (ho : byReg = false → r.r1 = out) :
    Reads (rho byReg r out (UInt64.ofBitVec g.rcx) (UInt64.ofBitVec g.rax) (UInt64.ofBitVec g.rdx)) (host0 byReg div) g := by
  have h1 : s.cpu.gpr.rdi = r.r1.toBitVec := hr 1
  have h2 : s.cpu.gpr.rsi = r.r2.toBitVec := hr 2
  have h3 : s.cpu.gpr.r8 = r.r3.toBitVec := hr 3
  have h4 : s.cpu.gpr.r9 = r.r4.toBitVec := hr 4
  have h5 : s.cpu.gpr.r10 = r.r5.toBitVec := hr 5
  have hfp : g.rbx = ((T.add 1 FP (.k 0xFFFFFFFFFFFFF000)).den
      (rho byReg r out (UInt64.ofBitVec g.rcx) (UInt64.ofBitVec g.rax) (UInt64.ofBitVec g.rdx))).toBitVec := by
    rw [E.fp]
    change _ = (1 * r.r10 + 0xFFFFFFFFFFFFF000).toBitVec
    rw [h10, UInt64.one_mul, UInt64.add_assoc]
    rw [show (4096 : UInt64) + 0xFFFFFFFFFFFFF000 = 0 by decide, UInt64.add_zero]
  have k (x : X64Reg) (a : x ≠ rax) (b : x ≠ rdx) (c : x ≠ rbx) := E.keep x a b c
  intro x hx
  have mdl : ∀ ρ : Nat → UInt64, (mkMod N D).den ρ = ρ 2 % ρ 4 := fun ρ => den_mkMod N D
  have q1 := E.quot
  have q2 := E.rem
  cases byReg <;> rcases work_cases x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  -- pointer results
  · cases div
    · rfl
    · refine (q1 rfl).trans ?_
      change (UInt64.ofBitVec s.cpu.gpr.rsi / UInt64.ofBitVec s.cpu.gpr.r9).toBitVec = (r.r2 / r.r4).toBitVec
      rw [h2, h4]
  · rfl
  · cases div
    · rfl
    · refine (q2 rfl).trans ?_
      refine Eq.trans ?_ (congrArg UInt64.toBitVec (mdl _)).symm
      change (UInt64.ofBitVec s.cpu.gpr.rsi % UInt64.ofBitVec s.cpu.gpr.r9).toBitVec = (r.r2 % r.r4).toBitVec
      rw [h2, h4]
  · exact hfp
  · exact (k rdi (by decide) (by decide) (by decide)).trans (h1.trans (congrArg UInt64.toBitVec (ho rfl)))
  · exact (k rsi (by decide) (by decide) (by decide)).trans h2
  · exact (k r8 (by decide) (by decide) (by decide)).trans hn
  · exact (k r9 (by decide) (by decide) (by decide)).trans h4
  · exact (k r10 (by decide) (by decide) (by decide)).trans hd
  -- register results
  · cases div
    · rfl
    · refine (q1 rfl).trans ?_
      change (UInt64.ofBitVec s.cpu.gpr.rdi / UInt64.ofBitVec s.cpu.gpr.r8).toBitVec = (r.r1 / r.r3).toBitVec
      rw [h1, h3]
  · rfl
  · cases div
    · rfl
    · refine (q2 rfl).trans ?_
      refine Eq.trans ?_ (congrArg UInt64.toBitVec (mdl _)).symm
      change (UInt64.ofBitVec s.cpu.gpr.rdi % UInt64.ofBitVec s.cpu.gpr.r8).toBitVec = (r.r1 % r.r3).toBitVec
      rw [h1, h3]
  · exact hfp
  · exact (k rdi (by decide) (by decide) (by decide)).trans h1
  · exact (k rsi (by decide) (by decide) (by decide)).trans hn
  · exact (k r8 (by decide) (by decide) (by decide)).trans h3
  · exact (k r9 (by decide) (by decide) (by decide)).trans hd
  · exact (k r10 (by decide) (by decide) (by decide)).trans h5

/-- The debit and the checked code, as one block. -/
def caseBlock (p : Profile) (c : Case) (bias d : Int32) : Block p :=
  .math (regsCode [iAlu64ri p .sub (by decide) r15 (Int32.ofInt c.cost)] (fun _ => ⟨trivial, trivial⟩)) (block p bias d c.ops)

theorem caseBlock_bytes (c : Case) (bias d : Int32) : (caseBlock p c bias d).bytes = c.bytes bias d := by
  unfold caseBlock Case.bytes
  rw [Block.bytes, block_bytes]
  congr 1
  exact List.append_nil _

/-- Checked division code marks at least the guest frame depth of every `.frame` store in `e.cells`. -/
theorem check_watermark_covers {F : Facts} {byReg div : Bool} {ops : List Op} {e : Cur}
    (hc : check F byReg div ops e = true) {j : Nat} {v : T}
    (hj : j < 12288) (hm : (.frame j, v) ∈ e.cells) :
    j / 4096 + 1 ≤ watermarkDepth ops := by
  unfold check at hc
  cases hs : symAll F (host0 byReg div) [] ops with
  | none => rw [hs] at hc; cases hc
  | some p =>
    rcases p with ⟨h', l'⟩
    rw [hs] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨c0, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hc
    exact watermarkDepth_covers hs hj (c0 ▸ hm)

/-- At `depth < 61` with `maxCallDepth = 64`, `StackRoom` leaves at least `752` bytes (≥ `336`, three
    112-byte native frames) below the caller's `rsp` at offset `i + 8`. -/
theorem caller_sp_room
    (hwf : AbiWf a) (hroom : StackRoom a ir.cfg)
    (hmax : ir.cfg.maxCallDepth = 64) (hdep : st.vm.frames.size < 61)
    (hi : i + 56 ≤ a.stackSpan.len)
    (h : Live p a img ir.version ir.cfg vmE bias ret thunk k st β (frameView (a.stackBase.add (i + 8)) s)) :
    336 ≤ i + 8 ∧ i + 8 + 264 ≤ a.stackDepth := by
  obtain ⟨o, ho, hup, hlo, _⟩ := (h.between hwf).sp hroom
  have eqo : o = i + 8 := by
    have hst := hwf.stack_lt
    have hsp : a.stackBase.add (i + 8) = a.stackBase.add o := ho
    have h1 := congrArg BitVec.toNat hsp
    change i + 56 ≤ a.stackDepth + 8 at hi
    rw [addr_add_toNat _ _ (by omega), addr_add_toNat _ _ (by omega)] at h1
    omega
  subst eqo
  unfold StackRoom at hroom
  omega

/-- A committed division marks `frameOffCtx` of callee frame `d + depth` (`depth ∈ 0..3`) on the
    native stack without disturbing caller frames, registers, or the return word `[rsp]`. -/
theorem watermark_run {o k depth : Nat}
    (hwf : AbiWf a) (hroom : StackRoom a ir.cfg) (himg : img.size ≤ a.codeLen)
    (hk : depth ≤ 3) (ho : 336 ≤ o) (hi : o + 264 ≤ a.stackDepth)
    (hsp : s.cpu.gpr.get rsp = a.stackBase.add (o - 8))
    (hc : CodeBuf.SliceAt img k ((watermark depth).map byteToU8))
    (h : Live p a img ir.version ir.cfg vmE bias ret thunk k st β (frameView (a.stackBase.add o) s)) :
    ExecReach p s fun t =>
      Live p a img ir.version ir.cfg vmE bias ret thunk (k + (watermark depth).length) st β
        (frameView (a.stackBase.add o) t) ∧
      t.cpu.gpr = s.cpu.gpr ∧
      (0 < depth → load64 t.proc.mm.mem (a.stackBase.add (o - watermarkOff depth)) = s.cpu.gpr.get rsp) ∧
      load64 t.proc.mm.mem (a.stackBase.add (o - 8)) = load64 s.proc.mm.mem (a.stackBase.add (o - 8)) := by
  have stepOne (disp : Int32) (off c : Nat)
      (hdisp : disp.toBitVec.signExtend 64 = -(BitVec.ofNat 64 c))
      (hoff : off = o - (c + 8)) (hc1 : c + 8 ≤ 328) (hc2 : 96 ≤ c)
      (hcode : CodeBuf.SliceAt img k ((mov64mr rsp disp rsp).map byteToU8)) :
      ExecReach p s fun t =>
        Live p a img ir.version ir.cfg vmE bias ret thunk (k + (mov64mr rsp disp rsp).length) st β
          (frameView (a.stackBase.add o) t) ∧
        t.cpu.gpr = s.cpu.gpr ∧
        load64 t.proc.mm.mem (a.stackBase.add off) = s.cpu.gpr.get rsp ∧
        load64 t.proc.mm.mem (a.stackBase.add (o - 8)) = load64 s.proc.mm.mem (a.stackBase.add (o - 8)) := by
    have hb := h.between hwf
    have he := hb.env himg
    have z : RunIn p a img o s := ⟨hwf, ⟨himg, he.loaded, he.noAlias, he.ctxR, he.ctxW,
      he.stackR, he.stackW, he.tf, he.ac, he.shstk⟩, by omega⟩
    let F := [Fact.w64 (.stk (o - 8)) (load64 s.proc.mm.mem (a.stackBase.add (o - 8)))]
    have start := CS.start (lo := 0) (c := false) (F := F) z (k := k) hb.rip (by
      intro f hf
      obtain rfl := List.mem_singleton.mp hf
      exact ⟨show o - 8 + 8 ≤ a.stackDepth + 8 by omega, rfl⟩)
    have run := start.store z rsp disp rsp (.stk off)
      (show off + 8 ≤ a.stackDepth + 8 by omega) ⟨by omega, by omega⟩
      (by
        intro f hf
        obtain rfl := List.mem_singleton.mp hf
        exact Or.inr (show off + 8 ≤ o - 8 by omega))
      (by
        rw [hsp]
        change _ = a.stackBase.add off
        exact X64MemRoutine.addr_down (c := c) hdisp (by omega)) hcode
    refine (ExecReach.of_steps run).mono ?_
    intro t ht
    refine ⟨?_, ht.gpr, (ht.held _ (List.mem_cons_self ..)).2,
      (ht.held _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2⟩
    let sp := a.stackBase.add o
    have C : CS a 0 o false (frameView sp s) (k + (mov64mr rsp disp rsp).length)
        (frameView sp s).cpu.gpr [] (frameView sp t) := by
      obtain ⟨m, v, c', zf, hx, fr, _⟩ := ht
      refine ⟨m, v, c', zf, ⟨hx.rip, ?_, hx.mem, hx.vec, hx.cf, hx.zf, hx.tf, hx.ac, hx.df, hx.pkru, hx.shstk⟩,
        fr, fun _ hf => nomatch hf⟩
      dsimp only [frameView]; rw [hx.gpr]
    exact Live.of_wrote hwf hroom himg h
      (hb.below hwf hroom (h.placed hwf) himg (p := o) rfl hi (Nat.le_refl _) C
        (fun _ _ _ _ _ => rfl) hb.rel.1.2) rfl (by omega) C.wrote
  match depth with
  | 0 => exact .refl ⟨h, rfl, fun h0 => absurd h0 (by decide), rfl⟩
  | 1 =>
    exact (stepOne (-96) (o - 104) 96 (by decide +kernel) rfl (by decide) (by decide) hc).mono
      fun t ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun _ => h3, h4⟩
  | 2 =>
    exact (stepOne (-208) (o - 216) 208 (by decide +kernel) rfl (by decide) (by decide) hc).mono
      fun t ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun _ => h3, h4⟩
  | 3 =>
    exact (stepOne (-320) (o - 328) 320 (by decide +kernel) rfl (by decide) (by decide) hc).mono
      fun t ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun _ => h3, h4⟩
  | _ + 4 => omega

#trjitt_verify_axioms check_watermark_covers
#trjitt_verify_axioms caller_sp_room
#trjitt_verify_axioms watermark_run

set_option maxHeartbeats 1200000 in
/-- **One case of the stub is the whole call**, up to the return instruction. -/
theorem part_run {div : Bool} {c : Case}
    (hwf : AbiWf a) (hroom : StackRoom a ir.cfg)
    (hop : ir.getSlot st.vm.pc = .callImm f)
    (hok : (decide (f.toNat ≥ ir.numSlots) || ir.getSlot f.toNat == .empty) = false)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hfund : β = 0 ∨ 1024 ≤ st.vm.cu.toInt) (himg : img.size ≤ a.codeLen)
    (hcov : ir.version.manualStackFrameBump = false →
      StackCovers ir.version ir.cfg stackBase.toNat vm0.mem.stack.data.size (vm0.getReg 10))
    (hFInv : ir.version.manualStackFrameBump = false → FrameInv ir.version ir.cfg (vm0.getReg 10) st.vm)
    (hstk : st.vm.mem.stack.data.size = vm0.mem.stack.data.size)
    (hFpos : ir.version.manualStackFrameBump = false → FramePos ir.cfg.stackFrameSize st)
    (swap : ir.version.swapSubImm = false) (pqr : ir.version.enablePqr = false)
    (cert : Certified ir f.toNat (factsOf div) q.byReg div c) (hel : eligible ir q bias d = true)
    (hcost : c.cost ≤ q.bound)
    (pass : Passed q s.cpu.gpr st.vm.frames.size (st.vm.getReg 10) d) (hfit : Fits2 div (nOf q s.cpu.gpr) (dOf q s.cpu.gpr))
    (hc : CodeBuf.SliceAt img k ((partBytes q.byReg div c (Int32.ofInt bias) d).map byteToU8))
    (hsp : s.cpu.gpr.get rsp = a.stackBase.add i) (hi : i + 56 ≤ a.stackSpan.len)
    (h : Live p a img ir.version ir.cfg vmE bias ret thunk k st (β + 1) (frameView (a.stackBase.add (i + 8)) s)) :
    ExecReach p s fun t =>
      Returned p a img ir vmE bias ret thunk sys st β (k + (partBytes q.byReg div c (Int32.ofInt bias) d).length)
        (frameView (a.stackBase.add (i + 8)) t) ∧
      t.cpu.gpr.get rsp = s.cpu.gpr.get rsp ∧
      (0 < watermarkDepth c.ops →
        load64 t.proc.mm.mem (a.stackBase.add (i + 8 - watermarkOff (watermarkDepth c.ops))) = s.cpu.gpr.get rsp) ∧
      load64 t.proc.mm.mem (a.stackBase.add i) = load64 s.proc.mm.mem (a.stackBase.add i) := by
  simp only [eligible, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hel
  obtain ⟨⟨⟨⟨⟨⟨hb, hbum⟩, hgap⟩, hfs⟩, hmax⟩, hdr⟩, -⟩ := hel
  obtain ⟨hlo336, hup264⟩ := caller_sp_room hwf hroom hmax pass.depth hi h
  obtain ⟨hV, hat, HL, hI⟩ := h
  have hB := boundary_view hV
  let fp := st.vm.getReg 10
  obtain ⟨hbump, o, hfp, ho, hs, hl⟩ := frame_room hbum hgap hfs hmax (hcov hbum) (hFInv hbum) hstk pass.depth
  obtain ⟨e, hrun, hle, hchk⟩ := cert
  let r := inputs ir st f
  have h10 : r.r10 = fp + 4096 := by
    change (st.vm.setReg 10 (st.vm.getReg 10 + callFrameBump ir.version ir.cfg)).getReg 10 = _
    rw [getReg10_setReg10 _ _ hB.1.2.1, hbump]
  have hreg := fun i => input_reg (ir := ir) (f := f) hB.1 i
  have hin : ∀ i : Fin 10, UInt64.ofBitVec (s.cpu.gpr.get (hostReg i)) = r.get i.val := fun i => congrArg UInt64.ofBitVec (hreg i)
  let out : UInt64 := fp + UInt64.ofBitVec (d.toBitVec.signExtend 64)
  let P := placeAt o d
  have hw := (hFpos hbum).writable
  have hvad : st.vm.mem.stack.vaddr = stackBase := hI.mapped.flat_vaddr .stack (by decide)
  have hout : out.toNat = stackBase.toNat + P.out := by
    have ht := fp.toNat_lt
    change (fp.toBitVec + d.toBitVec.signExtend 64).toNat = _
    rw [← BitVec.ofInt_toInt (x := d.toBitVec.signExtend 64), BitVec.toInt_signExtend_of_le (by decide), BitVec.toNat_add, BitVec.toNat_ofInt]
    change (fp.toNat + (d.toInt % _).toNat) % _ = _
    change fp.toNat = _ at hfp
    simp only [P, placeAt]
    omega
  have hptr : q.byReg = false → r.r1 = out := fun hq => UInt64.toBitVec_inj.mp ((hreg 1).symm.trans (pass.ptr hq))
  have hf10 : load64 s.proc.mm.mem ((a.stackBase.add (i + 8)).add 32) = fp.toBitVec := hI.inv.header.r10
  rw [addr_add_add] at hf10
  have cl : CodeBuf.LoadedX64 p.feat s a.codeBase img := hat.2
  have ip : s.cpu.rip = a.codeBase.add k := hat.1
  let front := fpBytes ++ (if div then divBytes q.byReg else [])
  have epart : partBytes q.byReg div c (Int32.ofInt bias) d =
      (front ++ (caseBlock p c (Int32.ofInt bias) d).bytes) ++ watermark (watermarkDepth c.ops) := by
    simp only [partBytes, front, caseBlock_bytes, List.append_assoc]
  rw [epart] at hc ⊢
  rw [List.map_append] at hc
  have hcMain := hc.append_left
  have hwm := hc.append_right
  rw [List.length_map, List.length_append, ← Nat.add_assoc] at hwm
  have cb : BytesAt p.feat s s.cpu.rip (front ++ (caseBlock p c (Int32.ofInt bias) d).bytes) := by
    rw [ip]; exact bytesAt_of_sliceAt_x64 cl hcMain
  refine (enter_run (div := div) (byReg := q.byReg) hB.1.1 hI.inv.proc.ac (sp := a.stackSpan) hI.env_ok.stack_read (o := i) (by omega) hsp
    hf10 pass.d cb.append_left).trans ?_
  rintro u ⟨g, E, hu⟩
  -- the walk's variables
  let ρ := rho q.byReg r out (UInt64.ofBitVec g.rcx) (UInt64.ofBitVec g.rax) (UInt64.ofBitVec g.rdx)
  have hN : ρ 2 = nOf q s.cpu.gpr := by
    change (if q.byReg then r.r1 else r.r2) = _
    unfold nOf nReg
    cases q.byReg
    · exact (hin 2).symm
    · exact (hin 1).symm
  have hD : ρ 4 = dOf q s.cpu.gpr := by
    change (if q.byReg then r.r3 else r.r4) = _
    unfold dOf dReg
    cases q.byReg
    · exact (hin 4).symm
    · exact (hin 3).symm
  have hF : Holds ρ (factsOf div) := facts_hold (by rw [hN]; exact pass.n) (by rw [hD]; exact pass.d) (by rw [hN, hD]; exact hfit)
  have H : Reads ρ (host0 q.byReg div) g := host_reads E hreg h10 pass.nHigh pass.dHigh hptr
  have laid : Laid P ρ st.vm.mem.stack.data.size := by
    refine ⟨?_, hout, ?_, hs, hl⟩
    · change r.r10.toNat = _
      change fp.toNat = _ at hfp
      rw [h10, UInt64.toNat_add, hfp, show (4096 : UInt64).toNat = 4096 from rfl, Nat.mod_eq_of_lt (by omega)]
      rfl
    · simp only [P, placeAt]; omega
  -- the guest
  have hdep : ¬ st.vm.frames.size + 1 ≥ ir.cfg.maxCallDepth := by have := pass.depth; omega
  have hg := guest_callImm (sys := sys) hcu hpc hcold hop hok hdep
  have set : Setup P ρ (factsOf div) ir (calledVm ir st f.toNat) :=
    { facts := hF, swap := swap, pqr := pqr, gaps := hgap, bump := hbump, vaddr := hvad, writable := hw, laid := laid
      frames := by simp [calledVm]
      depth := by simp only [calledVm, Array.size_push]; have := pass.depth; omega }
  have hsize : 11 ≤ (calledVm ir st f.toNat).regs.size := by
    simp only [calledVm, VmState.setReg, Array.size_set!]; exact hB.1.2.1
  have hbud : Budget (calledVm ir st f.toNat) (0 + c.cost) := by
    rw [Nat.zero_add]
    exact funded hB hfund hle (by have := pass.cu; omega)
  have hnh : (if q.byReg then r.r2 else r.r3) = 0 := by
    have := pass.nHigh
    unfold nHigh at this
    revert this
    cases q.byReg
    · intro e; exact (hin 3).symm.trans (congrArg UInt64.ofBitVec e)
    · intro e; exact (hin 2).symm.trans (congrArg UInt64.ofBitVec e)
  have hdh : (if q.byReg then r.r4 else r.r5) = 0 := by
    have := pass.dHigh
    unfold dHigh at this
    revert this
    cases q.byReg
    · intro e; exact (hin 5).symm.trans (congrArg UInt64.ofBitVec e)
    · intro e; exact (hin 4).symm.trans (congrArg UInt64.ofBitVec e)
  obtain ⟨hpos, R, m, path, rel⟩ := run_sound (sys := sys) set (k := 0) hrun (start_rel hnh hdh hptr) hbud
  have e0 : at' (calledVm ir st f.toNat) f.toNat 0 r (calledVm ir st f.toNat).mem (calledVm ir st f.toNat).frames =
      PackedIrState.clearWins (calledVm ir st f.toNat) := by
    have hr0 : withTail r (calledVm ir st f.toNat) = (calledVm ir st f.toNat).regs := withTail_init _ hsize
    unfold at' vmAt
    rw [hr0]
    simp [calledVm]
  change GPath ir sys c.cost (at' (calledVm ir st f.toNat) f.toNat 0 r _ _) _ at path
  rw [e0, Nat.zero_add, resume_eq] at path
  have path' : GPath ir sys (c.cost + 1) st (.clearWins (resumeVm ir st f c.cost R m)) := .step (.inl ⟨hg, rfl⟩) path
  -- the host
  let g1 := g.set r15 (g.get r15 - (Int32.ofInt c.cost).toBitVec.signExtend 64)
  have H1 : Reads ρ (host0 q.byReg div) g1 := by
    intro x hx
    rw [gprs_get_set_ne _ (by intro e; subst e; cases hx)]
    exact H x hx
  obtain ⟨⟨z0, z1, z2, z3, z4, z5⟩, zk, zw⟩ := check_sound (p := p) hchk hF (Int32.ofInt bias) d H1
  let ws : Words := P.words ρ e.cells
  have hbp : g1.rbp = s.cpu.gpr.rbp := by
    change (g.set r15 _).get rbp = _
    rw [gprs_get_set_ne _ (by decide)]
    exact E.keep rbp (by decide) (by decide) (by decide)
  have ef : HL.flatPtr .stack = (a.site vmE bias ret thunk).arena.stackPtr := by rw [hI.flat]; rfl
  have htop : s.cpu.gpr.rbp = x64HostFrameTop (a.site vmE bias ret thunk).arena bias fp := hI.inv.top
  have hwr : (caseBlock p c (Int32.ofInt bias) d).writes g = translate (HL.flatPtr .stack) ws := by
    change (block p (Int32.ofInt bias) d c.ops).writes g1 = _
    rw [zw]
    unfold ws Place.words translate
    rw [List.map_map]
    refine List.map_congr_left fun x hx => ?_
    simp only [Function.comp]
    rw [cell_addr hb hfp ho hdr (hbp.trans htop) (rel.tidy.1 x hx), ef]
  have hfits : Fits st.vm.mem ws := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    exact laid.fit (rel.tidy.1 x hx)
  -- both together
  let sp := a.stackBase.add (i + 8)
  have hu' : StateAt (frameView sp s) (frameView sp u) (s.cpu.rip.add front.length) (g.set rsp sp) :=
    ⟨hu.proc_eq, hu.pkru_eq, hu.rip_eq, hu.tf_false, by dsimp only [frameView]; rw [hu.gprs_eq], hu.vec_eq, hu.thread_eq, hu.acdf_eq⟩
  have hIu :=
    hI.sameMem (t := frameView sp u) (st' := st) (by rw [hu'.proc_eq]) hu'.pkru_eq (by rw [hu'.gprs_eq]; rfl)
      (by rw [hu'.gprs_eq]; exact E.keep rbp (by decide) (by decide) (by decide))
      (hu'.ac_eq.trans hI.inv.proc.ac) (hu'.df_eq.trans hI.df) (by rw [hu'.thread_eq]; exact hI.inv.proc.shstk) rfl rfl rfl
  have clu : CodeBuf.LoadedX64 p.feat (frameView sp u) a.codeBase img :=
    loadedX64_of_same_mem_pkru hat.2 (by rw [hu'.proc_eq]) hu'.pkru_eq
  have hipu : u.cpu.rip = a.codeBase.add (k + front.length) := by rw [hu.rip_eq, ip, addr_add_add]
  have cbu : BytesAt p.feat (frameView sp u) (frameView sp u).cpu.rip (caseBlock p c (Int32.ofInt bias) d).bytes := by
    have := hu'.bytesAt (show BytesAt p.feat (frameView sp s) (s.cpu.rip.add front.length) _ from cb.append_right)
    rw [show (frameView sp u).cpu.rip = _ from hu.rip_eq]; exact this
  have hsz : k + front.length + (caseBlock p c (Int32.ofInt bias) d).bytes.length ≤ img.size := by
    have he := hcMain.1
    rw [List.length_map, List.length_append] at he
    omega
  have rdy := ready (p := p) (ws := ws) hIu hw hfits hu.tf_false cbu hipu (Nat.le_trans hsz himg)
  have run := (caseBlock p c (Int32.ofInt bias) d).exec u g hu.gprs_eq (by
    rw [hwr]; exact ⟨rdy.tf, rdy.ac, rdy.priv, rdy.code, rdy.writable, rdy.separate⟩)
  rw [hwr] at run
  obtain ⟨hm, code, keep⟩ := commit_inv (p := p) hIu hw hfits himg clu
  refine (ExecReach.of_steps run).trans ?_
  intro v hv
  let g' := (block p (Int32.ofInt bias) d c.ops).finish g1
  have hgv : v.cpu.gpr = g' := hv.gprs_eq
  have old (x : X64Reg) (hx : work x = false) (hx' : x ≠ r15) (h1 : x ≠ rax) (h2 : x ≠ rdx) (h3 : x ≠ rbx) :
      g'.get x = s.cpu.gpr.get x := by
    refine (zk x hx).trans ?_
    rw [gprs_get_set_ne _ (Ne.symm hx')]
    exact E.keep x h1 h2 h3
  have orsp : g'.get rsp = s.cpu.gpr.get rsp := old rsp (by decide) (by decide) (by decide) (by decide) (by decide)
  have hmem : m = applyWords st.vm.mem ws := rel.mem
  have lay := layout st.vm.mem ws
  have hcuv : g'.r15 = s.cpu.gpr.r15 - BitVec.ofNat 64 c.cost := by
    refine (zk r15 (by decide)).trans ?_
    rw [gprs_get_set_self, E.keep r15 (by decide) (by decide) (by decide)]
    rw [sext_ofInt_nat _ (by omega)]
    rfl
  have hLiveV : Live p a img ir.version ir.cfg vmE bias ret thunk
      (k + front.length + (caseBlock p c (Int32.ofInt bias) d).bytes.length)
      { vm := resumeVm ir st f c.cost R m } β (frameView sp v) := by
    refine ⟨?_, ⟨?_, ?_⟩, HL, ?_⟩
    · refine resume_boundary (g := g'.set rsp sp) (R := R) m hB hv.tf_false (by dsimp only [frameView]; rw [hgv]) ?_ ?_ ?_ ?_ ?_ ?_
        (old r11 (by decide) (by decide) (by decide) (by decide) (by decide)) (old r12 (by decide) (by decide) (by decide) (by decide) (by decide))
        (old r13 (by decide) (by decide) (by decide) (by decide) (by decide)) (old r14 (by decide) (by decide) (by decide) (by decide) (by decide)) hcuv
      · exact z0.trans (congrArg UInt64.toBitVec (rel.regs 0 (by decide)).symm)
      · exact z1.trans (congrArg UInt64.toBitVec (rel.regs 1 (by decide)).symm)
      · exact z2.trans (congrArg UInt64.toBitVec (rel.regs 2 (by decide)).symm)
      · exact z3.trans (congrArg UInt64.toBitVec (rel.regs 3 (by decide)).symm)
      · exact z4.trans (congrArg UInt64.toBitVec (rel.regs 4 (by decide)).symm)
      · exact z5.trans (congrArg UInt64.toBitVec (rel.regs 5 (by decide)).symm)
    · change v.cpu.rip = _
      rw [hv.rip_eq, hipu, addr_add_add]
    · exact loadedX64_of_same_mem_pkru code (by dsimp only [frameView]; rw [hv.proc_eq]; rfl) hv.pkru_eq
    · rw [hmem]
      exact hm.sameMem (by dsimp only [frameView]; rw [hv.proc_eq]; rfl) hv.pkru_eq (by rfl)
        (by dsimp only [frameView]
            rw [hgv, hu.gprs_eq]
            exact (old rbp (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              (E.keep rbp (by decide) (by decide) (by decide)).symm)
        (hv.ac_eq.trans hm.inv.proc.ac) (hv.df_eq.trans hm.df)
        (by dsimp only [frameView]; rw [hv.thread_eq]; exact hm.inv.proc.shstk) rfl rfl (resume_fp _ _ _)
  have hvsp : v.cpu.gpr.get rsp = s.cpu.gpr.get rsp := by rw [hgv]; exact orsp
  have hvret : load64 v.proc.mm.mem (a.stackBase.add i) = load64 s.proc.mm.mem (a.stackBase.add i) := by
    refine load64_congr fun j hj => ?_
    rw [hv.proc_eq, addr_add_add]
    refine (keep (i + j) (Nat.lt_of_lt_of_le (by omega) hi)).trans ?_
    rw [show (frameView sp u).proc = s.proc from hu.proc_eq]
    rfl
  refine (watermark_run (ir := ir) (o := i + 8) (depth := watermarkDepth c.ops) hwf hroom himg
    (watermarkDepth_le c.ops) hlo336 hup264 (by rw [hvsp, hsp, Nat.add_sub_cancel]) hwm hLiveV).mono ?_
  rintro w ⟨hLiveW, hgw, hmark, hwret⟩
  rw [Nat.add_sub_cancel] at hwret
  have hlenW : k + front.length + (caseBlock p c (Int32.ofInt bias) d).bytes.length +
      (watermark (watermarkDepth c.ops)).length =
      k + ((front ++ (caseBlock p c (Int32.ofInt bias) d).bytes) ++ watermark (watermarkDepth c.ops)).length := by
    simp only [List.length_append]; omega
  rw [hlenW] at hLiveW
  refine ⟨⟨c.cost + 1, resumeVm ir st f c.cost R m, by omega, path', rfl, rfl, rfl,
    by rw [hmem] at *; exact lay.1, by rw [hmem] at *; exact lay.2.1,
    ⟨c.cost + 1, by omega, by omega, rfl⟩, hLiveW⟩,
    by rw [hgw, hvsp], fun hpos => (hmark hpos).trans hvsp, hwret.trans hvret⟩

#trjitt_verify_axioms part_run

/-! ## The stub and the call -/

open Trjitt.Backend.X64FundedSharedStub (return_run)

theorem targets_sound {f : Nat} (h : (targets ir).lookup f = some q) : q.Valid ir f := by
  have mem : ∀ {l : List (Nat × Plan)}, l.lookup f = some q → (f, q) ∈ l := by
    intro l
    induction l with
    | nil => simp [List.lookup]
    | cons x l ih =>
      intro he
      simp only [List.lookup] at he
      split at he
      · rename_i eq
        cases he
        rw [beq_iff_eq.mp eq]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih he)
  obtain ⟨⟨g, b⟩, -, hx⟩ := List.mem_filterMap.mp (mem h)
  obtain ⟨z, hz, e⟩ := Option.map_eq_some_iff.mp hx
  cases e
  exact select_sound hz

theorem site_ok {first pc : Nat} (h : site ir (targets ir) bias (some first) pc f.toNat = some (q, d)) :
    q.Valid ir f.toNat ∧ eligible ir q bias d = true := by
  unfold site at h
  dsimp only at h
  cases ht : (targets ir).lookup f.toNat with
  | none => rw [ht] at h; cases h
  | some z =>
    rw [ht] at h
    have pick (x : Int32) (e : (if eligible ir z bias x then some (z, x) else none) = some (q, d)) :
        q.Valid ir f.toNat ∧ eligible ir q bias d = true := by
      split at e
      · cases e; exact ⟨targets_sound ht, by assumption⟩
      · cases e
    exact pick _ h

/-- The shared code at a site is the stub of its plan. -/
theorem shared_site {start : Option Nat} {ts : List (Nat × Plan)} {pc g : Nat} (h : site ir ts bias start pc g = some (q, d)) :
    shared ts bias g d = stubBytes q (Int32.ofInt bias) d := by
  unfold site at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i z ht
      have pick (x : Int32) (e : (if eligible ir z bias x then some (z, x) else none) = some (q, d)) :
          shared ts bias g d = stubBytes q (Int32.ofInt bias) d := by
        split at e
        · rename_i he
          cases e
          simp only [eligible, Bool.and_eq_true, decide_eq_true_eq] at he
          unfold shared
          rw [ht]
          exact ite_eq_left he.2
        · cases e
      exact pick _ h

set_option maxHeartbeats 1200000 in
theorem stub_run {pro : UInt32}
    (hwf : AbiWf a) (hroom : StackRoom a ir.cfg)
    (hop : ir.getSlot st.vm.pc = .callImm f)
    (hok : (decide (f.toNat ≥ ir.numSlots) || ir.getSlot f.toNat == .empty) = false)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hfund : β = 0 ∨ 1024 ≤ st.vm.cu.toInt) (himg : img.size ≤ a.codeLen)
    (hcov : ir.version.manualStackFrameBump = false →
      StackCovers ir.version ir.cfg stackBase.toNat vm0.mem.stack.data.size (vm0.getReg 10))
    (hFInv : ir.version.manualStackFrameBump = false → FrameInv ir.version ir.cfg (vm0.getReg 10) st.vm)
    (hstk : st.vm.mem.stack.data.size = vm0.mem.stack.data.size)
    (hFpos : ir.version.manualStackFrameBump = false → FramePos ir.cfg.stackFrameSize st)
    (cert : q.Valid ir f.toNat) (hel : eligible ir q bias d = true)
    (hsmall : img.size < 2 ^ 31) (hk : kR < img.size) (hp : off pro < img.size)
    (hc : ItemsAt img off k [.ins (stubBytes q (Int32.ofInt bias) d), .rel [0xe9#8] pro])
    (hsp : s.cpu.gpr.get rsp = a.stackBase.add i) (hi : i + 56 ≤ a.stackSpan.len)
    (hm : load64 s.proc.mm.mem (a.stackBase.add i) = a.codeBase.add kR)
    (h : Live p a img ir.version ir.cfg vmE bias ret thunk k st (β + 1) (frameView (a.stackBase.add (i + 8)) s)) :
    ExecReach p s fun u => Scratch s u (a.codeBase.add (off pro)) ∨ Returned p a img ir vmE bias ret thunk sys st β kR u := by
  obtain ⟨swap, pqr, cdiv, csmall⟩ := cert
  have hbound : q.bound ≤ 1000 := by
    obtain ⟨_, _, h1, _⟩ := cdiv
    obtain ⟨_, _, h2, _⟩ := csmall
    unfold Plan.bound; omega
  let bs := stubBytes q (Int32.ofInt bias) d
  let cold := k + bs.length
  obtain ⟨piece, jump, -⟩ := hc
  change CodeBuf.SliceAt img k (bs.map byteToU8) at piece
  change CodeBuf.SliceAt img cold ((jmpRel32 (rel32Disp (cold + 5) (off pro))).map byteToU8) at jump
  have hj : cold + 5 ≤ img.size := jump.1
  have hat := h.2.1
  obtain ⟨L, I⟩ := h.2.2
  have ip : s.cpu.rip = a.codeBase.add k := hat.1
  have cl : CodeBuf.LoadedX64 p.feat s a.codeBase img := hat.2
  have hd : ir.cfg.maxCallDepth = 64 := by
    simp only [eligible, Bool.and_eq_true, beq_iff_eq] at hel; exact hel.1.1.2
  have hdn : st.vm.frames.size < 2 ^ 64 := by have := I.calls; omega
  have h10 : load64 s.proc.mm.mem ((a.stackBase.add (i + 8)).add 32) = (st.vm.getReg 10).toBitVec := I.inv.header.r10
  have dep : load64 s.proc.mm.mem ((a.stackBase.add (i + 8)).add 40) = BitVec.ofNat 64 st.vm.frames.size := I.inv.header.depth
  rw [addr_add_add] at h10 dep
  obtain ⟨pre, hpre⟩ := stub_tail q (Int32.ofInt bias) d
  let A := divPart q (Int32.ofInt bias) d
  let B := smallPart q (Int32.ofInt bias) d
  have hlen : bs.length = pre.length + (A.length + B.length) := by
    change (stubBytes q (Int32.ofInt bias) d).length = _
    rw [hpre, List.length_append, List.length_append]
  let kA := k + pre.length
  have sliceA : CodeBuf.SliceAt img kA ((A ++ B).map byteToU8) := by
    change CodeBuf.SliceAt img k ((stubBytes q (Int32.ofInt bias) d).map byteToU8) at piece
    rw [hpre, List.map_append] at piece
    have := piece.append_right
    rwa [List.length_map] at this
  have guard := guards_exec (p := p) (s := s) (q := q) (bias := Int32.ofInt bias) (d := d) (fp := st.vm.getReg 10)
    (endIp := a.codeBase.add cold) (tl := a.codeBase.add kA) hbound h.1.1.1 I.inv.proc.ac (sp := a.stackSpan) I.env_ok.stack_read
    (o := i) hi hsp h10 dep hdn (by rw [ip]; exact bytesAt_of_sliceAt_x64 cl piece) (by rw [ip, addr_add_add])
    (cl cold (by omega)).1 (by change bs.length < _; omega)
    (by rw [addr_add_add, List.length_append]; congr 1; change k + pre.length + (A.length + B.length) = k + bs.length; omega)
    (by rw [addr_add_add]; exact (cl _ (by change k + pre.length + A.length < _; omega)).1)
  refine guard.trans ?_
  -- a case that has been picked
  have go {div : Bool} {c : Case} {l : Nat} {x : BitVec 64} {t : State}
      (cert : Certified ir f.toNat (factsOf div) q.byReg div c) (hcost : c.cost ≤ q.bound)
      (pass : Passed q s.cpu.gpr st.vm.frames.size (st.vm.getReg 10) d) (hfit : Fits2 div (nOf q s.cpu.gpr) (dOf q s.cpu.gpr))
      (hs : CodeBuf.SliceAt img l ((partBytes q.byReg div c (Int32.ofInt bias) d ++ Trjitt.Emit.X64Encoder.ret).map byteToU8))
      (hx : StateAt s t (a.codeBase.add l) (s.cpu.gpr.set rax x)) :
      ExecReach p t fun u => Scratch s u (a.codeBase.add (off pro)) ∨ Returned p a img ir vmE bias ret thunk sys st β kR u := by
    let sp := a.stackBase.add (i + 8)
    have g (r : X64Reg) (hr : r ≠ rax) : t.cpu.gpr.get r = s.cpu.gpr.get r := by rw [hx.gprs_eq]; exact get_rax_ne _ _ hr
    have hv : Scratch (frameView sp s) (frameView sp t) (a.codeBase.add l) := by
      refine ⟨x, hx.proc_eq, hx.pkru_eq, hx.rip_eq, hx.tf_false, ?_, hx.vec_eq, hx.thread_eq, hx.acdf_eq⟩
      dsimp only [frameView]; rw [hx.gprs_eq]; rfl
    have live := scratch_live (ir := ir) h hv
    have pass' : Passed q t.cpu.gpr st.vm.frames.size (st.vm.getReg 10) d :=
      ⟨by have := g r15 (by decide); change (q.bound : Int) ≤ (t.cpu.gpr.get r15).toInt; rw [this]; exact pass.cu, pass.depth,
        fun hq => (g rdi (by decide)).trans (pass.ptr hq), (g _ (nHigh_ne _)).trans pass.nHigh, (g _ (dHigh_ne _)).trans pass.dHigh,
        by unfold nOf; rw [g _ (nReg_ne _)]; exact pass.n, by unfold dOf; rw [g _ (dReg_ne _)]; exact pass.d⟩
    have hfit' : Fits2 div (nOf q t.cpu.gpr) (dOf q t.cpu.gpr) := by
      unfold nOf dOf; rw [g _ (nReg_ne _), g _ (dReg_ne _)]; exact hfit
    rw [List.map_append] at hs
    have r := hs.append_right
    rw [List.length_map] at r
    have tsp : t.cpu.gpr.get rsp = a.stackBase.add i := (g rsp (by decide)).trans hsp
    refine (part_run (sys := sys) (vm0 := vm0) hwf hroom hop hok hcu hpc hcold hfund himg hcov hFInv hstk hFpos swap pqr cert hel hcost
      pass' hfit' hs.append_left tsp hi live).trans ?_
    rintro u ⟨⟨n, vm, hn, hg, pc, fr, side, sz, wr, cu, hu⟩, esp, _, hret⟩
    have word : load64 u.proc.mm.mem (a.stackBase.add i) = a.codeBase.add kR :=
      hret.trans (by rw [hx.proc_eq]; exact hm)
    refine (return_run (ir := ir) (i := i) hu r (esp.trans tsp) (by omega) word hk).mono ?_
    exact fun _ ht => .inr ⟨n, vm, hn, hg, pc, fr, side, sz, wr, cu, ht⟩
  rintro t (⟨x, hx⟩ | ⟨pass, x, ⟨hfit, hx⟩ | ⟨hfit, hx⟩⟩)
  · have dst : t.cpu.rip.add 5 + (rel32Disp (cold + 5) (off pro)).toBitVec.signExtend 64 = a.codeBase.add (off pro) := by
      rw [hx.rip_eq, addr_add_add]
      exact rel32_target_exact _ _ _ (by omega) (by omega)
    refine (ExecReach.of_steps (step_jmpRel32 p t _ hx.tf_false (by rw [dst]; exact (cl _ hp).1)
      (by rw [hx.rip_eq]; exact hx.bytesAt (bytesAt_of_sliceAt_x64 cl jump)))).mono ?_
    intro u hu
    rw [dst, hx.gprs_eq] at hu
    exact .inl ⟨x, hx.trans hu⟩
  · rw [List.map_append] at sliceA
    exact go (div := true) cdiv (Nat.le_max_left _ _) pass hfit sliceA.append_left hx
  · rw [List.map_append] at sliceA
    have hB := sliceA.append_right
    rw [List.length_map] at hB
    rw [addr_add_add] at hx
    exact go (div := false) csmall (Nat.le_max_right _ _) pass hfit hB hx

#trjitt_verify_axioms stub_run

end Trjitt.Backend.X64FundedDiv64
