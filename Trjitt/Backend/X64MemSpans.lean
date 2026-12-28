import Trjitt.Backend.X64MemEnds

/-!
# Slices in host memory

A slice found by the lookup lies in one buffer the host keeps for the guest: away from the code,
the context and the native stack, and away from every other slice that is apart in the guest.
-/

namespace Trjitt.Backend.X64MemRoutine
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64HostOracle
open Trjitt.Backend.X64StoreFault Trjitt.Backend.X64CallKit Trjitt.Backend.X64MemFill
open Trjitt.Backend.X64OpSimMem (WinPtr)

section
variable {prof : Profile} {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {HL : HostLayout} {m : GuestMem}
  {s0 s : State} {hp top J n : Nat} {img : ByteArray} {res : Bool → Nat}

/-- A slice as `n` bytes at offset `o` of an owner's span. -/
structure Lies (feat : Features) (env : HostEnv) (HL : HostLayout) (m : GuestMem) (s : State) (va n : Nat) (wr : Bool) (D : Addr)
    (w : Owner) (o : Nat) : Prop where
  valid : w.Valid m
  data  : w ≠ .table
  eq    : D = Addr.add (span HL m w).base o
  fits  : o + n ≤ (span HL m w).len
  read  : X86SpanPerm feat s ⟨D, n⟩ .read
  write : wr = true → X86SpanPerm feat s ⟨D, n⟩ .write

/-- The guest address at which an owner's span starts. -/
def startOf (HL : HostLayout) (m : GuestMem) : Owner → Nat
  | .flat rid => (getRegion m rid).vaddr.toNat
  | .table => 0
  | .ext i => (m.extRegions[i]!).vaddr.toNat

theorem startOf_eq {w : Owner} (h : w ≠ .table) : startOf HL m w = (regionOf m w).vaddr.toNat := by
  cases w <;> first | rfl | exact absurd rfl h

theorem lies_of_winPtr {va : Nat} {wr : Bool} {D : Addr} (h : WinPtr HL m va n wr D) (hm : GuestMapped ver prof.feat env HL m s) :
    ∃ w o, Lies prof.feat env HL m s va n wr D w o ∧ va = startOf HL m w + o := by
  cases h with
  | flat rid lo hi hwr hp =>
    subst hp
    refine ⟨.flat rid, va - (getRegion m rid).vaddr.toNat, ⟨trivial, (by intro h; cases h), rfl, by show _ ≤ (getRegion m rid).data.size; omega, ?_, fun h => ?_⟩, ?_⟩
    · exact subspan_perm (hm.owned_read _ (.flat rid)) (by show _ ≤ (getRegion m rid).data.size; omega)
    · exact subspan_perm (hm.flat_write rid (hwr h)) (by show _ ≤ (getRegion m rid).data.size; omega)
    · show va = (getRegion m rid).vaddr.toNat + _; omega
  | ext i hi lo hb hwr hp =>
    subst hp
    haveI := hm.policy_ok
    obtain ⟨how, hat, hfit⟩ := ReadableTable.owned hm.ext_ok hi lo hb
    have hh := hm.policy_ok.home hm.ext_ok i hi
    have hp := (hm.policy_ok.piece hm.ext_ok i hi).lo
    refine ⟨HL.home i, va - (regionOf m (HL.home i)).vaddr.toNat, ⟨hh.1, hh.2.1, hat, hfit, ?_, fun h => ?_⟩, ?_⟩
    · rw [hat]; exact subspan_perm (hm.owned_read _ how) hfit
    · exact subspan_perm (hm.ext_write i hi (hwr h)) hb
    · rw [startOf_eq hh.2.1]; omega

theorem Lies.canon {va : Nat} {wr : Bool} {D : Addr} {w : Owner} {o : Nat} (h : Lies prof.feat env HL m s va n wr D w o)
    (hm : GuestMapped ver prof.feat env HL m s) : HostSpan.canonicalLa48 ⟨D, n⟩ := by
  have hc := hm.owned_canon _ (owns_of_valid h.valid)
  have hf := h.fits
  have := span_add_toNat hc (i := o) (by omega)
  unfold HostSpan.canonicalLa48 at hc ⊢
  dsimp only
  rw [h.eq, this]; omega

/-- The slice shares no byte with a span that its owner is apart from. -/
theorem Lies.off {va : Nat} {wr : Bool} {D : Addr} {w : Owner} {o : Nat} (h : Lies prof.feat env HL m s va n wr D w o)
    (hm : GuestMapped ver prof.feat env HL m s) {sp : HostSpan} (hc : sp.canonicalLa48) (hd : (span HL m w).disjoint sp)
    {q : Nat} (hq : q < sp.len) : ¬ InBuf D n (Addr.add sp.base q) := by
  rintro ⟨j, hj, he⟩
  have hf := h.fits
  rw [h.eq, addr_add_add] at he
  have hcw := hm.owned_canon _ (owns_of_valid h.valid)
  have := congrArg BitVec.toNat he
  rw [span_add_toNat hc (by omega), span_add_toNat hcw (by omega)] at this
  unfold HostSpan.disjoint at hd
  omega

/-- Two slices apart in the guest are apart in the host. -/
theorem lies_apart {va vb nb : Nat} {wa wb : Bool} {D S : Addr} {w w' : Owner} {o o' : Nat}
    (ha : Lies prof.feat env HL m s va n wa D w o) (hb : Lies prof.feat env HL m s vb nb wb S w' o')
    (ea : va = startOf HL m w + o) (eb : vb = startOf HL m w' + o') (hm : GuestMapped ver prof.feat env HL m s)
    (hd : va + n ≤ vb ∨ vb + nb ≤ va) {j : Nat} (hj : j < nb) : ¬ InBuf D n (S.add j) := by
  have hf := hb.fits
  rw [hb.eq, addr_add_add]
  by_cases hw : w = w'
  · subst hw
    rintro ⟨i, hi, he⟩
    have hf' := ha.fits
    have hcw := hm.owned_canon _ (owns_of_valid ha.valid)
    rw [ha.eq, addr_add_add] at he
    have := congrArg BitVec.toNat he
    rw [span_add_toNat hcw (by omega), span_add_toNat hcw (by omega)] at this
    omega
  · exact ha.off hm (hm.owned_canon _ (owns_of_valid hb.valid)) (hm.apart w w' ha.valid hb.valid hw) (by omega)

/-- The code of the routine is in place in a state the lookup reached, away from a writable slice. -/
theorem fillOk_of_lies {va : Nat} {D : Addr} {w : Owner} {o : Nat} (P : Placed prof ver env img J res s0)
    (hl : CodeBuf.LoadedX64 prof.feat s env.code.base img) (henv : EnvOk prof.feat env s) (hm : GuestMapped ver prof.feat env HL m s)
    (h : Lies prof.feat env HL m s va n true D w o) : FillOk prof s (Addr.add env.code.base J) Ins D n where
  noalias := henv.noalias
  canon := h.canon hm
  write := h.write rfl
  code := fun hi => by rw [addr_add_add]; exact bytesAt_of_sliceAt_x64 hl (P.code hi)
  apart := fun {k bs} hi i hi' => by
    have hc := (P.code hi).1
    rw [List.length_map] at hc
    have := P.fits
    rw [addr_add_add, addr_add_add]
    exact h.off hm henv.code_canon (hm.owned_sep _ (owns_of_valid h.valid)).2.2 (by omega)

/-- The routine answered: `sC` is the state in which the slices were found; from its memory only
    the `n` bytes at `D` were written, with `V` of that memory. The guest's registers are as at
    entry, but `r0` is 0 and the meter 10 units lower; control is back at the call site. -/
def Answered (env : HostEnv) (s0 : State) (hp : Nat) (sC : State) (D : Addr) (n : Nat) (V : Nat → Byte) (s' : State) : Prop :=
  MemFrame (FastW env hp) s0.proc.mm.mem sC.proc.mm.mem ∧ sC.cpu.pkru = s0.cpu.pkru ∧
  ∃ g' mem vec cf zf, Is s0.cpu.pkru s0.cpu.rflags.df s' ⟨rd64 s0.proc.mm.mem (Addr.add env.stack.base hp), g', mem, vec, cf, zf⟩ ∧
    MemFrame (InBuf D n) sC.proc.mm.mem mem ∧ (∀ i, i < n → mem.readByte (D.add i) = V i) ∧
    Keep [rax, rcx, rdx, rbx, rsp, r15] s0.cpu.gpr g' ∧ g'.get rsp = Addr.add env.stack.base (hp + 8) ∧ g'.get rbx = 0 ∧
    g'.get r15 = s0.cpu.gpr.get r15 - 10

/-- `leave`, after a fill. -/
theorem leave_run {sC : State} {D : Addr} {V : Nat → Byte} {g : Gprs} {va : Nat} {w : Owner} {o : Nat}
    (hE : ProbeEntry ver cfg prof.feat env HL m s0 hp top)
    (frC : MemFrame (FastW env hp) s0.proc.mm.mem sC.proc.mm.mem) (hpk : sC.cpu.pkru = s0.cpu.pkru) (hdf : sC.cpu.rflags.df = s0.cpu.rflags.df)
    (z : FillOk prof sC (Addr.add env.code.base J) Ins D n) (hm : GuestMapped ver prof.feat env HL m sC)
    (h : Lies prof.feat env HL m sC va n true D w o)
    (hF : Filled sC (Addr.add env.code.base J) D n V g s) (hg : Entered env s0 hp g) : ExecReach prof s (Answered env s0 hp sC D n V) := by
  obtain ⟨g1, h1, k1⟩ := hF
  have hbel := hE.below
  have htop := hE.topIn
  have henv := hE.env_ok
  have lo : ∀ r : X64Reg, r ∉ [rax, rcx, rdx, rbx, rsp] → g1.get r = s0.cpu.gpr.get r := fun r hr =>
    (k1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hr ⊢; exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1⟩)).trans (hg.1 r hr)
  have hsp1 : g1.get rsp = Addr.add env.stack.base (hp - 8) := (k1 rsp (by decide)).trans hg.2
  have hroom := hE.room
  frun (At.addri (fill_code z) h1 rsp 8 (by mc)) at 1116 => s2 h2
  frun (At.subri (fill_code z) h2 r15 memUnits (by mc)) at 1120 => s3 h3
  frun (At.clear (fill_code z) h3 rbx (by mc)) at 1122 => s4 h4
  have hsp4 : g1.rsp + (8 : Int32).toBitVec.signExtend 64 = Addr.add env.stack.base hp := by
    rw [show g1.rsp = _ from hsp1]; exact addr_up (c := 8) (by decide +kernel) (by omega)
  have cd := Fill.bytes z h4 (k' := 1122) (bs := ret) (by decide +kernel)
  have hR : X86SpanPerm prof.feat sC env.stack .read := (envOk_of_frame henv hpk frC).stack_read
  have p := Fill.perm (prof := prof) h4 hR
  obtain ⟨mem, vec, cf, zf, is, fr, hv⟩ := h4
  have hret : rd64 mem (Addr.add env.stack.base hp) = rd64 s0.proc.mm.mem (Addr.add env.stack.base hp) := by
    rw [fr.rd64 fun i hi => by
      rw [addr_add_add]
      exact h.off hm henv.stack_canon (hm.owned_sep _ (owns_of_valid h.valid)).2.1 (by omega)]
    exact frC.rd64 (fastW_above henv (Nat.le_refl _) (by omega))
  refine ExecReach.of_steps ((K.ret is env.stack hp cd p (by omega) hsp4 (by rw [hret]; exact hE.ret)).mono fun s5 is5 => ?_)
  rw [hret, hpk, hdf] at is5
  refine ⟨frC, hpk, _, mem, vec, cf, zf, is5, fr, fun i hi => hv i hi trivial, ?_, gprs_get_set_self _ _ _, rfl, ?_⟩
  · refine fun r hr => Eq.trans ?_ (lo r (by simp only [List.mem_cons, List.not_mem_nil, or_false, _root_.not_or] at hr ⊢; exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1⟩))
    revert r
    kit_keep
  · show g1.r15 - _ = _
    rw [show g1.r15 = _ from lo r15 (by decide), show memUnits.toBitVec.signExtend 64 = (10 : BitVec 64) by decide +kernel]

end

#trjitt_verify_axioms lies_apart
#trjitt_verify_axioms fillOk_of_lies
#trjitt_verify_axioms leave_run

end Trjitt.Backend.X64MemRoutine
