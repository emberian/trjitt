-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64FundedDiv64Sim
import Trjitt.Backend.X64FundedWideLeaf

/-!
# The wide code is the call

`Wide.part_run`: one leaf of the wide code is the whole guest call. `X64FundedWide.stub_run`: from the entry of the combined stub the
machine reaches the callee's ordinary prologue with nothing changed but RAX and RDX, or it returns to the caller in the state behind the call.
-/

set_option autoImplicit false
namespace Trjitt.Backend.X64FundedDiv64.Wide
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86 Trjitt.Sbpf Trjitt.Ir Trjitt.Decompile Trjitt.Decompile.Summary Trjitt.Decompile.Udiv128
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64Proofs Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64Adequacy Trjitt.Backend.X64Rel Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64OpSimMem Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64MemBetween Trjitt.Backend.X64OpSimAlu32
open Trjitt.Backend.X64ConstDivSeq Trjitt.Backend.FrameGuest
open Trjitt.Backend.X64BlockRun (GPath)
open Trjitt.Backend.X64FundedDiv64 hiding half start check select select_sound case_sound case? Certified rho start_rel Passed part_run shared site targets stub_run
open Trjitt.Backend.X64FundedMulti3 (withTail withTail_get backToCaller)
open Trjitt.Backend.X64OpSimLatch Trjitt.Backend.X64RunKit
open Trjitt.Backend.X64FundedMulti3.Native (Here guardJcc Block Code regsCode Words applyWords translate Fits commitWords ready commit_inv Scratch
  Returned frameView boundary_view scratch_live)
open_private Trjitt.Backend.X64FundedMulti3.withTail_init from Trjitt.Backend.X64FundedMulti3
open_private Trjitt.Backend.X64FundedMulti3.Native.top_eq from Trjitt.Backend.X64FundedMulti3Window

variable {p : Profile} {a : X64Abi} {img : ByteArray} {ir : PackedIrProg}
  {vmE vm0 : VmState} {st : PackedIrState} {bias k kR i : Nat} {β : Int}
  {kS : Nat} {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop} {sys : SyscallHandler}
  {s t : State} {d : Int32} {f : UInt32} {off : UInt32 → Nat}

attribute [local irreducible] X Y P PH Wide.s

/-! ## The guards -/

theorem sle_zero {x : UInt64} (h : evalJcc64 .sle x (sext32To64 0) = false) : x ≠ 0 ∧ x.toNat < 2 ^ 63 := by
  have h' := of_decide_eq_false h
  rw [Int64.le_iff_toInt_le] at h'
  change ¬ x.toBitVec.toInt ≤ 0 at h'
  rw [BitVec.toInt_eq_toNat_cond] at h'
  change ¬ (if 2 * x.toNat < 2 ^ 64 then (x.toNat : Int) else (x.toNat : Int) - (2 ^ 64 : Nat)) ≤ 0 at h'
  have := x.toNat_lt
  refine ⟨fun e => ?_, ?_⟩
  · subst e; exact h' (by decide)
  · split at h' <;> omega

theorem wide_exec {b : Bool} {w : Cases} {bias d : Int32} {sp : HostSpan} {o : Nat} {fp : UInt64} {depth : Nat} {endIp : Addr}
    {ρ : Nat → UInt64} (V : Named ρ) (h2' : ρ 2 = UInt64.ofBitVec (s.cpu.gpr.get (nReg b))) (h3' : ρ 3 = UInt64.ofBitVec (s.cpu.gpr.get (nHigh b)))
    (h4' : ρ 4 = UInt64.ofBitVec (s.cpu.gpr.get (dReg b)))
    (hb : w.bound ≤ 1000) (ht : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hr : X86SpanPerm p.feat s sp .read) (hin : o + 56 ≤ sp.len) (hea : s.cpu.gpr.get rsp = Addr.add sp.base o)
    (hx : load64 s.proc.mm.mem (Addr.add sp.base (o + 40)) = fp.toBitVec)
    (hd : load64 s.proc.mm.mem (Addr.add sp.base (o + 48)) = BitVec.ofNat 64 depth) (hdn : depth < 2 ^ 64)
    (code : BytesAt p.feat s s.cpu.rip (bytes b w bias d)) (he : s.cpu.rip.add (bytes b w bias d).length = endIp)
    (can : Can p endIp (bytes b w bias d).length) (hs : (bytes b w bias d).length < 2 ^ 31) :
    ExecReach p s fun t => Miss s t endIp ∨ (Passed b w s.cpu.gpr depth fp d ∧ Dom (ρ 3) (ρ 4) ∧ Outcome p b w bias d ρ s endIp t) := by
  have h : Here p s s endIp s.cpu.gpr (bytes b w bias d) :=
    ⟨⟨rfl, rfl, rfl, ht, rfl, rfl, rfl, rfl⟩, code, he, can 0 (Nat.zero_le _) _ (addr_add_zero _), hs⟩
  have hM : (core b w bias d).length ≤ (bytes b w bias d).length := by
    unfold bytes guarded; dsimp only; cases b <;> simp only [List.length_append, Bool.false_eq_true, ↓reduceIte] <;> omega
  unfold bytes at h
  dsimp only at h
  refine (Here.branch h (flag_cmp64ri p .sle (by decide) 0 (x := UInt64.ofBitVec (s.cpu.gpr.get (nHigh b))) rfl)).trans ?_
  rintro t0 (⟨_, h0⟩ | ⟨hle, h0⟩)
  · exact .refl (.inl ⟨s.cpu.gpr.rax, s.cpu.gpr.rdx, h0⟩)
  rw [← h3'] at hle
  obtain ⟨n0', n1'⟩ := sle_zero hle
  refine (Here.branch h0 (flag_cmp64ri p .slt (by decide) _ (x := UInt64.ofBitVec s.cpu.gpr.r15) rfl)).trans ?_
  rintro t1 (⟨_, h1⟩ | ⟨hcu, h1⟩)
  · exact .refl (.inl ⟨s.cpu.gpr.rax, s.cpu.gpr.rdx, h1⟩)
  have cu : (w.bound : Int) ≤ s.cpu.gpr.r15.toInt := by
    have a := Int64.le_iff_toInt_le.mp (Int64.not_lt.mp (of_decide_eq_false hcu))
    have b : (Int64.ofUInt64 (sext32To64 (Int32.ofInt w.bound))).toInt = (w.bound : Int) := by
      change ((Int32.ofInt w.bound).toBitVec.signExtend 64).toInt = _
      rw [BitVec.toInt_signExtend_of_le (by decide)]
      exact Int32.toInt_ofInt_of_le (by omega) (by omega)
    rwa [b] at a
  refine (h1.load hac hr (by omega : o + 48 + 8 ≤ sp.len) (by rw [hea, ← addr_add_add]; rfl) hd).trans ?_
  intro t2 h2
  refine (Here.branch h2 (flag_cmp64ri p .ge (by decide) 61 (x := UInt64.ofNat depth) rfl)).trans ?_
  rintro t3 (⟨_, h3⟩ | ⟨hlt, h3⟩)
  · exact .refl (.inl (miss_of h3))
  have hdep : depth < 61 := by
    have a : ¬ (61 : UInt64) ≤ UInt64.ofNat depth := of_decide_eq_false hlt
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hdn] at a
    exact Nat.lt_of_not_ge a
  have args {x : BitVec 64} {v : State} (hptr : b = false → s.cpu.gpr.rdi = fp.toBitVec + d.toBitVec.signExtend 64)
      (h : Here p s v endIp (s.cpu.gpr.set rax x) (guarded (alu64ri32 .cmp (dHigh b) 0) .ne (core b w bias d))) :
      ExecReach p v fun t => Miss s t endIp ∨ (Passed b w s.cpu.gpr depth fp d ∧ Dom (ρ 3) (ρ 4) ∧ Outcome p b w bias d ρ s endIp t) := by
    refine (zero_test (dHigh_ne _) .ne (.inl rfl) h).trans ?_
    rintro v1 (⟨x, m⟩ | ⟨a1, h⟩)
    · exact .refl (.inl (miss_of m))
    have hz := a1.mp rfl
    refine (core_exec V can hM hz h2' h3' h4' n0' n1' h).mono ?_
    rintro v (m | ⟨D, o⟩)
    · exact .inl m
    · exact .inr ⟨⟨cu, hdep, hptr, hz⟩, D, o⟩
  split at h3
  · rename_i hreg
    exact args (fun h => by rw [hreg] at h; cases h) h3
  · refine (h3.load hac hr (by omega : o + 40 + 8 ≤ sp.len) (by
      change s.cpu.gpr.get rsp + _ = _
      rw [hea, ← addr_add_add]; rfl) hx).trans ?_
    intro t4 h4
    refine h4.add.trans ?_
    intro t5 h5
    refine (Here.branch h5 (flag_cmp64rr p .ne (by decide) (x := UInt64.ofBitVec (fp.toBitVec + d.toBitVec.signExtend 64))
      (y := UInt64.ofBitVec s.cpu.gpr.rdi) rfl rfl)).trans ?_
    rintro t6 (⟨_, h⟩ | ⟨hne, h⟩)
    · exact .refl (.inl (miss_of h))
    · have eq : UInt64.ofBitVec (fp.toBitVec + d.toBitVec.signExtend 64) = UInt64.ofBitVec s.cpu.gpr.rdi := by
        simpa [evalJcc64] using hne
      exact args (fun _ => congrArg UInt64.toBitVec eq.symm) h

#trjitt_verify_axioms wide_exec

/-! ## The variables -/

def rho (b : Bool) (r : Regs) (out : UInt64) : Nat → UInt64 :=
  let n := if b then r.r1 else r.r2
  let m := if b then r.r2 else r.r3
  let e := if b then r.r3 else r.r4
  let x := (m <<< ((0 - (64 - clzF m)) &&& 63)) ||| (n >>> ((64 - clzF m) &&& 63))
  let y := e >>> ((64 - clzF m) &&& 63)
  fun
  | 0 => r.r10
  | 1 => out
  | 2 => n
  | 3 => m
  | 4 => e
  | 6 => r.r6
  | 7 => r.r7
  | 8 => r.r8
  | 9 => r.r9
  | 10 => r.r0
  | 11 => r.r5
  | 20 => x
  | 21 => y
  | 22 => x / y
  | 23 => (e &&& 0xFFFFFFFF) * (x / y)
  | 24 => (e >>> (32 &&& 63)) * (x / y)
  | _ => 0

theorem named (b : Bool) (r : Regs) (out : UInt64) : Named (rho b r out) :=
  ⟨by rw [den_X]; rfl, by rw [den_Y]; rfl, rfl, rfl, rfl⟩

theorem start_rel {P : Place} {v : VmState} {b : Bool} {r : Regs} {out : UInt64} (V : Named (rho b r out))
    (D : Dom (rho b r out 3) (rho b r out 4)) (hd : (if b then r.r4 else r.r5) = 0) (ho : b = false → r.r1 = out) :
    Rel P (rho b r out) v (start b f.toNat) r v.mem v.frames := by
  refine ⟨fun i hi => ?_, rfl, ⟨fun _ h => (by cases h), List.Pairwise.nil⟩, rfl, names_hold V D⟩
  match i, hi with
  | 0, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => rfl
  | 1, _ => cases b
            · exact ho rfl
            · rfl
  | 2, _ => cases b <;> rfl
  | 3, _ => cases b <;> rfl
  | 4, _ => cases b
            · rfl
            · exact hd
  | 5, _ => cases b
            · exact hd
            · rfl

theorem den_plain {ρ : Nat → UInt64} (V : Named ρ) (D : Dom (ρ 3) (ρ 4)) {equal c : Bool} (h : Is ρ equal c) (t : T) :
    (plain equal c t).den ρ = t.den ρ := by
  unfold plain
  split
  · rfl
  · exact V.x.symm
  · exact den_shift.trans V.y.symm
  · split
    · rename_i e; subst e; exact (den_top V D h.1 h.2).symm
    · rfl

/-- **What `check` accepts**: the six registers and all the words of the walk's last state. -/
theorem wide_check {ρ : Nat → UInt64} {F : Facts} {h0 : Host} {l : T → T} {os : List Op} {e : Cur} (hc : check F h0 l os e = true) (hF : Holds ρ F)
    (hl : ∀ t, (l t).den ρ = t.den ρ) (bias disp : Int32) {g : Gprs} (H : Reads ρ h0 g) :
    let g' := (block p bias disp os).finish g
    (g'.rbx = ((e.regs 0).den ρ).toBitVec ∧ g'.rdi = ((e.regs 1).den ρ).toBitVec ∧ g'.rsi = ((e.regs 2).den ρ).toBitVec ∧
      g'.r8 = ((e.regs 3).den ρ).toBitVec ∧ g'.r9 = ((e.regs 4).den ρ).toBitVec ∧ g'.r10 = ((e.regs 5).den ρ).toBitVec) ∧
    (∀ r, work r = false → g'.get r = g.get r) ∧
    (block p bias disp os).writes g =
      e.cells.map fun x => (g.rbp + (cellDisp bias disp x.1).toBitVec.signExtend 64, (x.2.den ρ).toBitVec) := by
  unfold check at hc
  split at hc
  · cases hc
  · rename_i h w he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := hc
    obtain ⟨a1, a2, l2, a3, a4⟩ := ops_sound (p := p) hF bias disp he H
    rw [List.nil_append] at a3
    subst a3
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, a2, ?_⟩
    · rw [← hl, ← c1]; exact a1 rbx rfl
    · rw [← hl, ← c2]; exact a1 rdi rfl
    · rw [← hl, ← c3]; exact a1 rsi rfl
    · rw [← hl, ← c4]; exact a1 r8 rfl
    · rw [← hl, ← c5]; exact a1 r9 rfl
    · rw [← hl, ← c6]; exact a1 r10 rfl
    · rw [a4, c0, List.map_map]
      exact List.map_congr_left fun x _ => by simp only [Function.comp, hl]

/-- Checked wide-division code marks at least the guest frame depth of every `.frame` store in `e.cells`. -/
theorem check_watermark_covers {F : Facts} {h0 : Host} {l : T → T} {ops : List Op} {e : Cur}
    (hc : check F h0 l ops e = true) {j : Nat} {v : T}
    (hj : j < 12288) (hm : (.frame j, v) ∈ e.cells) :
    j / 4096 + 1 ≤ watermarkDepth ops := by
  unfold check at hc
  cases hs : symAll F h0 [] ops with
  | none => rw [hs] at hc; cases hc
  | some p =>
    rcases p with ⟨h', l'⟩
    rw [hs] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨c0, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hc
    have hmem : (.frame j, l v) ∈ e.cells.map fun x => (x.1, l x.2) :=
      List.mem_map.mpr ⟨(.frame j, v), hm, rfl⟩
    exact watermarkDepth_covers hs hj (c0 ▸ hmem)

#trjitt_verify_axioms wide_check
#trjitt_verify_axioms den_plain
#trjitt_verify_axioms check_watermark_covers

/-! ## One leaf -/

theorem cost_le (w : Cases) (e c : Bool) : (w.of e c).cost ≤ w.bound := by
  unfold Cases.bound
  cases e <;> cases c <;> simp only [Cases.of] <;> omega

set_option maxHeartbeats 1200000 in
/-- **One leaf is the whole call**, up to the return instruction. -/
theorem part_run {b equal c : Bool} {w : Cases} {q : X64FundedDiv64.Plan} {g0 : Gprs} {ρ : Nat → UInt64}
    (hwf : AbiWf a) (hroom : StackRoom a ir.cfg)
    (hrho : ρ = rho b (inputs ir st f) (st.vm.getReg 10 + UInt64.ofBitVec (d.toBitVec.signExtend 64)))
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
    (cert : Certified ir f.toNat b equal c (w.of equal c)) (hel : eligible ir q bias d = true)
    (pass : Passed b w s.cpu.gpr st.vm.frames.size (st.vm.getReg 10) d) (D : Dom (ρ 3) (ρ 4)) (hIs : Is ρ equal c)
    (hc : CodeBuf.SliceAt img k ((partBytes b false (w.of equal c) (Int32.ofInt bias) d).map byteToU8))
    (hsp : s.cpu.gpr.get rsp = a.stackBase.add i) (hi : i + 56 ≤ a.stackSpan.len)
    (h : Live p a img ir.version ir.cfg vmE bias ret thunk kS st (β + 1) (frameView (a.stackBase.add (i + 8)) s))
    (L : AtLeaf b ρ c s g0) (ht : StateAt s t (a.codeBase.add k) g0) :
    ExecReach p t fun t =>
      Returned p a img ir vmE bias ret thunk sys st β (k + (partBytes b false (w.of equal c) (Int32.ofInt bias) d).length)
        (frameView (a.stackBase.add (i + 8)) t) ∧
      t.cpu.gpr.get rsp = s.cpu.gpr.get rsp ∧
      (0 < watermarkDepth (w.of equal c).ops →
        load64 t.proc.mm.mem (a.stackBase.add (i + 8 - watermarkOff (watermarkDepth (w.of equal c).ops))) = s.cpu.gpr.get rsp) ∧
      load64 t.proc.mm.mem (a.stackBase.add i) = load64 s.proc.mm.mem (a.stackBase.add i) := by
  simp only [eligible, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hel
  obtain ⟨⟨⟨⟨⟨⟨hb, hbum⟩, hgap⟩, hfs⟩, hmax⟩, hdr⟩, -⟩ := hel
  obtain ⟨hlo336, hup264⟩ := caller_sp_room hwf hroom hmax pass.depth hi h
  obtain ⟨hV, hat, HL, hI⟩ := h
  have hB := boundary_view hV
  let fp := st.vm.getReg 10
  obtain ⟨hbump, o, hfp, ho, hs, hl⟩ := frame_room hbum hgap hfs hmax (hcov hbum) (hFInv hbum) hstk pass.depth
  have hcost : (w.of equal c).cost ≤ w.bound := cost_le w equal c
  obtain ⟨k0, u0, n, e, hpre, hrun, hsum, hle, hchk⟩ := cert
  generalize w.of equal c = x at *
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
  have hptr : b = false → r.r1 = out := fun hq => UInt64.toBitVec_inj.mp ((hreg 1).symm.trans (pass.ptr hq))
  have hf10 : load64 s.proc.mm.mem ((a.stackBase.add (i + 8)).add 32) = fp.toBitVec := hI.inv.header.r10
  rw [addr_add_add] at hf10
  have cl : CodeBuf.LoadedX64 p.feat s a.codeBase img := hat.2
  let front := fpBytes
  have epart : partBytes b false x (Int32.ofInt bias) d =
      (front ++ (caseBlock p x (Int32.ofInt bias) d).bytes) ++ watermark (watermarkDepth x.ops) := by
    simp only [partBytes, front, caseBlock_bytes, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_assoc]
  rw [epart] at hc ⊢
  rw [List.map_append] at hc
  have hcMain := hc.append_left
  have hwm := hc.append_right
  rw [List.length_map, List.length_append, ← Nat.add_assoc] at hwm
  have cb : BytesAt p.feat s (a.codeBase.add k) (front ++ (caseBlock p x (Int32.ofInt bias) d).bytes) :=
    bytesAt_of_sliceAt_x64 cl hcMain
  -- the caller's `r10`
  have grsp : g0.get rsp = a.stackBase.add i := (L.keep rsp (by decide) (by decide) (by decide) (by cases b <;> decide)).trans hsp
  have tperm : X86SpanPerm p.feat t a.stackSpan .read := by
    have hr := hI.env_ok.stack_read
    intro j hj
    have hh := hr j hj
    exact ⟨hh.1, by rw [ht.proc_eq, ht.pkru_eq]; exact hh.2⟩
  refine (ExecReach.of_steps (step_mov64rm p t rbx rsp 40 a.stackSpan (i + 40) ht.tf_false (ht.ac_eq.trans hI.inv.proc.ac) tperm (by omega)
    (by rw [ht.gprs_eq, grsp, ← addr_add_add]; rfl) (by rw [ht.rip_eq]; exact ht.bytesAt cb.append_left))).trans ?_
  intro u hu0
  have hu : StateAt s u (a.codeBase.add (k + front.length)) (g0.set rbx fp.toBitVec) := by
    have h1 := ht.trans hu0
    rw [ht.rip_eq, addr_add_add, ht.gprs_eq, ht.proc_eq] at h1
    change StateAt s u _ (g0.set rbx (load64 s.proc.mm.mem (a.stackBase.add (i + 40)))) at h1
    rw [show i + 40 = i + 8 + 32 by omega, hf10] at h1
    exact h1
  generalize hg : g0.set rbx fp.toBitVec = g at hu
  have keepG (z : X64Reg) (hz : work z = false) : g.get z = s.cpu.gpr.get z := by
    have ne (y : X64Reg) (hy : work y = true) : z ≠ y := fun e => by rw [e, hy] at hz; cases hz
    rw [← hg, gprs_get_set_ne _ (ne rbx rfl).symm]
    exact L.keep z (ne rax rfl) (ne rcx rfl) (ne rdx rfl) (ne _ (by cases b <;> rfl))
  -- the walk's variables
  subst hrho
  have V := named b r out
  let ρ := rho b r out
  have hF : Holds ρ (leaf equal c) := holds_leaf V D hIs.1 hIs.2
  have H : Reads ρ (host b c) g := by
    have hrbx : g.get rbx = ((T.add 1 FP (.k 0xFFFFFFFFFFFFF000)).den ρ).toBitVec := by
      rw [← hg, gprs_get_set_self]
      change _ = (1 * r.r10 + 0xFFFFFFFFFFFFF000).toBitVec
      rw [h10, UInt64.one_mul, UInt64.add_assoc, show (4096 : UInt64) + 0xFFFFFFFFFFFFF000 = 0 by decide, UInt64.add_zero]
    have o1 (z : X64Reg) (h : z ≠ rbx) : g.get z = g0.get z := by rw [← hg]; exact gprs_get_set_ne _ (Ne.symm h) _
    have in1 : s.cpu.gpr.get rdi = r.r1.toBitVec := hreg 1
    have in2 : s.cpu.gpr.get rsi = r.r2.toBitVec := hreg 2
    have in3 : s.cpu.gpr.get r8 = r.r3.toBitVec := hreg 3
    have in4 : s.cpu.gpr.get r9 = r.r4.toBitVec := hreg 4
    have in5 : s.cpu.gpr.get r10 = r.r5.toBitVec := hreg 5
    intro z hz
    cases b <;> rcases work_cases z hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (o1 rax (by decide)).trans L.a
    · exact (o1 rcx (by decide)).trans L.cx
    · exact (o1 rdx (by decide)).trans L.d
    · exact hrbx
    · exact (o1 rdi (by decide)).trans ((L.keep rdi (by decide) (by decide) (by decide) (by decide)).trans (in1.trans (congrArg UInt64.toBitVec (hptr rfl))))
    · exact (o1 rsi (by decide)).trans ((L.keep rsi (by decide) (by decide) (by decide) (by decide)).trans in2)
    · exact (o1 r8 (by decide)).trans ((L.keep r8 (by decide) (by decide) (by decide) (by decide)).trans in3)
    · exact (o1 r9 (by decide)).trans ((L.keep r9 (by decide) (by decide) (by decide) (by decide)).trans in4)
    · exact (o1 r10 (by decide)).trans L.low
    · exact (o1 rax (by decide)).trans L.a
    · exact (o1 rcx (by decide)).trans L.cx
    · exact (o1 rdx (by decide)).trans L.d
    · exact hrbx
    · exact (o1 rdi (by decide)).trans ((L.keep rdi (by decide) (by decide) (by decide) (by decide)).trans in1)
    · exact (o1 rsi (by decide)).trans ((L.keep rsi (by decide) (by decide) (by decide) (by decide)).trans in2)
    · exact (o1 r8 (by decide)).trans ((L.keep r8 (by decide) (by decide) (by decide) (by decide)).trans in3)
    · exact (o1 r9 (by decide)).trans L.low
    · exact (o1 r10 (by decide)).trans ((L.keep r10 (by decide) (by decide) (by decide) (by decide)).trans in5)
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
  have setF {F : Facts} (hF : Holds ρ F) : Setup P ρ F ir (calledVm ir st f.toNat) :=
    { facts := hF, swap := swap, pqr := pqr, gaps := hgap, bump := hbump, vaddr := hvad, writable := hw, laid := laid
      frames := by simp [calledVm]
      depth := by simp only [calledVm, Array.size_push]; have := pass.depth; omega }
  have hsize : 11 ≤ (calledVm ir st f.toNat).regs.size := by
    simp only [calledVm, VmState.setReg, Array.size_set!]; exact hB.1.2.1
  have hbud : Budget (calledVm ir st f.toNat) (k0 + n) := by
    rw [← hsum]
    exact funded hB hfund hle (by have := pass.cu; omega)
  have hdh : (if b then r.r4 else r.r5) = 0 := by
    have := pass.dHigh
    revert this
    cases b
    · intro e; exact (hin 5).symm.trans (congrArg UInt64.ofBitVec e)
    · intro e; exact (hin 4).symm.trans (congrArg UInt64.ofBitVec e)
  obtain ⟨R, m, path, rel⟩ := pre_sound (sys := sys) (e := e) (setF (holds_domain V D)) hpre (start_rel V D hdh hptr) hbud
    (fun hr => by
      obtain ⟨-, R', m', g', r'⟩ := run_sound (sys := sys) (setF hF) (k := k0) hrun hr hbud
      exact ⟨R', m', g', r'⟩)
  rw [Nat.sub_zero, ← hsum] at path
  have e0 : at' (calledVm ir st f.toNat) f.toNat 0 r (calledVm ir st f.toNat).mem (calledVm ir st f.toNat).frames =
      PackedIrState.clearWins (calledVm ir st f.toNat) := by
    have hr0 : withTail r (calledVm ir st f.toNat) = (calledVm ir st f.toNat).regs := withTail_init _ hsize
    unfold at' vmAt
    rw [hr0]
    simp [calledVm]
  change GPath ir sys x.cost (at' (calledVm ir st f.toNat) f.toNat 0 r _ _) _ at path
  rw [e0, resume_eq] at path
  have path' : GPath ir sys (x.cost + 1) st (.clearWins (resumeVm ir st f x.cost R m)) := .step (.inl ⟨hg, rfl⟩) path
  -- the host
  let g1 := g.set r15 (g.get r15 - (Int32.ofInt x.cost).toBitVec.signExtend 64)
  have H1 : Reads ρ (host b c) g1 := by
    intro z hz
    rw [gprs_get_set_ne _ (by intro e; subst e; cases hz)]
    exact H z hz
  obtain ⟨⟨z0, z1, z2, z3, z4, z5⟩, zk, zw⟩ := wide_check (p := p) hchk hF (den_plain V D hIs) (Int32.ofInt bias) d H1
  let ws : Words := P.words ρ e.cells
  have hbp : g1.rbp = s.cpu.gpr.rbp := by
    change (g.set r15 _).get rbp = _
    rw [gprs_get_set_ne _ (by decide)]
    exact keepG rbp (by decide)
  have ef : HL.flatPtr .stack = (a.site vmE bias ret thunk).arena.stackPtr := by rw [hI.flat]; rfl
  have htop : s.cpu.gpr.rbp = x64HostFrameTop (a.site vmE bias ret thunk).arena bias fp := hI.inv.top
  have hwr : (caseBlock p x (Int32.ofInt bias) d).writes g = translate (HL.flatPtr .stack) ws := by
    change (block p (Int32.ofInt bias) d x.ops).writes g1 = _
    rw [zw]
    unfold ws Place.words translate
    rw [List.map_map]
    refine List.map_congr_left fun y hy => ?_
    simp only [Function.comp]
    rw [cell_addr hb hfp ho hdr (hbp.trans htop) (rel.tidy.1 y hy), ef]
  have hfits : Fits st.vm.mem ws := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
    exact laid.fit (rel.tidy.1 y hy)
  -- both together
  let sp := a.stackBase.add (i + 8)
  have hu' : StateAt (frameView sp s) (frameView sp u) (a.codeBase.add (k + front.length)) (g.set rsp sp) :=
    ⟨hu.proc_eq, hu.pkru_eq, hu.rip_eq, hu.tf_false, by dsimp only [frameView]; rw [hu.gprs_eq], hu.vec_eq, hu.thread_eq, hu.acdf_eq⟩
  have hIu :=
    hI.sameMem (t := frameView sp u) (st' := st) (by rw [hu'.proc_eq]) hu'.pkru_eq (by rw [hu'.gprs_eq]; rfl)
      (by rw [hu'.gprs_eq]; exact keepG rbp (by decide))
      (hu'.ac_eq.trans hI.inv.proc.ac) (hu'.df_eq.trans hI.df) (by rw [hu'.thread_eq]; exact hI.inv.proc.shstk) rfl rfl rfl
  have clu : CodeBuf.LoadedX64 p.feat (frameView sp u) a.codeBase img :=
    loadedX64_of_same_mem_pkru hat.2 (by rw [hu'.proc_eq]) hu'.pkru_eq
  have hipu : u.cpu.rip = a.codeBase.add (k + front.length) := hu.rip_eq
  have cbu : BytesAt p.feat (frameView sp u) (frameView sp u).cpu.rip (caseBlock p x (Int32.ofInt bias) d).bytes := by
    have cr := cb.append_right
    rw [addr_add_add] at cr
    have := hu'.bytesAt (show BytesAt p.feat (frameView sp s) (a.codeBase.add (k + front.length)) _ from cr)
    rw [show (frameView sp u).cpu.rip = _ from hu.rip_eq]; exact this
  have hsz : k + front.length + (caseBlock p x (Int32.ofInt bias) d).bytes.length ≤ img.size := by
    have he := hcMain.1
    rw [List.length_map, List.length_append] at he
    omega
  have rdy := ready (p := p) (ws := ws) hIu hw hfits hu.tf_false cbu hipu (Nat.le_trans hsz himg)
  have run := (caseBlock p x (Int32.ofInt bias) d).exec u g hu.gprs_eq (by
    rw [hwr]; exact ⟨rdy.tf, rdy.ac, rdy.priv, rdy.code, rdy.writable, rdy.separate⟩)
  rw [hwr] at run
  obtain ⟨hm, code, keep⟩ := commit_inv (p := p) hIu hw hfits himg clu
  refine (ExecReach.of_steps run).trans ?_
  intro v hv
  let g' := (block p (Int32.ofInt bias) d x.ops).finish g1
  have hgv : v.cpu.gpr = g' := hv.gprs_eq
  have old (z : X64Reg) (hz : work z = false) (hx' : z ≠ r15) (_ : z ≠ rax) (_ : z ≠ rdx) (_ : z ≠ rbx) :
      g'.get z = s.cpu.gpr.get z := by
    refine (zk z hz).trans ?_
    rw [gprs_get_set_ne _ (Ne.symm hx')]
    exact keepG z hz
  have orsp : g'.get rsp = s.cpu.gpr.get rsp := old rsp (by decide) (by decide) (by decide) (by decide) (by decide)
  have hmem : m = applyWords st.vm.mem ws := rel.mem
  have lay := layout st.vm.mem ws
  have hcuv : g'.r15 = s.cpu.gpr.r15 - BitVec.ofNat 64 x.cost := by
    refine (zk r15 (by decide)).trans ?_
    rw [gprs_get_set_self, keepG r15 (by decide)]
    rw [sext_ofInt_nat _ (by omega)]
    rfl
  have hLiveV : Live p a img ir.version ir.cfg vmE bias ret thunk
      (k + front.length + (caseBlock p x (Int32.ofInt bias) d).bytes.length)
      { vm := resumeVm ir st f x.cost R m } β (frameView sp v) := by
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
              (keepG rbp (by decide)).symm)
        (hv.ac_eq.trans hm.inv.proc.ac) (hv.df_eq.trans hm.df)
        (by dsimp only [frameView]; rw [hv.thread_eq]; exact hm.inv.proc.shstk) rfl rfl (resume_fp _ _ _)
  have hvsp : v.cpu.gpr.get rsp = s.cpu.gpr.get rsp := by rw [hgv]; exact orsp
  have hvret : load64 v.proc.mm.mem (a.stackBase.add i) = load64 s.proc.mm.mem (a.stackBase.add i) := by
    refine load64_congr fun j hj => ?_
    rw [hv.proc_eq, addr_add_add]
    refine (keep (i + j) (Nat.lt_of_lt_of_le (by omega) hi)).trans ?_
    rw [show (frameView sp u).proc = s.proc from hu.proc_eq]
    rfl
  refine (watermark_run (ir := ir) (o := i + 8) (depth := watermarkDepth x.ops) hwf hroom himg
    (watermarkDepth_le x.ops) hlo336 hup264 (by rw [hvsp, hsp, Nat.add_sub_cancel]) hwm hLiveV).mono ?_
  rintro w ⟨hLiveW, hgw, hmark, hwret⟩
  rw [Nat.add_sub_cancel] at hwret
  have hlenW : k + front.length + (caseBlock p x (Int32.ofInt bias) d).bytes.length +
      (watermark (watermarkDepth x.ops)).length =
      k + ((front ++ (caseBlock p x (Int32.ofInt bias) d).bytes) ++ watermark (watermarkDepth x.ops)).length := by
    simp only [List.length_append]; omega
  rw [hlenW] at hLiveW
  refine ⟨⟨x.cost + 1, resumeVm ir st f x.cost R m, by omega, path', rfl, rfl, rfl,
    by rw [hmem] at *; exact lay.1, by rw [hmem] at *; exact lay.2.1,
    ⟨x.cost + 1, by omega, by omega, rfl⟩, hLiveW⟩,
    by rw [hgw, hvsp], fun hpos => (hmark hpos).trans hvsp, hwret.trans hvret⟩

#trjitt_verify_axioms part_run

end Trjitt.Backend.X64FundedDiv64.Wide
