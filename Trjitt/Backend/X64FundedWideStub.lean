-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64FundedWideSim

/-!
# The combined stub is the call

`stub_run`: from the entry of the combined stub the machine reaches the callee's ordinary prologue with nothing changed
but RAX and RDX, or it returns to the caller in the state behind the call.
-/

set_option autoImplicit false

namespace Trjitt.Backend.X64FundedWide
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}
open ZellicX86 Trjitt.Sbpf Trjitt.Ir Trjitt.Decompile Trjitt.Decompile.Udiv128
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64Proofs Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64Adequacy Trjitt.Backend.X64Rel Trjitt.Backend.X64CallKit
open Trjitt.Backend.X64OpSimMem Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64MemBetween Trjitt.Backend.X64OpSimAlu32
open Trjitt.Backend.X64ConstDivSeq Trjitt.Backend.FrameGuest
open Trjitt.Backend.X64FundedMulti3.Native (Returned frameView guardJcc)
open Trjitt.Backend.X64FundedSharedStub (Touched return_run)
open Trjitt.Backend.X64FundedDiv64 (eligible guarded opsBytes partBytes front guarded_tail)
open Trjitt.Backend.X64FundedDiv64.Wide (Cases)

variable {p : Profile} {a : X64Abi} {img : ByteArray} {ir : PackedIrProg}
  {vmE vm0 : VmState} {st : PackedIrState} {bias k kR i : Nat} {β : Int}
  {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop} {sys : SyscallHandler}
  {s t : State} {q : Plan} {d : Int32} {f : UInt32} {off : UInt32 → Nat}

theorem touched_live {l : Nat} (h : Live p a img ir.version ir.cfg vmE bias ret thunk k st β s) (hs : Touched s t (a.codeBase.add l)) :
    Live p a img ir.version ir.cfg vmE bias ret thunk l st β t := by
  obtain ⟨hB, hat, HL, hI⟩ := h
  obtain ⟨x, y, e⟩ := hs
  have em : t.proc.mm.mem = s.proc.mm.mem := by rw [e.proc_eq]
  have nd : ∀ j : Fin 10, rdx ≠ hostReg j := by decide
  refine ⟨⟨⟨e.tf_false, hB.1.2.1, fun i => ?_⟩, ?_⟩, ⟨e.rip_eq, loadedX64_of_same_mem_pkru hat.2 em e.pkru_eq⟩, HL, ?_⟩
  · rw [e.gprs_eq, gprs_get_set_ne _ (nd i) _, gprs_get_set_ne _ ((hostReg_ne_rax i).symm) _]
    exact hB.1.2.2 i
  · rw [e.gprs_eq]; exact hB.2
  · exact hI.sameMem em e.pkru_eq (by rw [e.gprs_eq]; rfl) (by rw [e.gprs_eq]; rfl)
      (e.ac_eq.trans hI.inv.proc.ac) (e.df_eq.trans hI.df) (by rw [e.thread_eq]; exact hI.inv.proc.shstk) rfl rfl rfl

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
  unfold targets at h
  split at h
  · obtain ⟨⟨g, b⟩, -, hx⟩ := List.mem_filterMap.mp (mem h)
    obtain ⟨z, hz, e⟩ := Option.map_eq_some_iff.mp hx
    cases e
    exact select_sound hz
  · cases h

theorem site_ok {first pc : Nat} (h : site ir (targets ir) bias (some first) pc f.toNat = some (q, d)) :
    q.Valid ir f.toNat ∧ eligible ir q.base bias d = true := by
  unfold site at h
  dsimp only at h
  cases ht : (targets ir).lookup f.toNat with
  | none => rw [ht] at h; cases h
  | some z =>
    rw [ht] at h
    have pick (x : Int32) (e : (if eligible ir z.base bias x then some (z, x) else none) = some (q, d)) :
        q.Valid ir f.toNat ∧ eligible ir q.base bias d = true := by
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
      have pick (x : Int32) (e : (if eligible ir z.base bias x then some (z, x) else none) = some (q, d)) :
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

open Trjitt.Backend.X64FundedDiv64.Wide in
/-- Every leaf lies in the wide code. -/
theorem leaf_in (b : Bool) (w : Cases) (bias d : Int32) (e c : Bool) :
    ∃ pre, bytes b w bias d = pre ++ (part b w bias d e c ++ after b w bias d e c) := by
  have pickIn (e : Bool) : ∃ pre, X64FundedDiv64.Wide.pick b w bias d e ++ tail b w bias d e = pre ++ (part b w bias d e c ++ after b w bias d e c) := by
    unfold X64FundedDiv64.Wide.pick
    simp only [List.append_assoc]
    have last (l : List Byte) : ∃ pre, l = pre ++ l := ⟨[], rfl⟩
    cases c
    · rw [show after b w bias d e false = part b w bias d e true ++ tail b w bias d e from rfl]
      exact front (front (front (last _)))
    · rw [show after b w bias d e true = tail b w bias d e from rfl]
      exact front (front (front (front (last _))))
  have judgeIn : ∃ pre, judge b w bias d ++ restore b = pre ++ (part b w bias d e c ++ after b w bias d e c) := by
    unfold judge
    simp only [List.append_assoc]
    refine front (front ?_)
    cases e
    · refine front ?_
      have h := pickIn false
      rw [show tail b w bias d false = restore b from rfl] at h
      unfold onBorrow
      simp only [List.append_assoc]
      exact front (front h)
    · have h := pickIn true
      rw [show tail b w bias d true = onBorrow b w bias d ++ restore b from rfl] at h
      unfold onEqual
      simp only [List.append_assoc]
      exact front (front h)
  have coreIn : ∃ pre, core b w bias d = pre ++ (part b w bias d e c ++ after b w bias d e c) := by
    unfold core
    simp only [List.append_assoc]
    exact front (front (front (front judgeIn)))
  unfold bytes
  dsimp only
  refine guarded_tail _ (guarded_tail _ (front (guarded_tail _ ?_)))
  split
  · exact guarded_tail _ coreIn
  · exact front (front (guarded_tail _ (guarded_tail _ coreIn)))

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
    (cert : q.Valid ir f.toNat) (hel : eligible ir q.base bias d = true)
    (hsmall : img.size < 2 ^ 31) (hk : kR < img.size) (hp : off pro < img.size)
    (hc : ItemsAt img off k [.ins (stubBytes q (Int32.ofInt bias) d), .rel [0xe9#8] pro])
    (hsp : s.cpu.gpr.get rsp = a.stackBase.add i) (hi : i + 56 ≤ a.stackSpan.len)
    (hm : load64 s.proc.mm.mem (a.stackBase.add i) = a.codeBase.add kR)
    (h : Live p a img ir.version ir.cfg vmE bias ret thunk k st (β + 1) (frameView (a.stackBase.add (i + 8)) s)) :
    ExecReach p s fun u => Touched s u (a.codeBase.add (off pro)) ∨ Returned p a img ir vmE bias ret thunk sys st β kR u := by
  -- the old stub, from any state that a miss leaves
  have old {l : Nat} {t : State} (hc : ItemsAt img off l [.ins (X64FundedDiv64.stubBytes q.base (Int32.ofInt bias) d), .rel [0xe9#8] pro])
      (ht : Touched s t (a.codeBase.add l)) :
      ExecReach p t fun u => Touched s u (a.codeBase.add (off pro)) ∨ Returned p a img ir vmE bias ret thunk sys st β kR u := by
    obtain ⟨x, y, e⟩ := ht
    let sp := a.stackBase.add (i + 8)
    have hv : Touched (frameView sp s) (frameView sp t) (a.codeBase.add l) := by
      refine ⟨x, y, e.proc_eq, e.pkru_eq, e.rip_eq, e.tf_false, ?_, e.vec_eq, e.thread_eq, e.acdf_eq⟩
      dsimp only [frameView]; rw [e.gprs_eq]; rfl
    refine (X64FundedDiv64.stub_run (sys := sys) (vm0 := vm0) hwf hroom hop hok hcu hpc hcold hfund himg hcov hFInv hstk hFpos cert.1 hel hsmall hk hp hc
      (by rw [e.gprs_eq]; exact hsp) hi (by rw [e.proc_eq]; exact hm) (touched_live (ir := ir) h hv)).mono ?_
    rintro u (⟨z, hu⟩ | r)
    · refine .inl ⟨z, y, ?_⟩
      have := e.trans hu
      rw [e.gprs_eq] at this
      exact this
    · exact .inr r
  have start : Touched s s (a.codeBase.add k) :=
    ⟨s.cpu.gpr.rax, s.cpu.gpr.rdx, rfl, rfl, h.2.1.1, h.1.1.1, rfl, rfl, rfl, rfl⟩
  unfold stubBytes at hc
  dsimp only at hc
  split at hc
  · exact old hc start
  rename_i w hw
  split at hc
  rotate_left
  · exact old hc start
  let b := q.base.byReg
  let W := X64FundedDiv64.Wide.bytes b w (Int32.ofInt bias) d
  have wv := cert.2 w hw
  obtain ⟨piece, jump⟩ := hc
  rw [List.map_append] at piece
  have hW : CodeBuf.SliceAt img k (W.map byteToU8) := piece.append_left
  have hold : ItemsAt img off (k + W.length) [.ins (X64FundedDiv64.stubBytes q.base (Int32.ofInt bias) d), .rel [0xe9#8] pro] := by
    refine ⟨?_, ?_⟩
    · have := piece.append_right
      rwa [List.length_map] at this
    · rw [List.length_append, ← Nat.add_assoc] at jump; exact jump
  have hWi : k + W.length ≤ img.size := by have := hW.1; rwa [List.length_map] at this
  obtain ⟨L, I⟩ := h.2.2
  have ip : s.cpu.rip = a.codeBase.add k := h.2.1.1
  have cl : CodeBuf.LoadedX64 p.feat s a.codeBase img := h.2.1.2
  have hd : ir.cfg.maxCallDepth = 64 := by
    simp only [eligible, Bool.and_eq_true, beq_iff_eq] at hel; exact hel.1.1.2
  have hdn : st.vm.frames.size < 2 ^ 64 := by have := I.calls; omega
  have h10 : load64 s.proc.mm.mem ((a.stackBase.add (i + 8)).add 32) = (st.vm.getReg 10).toBitVec := I.inv.header.r10
  have dep : load64 s.proc.mm.mem ((a.stackBase.add (i + 8)).add 40) = BitVec.ofNat 64 st.vm.frames.size := I.inv.header.depth
  rw [addr_add_add] at h10 dep
  have hreg := fun j => X64FundedDiv64.input_reg (ir := ir) (f := f) (X64FundedMulti3.Native.boundary_view h.1).1 j
  let r := X64FundedDiv64.inputs ir st f
  let out : UInt64 := st.vm.getReg 10 + UInt64.ofBitVec (d.toBitVec.signExtend 64)
  let ρ := X64FundedDiv64.Wide.rho b r out
  have e2 : ρ 2 = UInt64.ofBitVec (s.cpu.gpr.get (X64FundedDiv64.nReg b)) := by
    change (if b then r.r1 else r.r2) = _
    generalize b = b'
    cases b'
    · exact (congrArg UInt64.ofBitVec (hreg 2)).symm
    · exact (congrArg UInt64.ofBitVec (hreg 1)).symm
  have e3 : ρ 3 = UInt64.ofBitVec (s.cpu.gpr.get (X64FundedDiv64.nHigh b)) := by
    change (if b then r.r2 else r.r3) = _
    generalize b = b'
    cases b'
    · exact (congrArg UInt64.ofBitVec (hreg 3)).symm
    · exact (congrArg UInt64.ofBitVec (hreg 2)).symm
  have e4 : ρ 4 = UInt64.ofBitVec (s.cpu.gpr.get (X64FundedDiv64.dReg b)) := by
    change (if b then r.r3 else r.r4) = _
    generalize b = b'
    cases b'
    · exact (congrArg UInt64.ofBitVec (hreg 4)).symm
    · exact (congrArg UInt64.ofBitVec (hreg 3)).symm
  have hbound : w.bound ≤ 1000 := by
    have c (e c : Bool) : (w.of e c).cost ≤ 1000 := by obtain ⟨_, _, _, _, _, _, _, h, _⟩ := wv e c; exact h
    have c1 := c true true; have c2 := c true false; have c3 := c false true; have c4 := c false false
    simp only [Cases.of] at c1 c2 c3 c4
    unfold Cases.bound; omega
  have can : X64FundedDiv64.Wide.Can p (a.codeBase.add (k + W.length)) W.length := by
    intro n hn x hx
    have : x = a.codeBase.add (k + (W.length - n)) :=
      X64FundedDiv64.addr_cancel (hx.trans (by rw [addr_add_add]; congr 1; omega))
    rw [this]
    have hj : k + W.length < img.size := by
      have := jump.1.1
      rw [List.length_append, List.length_map, List.length_append] at this
      change k + (W.length + _) + (1 + _) ≤ _ at this
      omega
    exact (cl _ (by omega)).1
  refine (X64FundedDiv64.Wide.wide_exec (p := p) (s := s) (b := b) (w := w) (bias := Int32.ofInt bias) (d := d) (fp := st.vm.getReg 10)
    (X64FundedDiv64.Wide.named b r out) e2 e3 e4 hbound h.1.1.1 I.inv.proc.ac (sp := a.stackSpan) I.env_ok.stack_read (o := i) hi hsp h10 dep hdn
    (by rw [ip]; exact bytesAt_of_sliceAt_x64 cl hW) (by rw [ip, addr_add_add]) can (by change W.length < _; omega)).trans ?_
  rintro t (m | ⟨pass, D, m | ⟨e, c, g, hIs, L', H⟩⟩)
  · exact old hold m
  · exact old hold m
  -- a leaf
  obtain ⟨pre, hpre⟩ := leaf_in b w (Int32.ofInt bias) d e c
  have hlen : W.length = pre.length + (X64FundedDiv64.Wide.part b w (Int32.ofInt bias) d e c ++ X64FundedDiv64.Wide.after b w (Int32.ofInt bias) d e c).length := by
    change (X64FundedDiv64.Wide.bytes b w (Int32.ofInt bias) d).length = _
    rw [hpre, List.length_append]
  have slice : CodeBuf.SliceAt img (k + pre.length)
      ((partBytes b false (w.of e c) (Int32.ofInt bias) d ++ Trjitt.Emit.X64Encoder.ret).map byteToU8) := by
    have h1 := hW
    change CodeBuf.SliceAt img k ((X64FundedDiv64.Wide.bytes b w (Int32.ofInt bias) d).map byteToU8) at h1
    rw [hpre, List.map_append, List.map_append] at h1
    have := h1.append_right.append_left
    rwa [List.length_map] at this
  have hr : t.cpu.rip = a.codeBase.add (k + pre.length) := by
    refine H.rip ?_
    rw [addr_add_add, hlen, Nat.add_assoc]
  have kept := H.kept
  rw [hr] at kept
  rw [List.map_append] at slice
  have rs := slice.append_right
  rw [List.length_map] at rs
  refine (X64FundedDiv64.Wide.part_run (sys := sys) (vm0 := vm0) (ir := ir) (q := q.base) hwf hroom rfl hop hok hcu hpc hcold hfund himg hcov hFInv hstk hFpos
    cert.1.swap cert.1.pqr (wv e c) hel pass D hIs slice.append_left hsp hi h L' kept).trans ?_
  rintro u ⟨⟨n, vm, hn, hg, pc, fr, side, sz, wr, cu, hu⟩, esp, _, hret⟩
  have word : load64 u.proc.mm.mem (a.stackBase.add i) = a.codeBase.add kR := hret.trans hm
  refine (return_run (ir := ir) (i := i) hu rs (esp.trans hsp) (by omega) word hk).mono ?_
  exact fun _ ht => .inr ⟨n, vm, hn, hg, pc, fr, side, sz, wr, cu, ht⟩

#trjitt_verify_axioms leaf_in
#trjitt_verify_axioms stub_run
end Trjitt.Backend.X64FundedWide
