-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64FundedMulti3Window
import Trjitt.Backend.X64CallDirect
import Trjitt.Backend.X64MemCopy

/-! A guarded multiply either reaches the ordinary direct-call stub in the
    original simulation relation or resumes the caller after an exact GPath. -/

set_option autoImplicit false
namespace Trjitt.Backend.X64FundedMulti3.Native
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86 Trjitt.Sbpf Trjitt.Ir Trjitt.Decompile Trjitt.Decompile.Summary
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64Adequacy Trjitt.Backend.X64Rel
open Trjitt.Backend.X64OpSimMem Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64MemBetween
open Trjitt.Backend.X64BlockRun (GPath)
open Trjitt.Backend.X64CallKit

variable {p : Profile} {a : X64Abi} {img : ByteArray} {ir : PackedIrProg}
  {vmE vm0 : VmState} {st : PackedIrState} {bias k l : Nat} {β : Int}
  {ret : Nat → Addr → Prop} {thunk : CallKind → Addr → Prop} {sys : SyscallHandler}
  {s t : State} {q : Shape} {d : Int32} {f : UInt32}

theorem scratch_live
    (h : Live p a img ir.version ir.cfg vmE bias ret thunk k st β s)
    (hs : Scratch s t (a.codeBase.add l)) :
    Live p a img ir.version ir.cfg vmE bias ret thunk l st β t := by
  obtain ⟨hB,hat,HL,hI⟩ := h
  obtain ⟨x,e⟩ := hs
  have em : t.proc.mm.mem = s.proc.mm.mem := by rw [e.proc_eq]
  refine ⟨⟨⟨e.tf_false,hB.1.2.1,fun i => ?_⟩,?_⟩,
    ⟨e.rip_eq,loadedX64_of_same_mem_pkru hat.2 em e.pkru_eq⟩,HL,?_⟩
  · rw [e.gprs_eq,gprs_get_set_ne _ ((hostReg_ne_rax i).symm) _]
    exact hB.1.2.2 i
  · rw [e.gprs_eq]; exact hB.2
  · exact hI.sameMem em e.pkru_eq (by rw [e.gprs_eq]; rfl) (by rw [e.gprs_eq]; rfl)
      (e.ac_eq.trans hI.inv.proc.ac) (e.df_eq.trans hI.df) (by rw [e.thread_eq]; exact hI.inv.proc.shstk)
      rfl rfl rfl

private theorem funded (h : X64Boundary s st (β + 1))
    (hf : β = 0 ∨ 1024 ≤ st.vm.cu.toInt)
    (hcu : (q.bound : Int) ≤ s.cpu.gpr.r15.toInt) :
    Budget (calledVm ir st f.toNat) q.bound := by
  change (q.bound : Int) ≤ (st.vm.cu - 1).toInt
  rcases hf with e | e
  · subst β
    have hc : s.cpu.gpr.r15 = (st.vm.cu - 1).toBitVec := by
      have x := h.2.trans (cu_debit_step _ _)
      exact x.trans (BitVec.sub_zero _)
    rw [hc] at hcu; exact hcu
  · have hb : q.bound ≤ 47 := by cases q <;> simp [Shape.bound]
    have hi := st.vm.cu.toInt_lt
    rw [Int64.toInt_sub, show (1 : Int64).toInt = 1 from rfl, Int.bmod_eq_of_le (by omega) (by omega)]
    omega

private def inputs (ir : PackedIrProg) (st : PackedIrState) (f : UInt32) :=
  Regs.ofArray (calledVm ir st f.toNat).regs

private theorem pin_eq (h : X64SimRel st.vm s) :
    s.cpu.gpr = pin s.cpu.gpr (inputs ir st f) ∧
    s.cpu.gpr.rdi = (inputs ir st f).r1.toBitVec := by
  have e (i : Fin 10) : s.cpu.gpr.get (hostReg i) =
      ((calledVm ir st f.toNat).getReg i.val.toUInt8).toBitVec := by
    rw [h.2.2]
    exact congrArg UInt64.toBitVec (vmState_getReg_setReg_ne st.vm 10 i.val.toUInt8 _ (by
      intro he
      have e := congrArg UInt8.toNat he
      rw [fin10_toUInt8_toNat] at e
      change i.val = 10 at e; omega)).symm
  let r := inputs ir st f
  have h0 : s.cpu.gpr.rbx = r.r0.toBitVec := e 0
  have h1 : s.cpu.gpr.rdi = r.r1.toBitVec := e 1
  have h2 : s.cpu.gpr.rsi = r.r2.toBitVec := e 2
  have h3 : s.cpu.gpr.r8 = r.r3.toBitVec := e 3
  have h4 : s.cpu.gpr.r9 = r.r4.toBitVec := e 4
  have h5 : s.cpu.gpr.r10 = r.r5.toBitVec := e 5
  refine ⟨?_,h1⟩
  change _ = pin _ r
  unfold pin
  rw [← h0,← h1,← h2,← h3,← h4,← h5]

private def restored (st : PackedIrState) (r : Regs) :=
  { r with
    r6 := st.vm.getReg 6, r7 := st.vm.getReg 7, r8 := st.vm.getReg 8,
    r9 := st.vm.getReg 9, r10 := st.vm.getReg 10 }

private def resumeVm (ir : PackedIrProg) (st : PackedIrState) (f : UInt32) (q : Shape) (m : GuestMem) :=
  let r := inputs ir st f
  let n := debit q (argA q r) (argB q r)
  { st.vm with
    pc := st.vm.pc + 1, mem := m,
    regs := withTail (restored st ((route q r).result.regs r)) (calledVm ir st f.toNat),
    cu := st.vm.cu - Int64.ofInt ((n+1 : Nat) : Int) }

private theorem resume_eq (m : GuestMem) :
    let r := inputs ir st f
    let n := debit q (argA q r) (argB q r)
    backToCaller (calledVm ir st f.toNat) n ((route q r).result.regs r) m =
      resumeVm ir st f q m := by
  intro r n
  unfold backToCaller leave
  simp only [calledVm,Array.back!_push,Array.pop_push]
  have e : st.vm.cu - 1 - Int64.ofInt (n : Int) = st.vm.cu - Int64.ofInt ((n+1 : Nat) : Int) := by
    rw [Nat.add_comm]; exact sub_ofInt st.vm.cu 1 n
  rw [e]; rfl

private theorem resume_fp (m : GuestMem) :
    (resumeVm ir st f q m).getReg 10 = st.vm.getReg 10 :=
  withTail_get (restored st ((route q (inputs ir st f)).result.regs (inputs ir st f)))
    (calledVm ir st f.toNat) (i := 10) (by decide)

private theorem pin_restore (h : X64SimRel st.vm s) (R : Regs) (x y z w : BitVec 64) (i : Fin 10) :
    ({ pin s.cpu.gpr R with rax := x, rcx := y, rdx := z, r15 := w } : Gprs).get (hostReg i) =
      ((restored st R).get i.val).toBitVec := by
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ => rfl
  | ⟨6,_⟩ => exact h.2.2 6
  | ⟨7,_⟩ => exact h.2.2 7
  | ⟨8,_⟩ => exact h.2.2 8
  | ⟨9,_⟩ => exact h.2.2 9

private theorem resume_boundary (m : GuestMem) (h : X64Boundary s st (β + 1))
    (ht : t.cpu.rflags.tf = false) (he : t.cpu.gpr = result q s.cpu.gpr (inputs ir st f)) :
    X64Boundary t {vm := resumeVm ir st f q m} β := by
  let r := inputs ir st f
  let n := debit q (argA q r) (argB q r)
  let z := restored st ((route q r).result.regs r)
  refine ⟨⟨ht,?_,fun i => ?_⟩,?_⟩
  · change 11 ≤ (withTail z (calledVm ir st f.toNat)).size
    rw [withTail,Array.size_append]
    exact Nat.le_add_right 11 _
  · rw [he]
    change (result q s.cpu.gpr r).get (hostReg i) =
      (withTail z (calledVm ir st f.toNat))[i.val.toUInt8.toNat]!.toBitVec
    rw [fin10_toUInt8_toNat,withTail_get _ _ (by omega)]
    apply pin_restore h.1
  · rw [he]
    change s.cpu.gpr.get x64Cu - BitVec.ofNat 64 n =
      (st.vm.cu - Int64.ofInt ((n+1 : Nat) : Int)).toBitVec - BitVec.ofInt 64 β
    rw [h.2, ← cu_debit_steps, BitVec.sub_sub, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add,
      show β + 1 + (n : Int) = β + ((n+1 : Nat) : Int) by omega]

/-- Exactly the fast-return case consumed by the block handover. -/
def Returned (p : Profile) (a : X64Abi) (img : ByteArray) (ir : PackedIrProg)
    (vmE : VmState) (bias : Nat) (ret : Nat → Addr → Prop) (thunk : CallKind → Addr → Prop)
    (sys : SyscallHandler) (st : PackedIrState) (β : Int) (l : Nat) (s : State)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  ∃ steps vm', 1 ≤ steps ∧ GPath ir sys steps st (PackedIrState.clearWins vm') ∧
    vm'.pc = st.vm.pc + 1 ∧ vm'.frames = st.vm.frames ∧ HostSide.of vm' = HostSide.of st.vm ∧
    vm'.mem.stack.data.size = st.vm.mem.stack.data.size ∧
    vm'.mem.stack.writable = st.vm.mem.stack.writable ∧
    (∃ u : Nat, 1 ≤ u ∧ u ≤ 1024 ∧ vm'.cu = st.vm.cu - Int64.ofInt (u : Int)) ∧
    Live p a img ir.version ir.cfg vmE bias ret thunk l {vm := vm'} β s policy

private theorem jump_live
    (hc : CodeBuf.SliceAt img k ((jmpRel8 10).map byteToU8)) (hi : k + 2 + 10 < img.size)
    (h : Live p a img ir.version ir.cfg vmE bias ret thunk k st β s) :
    ExecReach p s (Live p a img ir.version ir.cfg vmE bias ret thunk (k+2+10) st β) := by
  have e : s.cpu.rip.add 2 + (10 : Int8).toBitVec.signExtend 64 = a.codeBase.add (k+2+10) := by
    rw [h.2.1.1,addr_add_add]
    exact addr_add_add _ _ 10
  refine (ExecReach.of_steps (step_jmpRel8 p s 10 h.1.1.1 (by rw [e]; exact (h.2.1.2 _ hi).1)
    (by rw [h.2.1.1]; exact bytesAt_of_sliceAt_x64 h.2.1.2 hc))).mono ?_
  intro t ht
  rw [e] at ht
  exact scratch_live (ir := ir) h ⟨s.cpu.gpr.rax,ht⟩

private theorem result_frame (q : Shape) (g : Gprs) (r : Regs) :
    (result q g r).get rsp = g.get rsp ∧ (result q g r).get rbp = g.get rbp := by
  simp only [result, pin, Gprs.get, rsp, rbp]; exact ⟨trivial,trivial⟩

/-- For a native CALL, the invariant is indexed at the caller's RSP, eight
    bytes above the actual register. No instruction of the body uses RSP.
    Inline emission takes the identity view. -/
def frameView (sp : Addr) (s : State) : State :=
  { s with cpu := { s.cpu with gpr := s.cpu.gpr.set rsp sp } }

theorem boundary_view {sp : Addr} (h : X64Boundary (frameView sp s) st β) :
    X64Boundary s st β := by
  refine ⟨⟨h.1.1, h.1.2.1, fun i => ?_⟩, h.2⟩
  have e := h.1.2.2 i
  dsimp only [frameView] at e
  have ne : ∀ j : Fin 10, rsp ≠ hostReg j := by decide
  rwa [gprs_get_set_ne _ (ne i)] at e

/-- A committed multiply marks the same word as the child prologue.
    The caller's frame starts at offset o. Even the return word just
    below it survives, so a shared entry can still use RET. -/
theorem watermark_run {o : Nat} {pushed : Bool}
    (hwf : AbiWf a) (hroom : StackRoom a ir.cfg) (himg : img.size ≤ a.codeLen)
    (ho : 112 ≤ o) (hi : o + 264 ≤ a.stackDepth)
    (hsp : s.cpu.gpr.get rsp = a.stackBase.add (o - (if pushed then 8 else 0)))
    (hc : CodeBuf.SliceAt img k ((watermark pushed).map byteToU8))
    (h : Live p a img ir.version ir.cfg vmE bias ret thunk k st β (frameView (a.stackBase.add o) s)) :
    ExecReach p s fun t =>
      Live p a img ir.version ir.cfg vmE bias ret thunk (k + (watermark pushed).length) st β
        (frameView (a.stackBase.add o) t) ∧
      t.cpu.gpr = s.cpu.gpr ∧
      load64 t.proc.mm.mem (a.stackBase.add (o-104)) = s.cpu.gpr.get rsp ∧
      load64 t.proc.mm.mem (a.stackBase.add (o-8)) = load64 s.proc.mm.mem (a.stackBase.add (o-8)) := by
  have hb := h.between hwf
  have he := hb.env himg
  have z : RunIn p a img o s := ⟨hwf, ⟨himg,he.loaded,he.noAlias,he.ctxR,he.ctxW,
    he.stackR,he.stackW,he.tf,he.ac,he.shstk⟩,by omega⟩
  let F := [Fact.w64 (.stk (o-8)) (load64 s.proc.mm.mem (a.stackBase.add (o-8)))]
  have start := CS.start (lo := 0) (c := false) (F := F) z (k := k) hb.rip (by
    intro f hf
    obtain rfl := List.mem_singleton.mp hf
    exact ⟨show o-8+8 ≤ a.stackDepth+8 by omega,rfl⟩)
  have run := start.store z rsp (if pushed then -96 else -104) rsp (.stk (o-104))
    (show o-104+8 ≤ a.stackDepth+8 by omega) ⟨by omega,by omega⟩
    (by
      intro f hf
      obtain rfl := List.mem_singleton.mp hf
      exact Or.inr (show o-104+8 ≤ o-8 by omega))
    (by
      rw [hsp]
      change _ = a.stackBase.add (o-104)
      cases pushed <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
      · exact X64MemRoutine.addr_down (c := 104) (by decide +kernel) (by omega)
      · exact X64MemRoutine.addr_down (c := 96) (by decide +kernel) (by omega)) hc
  refine (ExecReach.of_steps run).mono ?_
  intro t ht
  refine ⟨?_,ht.gpr,(ht.held _ (List.mem_cons_self ..)).2,
    (ht.held _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2⟩
  let sp := a.stackBase.add o
  have C : CS a 0 o false (frameView sp s) (k + (watermark pushed).length)
      (frameView sp s).cpu.gpr [] (frameView sp t) := by
    obtain ⟨m,v,c,zf,hx,fr,_⟩ := ht
    refine ⟨m,v,c,zf,⟨hx.rip,?_,hx.mem,hx.vec,hx.cf,hx.zf,hx.tf,hx.ac,hx.df,hx.pkru,hx.shstk⟩,
      fr,fun _ hf => nomatch hf⟩
    dsimp only [frameView]; rw [hx.gpr]
  exact Live.of_wrote hwf hroom himg h
    (hb.below hwf hroom (h.placed hwf) himg (p := o) rfl hi (Nat.le_refl _) C
      (fun _ _ _ _ _ => rfl) hb.rel.1.2) rfl (by omega) C.wrote

#trjitt_verify_axioms watermark_run

set_option maxHeartbeats 950000 in
theorem body_run {sp : Addr}
    (hop : ir.getSlot st.vm.pc = .callImm f)
    (hok : (decide (f.toNat ≥ ir.numSlots) || ir.getSlot f.toNat == .empty) = false)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hfund : β = 0 ∨ 1024 ≤ st.vm.cu.toInt)
    (hwf : OperandWf ir) (himg : img.size ≤ a.codeLen)
    (hcov : ir.version.manualStackFrameBump = false →
      StackCovers ir.version ir.cfg FrameGuest.stackBase.toNat vm0.mem.stack.data.size (vm0.getReg 10))
    (hFInv : ir.version.manualStackFrameBump = false → FrameInv ir.version ir.cfg (vm0.getReg 10) st.vm)
    (hstk : st.vm.mem.stack.data.size = vm0.mem.stack.data.size)
    (hFpos : ir.version.manualStackFrameBump = false → FramePos ir.cfg.stackFrameSize st)
    (cert : packedCert ir f.toNat q = true) (hel : eligible ir q bias d = true)
    (pass : Passed q s.cpu.gpr st.vm.frames.size (st.vm.getReg 10) d)
    (hc : CodeBuf.SliceAt img k ((bodyBytes q (Int32.ofInt bias) d).map byteToU8))
    (h : Live p a img ir.version ir.cfg vmE bias ret thunk k st (β+1) (frameView sp s)) :
    ExecReach p s fun t =>
      Returned p a img ir vmE bias ret thunk sys st β
        (k + (bodyBytes q (Int32.ofInt bias) d).length) (frameView sp t) ∧
      t.cpu.gpr.get rsp = s.cpu.gpr.get rsp ∧
      ∀ j, j < a.stackSpan.len → t.proc.mm.mem.readByte (a.stackBase.add j) =
        s.proc.mm.mem.readByte (a.stackBase.add j) := by
  simp only [eligible,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,decide_eq_true_eq,
    Bool.or_eq_true] at hel
  obtain ⟨⟨⟨⟨⟨hb,hbum⟩,hgap⟩,hfs⟩,hmax⟩,hd⟩ := hel
  obtain ⟨hV,hat,HL,hI⟩ := h
  have hB := boundary_view hV
  obtain ⟨hbump,o,hfp,ho,hs,hl⟩ := frame_window hbum hgap hfs hmax (hcov hbum)
    (hFInv hbum) hstk pass.2.1
  let r := inputs ir st f
  let n := debit q (argA q r) (argB q r)
  have h10 : r.r10 = st.vm.getReg 10 + 4096 := by
    change (st.vm.setReg 10 (st.vm.getReg 10 + callFrameBump ir.version ir.cfg)).getReg 10 = _
    rw [getReg10_setReg10 _ _ hB.1.2.1, hbump]
  have hv : st.vm.mem.stack.vaddr = FrameGuest.stackBase :=
    hI.mapped.flat_vaddr .stack (by decide)
  have hw := (hFpos hbum).writable
  obtain ⟨hpin,h1⟩ := pin_eq (ir := ir) (f := f) hB.1
  obtain ⟨ws,hfit,hmem,hlog⟩ := window (r := r) (q := q) (d := d) (g := s.cpu.gpr)
    (arena := (a.site vmE bias ret thunk).arena) hgap hv hw hb hfp ho hs hl h10 hI.inv.top
    (fun hq => hd.resolve_left (by simp [hq])) (fun hq => h1.symm.trans (pass.2.2 hq))
  have ef : HL.flatPtr .stack = (a.site vmE bias ret thunk).arena.stackPtr := by rw [hI.flat]; rfl
  rw [← ef] at hlog
  let out := applyWords st.vm.mem ws
  have hdep : ¬ st.vm.frames.size + 1 ≥ ir.cfg.maxCallDepth := by
    have := pass.2.1; omega
  have hg := guest_callImm (sys := sys) hcu hpc hcold hop hok hdep
  have hsize : 11 ≤ (calledVm ir st f.toNat).regs.size := by
    simp only [calledVm,VmState.setReg,Array.size_set!]; exact hB.1.2.1
  have path := packedCert_sound hwf cert sys (calledVm ir st f.toNat) rfl
    (by simp [calledVm]) hsize (funded hB hfund pass.1) out hmem
  change GPath ir sys n _ (.clearWins (backToCaller (calledVm ir st f.toNat) n
    ((route q r).result.regs r) out)) at path
  rw [resume_eq (q := q) (st := st) (f := f) (ir := ir)] at path
  have path' : GPath ir sys (n+1) st (.clearWins (resumeVm ir st f q out)) :=
    .step (.inl ⟨hg,rfl⟩) path
  have hn : 41 ≤ n ∧ n ≤ q.bound := charge_bounds _ _ _
  have hbound : q.bound ≤ 47 := by cases q <;> simp [Shape.bound]
  rw [bodyBytes_eq p] at hc ⊢
  have run := funded_exec p q (Int32.ofInt bias) d s s.cpu.gpr r hpin (by
    rw [hlog]
    have hc' : BytesAt p.feat (frameView sp s) (frameView sp s).cpu.rip
        (stores p q (Int32.ofInt bias) d).bytes := by
      rw [hat.1]; exact bytesAt_of_sliceAt_x64 hat.2 hc
    have rdy := ready (p := p) hI hw hfit hB.1.1 hc' hat.1 (by
      have he := hc.1; rw [List.length_map] at he; exact Nat.le_trans he himg)
    exact ⟨rdy.tf,rdy.ac,rdy.priv,rdy.code,rdy.writable,rdy.separate⟩)
  rw [hlog] at run
  obtain ⟨hm,code,keep⟩ := commit_inv (p := p) hI hw hfit himg hat.2
  apply (ExecReach.of_steps run).mono
  intro u he
  refine ⟨?_, by rw [he.gprs_eq]; exact (result_frame q _ r).1, ?_⟩
  rotate_left
  ·
    intro j hj
    rw [he.proc_eq]
    exact keep j hj
  have hy := layout st.vm.mem ws
  refine ⟨n+1,resumeVm ir st f q out,by omega,path',rfl,rfl,rfl,hy.1,hy.2,
    ⟨n+1,by omega,by omega,rfl⟩,resume_boundary out hV he.tf_false
      (by dsimp only [frameView]; rw [he.gprs_eq]; rfl),
    ⟨by change u.cpu.rip = _; rw [he.rip_eq,show s.cpu.rip = _ from hat.1,addr_add_add],
      loadedX64_of_same_mem_pkru code (by dsimp only [frameView]; rw [he.proc_eq]; rfl) he.pkru_eq⟩,HL,?_⟩
  exact hm.sameMem (by dsimp only [frameView]; rw [he.proc_eq]; rfl) he.pkru_eq (by rfl)
    (by dsimp only [frameView]; rw [he.gprs_eq]; exact (result_frame q s.cpu.gpr r).2) (he.ac_eq.trans hm.inv.proc.ac) (he.df_eq.trans hm.df)
    (by dsimp only [frameView]; rw [he.thread_eq]; exact hm.inv.proc.shstk) rfl rfl (resume_fp out)

theorem site_ok {first pc : Nat}
    (h : site ir (targets ir) bias (some first) pc f.toNat = some (q,d)) :
    packedCert ir f.toNat q = true ∧ eligible ir q bias d = true := by
  unfold site at h
  cases ht : (targets ir).lookup f.toNat with
  | none => rw [ht] at h; cases h
  | some z =>
    rw [ht] at h
    have pick (x : Int32) (e : (if eligible ir z bias x then some (z,x) else none) = some (q,d)) :
        packedCert ir f.toNat q = true ∧ eligible ir q bias d = true := by
      split at e
      · cases e; exact ⟨(targets_sound ht).2,by assumption⟩
      · cases e
    exact pick _ h

set_option maxHeartbeats 750000 in
/-- A certified prefix runs the guard, hardware body and skip. Its only other
    outcome is a live entry to the existing MOV/CALL, also used for an empty prefix. -/
theorem site_run {first : Nat}
    (ha : AbiWf a) (hr : StackRoom a ir.cfg)
    (hop : ir.getSlot st.vm.pc = .callImm f)
    (hok : (decide (f.toNat ≥ ir.numSlots) || ir.getSlot f.toNat == .empty) = false)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hfund : β = 0 ∨ 1024 ≤ st.vm.cu.toInt)
    (hwf : OperandWf ir) (himg : img.size ≤ a.codeLen)
    (hcov : ir.version.manualStackFrameBump = false →
      StackCovers ir.version ir.cfg FrameGuest.stackBase.toNat vm0.mem.stack.data.size (vm0.getReg 10))
    (hFInv : ir.version.manualStackFrameBump = false → FrameInv ir.version ir.cfg (vm0.getReg 10) st.vm)
    (hstk : st.vm.mem.stack.data.size = vm0.mem.stack.data.size)
    (hFpos : ir.version.manualStackFrameBump = false → FramePos ir.cfg.stackFrameSize st)
    (hsmall : img.size < 2^31)
    (hc : CodeBuf.SliceAt img k ((siteBytes ir (targets ir) bias (some first)
      st.vm.pc f.toNat).map byteToU8))
    (he : k + (siteBytes ir (targets ir) bias (some first) st.vm.pc f.toNat).length = l)
    (hi : l + 10 < img.size)
    (h : Live p a img ir.version ir.cfg vmE bias ret thunk k st (β+1) s) :
    ExecReach p s fun t =>
      Live p a img ir.version ir.cfg vmE bias ret thunk l st (β+1) t ∨
      Returned p a img ir vmE bias ret thunk sys st β (l+10) t := by
  unfold siteBytes at hc he
  cases hs : site ir (targets ir) bias (some first) st.vm.pc f.toNat with
  | none =>
    rw [hs] at he
    change k = l at he
    subst l; exact .refl (.inl h)
  | some z =>
    obtain ⟨q,d⟩ := z
    obtain ⟨cert,hel⟩ := site_ok hs
    let body := bodyBytes q (Int32.ofInt bias) d
    let hot := watermark false ++ (body ++ jmpRel8 10)
    let gs := guards q d hot.length
    rw [hs] at hc he
    change CodeBuf.SliceAt img k ((gs ++ hot).map byteToU8) at hc
    change k + (gs ++ hot).length = l at he
    have hd : ir.cfg.maxCallDepth = 64 := by
      simp only [eligible,Bool.and_eq_true,beq_iff_eq] at hel; exact hel.1.2
    obtain ⟨HL,hI⟩ := h.2.2
    obtain ⟨o,ho,_,ho',_⟩ := hI.rsp
    have hdn : st.vm.frames.size < 2^64 := by have := hI.calls; omega
    have guard := guards_exec (pushed := false) (p := p) (q := q) (d := d) (hot := hot)
      (endIp := a.codeBase.add l) h.1.1.1 hI.inv.proc.ac hI.env_ok.stack_read
      (o := o) (by have := hI.topIn; change o + 48 ≤ _; omega) ho hI.inv.header.r10 hI.inv.header.depth hdn
      (by rw [h.2.1.1]; exact bytesAt_of_sliceAt_x64 h.2.1.2 hc)
      (by rw [h.2.1.1,addr_add_add]; exact congrArg a.codeBase.add he)
      (h.2.1.2 l (by omega)).1 (by change (gs ++ hot).length < _; omega)
    refine guard.trans ?_
    intro t ht
    rcases ht with ht | ⟨hp,ht⟩
    · exact .refl (.inl (scratch_live (ir := ir) h ht))
    · have pass : Passed q t.cpu.gpr st.vm.frames.size (st.vm.getReg 10) d := by
        obtain ⟨x,hx⟩ := ht
        rw [hx.gprs_eq]; exact hp
      rw [h.2.1.1,addr_add_add] at ht
      have h' := scratch_live (ir := ir) h ht
      rw [List.map_append] at hc
      have hhot := hc.append_right
      rw [List.length_map] at hhot
      change CodeBuf.SliceAt img (k+gs.length) ((watermark false ++ (body ++ jmpRel8 10)).map byteToU8) at hhot
      rw [List.map_append] at hhot
      obtain ⟨j,hj,hup,hlo,_⟩ := (h'.between ha).sp hr
      have room : 112 ≤ j := by
        have := pass.2.1
        unfold StackRoom at hr
        omega
      have view : Live p a img ir.version ir.cfg vmE bias ret thunk (k+gs.length) st (β+1)
          (frameView (a.stackBase.add j) t) := by rw [← hj]; exact h'
      refine (watermark_run (ir := ir) (s := t) (pushed := false) ha hr himg room hup hj
        hhot.append_left view).trans ?_
      rintro v ⟨live,eqg,_,_⟩
      have pv : Passed q v.cpu.gpr st.vm.frames.size (st.vm.getReg 10) d := by rw [eqg]; exact pass
      have tail := hhot.append_right
      rw [List.length_map,List.map_append] at tail
      have jump := tail.append_right
      rw [List.length_map] at jump
      have e : k + gs.length + (watermark false).length + body.length + 2 = l := by
        unfold hot at he
        rw [List.length_append,List.length_append,List.length_append] at he
        rw [show (jmpRel8 10).length = 2 from rfl] at he
        omega
      refine (body_run (s := v) (sp := a.stackBase.add j) (sys := sys) hop hok hcu hpc hcold hfund hwf himg hcov hFInv hstk hFpos
        cert hel pv tail.append_left live).trans ?_
      intro u hu
      obtain ⟨hu,esp,-⟩ := hu
      rw [← hj,← eqg,← esp] at hu
      have idv : frameView (u.cpu.gpr.get rsp) u = u := rfl
      rw [idv] at hu
      obtain ⟨n,vm,hn,hg,pc,fr,side,sz,wr,cu,hu⟩ := hu
      refine (jump_live (ir := ir) jump (by omega) hu).mono ?_
      intro v hv
      rw [e] at hv
      exact .inr ⟨n,vm,hn,hg,pc,fr,side,sz,wr,cu,hv⟩

#trjitt_verify_axioms body_run
#trjitt_verify_axioms site_run
end Trjitt.Backend.X64FundedMulti3.Native
