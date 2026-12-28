import Trjitt.Backend.Arm64Sym
import Trjitt.Backend.Arm64ReturnSites
import Trjitt.Backend.Arm64OracleHost

/-!
# The host between two slots of a compiled ARM64 program

`Live st n i s`: the host stands at word `i` of the image with `n` units of the block debit still unspent,
holding guest state `st`, on the frame the prologue made. Every slot theorem turns one `Live` state into the
next (`Live.quiet`, `Live.loaded`, `Live.stored`) or into `Stopped`: the guest halted and the host is at the
slot's stub. `Stopped.halts` runs stub, dispatcher and epilogue back to the C caller.
-/

namespace Trjitt.Backend.Arm64ProgramSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64OpSimAlu
open Trjitt.Backend.Arm64BranchHost Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.Arm64Call Trjitt.Backend.Arm64Rel Trjitt.Backend.Arm64Relocation Trjitt.Backend.Arm64FaultPath
open Trjitt.Backend.Arm64Driver
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xWin0 xWin1 sbpfGpr)

/-! ## What the C caller sees -/

/-- The C caller is back in control and reads the guest's exit code, meter, halt pc and, after `ok`, result. -/
structure Observed (ctx sp ra : BitVec 64) (code : ExitCode) (vm : VmState) (s : ArmState) : Prop where
  err  : r .ERR s = .None
  pc   : r .PC s = ra
  sp   : r (.GPR 31#5) s = sp
  exit : code ≠ .syscallAbort → read_mem_bytes 4 (ctx + 96#64) s = code.toUInt32.toBitVec
  abort : code = .syscallAbort → read_mem_bytes 4 (ctx + 96#64) s ≠ 0#32
  cu   : read_mem_bytes 8 (ctx + 88#64) s = vm.cu.toBitVec
  halt : read_mem_bytes 8 (ctx + 192#64) s = BitVec.ofNat 64 vm.pc
  r0   : code = .ok → read_mem_bytes 8 ctx s = (vm.getReg 0).toBitVec

theorem Observed.of_haltRel {ctx sp ra : BitVec 64} {code : ExitCode} {vm : VmState} {s : ArmState} (h : haltRel ctx sp ra code vm s) :
    Observed ctx sp ra code vm s := by
  obtain ⟨h1, h2, h3, ⟨h4, h5⟩, h6, h7⟩ := h
  refine ⟨h1, h2, h3, fun _ => h6, fun e => ?_, h5, h7, fun _ => ?_⟩
  · rw [h6, e]; decide
  · have := h4 ⟨0, by decide⟩
    simpa using this

/-! ## Stopped at a stub -/

section
variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {base sp ra fb : BitVec 64}

/-- The host stands at word `q`, a stub, for a guest that halted in `vm`; `n` units of the debit are left. -/
structure Stopped (ir : PackedIrProg) (plan : MachPlan) (env : HostEnv) (base sp ra fb : BitVec 64) (vm : VmState) (n q : Nat) (t : ArmState) : Prop where
  rel    : Boundary t { vm := vm } n
  at'    : AtWord base (image ir plan) q t
  ctx    : r (.GPR xCtx) t = env.ctx
  fp     : r (.GPR 29#5) t = fb
  ready  : HostReady env t
  caller : Caller env.ctx sp ra fb t.mem

/-- **From a stub back to the C caller.** -/
theorem Stopped.halts {vm : VmState} {n q : Nat} {t : ArmState} (h : Stopped ir plan env base sp ra fb vm n q t) (hwf : EnvWf env)
    {code : ExitCode} {aux : BitVec 8} (hcode : code ≠ .syscallAbort) (hn : n < 65536) (hpc : vm.pc < 2 ^ 32) {bCom : CodeBuf} {iCom : Nat}
    (E : Epilogue bCom (fin ir plan).1 iCom) (S : StubHere base (fin ir plan).1 (fin ir plan).2 env q iCom vm.pc n code aux) :
    ∃ k u, StepN arm64HostMachine k t u ∧ haltRel env.ctx sp ra code vm u := by
  obtain ⟨bs, bh, idx, helper, ft, ep, jh, jt, w1, p1, x1, L1, w2, p2, x2, site, L2, En, hi, ap⟩ := (S.at hwf h.ready.image).stub
  obtain ⟨k1, u, hk1, hau, hu, hx1, hr, hmu⟩ := stub_jump ⟨h.rel.1, w1, p1, h.at'⟩ x1 L1
  have hrn : (BitVec.ofNat 16 n).toNat = n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn
  obtain ⟨k2, v, hk2, hh, _⟩ := fault_halt (vm := vm) E ⟨hu, w2, p2, hau⟩ x2 site L2 hcode hpc
    (by rw [hrn]
        exact ⟨hu, (hr _ (by decide)).trans h.rel.2.1, fun j => (hr _ (Arm64IsaLemmas.sbpfGpr_ne_xTmp1 j.isLt)).trans (h.rel.2.2 j)⟩)
    ((hr _ (by decide)).trans h.ctx) ((hr _ (by decide)).trans h.fp) (by rw [hmu]; exact h.caller) hx1
    (by rw [hmu]; exact En) hi ap
  exact ⟨_, v, hk1.trans hk2, hh⟩

/-! ## Between slots -/

/-- **The host between two slots.** -/
structure Live (ir : PackedIrProg) (plan : MachPlan) (env : HostEnv) (base sp ra fb : BitVec 64) (st : PackedIrState) (n i : Nat) (s : ArmState)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  rel    : Boundary s st n
  at'    : AtWord base (image ir plan) i s
  inv    : ∃ arena o, MemInv ir.version arena env (fixedFrame4K plan.version plan.cfg) plan.hasInternalCalls fb (stk ir plan base o) st s policy ∧ FramesOk ir plan o st.vm.frames
  caller : Caller env.ctx sp ra fb s.mem
  size   : 11 ≤ st.vm.regs.size
  cold   : st.coldMidBlock = false

theorem Caller.congr {ctx : BitVec 64} {M M' : Memory} (C : Caller ctx sp ra fb M)
    (h : ∀ x : BitVec 64, fb.toNat + 176 ≤ x.toNat → x.toNat < fb.toNat + 192 → M' x = M x) : Caller ctx sp ra fb M' := by
  refine { C with link := ?_ }
  have := C.fbHi
  rw [readBytes_congr (by decide) (M' := M) (fun i hi => h _ ?_ ?_)]
  · exact C.link
  all_goals
    rw [show (176#64 : BitVec 64) = BitVec.ofNat 64 176 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add, add_toNat (by omega)]
    omega

theorem Live.ctx {st : PackedIrState} {n i : Nat} {s : ArmState} (h : Live ir plan env base sp ra fb st n i s) : r (.GPR xCtx) s = env.ctx := by
  obtain ⟨_, _, I, _⟩ := h.inv
  exact I.inv.ctx.1.trans I.site.ctx

theorem Live.fp {st : PackedIrState} {n i : Nat} {s : ArmState} (h : Live ir plan env base sp ra fb st n i s) : r (.GPR 29#5) s = fb := by
  obtain ⟨_, _, I, _⟩ := h.inv
  exact I.inv.fp

theorem Live.ready {st : PackedIrState} {n i : Nat} {s : ArmState} (h : Live ir plan env base sp ra fb st n i s) : HostReady env s := by
  obtain ⟨_, _, I, _⟩ := h.inv
  exact MemInv.ready I

/-- A slot that only computes. -/
theorem Live.quiet {st st' : PackedIrState} {n n' i j : Nat} {s t : ArmState} (h : Live ir plan env base sp ra fb st n i s)
    (hq : Quiet st s st' t) (hb : Boundary t st' n') (ha : AtWord base (image ir plan) j t) (hz : st'.vm.regs.size = st.vm.regs.size)
    (hc : st'.coldMidBlock = false) : Live ir plan env base sp ra fb st' n' j t := by
  obtain ⟨a, o, I, F⟩ := h.inv
  exact ⟨hb, ha, ⟨a, o, memInv_quiet hq I, by rw [hq.2.2.1]; exact F⟩, by rw [hq.1.mem_eq_of_pure]; exact h.caller, Nat.le_trans h.size (Nat.le_of_eq hz.symm), hc⟩

/-- The native stack from the saved return address on is out of reach of a slot's scratch space. -/
theorem Live.above64 {st : PackedIrState} {n i : Nat} {s : ArmState} (h : Live ir plan env base sp ra fb st n i s) {x : BitVec 64}
    (h1 : fb.toNat + 176 ≤ x.toNat) (h2 : x.toNat < fb.toNat + 192) : ¬ Below64 (r (.GPR 31#5) s) x ∧ ¬ Hint (r (.GPR xCtx) s) x := by
  obtain ⟨_, _, I, _⟩ := h.inv
  have hr := I.stackRoom
  have hC := h.caller.apart
  have hx := h.ctx
  refine ⟨?_, ?_⟩
  · unfold Below64; omega
  · unfold Hint; rw [hx]; omega

theorem Live.above {st : PackedIrState} {n i : Nat} {s : ArmState} (h : Live ir plan env base sp ra fb st n i s) {x : BitVec 64}
    (h1 : fb.toNat + 176 ≤ x.toNat) (h2 : x.toNat < fb.toNat + 192) : ¬ Below48 (r (.GPR 31#5) s) x ∧ ¬ Hint (r (.GPR xCtx) s) x := by
  obtain ⟨a, b⟩ := h.above64 h1 h2
  exact ⟨fun h48 => a ⟨by unfold Below48 at h48; omega, h48.2⟩, b⟩

/-- Host code between two slots that writes only scratch and window registers, and memory only below `sp` (`64` B) and in the guess table. -/
theorem Live.low64 {st : PackedIrState} {n i j : Nat} {s t : ArmState} (h : Live ir plan env base sp ra fb st n i s) (he : r .ERR t = .None)
    (ha : AtWord base (image ir plan) j t)
    (hg : ∀ rn, rn ∉ ([xTmp1, xTmp2, xTmp3, xWin0, xWin1] : List (BitVec 5)) → r (.GPR rn) t = r (.GPR rn) s)
    (hm : ∀ a, ¬ Below64 (r (.GPR 31#5) s) a → ¬ Hint env.ctx a → t.mem a = s.mem a) : Live ir plan env base sp ra fb st n j t := by
  obtain ⟨a, o, I, F⟩ := h.inv
  have key : ∀ i : Fin 11, sbpfGpr i.val ∉ ([xTmp1, xTmp2, xTmp3, xWin0, xWin1] : List (BitVec 5)) := by decide
  have key2 : ∀ rn ∈ ([0#5, 29#5, 30#5, 31#5, Arm64IsaLemmas.xCallDepth, Arm64IsaLemmas.xFrameTop] : List (BitVec 5)), rn ∉ ([xTmp1, xTmp2, xTmp3, xWin0, xWin1] : List (BitVec 5)) := by decide
  refine ⟨⟨he, (hg _ (by decide)).trans h.rel.2.1, fun i => (hg _ (key i)).trans (h.rel.2.2 i)⟩, ha,
    ⟨a, o, memInv_low64 rfl rfl rfl (fun rn hr => hg rn (key2 rn hr)) hm I, F⟩, Caller.congr h.caller (fun x h1 h2 => hm x (h.above64 h1 h2).1 ?_), h.size, h.cold⟩
  rw [← h.ctx]; exact (h.above64 h1 h2).2

theorem Live.low {st : PackedIrState} {n i j : Nat} {s t : ArmState} (h : Live ir plan env base sp ra fb st n i s) (he : r .ERR t = .None)
    (ha : AtWord base (image ir plan) j t)
    (hg : ∀ rn, rn ∉ ([xTmp1, xTmp2, xTmp3, xWin0, xWin1] : List (BitVec 5)) → r (.GPR rn) t = r (.GPR rn) s)
    (hm : ∀ a, ¬ Below48 (r (.GPR 31#5) s) a → ¬ Hint env.ctx a → t.mem a = s.mem a) : Live ir plan env base sp ra fb st n j t :=
  h.low64 he ha hg (fun a h64 hh => hm a (fun h48 => h64 ⟨by unfold Below48 at h48; omega, h48.2⟩) hh)

/-- A slow load. -/
theorem Live.loaded {st st' : PackedIrState} {n n' i j : Nat} {s t : ArmState} {dst : Reg} (hd : dst.toNat < 10) (h : Live ir plan env base sp ra fb st n i s)
    (hq : SlowLoaded (gprOf dst) st s st' t) (hb : Boundary t st' n') (ha : AtWord base (image ir plan) j t) (hz : st'.vm.regs.size = st.vm.regs.size)
    (hc : st'.coldMidBlock = false) : Live ir plan env base sp ra fb st' n' j t := by
  obtain ⟨a, o, I, F⟩ := h.inv
  exact ⟨hb, ha, ⟨a, o, memInv_slowLoaded hd hq I, by rw [hq.2.2.1]; exact F⟩, Caller.congr h.caller (fun x h1 h2 => hq.1.mem x (h.above64 h1 h2).1 (h.above64 h1 h2).2),
    Nat.le_trans h.size (Nat.le_of_eq hz.symm), hc⟩

/-- A slow load or key loop that may have opened lazy-read rows and refreshed `[fb, fb+160)`. -/
theorem Live.afterOracle {st st' : PackedIrState} {n n' i j : Nat} {s t : ArmState}
    {arena : NativeArena} {o : Nat → Bool} {L L' : HostLayout}
    (h : Live ir plan env base sp ra fb st n i s)
    (I : MemInv ir.version arena env (fixedFrame4K plan.version plan.cfg) plan.hasInternalCalls fb (stk ir plan base o) st s)
    (F : FramesOk ir plan o st.vm.frames)
    (hroom : fb.toNat + 192 ≤ env.stack.base.toNat + env.stack.len)
    (hL : ∀ rid, L.flatPtr rid = arena.regionPtr rid) (hp : L'.flatPtr = L.flatPtr)
    (hm : st'.vm.mem = st.vm.mem) (hfr : st'.vm.frames = st.vm.frames) (h10 : st'.vm.getReg 10 = st.vm.getReg 10)
    (reg : ∀ rn : BitVec 5, rn ∈ ([0#5, 29#5, 30#5, 31#5, Arm64IsaLemmas.xCallDepth, Arm64IsaLemmas.xFrameTop] : List (BitVec 5)) →
      r (.GPR rn) t = r (.GPR rn) s)
    (above : ∀ a : BitVec 64, (r (.GPR 31#5) s).toNat ≤ a.toNat → a.toNat < env.stack.base.toNat + env.stack.len →
      (a.toNat < fb.toNat ∨ fb.toNat + 160 ≤ a.toNat) → t.mem a = s.mem a)
    (hm' : HostMem ir.version env L' st.vm.mem fb.toNat t)
    (hb : Boundary t st' n') (ha : AtWord base (image ir plan) j t)
    (hz : st'.vm.regs.size = st.vm.regs.size) (hc : st'.coldMidBlock = false) :
    Live ir plan env base sp ra fb st' n' j t := by
  have hr := I.stackRoom
  exact ⟨hb, ha, ⟨arena, o, memInv_oracle hL hp hm hfr h10 reg above hm' I, by rw [hfr]; exact F⟩,
    Caller.congr h.caller (fun x h1 h2 => above x (by omega) (by omega) (by omega)),
    Nat.le_trans h.size (Nat.le_of_eq hz.symm), hc⟩

/-- A slow store. -/
theorem Live.stored {st st' : PackedIrState} {n n' i j : Nat} {s t : ArmState} {arena : NativeArena} {o : Nat → Bool} {L : HostLayout}
    (h : Live ir plan env base sp ra fb st n i s) (I : MemInv ir.version arena env (fixedFrame4K plan.version plan.cfg) plan.hasInternalCalls fb (stk ir plan base o) st s) (F : FramesOk ir plan o st.vm.frames)
    (hroom : fb.toNat + 192 ≤ env.stack.base.toNat + env.stack.len)
    (hL : ∀ rid, L.flatPtr rid = arena.regionPtr rid) (hq : StoreEff ir.version env L fb.toNat st s st' t) (hb : Boundary t st' n')
    (ha : AtWord base (image ir plan) j t) (hz : st'.vm.regs.size = st.vm.regs.size) (hc : st'.coldMidBlock = false) :
    Live ir plan env base sp ra fb st' n' j t := by
  have hr := I.stackRoom
  exact ⟨hb, ha, ⟨arena, o, memInv_stored hL hq I, by rw [hq.frames]; exact F⟩, Caller.congr h.caller (fun x h1 h2 => hq.kept.above x (by omega) (by omega) (by omega)),
    Nat.le_trans h.size (Nat.le_of_eq hz.symm), hc⟩

/-! ## Traps -/

theorem boundary_kept {st : PackedIrState} {vm : VmState} {n : Nat} {s t : ArmState} (h : Boundary s st (n + 1)) (hcu : vm.cu = st.vm.cu - 1)
    (hr : vm.regs = st.vm.regs) (he : r .ERR t = .None) (hg : ∀ rn, rn ≠ xTmp1 → rn ≠ xTmp2 → rn ≠ xTmp3 → rn ≠ 18#5 → r (.GPR rn) t = r (.GPR rn) s) :
    Boundary t { vm := vm } n := by
  have key : ∀ i : Fin 11, sbpfGpr i.val ≠ xTmp1 ∧ sbpfGpr i.val ≠ xTmp2 ∧ sbpfGpr i.val ≠ xTmp3 ∧ sbpfGpr i.val ≠ 18#5 := by decide
  refine ⟨he, ?_, fun i => ?_⟩
  · rw [hg _ (by decide) (by decide) (by decide) (by decide), h.2.1]
    show _ = vm.cu.toBitVec - _
    rw [hcu]
    exact Arm64OpSim.cu_refund_step _ _
  · obtain ⟨a, b, c, d⟩ := key i
    rw [hg _ a b c d, h.2.2 i]
    unfold VmState.getReg
    rw [hr]

/-- A load that faulted. -/
theorem Live.loadStop {st : PackedIrState} {vm : VmState} {n i q : Nat} {s t : ArmState} (h : Live ir plan env base sp ra fb st (n + 1) i s)
    (hcu : vm.cu = st.vm.cu - 1) (hr : vm.regs = st.vm.regs) (hpc : r .PC t = wordAddr base q) (hk : Kept s t none) :
    Stopped ir plan env base sp ra fb vm n q t := by
  have g := fun rn a b c (_ : rn ≠ 18#5) => hk.gpr rn a b c (by simp)
  obtain ⟨_, _, I, _⟩ := h.inv
  have hst := I.stackRoom
  have htop := I.site.top
  refine ⟨boundary_kept h.rel hcu hr hk.err g, atWord_kept h.at' hk.program hpc, (g _ (by decide) (by decide) (by decide) (by decide)).trans h.ctx,
    (g _ (by decide) (by decide) (by decide) (by decide)).trans h.fp, h.ready.congr I.site.wf (fun x hx => hk.mem x ?_ ?_),
    Caller.congr h.caller (fun x h1 h2 => hk.mem x (h.above h1 h2).1 (h.above h1 h2).2)⟩
  · have := I.site.wf.ready_apart hx; unfold Below48; omega
  · have := I.site.wf.ready_apart hx; unfold Hint; rw [h.ctx]; omega

/-- A store that faulted. -/
theorem Live.storeStop {st : PackedIrState} {vm : VmState} {n i q : Nat} {s t : ArmState} (h : Live ir plan env base sp ra fb st (n + 1) i s)
    (hroom : fb.toNat + 192 ≤ env.stack.base.toNat + env.stack.len)
    (hcu : vm.cu = st.vm.cu - 1) (hr : vm.regs = st.vm.regs) (hpc : r .PC t = wordAddr base q) (hk : StoreKept env fb.toNat s t) (hd : HostReady env t) :
    Stopped ir plan env base sp ra fb vm n q t := by
  obtain ⟨_, _, I, _⟩ := h.inv
  have hst := I.stackRoom
  exact ⟨boundary_kept h.rel hcu hr hk.err hk.gpr, atWord_kept h.at' hk.program hpc, (hk.gpr _ (by decide) (by decide) (by decide) (by decide)).trans h.ctx,
    (hk.gpr _ (by decide) (by decide) (by decide) (by decide)).trans h.fp, hd,
    Caller.congr h.caller (fun x h1 h2 => hk.above x (by omega) (by omega) (by omega))⟩

/-- A slot that trapped without touching memory. -/
theorem Live.quietStop {st : PackedIrState} {vm : VmState} {n n' i q : Nat} {s t : ArmState} (h : Live ir plan env base sp ra fb st n' i s)
    (hb : Boundary t { vm := vm } n) (ha : AtWord base (image ir plan) q t) (hf : Arm64Frame defaultZoneMap scratchMask 0 s t) :
    Stopped ir plan env base sp ra fb vm n q t := by
  obtain ⟨_, _, I, _⟩ := h.inv
  have hm := hf.mem_eq_of_pure
  exact ⟨hb, ha, (hf.gpr _ (by decide)).trans h.ctx, (hf.gpr _ (by decide)).trans h.fp, h.ready.congr I.site.wf (fun x _ => congrFun hm x),
    by rw [hm]; exact h.caller⟩

end

#trjitt_verify_axioms Stopped.halts
#trjitt_verify_axioms Live.quiet
#trjitt_verify_axioms Live.low
#trjitt_verify_axioms Live.loaded
#trjitt_verify_axioms Live.stored
#trjitt_verify_axioms Live.loadStop
#trjitt_verify_axioms Live.storeStop

end Trjitt.Backend.Arm64ProgramSim
