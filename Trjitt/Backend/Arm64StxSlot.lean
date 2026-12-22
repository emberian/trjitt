import Trjitt.Backend.Arm64StoreCall
import Trjitt.Backend.Arm64LdxSlot

/-!
# The ARM64 `stx` and `stImm` slots

`stx_slot` and `stImm_slot` run the words `emitOpToBuf` writes for the two general stores, wherever
they sit in the relocated image, and match them with the guest step: the next slot with the guest's
memory after the store, or the fault stub when the guest halts with an access violation. The run may
include one copy-on-write host callback, so it is a run of `oracleMachine`.
-/

namespace Trjitt.Backend.Arm64SlowMem

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64CoreSpecs Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64OpSim Trjitt.Backend.Arm64SliceSim
open Trjitt.Backend.Arm64OpSimAlu Trjitt.Backend.Arm64FrameHost
open Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)

variable {ver : Version} {env : HostEnv} {sys : SyscallHandler} {L : HostLayout} {m : GuestMem} {base : BitVec 64}

/-! ## The call -/

/-- What a slow store keeps: every register but `x13`, `x14`, `x15` and `x18`, and the native stack
    from the stack pointer up, except the region tables at `T`. -/
structure StoreKept (env : HostEnv) (T : Nat) (s t : ArmState) : Prop where
  err     : r .ERR t = .None
  program : t.program = s.program
  gpr     : ∀ rn, rn ≠ xTmp1 → rn ≠ xTmp2 → rn ≠ xTmp3 → rn ≠ 18#5 → r (.GPR rn) t = r (.GPR rn) s
  above   : ∀ x : BitVec 64, (r (.GPR 31#5) s).toNat ≤ x.toNat →
              x.toNat < env.stack.base.toNat + env.stack.len → (x.toNat < T ∨ T + 160 ≤ x.toNat) → t.mem x = s.mem x

/-- The host side of the memory invariant for guest memory `m`. -/
structure HostMem (ver : Version) (env : HostEnv) (L : HostLayout) (m : GuestMem) (T : Nat) (t : ArmState) : Prop where
  fixed  : L.Fixed m
  mapped : GuestMapped ver env L m t
  tables : RegionTables ver L m T t
  tramp  : TrampOk env t

theorem HostMem.congr {T : Nat} {s t : ArmState} (h : HostMem ver env L m T s) (hwf : EnvWf env)
    (hmem : t.mem = s.mem) : HostMem ver env L m T t :=
  ⟨h.fixed, h.mapped.frame (fun _ _ a _ _ => congrFun hmem a) (fun _ _ => congrFun hmem _),
    h.tables.congr (fun x _ _ => congrFun hmem x), h.tramp.congr hwf (fun x _ _ => congrFun hmem x)⟩

/-- **The slow store up to its `STR`.** Word `i` moves the width into `xTmp2`; the helper is at word `J`
    and the fault stub at word `F`. If the guest accepts the store the host is at word `i + 5` with the
    host address in `xTmp1`; if not it is at the stub with the guest address in `xTmp3`. -/
theorem slowStore (H : HostCallContract ver env sys) (hserve : ServesFaults H) (base : BitVec 64) (i J F T : Nat)
    (w : MemWidth) {s : ArmState} (g : HostSide) (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None)
    (hsp : CheckSPAlignment s)
    (w0 : fetch_inst (wordAddr base i) s =
      some (encodeMovz64 xTmp2 (BitVec.ofNat 16 w.bytes.toNat) 0#2))
    (w1 : fetch_inst (wordAddr base (i + 1)) s =
      some (encodeStp64Pre 30#5 xTmp1 31#5 (BitVec.ofInt 7 (-2))))
    (w2 : fetch_inst (wordAddr base (i + 2)) s =
      some (patchArm64Word (UInt32.ofBitVec (encodeBl 0#26)) fixupBl26 (4 * (i + 2)) (4 * J)).toBitVec)
    (w3 : fetch_inst (wordAddr base (i + 3)) s = some (encodeLdp64Post 30#5 xTmp3 31#5 2#7))
    (w4 : fetch_inst (wordAddr base (i + 4)) s =
      some (patchArm64Word (UInt32.ofBitVec (encodeCbz64 xTmp1 0#19)) fixupCbz64 (4 * (i + 4)) (4 * F)).toBitVec)
    (hJ : -(2 ^ 25 : Int) ≤ (J : Int) - (i + 2 : Nat) ∧ (J : Int) - (i + 2 : Nat) < 2 ^ 25)
    (hF : -(2 ^ 18 : Int) ≤ (F : Int) - (i + 4 : Nat) ∧ (F : Int) - (i + 4 : Nat) < 2 ^ 18)
    (hw : HelperAt true base J s (storeHelperWords ver) m.extRegions.size) (hwf : EnvWf env) (hm : HostMem ver env L m T s)
    (hx : r (.GPR xCtx) s = env.ctx) (hT : (r (.GPR 29#5) s).toNat = T)
    (hlo : env.stack.base.toNat + 176 ≤ (r (.GPR 31#5) s).toNat) (hST : (r (.GPR 31#5) s).toNat ≤ T)
    (hhi : T + 160 ≤ env.stack.base.toNat + env.stack.len)
    (v : UInt64) (hv : r (.GPR xTmp1) s = v.toBitVec) :
    ∃ k t, StepN (oracleMachine H) k (s, g) (t, g) ∧ StoreKept env T s t ∧ r (.GPR xTmp3) t = v.toBitVec ∧
      ∃ L' : HostLayout, L'.flatPtr = L.flatPtr ∧ HostMem ver env L' m T t ∧
        ((r .PC t = wordAddr base (i + 5) ∧ WritesTo L' m v w (r (.GPR xTmp1) t)) ∨
         (r .PC t = wordAddr base F ∧ ∀ (cfg : AgaveConfig) (x : UInt64), cfg.enableStackFrameGaps = false →
            m.storeWithCfg cfg w v x = none)) := by
  have hlt := (r (.GPR 31#5) s).isLt
  have hcs := hwf.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  dsimp only at hcs
  -- width, push, call
  obtain ⟨t1, c1, g1, _, e1⟩ := (Cur.start hpc herr).step (j := i + 1)
    (stepSpec_movz64 _ (wordAddr base i) xTmp2 _ 0#2 (by decide)) ⟨hpc, w0⟩
    (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have n1 : r (.GPR xTmp2) t1 = BitVec.ofNat 64 w.bytes.toNat := e1.trans (by cases w <;> decide)
  have sp1 : r (.GPR 31#5) t1 = r (.GPR 31#5) s := g1.sp
  obtain ⟨t2, r2, p2, er2, g2, sp2, o2, m2⟩ := push base (i + 1) 30#5 xTmp1 (by decide) (by decide) t1
    c1.pc c1.frame.err (CheckSPAlignment_of_r_sp_eq sp1 hsp) (c1.fetch w1)
  have pr2 : t2.program = s.program := g2.trans c1.frame.prog
  rw [sp1, g1.gpr 30#5 (by decide), g1.gpr xTmp1 (by decide), hv] at m2
  rw [sp1] at sp2
  have n16 := sp_sub (s := s) 16 (by omega)
  have mem2 : ∀ a : BitVec 64, a.toNat < (r (.GPR 31#5) s).toNat - 16 ∨ (r (.GPR 31#5) s).toNat ≤ a.toNat →
      t2.mem a = s.mem a := fun a ha =>
    (congrFun m2 a).trans ((mem_write16_other _ _ _ _ (by rw [n16]; omega) (by rw [n16]; omega)).trans
      (congrFun c1.frame.mem_eq_of_pure a))
  obtain ⟨f3, p3, lr3⟩ := (stepSpec_bl_patched defaultZoneMap base _ (i + 2) J hJ.1 hJ.2).sound t2 er2
    ⟨p2, fetch_prog pr2 w2⟩
  generalize ht3 : runSteps stepi_arm64_ext 1 t2 = t3 at f3 p3 lr3
  have r3 : StepN arm64HostMachine 1 t2 t3 := ht3 ▸ stepN_arm64HostMachine_of_runSteps 1 t2
  have pr3 : t3.program = s.program := f3.prog.trans pr2
  have m3 : t3.mem = t2.mem := f3.mem_eq_of_pure
  have mem3 : ∀ a : BitVec 64, a.toNat < (r (.GPR 31#5) s).toNat - 16 ∨ (r (.GPR 31#5) s).toNat ≤ a.toNat →
      t3.mem a = s.mem a := fun a ha => (congrFun m3 a).trans (mem2 a ha)
  have sp3 : r (.GPR 31#5) t3 = r (.GPR 31#5) s - 16#64 := f3.sp.trans sp2
  have k3 : ∀ rn, rn ≠ 31#5 → rn ≠ 30#5 → r (.GPR rn) t3 = r (.GPR rn) t1 := fun rn h1 h2 =>
    (f3.gpr rn (regBit_disj_of_ne (a := 30#5) (b := rn) (Ne.symm h2))).trans (o2 rn h1)
  have hm3 : GuestMapped ver env L m t3 :=
    mapped_below48 (sp := r (.GPR 31#5) s) hm.mapped hwf ⟨by omega, by omega⟩ (fun a ha => mem3 a (by unfold Below48 at ha; omega))
  have a3 : CheckSPAlignment t3 := aligned_sub s hsp t3 (-1) (sp3.trans (sub_ofInt 1 (by decide)))
  obtain ⟨kh, t4, r4, out⟩ := storeHelperAt H hserve base J T t3 g p3 f3.err a3
    (hw.of_program pr3) hwf hm3 hm.fixed
    (hm.tramp.congr hwf (fun (x : BitVec 64) (h1 : _ ≤ x.toNat) (h2 : x.toNat < _) => mem3 x (by omega)))
    (hm.tables.congr (fun x h1 h2 => mem3 x (.inr (by omega))))
    ((k3 _ (by decide) (by decide)).trans ((g1.gpr _ (by decide)).trans hx))
    ((congrArg BitVec.toNat ((k3 _ (by decide) (by decide)).trans (g1.gpr _ (by decide)))).trans hT)
    (by rw [sp3, n16]; omega) (by rw [sp3, n16]; omega) hhi v w
    ((k3 _ (by decide) (by decide)).trans ((g1.gpr _ (by decide)).trans hv))
    ((k3 _ (by decide) (by decide)).trans n1)
  obtain ⟨ret, tramp4, L', hp', hL', hm4, tab4, ans⟩ := out
  have pr4 : t4.program = s.program := ret.program.trans pr3
  have sp4 : r (.GPR 31#5) t4 = r (.GPR 31#5) s - 16#64 :=
    (ret.gpr _ (by decide) (by decide) (by decide) (by decide)).trans sp3
  have saved : read_mem_bytes 16 (r (.GPR 31#5) t4) t4 =
      (v.toBitVec ++ r (.GPR 30#5) s).cast (by decide) := by
    have a16 : ∀ k, k < 16 → (r (.GPR 31#5) s - 16#64 + BitVec.ofNat 64 k).toNat = (r (.GPR 31#5) s).toNat - 16 + k :=
      fun k hk => (add_toNat (by rw [n16]; omega)).trans (by rw [n16])
    rw [sp4, read_congr (s := t2) (by decide) (fun k hk => (ret.above _ (by rw [sp3, a16 k hk, n16]; omega)
        (by rw [a16 k hk]; omega) (by rw [a16 k hk]; omega)).trans (congrFun m3 _)),
      read_congr (by decide) (fun k _ => congrFun m2 _)]
    exact read16_write16_same _ _ _ (by rw [n16]; omega)
  obtain ⟨t5, r5, p5, er5, g5, sp5, a5, b5, o5, m5⟩ := pop base (i + 3) 30#5 xTmp3 (by decide) (by decide)
    (by decide) t4 (ret.pc.trans lr3) ret.err (aligned_sub s hsp t4 (-1) (sp4.trans (sub_ofInt 1 (by decide))))
    (fetch_prog pr4 w3) saved
  have pr5 : t5.program = s.program := g5.trans pr4
  have sp5' : r (.GPR 31#5) t5 = r (.GPR 31#5) s := by
    rw [sp5, sp4]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have kept5 : StoreKept env T s t5 := by
    refine ⟨er5, pr5, fun rn h1 h2 h3 h4 => ?_, fun a ha1 ha2 ha3 => ?_⟩
    · by_cases q0 : rn = 31#5
      · subst q0; exact sp5'
      by_cases q1 : rn = 30#5
      · subst q1; exact a5
      exact (o5 rn q0 q1 h3).trans ((ret.gpr rn h1 h2 h3 h4).trans ((k3 rn q0 q1).trans
        (g1.gpr rn (regBit_disj_of_ne (a := xTmp2) (b := rn) (Ne.symm h2)))))
    · exact (congrFun m5 a).trans ((ret.above a (by rw [sp3, n16]; omega) ha2 ha3).trans (mem3 a (.inr ha1)))
  have host5 : HostMem ver env L' m T t5 := HostMem.congr ⟨hL', hm4, tab4, tramp4⟩ hwf m5
  have x5 : r (.GPR xTmp1) t5 = r (.GPR xTmp1) t4 := o5 xTmp1 (by decide) (by decide) (by decide)
  -- the branch on the answer
  obtain ⟨f6, p6⟩ := (stepSpec_cbz64_patched defaultZoneMap base xTmp1 (by decide) (i + 4) F hF.1 hF.2).sound
    t5 er5 ⟨p5, fetch_prog pr5 w4⟩
  generalize ht6 : runSteps stepi_arm64_ext 1 t5 = t6 at f6 p6
  have r6 : StepN arm64HostMachine 1 t5 t6 := ht6 ▸ stepN_arm64HostMachine_of_runSteps 1 t5
  have all6 : ∀ rn, r (.GPR rn) t6 = r (.GPR rn) t5 := fun rn => f6.gpr rn (by simp)
  obtain ⟨k1, run1⟩ := c1.run
  have run6 := ((stepN_oracle H g ((run1.trans (.succ r2 (.zero _))).trans r3)).trans r4).trans
    (stepN_oracle H g ((StepN.succ r5 (.zero _)).trans r6))
  refine ⟨_, t6, run6, ⟨f6.err, f6.prog.trans pr5, fun rn h1 h2 h3 h4 => (all6 rn).trans (kept5.gpr rn h1 h2 h3 h4),
      fun a h1 h2 h3 => (congrFun f6.mem_eq_of_pure a).trans (kept5.above a h1 h2 h3)⟩, (all6 _).trans b5,
    L', hp', host5.congr hwf f6.mem_eq_of_pure, ?_⟩
  cases ans with
  | hit ne to =>
    refine .inl ⟨?_, by rw [all6, x5]; exact to⟩
    rw [p6, ite_eq_right (by rw [x5]; exact ne)]
  | none zero addr guest =>
    refine .inr ⟨?_, guest⟩
    rw [p6, ite_eq_left (by rw [x5]; exact zero)]

/-- Same layout, region by region. -/
theorem layout_flat {m m' : GuestMem} (h : ExtMemLayoutEq m m') (rid : MemRegionId) :
    (getRegion m' rid).vaddr = (getRegion m rid).vaddr ∧ (getRegion m' rid).data.size = (getRegion m rid).data.size ∧
      (getRegion m' rid).writable = (getRegion m rid).writable := by
  obtain ⟨⟨v1, s1, w1, v2, s2, w2, v3, s3, w3, v4, s4, w4⟩, _⟩ := h
  cases rid <;> refine ⟨?_, ?_, ?_⟩ <;> (symm; assumption)

/-- Everything the invariant reads survives a guest store. -/
theorem HostMem.stored {T : Nat} {m' : GuestMem} {t u : ArmState} (h : HostMem ver env L m T t) (hwf : EnvWf env)
    (hlo : env.stack.base.toNat ≤ T) (hhi : T + 160 ≤ env.stack.base.toNat + env.stack.len)
    (S : Stored ver env L m m' t u) : HostMem ver env L m' T u := by
  refine ⟨S.fixed h.fixed, S.mapped,
    (h.tables.congr (fun x h1 h2 => S.mem x (fun sp ho => ?_))).relayout rfl (layout_flat S.layout),
    h.tramp.congr hwf (fun x h1 h2 => S.mem x (fun sp ho => ?_))⟩
  · have hd := (h.mapped.owned_sep sp ho).2
    unfold HostSpan.disjoint at hd
    omega
  · have hd := (h.mapped.owned_sep sp ho).1
    unfold HostSpan.disjoint HostEnv.ctxSpan at hd
    dsimp only at hd
    omega

/-- **The final `STR`.** The guest's store happens, and everything else is kept. -/
theorem finishStore (hwf : EnvWf env) {base : BitVec 64} {i T : Nat} {mw : MemWidth} {rt : BitVec 5}
    {s t : ArmState} (hk : StoreKept env T s t) (hm : HostMem ver env L m T t) (hpc : r .PC t = wordAddr base i)
    (hST : (r (.GPR 31#5) s).toNat ≤ T) (hS : env.stack.base.toNat ≤ (r (.GPR 31#5) s).toNat)
    (hhi : T + 160 ≤ env.stack.base.toNat + env.stack.len)
    (hf : fetch_inst (wordAddr base i) t = some (encodeStoreWidth mw rt xTmp1 0#12))
    {v x : UInt64} (hto : WritesTo L m v mw (r (.GPR xTmp1) t)) (hx : storeReg rt t = x.toBitVec)
    {cfg : AgaveConfig} (hg : cfg.enableStackFrameGaps = false) :
    ∃ u m', arm64HostMachine.step t u ∧ r .PC u = wordAddr base (i + 1) ∧ m.storeWithCfg cfg mw v x = some m' ∧
      StoreKept env T s u ∧ HostMem ver env L m' T u ∧ ExtMemLayoutEq m m' := by
  have hs := store_str mw (rt := rt) (rn := xTmp1) 0#12 (by decide) (wordAddr base i) t hk.err hpc hf
  rw [scaledOff_zero, BitVec.add_zero, hx] at hs
  obtain ⟨m', hst, S⟩ := mapped_store (t := stepi_arm64_ext t) hm.mapped hwf hto x hg
    (by rw [hs, ArmState.mem_w_eq_mem])
  refine ⟨stepi_arm64_ext t, m', rfl, ?_, hst, ⟨?_, ?_, fun rn h1 h2 h3 h4 => ?_, fun a h1 h2 h3 => ?_⟩,
    hm.stored hwf (by omega) hhi S, S.layout⟩
  · rw [hs, r_of_w_same]; exact wordAddr_succ _ _
  · rw [hs, r_of_w_different (by decide), r_of_write_mem_bytes]; exact hk.err
  · rw [hs]; simp only [w_program, write_mem_bytes_program]; exact hk.program
  · rw [hs, r_of_w_different (by simp), r_of_write_mem_bytes]; exact hk.gpr rn h1 h2 h3 h4
  · refine (S.mem a (fun sp ho => ?_)).trans (hk.above a h1 h2 h3)
    have hd := (hm.mapped.owned_sep sp ho).2
    unfold HostSpan.disjoint at hd
    omega

/-! ## The slots -/

/-- `SlotStep` over the machine with host calls. -/
def OSlotStep (H : HostCallContract ver env sys) (E : Effect) (base : BitVec 64) (img : ByteArray) (ir : PackedIrProg)
    (st : PackedIrState) (s : ArmState) (g : HostSide) (n next i' : Nat) : Prop :=
  ∃ (st' : PackedIrState) (t : ArmState) (k : Nat),
    stepPackedIr ir sys st = .cont st' ∧ st'.vm.pc = next ∧ st'.vm.cu = st.vm.cu - 1 ∧
    st'.vm.regs.size = st.vm.regs.size ∧ st'.coldMidBlock = false ∧
    StepN (oracleMachine H) k (s, g) (t, g) ∧ Boundary t st' n ∧ AtWord base img i' t ∧ E st s st' t

/-- What a store does besides the boundary: guest memory keeps its layout, frames and `r10` stay, and the
    host maps the new guest memory, possibly with moved ext regions. -/
structure StoreEff (ver : Version) (env : HostEnv) (L : HostLayout) (T : Nat) (st : PackedIrState) (s : ArmState)
    (st' : PackedIrState) (t : ArmState) : Prop where
  kept   : StoreKept env T s t
  frames : st'.vm.frames = st.vm.frames
  r10    : st'.vm.getReg 10 = st.vm.getReg 10
  layout : ExtMemLayoutEq st.vm.mem st'.vm.mem
  host   : ∃ L' : HostLayout, L'.flatPtr = L.flatPtr ∧ HostMem ver env L' st'.vm.mem T t

/-- The store faulted: the guest halts, and the host is at the stub with the address in `xTmp3`. -/
def StoreTrap (H : HostCallContract ver env sys) (L : HostLayout) (T : Nat) (base : BitVec 64) (ir : PackedIrProg)
    (st : PackedIrState) (s : ArmState) (g : HostSide) (w : MemWidth) (addr : UInt64) (F : Nat) : Prop :=
  stepPackedIr ir sys st = .halt .accessViolation
      (storeFaultVm ir.cfg { st.vm with cu := st.vm.cu - 1 } w addr) ∧
    ∃ k t, StepN (oracleMachine H) k (s, g) (t, g) ∧ r .PC t = wordAddr base F ∧ StoreKept env T s t ∧
      r (.GPR xTmp3) t = addr.toBitVec ∧ ∃ L' : HostLayout, L'.flatPtr = L.flatPtr ∧ HostMem ver env L' st.vm.mem T t

/-- One CU charged, guest memory `m'`, control at the next slot. -/
def storedMem (st : PackedIrState) (m' : GuestMem) : PackedIrState :=
  { st with vm := { st.vm with cu := st.vm.cu - 1, mem := m', pc := st.vm.pc + 1 }, coldMidBlock := false }

/-- Hypotheses shared by the two store slots, at the first word. -/
structure StoreHere (H : HostCallContract ver env sys) (L : HostLayout) (T : Nat) (base : BitVec 64) (J : Nat)
    (m : GuestMem) (s : ArmState) : Prop where
  serve  : ServesFaults H
  wf     : EnvWf env
  mem    : HostMem ver env L m T s
  helper : HelperAt true base J s (storeHelperWords ver) m.extRegions.size
  ctx    : r (.GPR xCtx) s = env.ctx
  align  : CheckSPAlignment s
  tables : (r (.GPR 29#5) s).toNat = T
  lo     : env.stack.base.toNat + 176 ≤ (r (.GPR 31#5) s).toNat
  below  : (r (.GPR 31#5) s).toNat ≤ T
  hi     : T + 160 ≤ env.stack.base.toNat + env.stack.len

/-- The words both store slots start with: address, width, call, answer, branch to the stub. -/
def storeHeadBuf (b : CodeBuf) (emv : EmitEnv) (w : MemWidth) (dst : Reg) (off : Int16) (av : UInt32) : CodeBuf :=
  emitCbzToTarget (((emitBlToTarget (((emitAddImm64DeltaToBuf b xTmp1 (gprOf dst) (Int32.ofInt off.toInt)).emitArm64Word
    (encodeMovz64 xTmp2 (BitVec.ofNat 16 w.bytes.toNat) 0#2)).emitArm64Word
    (encodeStp64Pre 30#5 xTmp1 31#5 (BitVec.ofInt 7 (-2)))) emv.helperStoreSlow).emitArm64Word
    (encodeLdp64Post 30#5 xTmp3 31#5 2#7))) xTmp1 av true

def storeHeadLen (dst : Reg) (off : Int16) : Nat :=
  measureAddImm64DeltaWords xTmp1 (gprOf dst) (Int32.ofInt off.toInt) + 5

theorem StoreKept.run {T : Nat} {base : BitVec 64} {img : ByteArray} {b' : CodeBuf} {j : Nat} {mk : UInt32}
    {s t u : ArmState} (h : StoreKept env T s t) (hr : HostRun base img mk t b' j u)
    (hk : ((mk &&& probeMask) == mk) = true) : StoreKept env T s u := by
  have f : Arm64Frame defaultZoneMap probeMask 0 t u := hr.frame.weaken hk (by decide)
  have hm : u.mem = t.mem := hr.frame.mem_eq_of_pure
  have key : ∀ y : Fin 32, BitVec.ofFin y ∈ ([xTmp1, xTmp2, xTmp3, 31#5] : List (BitVec 5)) ∨
      ((probeMask &&& regBit y.val) == 0) = true := by decide
  refine ⟨f.err, f.prog.trans h.program, fun rn h1 h2 h3 h4 => Eq.trans ?_ (h.gpr rn h1 h2 h3 h4),
    fun a h1 h2 h3 => (congrFun hm a).trans (h.above a h1 h2 h3)⟩
  rcases key rn.toFin with hc | hc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with hc | hc | hc | hc
    · exact absurd hc h1
    · exact absurd hc h2
    · exact absurd hc h3
    · have hc : rn = 31#5 := hc
      rw [hc]; exact f.sp
  · exact f.gpr rn hc

/-- **The shared head.** After it the host is at the `STR` part with the host address in `xTmp1`, or at the
    fault stub. -/
theorem storeHead {b cb : CodeBuf} {offs : Array UInt32} {i J F T : Nat} {s : ArmState}
    (H : HostCallContract ver env sys) (g : HostSide) (P : StoreHere H L T base J m s) {emv : EmitEnv} {w : MemWidth}
    {dst : Reg} {off : Int16} {av : UInt32} (hd : dst.toNat < 11) {a : UInt64}
    (ha : r (.GPR (gprOf dst)) s = a.toBitVec)
    (here : Here base (applyArm64Fixups cb offs) b i s) (ext : CodeBufExtends (storeHeadBuf b emv w dst off av) cb)
    (call : ∀ b3 : CodeBuf, b3.bytes.size = 4 * (i + storeHeadLen dst off - 3) →
      BranchSite b3 cb offs emv.helperStoreSlow (i + storeHeadLen dst off - 3) J 25)
    (trap : ∀ b5 : CodeBuf, b5.bytes.size = 4 * (i + storeHeadLen dst off - 1) →
      BranchSite b5 cb offs av (i + storeHeadLen dst off - 1) F 18) :
    ∃ k t, StepN (oracleMachine H) k (s, g) (t, g) ∧ StoreKept env T s t ∧
      ∃ L' : HostLayout, L'.flatPtr = L.flatPtr ∧ HostMem ver env L' m T t ∧
        ((Here base (applyArm64Fixups cb offs) (storeHeadBuf b emv w dst off av) (i + storeHeadLen dst off) t ∧
            WritesTo L' m (a + sextInt64 off.toInt) w (r (.GPR xTmp1) t)) ∨
         (r .PC t = wordAddr base F ∧ r (.GPR xTmp3) t = (a + sextInt64 off.toInt).toBitVec ∧
            ∀ (cfg : AgaveConfig) (x : UInt64), cfg.enableStackFrameGaps = false →
              m.storeWithCfg cfg w (a + sextInt64 off.toInt) x = none)) := by
  have hs31 : gprOf dst ≠ 31#5 := sbpfGpr_ne_31 hd
  have hs13 : gprOf dst ≠ xTmp1 := sbpfGpr_ne_xTmp1 hd
  unfold storeHeadBuf storeHeadLen at *
  have hsz := here.pos
  generalize hA : measureAddImm64DeltaWords xTmp1 (gprOf dst) (Int32.ofInt off.toInt) = A at *
  have z1 : (emitAddImm64DeltaToBuf b xTmp1 (gprOf dst) (Int32.ofInt off.toInt)).bytes.size = 4 * (i + A) := by
    rw [emitAddImm64DeltaToBuf_size, hA, hsz]; omega
  generalize hb1 : emitAddImm64DeltaToBuf b xTmp1 (gprOf dst) (Int32.ofInt off.toInt) = b1 at ext z1 ⊢
  have z2 : (b1.emitArm64Word (encodeMovz64 xTmp2 (BitVec.ofNat 16 w.bytes.toNat) 0#2)).bytes.size = 4 * (i + A + 1) := by
    rw [emitArm64Word_size, z1]; omega
  generalize hb2 : b1.emitArm64Word (encodeMovz64 xTmp2 (BitVec.ofNat 16 w.bytes.toNat) 0#2) = b2 at ext z2 ⊢
  have z3 : (b2.emitArm64Word (encodeStp64Pre 30#5 xTmp1 31#5 (BitVec.ofInt 7 (-2)))).bytes.size = 4 * (i + A + 2) := by
    rw [emitArm64Word_size, z2]; omega
  generalize hb3 : b2.emitArm64Word (encodeStp64Pre 30#5 xTmp1 31#5 (BitVec.ofInt 7 (-2))) = b3 at ext z3 ⊢
  have sc := call b3 (by rw [z3]; omega)
  rw [show i + (A + 5) - 3 = i + A + 2 by omega] at sc
  unfold emitBlToTarget at ext ⊢
  have z4 : (emitFixupWord b3 (encodeBl 0#26) emv.helperStoreSlow fixupBl26).bytes.size = 4 * (i + A + 3) := by
    rw [emitFixupWord_size, z3]; omega
  generalize hb4 : emitFixupWord b3 (encodeBl 0#26) emv.helperStoreSlow fixupBl26 = b4 at ext z4 ⊢
  have z5 : (b4.emitArm64Word (encodeLdp64Post 30#5 xTmp3 31#5 2#7)).bytes.size = 4 * (i + A + 4) := by
    rw [emitArm64Word_size, z4]; omega
  generalize hb5 : b4.emitArm64Word (encodeLdp64Post 30#5 xTmp3 31#5 2#7) = b5 at ext z5 ⊢
  have st5 := trap b5 (by rw [z5]; omega)
  rw [show i + (A + 5) - 1 = i + A + 4 by omega] at st5
  simp only [emitCbzToTarget, ↓reduceIte] at ext ⊢
  have z6 : (emitFixupWord b5 (encodeCbz64 xTmp1 0#19) av fixupCbz64).bytes.size = 4 * (i + (A + 5)) := by
    rw [emitFixupWord_size, z5]; omega
  have x5 := (CodeBufExtends.emitFixupWord b5 (encodeCbz64 xTmp1 0#19) av fixupCbz64 st5.fits).trans ext
  have x4 : CodeBufExtends b4 cb := (hb5 ▸ CodeBufExtends.emitArm64Word b4 _).trans x5
  have x3 : CodeBufExtends b3 cb := (hb4 ▸ CodeBufExtends.emitFixupWord b3 _ _ _ sc.fits).trans x4
  have x2 : CodeBufExtends b2 cb := (hb3 ▸ CodeBufExtends.emitArm64Word b2 _).trans x3
  have x1 : CodeBufExtends b1 cb := (hb2 ▸ CodeBufExtends.emitArm64Word b1 _).trans x2
  obtain ⟨s1, h1, v1⟩ := address_host hs31 hs13 here (hb1 ▸ x1)
  rw [hA, hb1] at h1
  have f1 := h1.frame
  have v1' : r (.GPR xTmp1) s1 = (a + sextInt64 off.toInt).toBitVec := by rw [v1, ha, sext_off]; rfl
  have wf1 := h1.here.wf
  have wf2 : CodeBufFixupsWf b2 := hb2 ▸ wf1.emitArm64Word _
  have wf3 : CodeBufFixupsWf b3 := hb3 ▸ wf2.emitArm64Word _
  have wf4 : CodeBufFixupsWf b4 := hb4 ▸ wf3.emitFixupWord _ _ _ sc.fits
  have wf5 : CodeBufFixupsWf b5 := hb5 ▸ wf4.emitArm64Word _
  have wf6 := wf5.emitFixupWord (encodeCbz64 xTmp1 0#19) av fixupCbz64 st5.fits
  have hl := h1.here.at'.1
  have mem1 : s1.mem = s.mem := f1.mem_eq_of_pure
  have sp1 : r (.GPR 31#5) s1 = r (.GPR 31#5) s := f1.sp
  obtain ⟨k, t, hk, kp, a3, L', hp, hmem, ans⟩ := slowStore H P.serve base (i + A) J F T w g h1.here.at'.2 f1.err
    (CheckSPAlignment_of_r_sp_eq sp1 P.align)
    (fetch_emitted_word wf1 z1 (hb2 ▸ x2) hl) (fetch_emitted_word wf2 z2 (hb3 ▸ x3) hl)
    (fetch_fixup sc (hb4 ▸ x4) hl) (fetch_emitted_word wf4 z4 (hb5 ▸ x5) hl)
    (fetch_fixup st5 ext hl) ⟨sc.lo, sc.hi⟩ ⟨st5.lo, st5.hi⟩
    (P.helper.of_program f1.prog) P.wf (P.mem.congr P.wf mem1) ((f1.gpr _ (by decide)).trans P.ctx)
    ((congrArg BitVec.toNat (f1.gpr _ (by decide))).trans P.tables) (by rw [sp1]; exact P.lo) (by rw [sp1]; exact P.below)
    P.hi _ v1'
  obtain ⟨k1, r1⟩ := h1.run
  have back : StoreKept env T s t :=
    ⟨kp.err, kp.program.trans f1.prog, fun rn n1 n2 n3 n4 => (kp.gpr rn n1 n2 n3 n4).trans
      (f1.gpr rn (regBit_disj_of_ne (a := xTmp1) (b := rn) (Ne.symm n1))),
      fun x h1 h2 h3 => (kp.above x (by rw [sp1]; exact h1) h2 h3).trans (congrFun mem1 x)⟩
  refine ⟨_, t, (stepN_oracle H g r1).trans hk, back, L', hp, hmem, ?_⟩
  rcases ans with ⟨pc, to⟩ | ⟨pc, no⟩
  · exact .inl ⟨⟨kp.err, wf6, z6, loadedArm64_of_program_eq here.at'.1 back.program, pc⟩, to⟩
  · exact .inr ⟨pc, a3, no⟩

theorem boundary_kept {T n : Nat} {s t : ArmState} {st st' : PackedIrState} (hrel : Boundary s st (n + 1))
    (hk : StoreKept env T s t) (hcu : st'.vm.cu = st.vm.cu - 1) (hregs : st'.vm.regs = st.vm.regs) :
    Boundary t st' n := by
  have key : ∀ k : Fin 11, sbpfGpr k.val ≠ xTmp1 ∧ sbpfGpr k.val ≠ xTmp2 ∧ sbpfGpr k.val ≠ xTmp3 ∧
      sbpfGpr k.val ≠ 18#5 := by decide
  refine ⟨hk.err, ?_, fun k => ?_⟩
  · rw [hk.gpr xCu (by decide) (by decide) (by decide) (by decide), hrel.2.1, hcu]
    exact cu_refund_step st.vm.cu n
  · obtain ⟨n1, n2, n3, n4⟩ := key k
    rw [hk.gpr _ n1 n2 n3 n4, hrel.2.2 k]
    unfold VmState.getReg
    rw [hregs]

section Slots
variable {ir : PackedIrProg} {st : PackedIrState} {emv : EmitEnv} {b cb : CodeBuf} {offs : Array UInt32}
  {i J F T n : Nat} {s : ArmState} {w : MemWidth} {dst : Reg} {off : Int16}

/-- The last word and the guest step, for either store. -/
theorem store_done {H : HostCallContract ir.version env sys} {g : HostSide} (P : StoreHere H L T base J st.vm.mem s)
    (hrel : Boundary s st (n + 1)) {j k : Nat} {t : ArmState} {rt : BitVec 5} {b6 : CodeBuf} {L' : HostLayout}
    {addr x : UInt64} (hat : AtWord base (applyArm64Fixups cb offs) i s)
    (run : StepN (oracleMachine H) k (s, g) (t, g)) (kept : StoreKept env T s t) (hp : L'.flatPtr = L.flatPtr)
    (hm : HostMem ir.version env L' st.vm.mem T t) (here : Here base (applyArm64Fixups cb offs) b6 j t)
    (ext : CodeBufExtends (b6.emitArm64Word (encodeStoreWidth w rt xTmp1 0#12)) cb)
    (hto : WritesTo L' st.vm.mem addr w (r (.GPR xTmp1) t)) (hx : storeReg rt t = x.toBitVec)
    (hg : ir.cfg.enableStackFrameGaps = false)
    (guest : ∀ m', st.vm.mem.storeWithCfg ir.cfg w addr x = some m' →
      stepPackedIr ir sys st = .cont (storedMem st m')) :
    OSlotStep H (StoreEff ir.version env L T) base (applyArm64Fixups cb offs) ir st s g n (st.vm.pc + 1) (j + 1) := by
  have hlo := P.lo
  obtain ⟨u, m', hstep, pc, hst, kept', hm', lay⟩ := finishStore P.wf kept hm here.at'.2 P.below (by omega) P.hi
    (fetch_emitted_word here.wf here.pos ext here.at'.1) hto hx hg
  exact ⟨_, u, _, guest m' hst, rfl, rfl, rfl, rfl, run.trans (stepN_oracle H g (.succ hstep (.zero _))),
    boundary_kept hrel kept' rfl rfl, ⟨loadedArm64_of_program_eq hat.1 kept'.program, pc⟩,
    kept', rfl, rfl, lay, L', hp, hm'⟩

/-- **The `stx` slot.** -/
theorem stx_slot {src : Reg} (H : HostCallContract ir.version env sys) (g : HostSide)
    (P : StoreHere H L T base J st.vm.mem s)
    (hop : ir.getSlot st.vm.pc = .stx w dst src off) (hd : dst.toNat < 11) (hs : src.toNat < 11)
    (hg : ir.cfg.enableStackFrameGaps = false) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots)
    (hcold : st.coldMidBlock = false) (hrel : Boundary s st (n + 1)) (hw : CodeBufFixupsWf b)
    (hsz : b.bytes.size = 4 * i) (ext : CodeBufExtends (emitOpToBuf b emv st.vm.pc (.stx w dst src off)) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s)
    -- the two relocated words: the call of the helper at word `J`, the branch to the stub at `F`
    (call : ∀ b3 : CodeBuf, b3.bytes.size = 4 * (i + storeHeadLen dst off - 3) →
      BranchSite b3 cb offs emv.helperStoreSlow (i + storeHeadLen dst off - 3) J 25)
    (trap : ∀ b5 : CodeBuf, b5.bytes.size = 4 * (i + storeHeadLen dst off - 1) →
      BranchSite b5 cb offs (emv.avStoreStubOf st.vm.pc) (i + storeHeadLen dst off - 1) F 18) :
    OSlotStep H (StoreEff ir.version env L T) base (applyArm64Fixups cb offs) ir st s g n (st.vm.pc + 1)
        (i + measureOpWords emv st.vm.pc (.stx w dst src off)) ∨
      StoreTrap H L T base ir st s g w (st.vm.getReg dst + sextInt64 off.toInt) F := by
  have ext : CodeBufExtends ((storeHeadBuf b emv w dst off (emv.avStoreStubOf st.vm.pc)).emitArm64Word
      (encodeStoreWidth w (gprOf src) xTmp1 0#12)) cb := ext
  obtain ⟨k, t, run, kept, L', hp, hm, ans⟩ := storeHead H g P hd (boundaryReg hrel hd) ⟨hrel.1, hw, hsz, hat⟩
    ((CodeBufExtends.emitArm64Word _ _).trans ext) call trap
  have src_ne : gprOf src ≠ xTmp1 ∧ gprOf src ≠ xTmp2 ∧ gprOf src ≠ xTmp3 ∧ gprOf src ≠ 18#5 := by
    have : ∀ j : Fin 11, sbpfGpr j.val ≠ xTmp1 ∧ sbpfGpr j.val ≠ xTmp2 ∧ sbpfGpr j.val ≠ xTmp3 ∧
      sbpfGpr j.val ≠ 18#5 := by decide
    exact this ⟨src.toNat, hs⟩
  rcases ans with ⟨here, to⟩ | ⟨pc, a3, no⟩
  · refine .inl (store_done P hrel hat run kept hp hm here ext to (x := st.vm.getReg src) ?_ hg (fun m' hst => ?_))
    · unfold storeReg
      rw [ite_eq_right (show gprOf src ≠ 31#5 from sbpfGpr_ne_31 hs), kept.gpr _ src_ne.1 src_ne.2.1 src_ne.2.2.1 src_ne.2.2.2]
      exact boundaryReg hrel hs
    · have hl : GuestMem.storeWithCfg ir.cfg st.vm.mem w
          (VmState.getReg { st.vm with cu := st.vm.cu - 1 } dst + sextInt64 off.toInt)
          (VmState.getReg { st.vm with cu := st.vm.cu - 1 } src) = some m' := hst
      rw [stepPackedIr_hot hcu hpc hcold hop]
      simp only [stepOpView, hl, IrOpView.slotSpan, Bool.false_and]
      rfl
  · refine .inr ⟨?_, k, t, run, pc, kept, a3, L', hp, hm⟩
    have hl : GuestMem.storeWithCfg ir.cfg st.vm.mem w
        (VmState.getReg { st.vm with cu := st.vm.cu - 1 } dst + sextInt64 off.toInt)
        (VmState.getReg { st.vm with cu := st.vm.cu - 1 } src) = none := no _ _ hg
    rw [stepPackedIr_hot hcu hpc hcold hop]
    simp only [stepOpView, hl]
    rfl

/-- **The `stImm` slot.** -/
theorem stImm_slot {imm : Int32} (H : HostCallContract ir.version env sys) (g : HostSide)
    (P : StoreHere H L T base J st.vm.mem s)
    (hop : ir.getSlot st.vm.pc = .stImm w dst off imm) (hd : dst.toNat < 11)
    (hg : ir.cfg.enableStackFrameGaps = false) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots)
    (hcold : st.coldMidBlock = false) (hrel : Boundary s st (n + 1)) (hw : CodeBufFixupsWf b)
    (hsz : b.bytes.size = 4 * i) (ext : CodeBufExtends (emitOpToBuf b emv st.vm.pc (.stImm w dst off imm)) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s)
    (call : ∀ b3 : CodeBuf, b3.bytes.size = 4 * (i + storeHeadLen dst off - 3) →
      BranchSite b3 cb offs emv.helperStoreSlow (i + storeHeadLen dst off - 3) J 25)
    (trap : ∀ b5 : CodeBuf, b5.bytes.size = 4 * (i + storeHeadLen dst off - 1) →
      BranchSite b5 cb offs (emv.avStoreStubOf st.vm.pc) (i + storeHeadLen dst off - 1) F 18) :
    OSlotStep H (StoreEff ir.version env L T) base (applyArm64Fixups cb offs) ir st s g n (st.vm.pc + 1)
        (i + measureOpWords emv st.vm.pc (.stImm w dst off imm)) ∨
      StoreTrap H L T base ir st s g w (st.vm.getReg dst + sextInt64 off.toInt) F := by
  have hlen : ∀ q, i + measureOpWords emv st.vm.pc (.stImm w dst off imm) = q ↔
      i + (storeHeadLen dst off + 1 + (if imm == 0 then 0 else measureMovImm64Words (sext32To64 imm))) = q := fun _ => Iff.rfl
  have ext : CodeBufExtends (if imm == 0 then
      (storeHeadBuf b emv w dst off (emv.avStoreStubOf st.vm.pc)).emitArm64Word (encodeStoreWidth w 31#5 xTmp1 0#12)
      else (emitMovImm64ToBuf (storeHeadBuf b emv w dst off (emv.avStoreStubOf st.vm.pc)) xTmp2 (sext32To64 imm)).emitArm64Word
        (encodeStoreWidth w xTmp2 xTmp1 0#12)) cb := ext
  have head : CodeBufExtends (storeHeadBuf b emv w dst off (emv.avStoreStubOf st.vm.pc)) cb := by
    split at ext
    · exact (CodeBufExtends.emitArm64Word _ _).trans ext
    · exact ((ext_mov _ _ _).trans (CodeBufExtends.emitArm64Word _ _)).trans ext
  obtain ⟨k, t, run, kept, L', hp, hm, ans⟩ := storeHead H g P hd (boundaryReg hrel hd) ⟨hrel.1, hw, hsz, hat⟩
    head call trap
  rcases ans with ⟨here, to⟩ | ⟨pc, a3, no⟩
  · refine .inl ?_
    have guest : ∀ m', st.vm.mem.storeWithCfg ir.cfg w (st.vm.getReg dst + sextInt64 off.toInt) (sext32To64 imm) = some m' →
        stepPackedIr ir sys st = .cont (storedMem st m') := fun m' hst => by
      have hl : GuestMem.storeWithCfg ir.cfg st.vm.mem w
          (VmState.getReg { st.vm with cu := st.vm.cu - 1 } dst + sextInt64 off.toInt) (sext32To64 imm) = some m' := hst
      rw [stepPackedIr_hot hcu hpc hcold hop]
      simp only [stepOpView, hl, IrOpView.slotSpan, Bool.false_and]
      rfl
    split at ext <;> rename_i h0
    · have hq := (hlen (i + storeHeadLen dst off + 1)).mpr (by rw [ite_eq_left h0]; omega)
      rw [hq]
      refine store_done P hrel hat run kept hp hm here ext to ?_ hg guest
      have h0 : imm = 0 := by simpa using h0
      rw [h0]; rfl
    · have hq := (hlen (i + storeHeadLen dst off + measureMovImm64Words (sext32To64 imm) + 1)).mpr
        (by rw [ite_eq_right h0]; omega)
      rw [hq]
      obtain ⟨u, hr, hv⟩ := run_mov (rd := xTmp2) (by decide) (sext32To64 imm) here
        ((CodeBufExtends.emitArm64Word _ _).trans ext)
      obtain ⟨k', hk'⟩ := hr.run
      refine store_done P hrel hat (run.trans (stepN_oracle H g hk')) (kept.run hr (by decide)) hp
        (hm.congr P.wf hr.frame.mem_eq_of_pure) hr.here ext (by rw [hr.frame.gpr _ (by decide)]; exact to) ?_ hg guest
      unfold storeReg
      rw [ite_eq_right (by decide)]; exact hv
  · refine .inr ⟨?_, k, t, run, pc, kept, a3, L', hp, hm⟩
    have hl : GuestMem.storeWithCfg ir.cfg st.vm.mem w
        (VmState.getReg { st.vm with cu := st.vm.cu - 1 } dst + sextInt64 off.toInt) (sext32To64 imm) = none := no _ _ hg
    rw [stepPackedIr_hot hcu hpc hcold hop]
    simp only [stepOpView, hl]
    rfl

end Slots

#trjitt_verify_axioms slowStore
#trjitt_verify_axioms finishStore
#trjitt_verify_axioms storeHead
#trjitt_verify_axioms stx_slot
#trjitt_verify_axioms stImm_slot

end Trjitt.Backend.Arm64SlowMem
