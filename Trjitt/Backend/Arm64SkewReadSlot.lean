-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64SkewReadFirst
import Trjitt.Backend.Arm64SkewRun

/-! The scalar visit of a relocated ARM64 load. The proof keeps the
actual saved call and reply through the conditional branch and LDR.
In particular the postcondition supplies the layout for the next slot. -/
namespace Trjitt.Backend.Arm64SlowMem.LazyReader

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64CoreSpecs Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64OpSim Trjitt.Backend.Arm64SliceSim
open Trjitt.Backend.Arm64OpSimAlu Trjitt.Backend.Arm64FrameHost
open Trjitt.Backend.Arm64HostOracle (GuestMapped EnvWf HostEnv HostCallContract oracleMachine stepN_oracle add_toNat read_congr)
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open X64HostOracle (Capacity SkewTableOk)
open GuestStore Arm64Relocation

private theorem site
    {ver : Version} {env : HostEnv} {sys : SyscallHandler} {L : HostLayout} {m : GuestMem}
    {C : Capacity} {acct : Nat}
    (hsys : MemorySyscalls sys) (hmem : env.answers = true → MemSyscalls.BuiltinMem sys)
    (base : BitVec 64) (i J F T : Nat) (w : MemWidth)
    (dst : BitVec 5) (hd : dst ≠ 31#5)
    {s : ArmState} (g : HostSide) (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None)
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
    (w5 : fetch_inst (wordAddr base (i + 5)) s = some (encodeLoadWidth w dst xTmp1 0#12))
    (hJ : -(2 ^ 25 : Int) ≤ (J : Int) - (i + 2 : Nat) ∧ (J : Int) - (i + 2 : Nat) < 2 ^ 25)
    (hF : -(2 ^ 18 : Int) ≤ (F : Int) - (i + 4 : Nat) ∧ (F : Int) - (i + 4 : Nat) < 2 ^ 18)
    (hw : HelperAt false base J s (lazyLoadHelperWords ver)) (hwf : EnvWf env) (hm : HostMem ver env L m T s (SkewTableOk C))
    (hx : r (.GPR xCtx) s = env.ctx) (hT : (r (.GPR 29#5) s).toNat = T)
    (hlo : env.stack.base.toNat + 176 ≤ (r (.GPR 31#5) s).toNat) (hST : (r (.GPR 31#5) s).toNat ≤ T)
    (hhi : T + 160 ≤ env.stack.base.toNat + env.stack.len)
    (v : UInt64) (hv : r (.GPR xTmp1) s = v.toBitVec) {x : UInt64} (hl : m.load w v = some x)
    (valid : SkewReadTrace.Access.Valid ⟨acct, v, w.bytes.toNat⟩ m)
    (safe : NoBypass L m v w.bytes.toNat) :
    ∃ u K log, Visit (probes C m ver env hwf hsys hmem) L ⟨acct,v,w.bytes.toNat⟩ g s u K log ∧
      r .PC u = wordAddr base (i + 6) ∧
      r (.GPR dst) u = x.toBitVec ∧
      r .ERR u = .None ∧ u.program = s.program ∧
      (∀ rn, rn ≠ dst → rn ≠ xTmp1 → rn ≠ xTmp2 → rn ≠ xTmp3 → rn ≠ 18#5 →
        r (.GPR rn) u = r (.GPR rn) s) ∧
      (∀ a : BitVec 64, (r (.GPR 31#5) s).toNat ≤ a.toNat → a.toNat < env.stack.base.toNat + env.stack.len →
        (a.toNat < T ∨ T + 160 ≤ a.toNat) → u.mem a = s.mem a) ∧
      HostMem ver env K m T u (SkewTableOk C) := by
  have hlt := (r (.GPR 31#5) s).isLt
  have hcs := hwf.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs; dsimp only at hcs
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
  have hm3 : GuestMapped ver env L m t3 (SkewTableOk C) :=
    mapped_below48 (sp := r (.GPR 31#5) s) hm.mapped hwf ⟨by omega, by omega⟩ (fun a ha _ => mem3 a (by unfold Below48 at ha; omega))
  have a3 : CheckSPAlignment t3 := aligned_sub s hsp t3 (-1) (sp3.trans (sub_ofInt 1 (by decide)))
  obtain ⟨t4, K, log, r4, out⟩ := translate hsys hmem base J T t3 g p3 f3.err a3
    (hw.of_program pr3) hwf hm3
    (hm.ready.congr hwf (fun x hx => mem3 x (by have := hwf.ready_apart hx; omega)))
    (hm.tables.congr (fun x h1 h2 => mem3 x (.inr (by omega))))
    ((k3 _ (by decide) (by decide)).trans ((g1.gpr _ (by decide)).trans hx))
    ((congrArg BitVec.toNat ((k3 _ (by decide) (by decide)).trans (g1.gpr _ (by decide)))).trans hT)
    (by rw [sp3, n16]; omega) (by rw [sp3, n16]; omega) hhi v (memWidth_bytes_pos w).1 (by cases w <;> decide)
    ((k3 _ (by decide) (by decide)).trans ((g1.gpr _ (by decide)).trans hv))
    ((k3 _ (by decide) (by decide)).trans n1) valid safe
  obtain ⟨ret, host4, ne4, ans⟩ := out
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
  have sp5' : r (.GPR 31#5) t5 = r (.GPR 31#5) s := by rw [sp5, sp4, BitVec.sub_add_cancel]
  have kept5 : StoreKept env T s t5 := by
    refine ⟨er5, pr5, fun rn h1 h2 h3 h4 => ?_, fun a ha1 ha2 ha3 => ?_⟩
    · by_cases q0 : rn = 31#5
      · subst q0; exact sp5'
      by_cases q1 : rn = 30#5
      · subst q1; exact a5
      exact (o5 rn q0 q1 h3).trans ((ret.gpr rn h1 h2 h3 h4).trans ((k3 rn q0 q1).trans
        (g1.gpr rn (regBit_disj_of_ne (a := xTmp2) (b := rn) (Ne.symm h2)))))
    · exact (congrFun m5 a).trans ((ret.above a (by rw [sp3, n16]; omega) ha2 ha3).trans (mem3 a (.inr ha1)))
  have host5 := host4.congr (t := t5) hwf m5
  have x5 : r (.GPR xTmp1) t5 = r (.GPR xTmp1) t4 := o5 xTmp1 (by decide) (by decide) (by decide)
  obtain ⟨f6, p6⟩ := (stepSpec_cbz64_patched defaultZoneMap base xTmp1 (by decide) (i + 4) F hF.1 hF.2).sound
    t5 er5 ⟨p5, fetch_prog pr5 w4⟩
  generalize ht6 : runSteps stepi_arm64_ext 1 t5 = t6 at f6 p6
  have r6 : StepN arm64HostMachine 1 t5 t6 := ht6 ▸ stepN_arm64HostMachine_of_runSteps 1 t5
  have all6 : ∀ rn, r (.GPR rn) t6 = r (.GPR rn) t5 := fun rn => f6.gpr rn (by simp)
  obtain ⟨k1, run1⟩ := c1.run
  have run6 := (r4.before ((run1.trans (.succ r2 (.zero _))).trans r3)).after (.succ r5 r6)
  have host6 := host5.congr (t := t6) hwf f6.mem_eq_of_pure
  have kept : StoreKept env T s t6 :=
    ⟨f6.err, f6.prog.trans pr5,
    fun rn h1 h2 h3 h4 => (all6 rn).trans (kept5.gpr rn h1 h2 h3 h4),
    fun a h1 h2 h3 => (congrFun f6.mem_eq_of_pure a).trans (kept5.above a h1 h2 h3)⟩
  have pc : r .PC t6 = wordAddr base (i + 5) := by rw [p6, ite_eq_right (by rw [x5]; exact ne4)]
  have val : (read_mem_bytes w.bytes.toNat (r (.GPR xTmp1) t6) t6).setWidth 64 = x.toBitVec := by
    rcases armLoadOut_settled host4.mapped w v (fun _ => ne4) ans with ⟨hz,_⟩ | ⟨_, p, hp, hin, hsome, hhost⟩
    · exact absurd hz ne4
    rw [hl] at hsome
    injection hsome with eq
    rw [all6, x5, hhost, eq]
    refine lnsym_read_mem_bytes_eq_readRegionBytes t6 p.2 p.1 w _ (fun k hk => ?_)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact placed_synced host6.mapped p hp _ (by have := hin.2; omega)
  obtain ⟨f, pc', d⟩ := (stepSpec_loadWidth0 defaultZoneMap (wordAddr base (i + 5)) w dst xTmp1 hd
    (by decide)).sound t6 kept.err ⟨pc, fetch_prog kept.program w5⟩
  generalize hu : runSteps stepi_arm64_ext 1 t6 = u at f pc' d
  have step : StepN arm64HostMachine 1 t6 u := hu ▸ stepN_arm64HostMachine_of_runSteps 1 t6
  exact ⟨u, K, log, run6.after step, pc'.trans (wordAddr_succ _ _), d.trans val,
    f.err, f.prog.trans kept.program, fun rn nd h1 h2 h3 h4 =>
      (f.gpr rn (regBit_disj_of_ne (a := dst) (b := rn) (Ne.symm nd))).trans (kept.gpr rn h1 h2 h3 h4),
    fun a h1 h2 h3 => (congrFun f.mem_eq_of_pure a).trans (kept.above a h1 h2 h3),
    host6.congr hwf f.mem_eq_of_pure⟩

variable {base : BitVec 64} {b cb : CodeBuf} {offs : Array UInt32} {i : Nat} {s : ArmState}

/-- Execute the guest and native load from the same boundary. No call,
path, or final mapping is required of the caller. -/
theorem slot
    {ir : PackedIrProg} {sys : SyscallHandler} {st : PackedIrState} {emv : EmitEnv}
    {env : HostEnv} {L : HostLayout} {w : MemWidth} {dst src : Reg} {off : Int16} {n T : Nat}
    {C : Capacity} {acct : Nat} {x : UInt64}
    (R : relocOk cb offs = true) (hsys : MemorySyscalls sys)
    (hmem : env.answers = true → MemSyscalls.BuiltinMem sys) (g : HostSide)
    (hop : ir.getSlot st.vm.pc = .ldx w dst src off) (hd : dst.toNat < 10) (hs : src.toNat < 11)
    (hg : ir.cfg.enableStackFrameGaps = false)
    (hsize : 11 ≤ st.vm.regs.size) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots)
    (hcold : st.coldMidBlock = false) (hrel : Boundary s st (n + 1)) (hw : CodeBufFixupsWf b)
    (hsz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (emitOpToBuf b emv st.vm.pc (.ldx w dst src off)) cb)
    (hat : AtWord base (applyArm64Fixups cb offs) i s)
    (helper : HelperAt false base (wordOf offs emv.helperLoadSlow) s (lazyLoadHelperWords ir.version))
    (hwf : EnvWf env) (fr : LoadRun.Frame ir.version env (SkewTableOk C) L T st.vm.mem s)
    (hv : st.vm.mem.load w (st.vm.getReg src + sextInt64 off.toInt) = some x)
    (valid : SkewReadTrace.Access.Valid ⟨acct,st.vm.getReg src + sextInt64 off.toInt,w.bytes.toNat⟩ st.vm.mem)
    (safe : NoBypass L st.vm.mem (st.vm.getReg src + sextInt64 off.toInt) w.bytes.toNat) :
    let addr := st.vm.getReg src + sextInt64 off.toInt
    let u := wrote st dst x (st.vm.pc + 1)
    stepPackedIr ir sys st = .cont u ∧
    ∃ t K log, Visit (probes C st.vm.mem ir.version env hwf hsys hmem) L ⟨acct,addr,w.bytes.toNat⟩ g s t K log ∧
      Boundary t u n ∧
      AtWord base (applyArm64Fixups cb offs) (i + measureOpWords emv st.vm.pc (.ldx w dst src off)) t ∧
      LoadRun.Frame ir.version env (SkewTableOk C) K T st.vm.mem t := by
  intro addr u
  obtain ⟨hm,hx,hT,hsp,hlo,hST,hhi⟩ := fr
  have meas : measureSlowLoadWords src off = measureAddImm64DeltaWords xTmp1 (gprOf src) (Int32.ofInt off.toInt) + 6 := rfl
  obtain ⟨call, trap⟩ := access_sites (q := i + measureSlowLoadWords src off - 4) R
    ((CodeBufExtends.emitArm64Word _ (encodeLoadWidth w (gprOf dst) xTmp1 0#12)).trans ext)
    (by simp only [emitArm64Word_size, emitAddImm64DeltaToBuf_size, hsz]; omega)
  rw [show i + measureSlowLoadWords src off - 4 + 2 = i + measureSlowLoadWords src off - 2 by omega] at trap
  let J := wordOf offs emv.helperLoadSlow
  let F := wordOf offs (emv.avLoadStubOf st.vm.pc)
  have hs31 : gprOf src ≠ 31#5 := sbpfGpr_ne_31 hs
  have hs13 : gprOf src ≠ xTmp1 := by
    have : ∀ j : Fin 11, sbpfGpr j.val ≠ xTmp1 := by decide
    exact this ⟨src.toNat, hs⟩
  have hd31 : gprOf dst ≠ 31#5 := sbpfGpr_ne_31 (by omega)
  simp only [emitOpToBuf, measureOpWords] at ext ⊢
  unfold emitSlowLoadToBuf at ext
  dsimp only at ext
  -- the address, then the six words
  have m1 : measureSlowLoadWords src off = measureAddImm64DeltaWords xTmp1 (gprOf src) (Int32.ofInt off.toInt) + 6 := rfl
  generalize hA : measureAddImm64DeltaWords xTmp1 (gprOf src) (Int32.ofInt off.toInt) = A at m1
  have z1 : (emitAddImm64DeltaToBuf b xTmp1 (gprOf src) (Int32.ofInt off.toInt)).bytes.size = 4 * (i + A) := by
    rw [emitAddImm64DeltaToBuf_size, hA, hsz]; omega
  generalize hb1 : emitAddImm64DeltaToBuf b xTmp1 (gprOf src) (Int32.ofInt off.toInt) = b1 at ext z1
  have z2 : (b1.emitArm64Word (encodeMovz64 xTmp2 (BitVec.ofNat 16 w.bytes.toNat) 0#2)).bytes.size = 4 * (i + A + 1) := by
    rw [emitArm64Word_size, z1]; omega
  generalize hb2 : b1.emitArm64Word (encodeMovz64 xTmp2 (BitVec.ofNat 16 w.bytes.toNat) 0#2) = b2 at ext z2
  have z3 : (b2.emitArm64Word (encodeStp64Pre 30#5 xTmp1 31#5 (BitVec.ofInt 7 (-2)))).bytes.size = 4 * (i + A + 2) := by
    rw [emitArm64Word_size, z2]; omega
  generalize hb3 : b2.emitArm64Word (encodeStp64Pre 30#5 xTmp1 31#5 (BitVec.ofInt 7 (-2))) = b3 at ext z3
  have sc := call b3 (by rw [z3, m1]; omega)
  rw [m1, show i + (A + 6) - 4 = i + A + 2 by omega] at sc
  unfold emitBlToTarget at ext
  have z4 : (emitFixupWord b3 (encodeBl 0#26) emv.helperLoadSlow fixupBl26).bytes.size = 4 * (i + A + 3) := by
    rw [emitFixupWord_size, z3]; omega
  generalize hb4 : emitFixupWord b3 (encodeBl 0#26) emv.helperLoadSlow fixupBl26 = b4 at ext z4
  have z5 : (b4.emitArm64Word (encodeLdp64Post 30#5 xTmp3 31#5 2#7)).bytes.size = 4 * (i + A + 4) := by
    rw [emitArm64Word_size, z4]; omega
  generalize hb5 : b4.emitArm64Word (encodeLdp64Post 30#5 xTmp3 31#5 2#7) = b5 at ext z5
  have st5 := trap b5 (by rw [z5, m1]; omega)
  rw [m1, show i + (A + 6) - 2 = i + A + 4 by omega] at st5
  simp only [emitCbzToTarget, ↓reduceIte] at ext
  have z6 : (emitFixupWord b5 (encodeCbz64 xTmp1 0#19) (emv.avLoadStubOf st.vm.pc) fixupCbz64).bytes.size = 4 * (i + A + 5) := by
    rw [emitFixupWord_size, z5]; omega
  have x6 := (CodeBufExtends.emitArm64Word _ _).trans ext
  have x5 := (CodeBufExtends.emitFixupWord b5 (encodeCbz64 xTmp1 0#19) (emv.avLoadStubOf st.vm.pc) fixupCbz64 st5.fits).trans x6
  have x4 : CodeBufExtends b4 cb := (hb5 ▸ CodeBufExtends.emitArm64Word b4 _).trans x5
  have x3 : CodeBufExtends b3 cb := (hb4 ▸ CodeBufExtends.emitFixupWord b3 _ _ _ sc.fits).trans x4
  have x2 : CodeBufExtends b2 cb := (hb3 ▸ CodeBufExtends.emitArm64Word b2 _).trans x3
  have x1 : CodeBufExtends b1 cb := (hb2 ▸ CodeBufExtends.emitArm64Word b1 _).trans x2
  obtain ⟨s1, h1, v1⟩ := address_host hs31 hs13 ⟨hrel.1, hw, hsz, hat⟩ (hb1 ▸ x1)
  rw [hA, hb1] at h1
  have f1 := h1.frame
  have src1 : r (.GPR (gprOf src)) s = (st.vm.getReg src).toBitVec := boundaryReg hrel hs
  have v1' : r (.GPR xTmp1) s1 = addr.toBitVec := by rw [v1, src1, sext_off]; rfl
  have wf1 := h1.here.wf
  have wf2 : CodeBufFixupsWf b2 := hb2 ▸ wf1.emitArm64Word _
  have wf3 : CodeBufFixupsWf b3 := hb3 ▸ wf2.emitArm64Word _
  have wf4 : CodeBufFixupsWf b4 := hb4 ▸ wf3.emitFixupWord _ _ _ sc.fits
  have wf5 : CodeBufFixupsWf b5 := hb5 ▸ wf4.emitArm64Word _
  have wf6 := wf5.emitFixupWord (encodeCbz64 xTmp1 0#19) (emv.avLoadStubOf st.vm.pc) fixupCbz64 st5.fits
  have hl := h1.here.at'.1
  have mem1 : s1.mem = s.mem := f1.mem_eq_of_pure
  have hlp := helper.of_program f1.prog
  have hm1 : HostMem ir.version env L st.vm.mem T s1 (SkewTableOk C) := hm.congr hwf mem1
  obtain ⟨k1, r1⟩ := h1.run
  have guestLoad : GuestMem.loadWithCfg ir.cfg st.vm.mem w addr = st.vm.mem.load w addr := by
    unfold GuestMem.loadWithCfg; simp only [hg, Bool.not_false, ↓reduceIte]
  obtain ⟨t,K,log,hk,pc,hval,err,prog,kept,above,host⟩ :=
    site hsys hmem base (i + A) J F T w (gprOf dst) hd31 g
    h1.here.at'.2 f1.err (CheckSPAlignment_of_r_sp_eq f1.sp hsp)
    (fetch_emitted_word wf1 z1 (hb2 ▸ x2) hl) (fetch_emitted_word wf2 z2 (hb3 ▸ x3) hl)
    (fetch_fixup sc (hb4 ▸ x4) hl) (fetch_emitted_word wf4 z4 (hb5 ▸ x5) hl)
    (fetch_fixup st5 x6 hl) (fetch_emitted_word wf6 z6 ext hl)
    ⟨sc.lo, sc.hi⟩ ⟨st5.lo, st5.hi⟩ hlp hwf hm1 ((f1.gpr _ (by decide)).trans hx)
    ((congrArg BitVec.toNat (f1.gpr _ (by decide))).trans hT)
    (by rw [f1.sp]; exact hlo) (by rw [f1.sp]; exact hST) hhi addr v1' hv valid safe
  have keep : ∀ rn, rn ≠ gprOf dst → rn ≠ xTmp1 → rn ≠ xTmp2 → rn ≠ xTmp3 → rn ≠ 18#5 →
      r (.GPR rn) t = r (.GPR rn) s := fun rn nd n1 n2 n3 n4 =>
    (kept rn nd n1 n2 n3 n4).trans (f1.gpr rn (regBit_disj_of_ne (a := xTmp1) (b := rn) (Ne.symm n1)))
  have next : LoadRun.Frame ir.version env (SkewTableOk C) K T st.vm.mem t := by
    have ne : ∀ d : Fin 10, xCtx ≠ sbpfGpr d.val ∧ 29#5 ≠ sbpfGpr d.val ∧
        31#5 ≠ sbpfGpr d.val := by decide
    obtain ⟨cx, fp, sp⟩ := ne ⟨dst.toNat, hd⟩
    have same := keep 31#5 sp (by decide) (by decide) (by decide) (by decide)
    exact ⟨host, (keep _ cx (by decide) (by decide) (by decide) (by decide)).trans hx,
      (congrArg BitVec.toNat (keep _ fp (by decide) (by decide) (by decide) (by decide))).trans hT,
      CheckSPAlignment_of_r_sp_eq same hsp, by rw [same]; exact hlo, by rw [same]; exact hST, hhi⟩
  have guest : stepPackedIr ir sys st = .cont (wrote st dst x (st.vm.pc + 1)) := by
    have hl' : GuestMem.loadWithCfg ir.cfg st.vm.mem w
        (VmState.getReg { st.vm with cu := st.vm.cu - 1 } src + sextInt64 off.toInt) = some x := guestLoad.trans hv
    rw [stepPackedIr_hot hcu hpc hcold hop]
    simp only [stepOpView, hl', IrOpView.slotSpan, Bool.false_and]
    rfl
  refine ⟨guest, t,K,log,hk.before r1,⟨err,?_,?_⟩,
    ⟨loadedArm64_of_program_eq hat.1 (prog.trans f1.prog),by rw [pc,m1,Nat.add_assoc]⟩,next⟩
  · rw [keep _ (Ne.symm (sbpfGpr_ne_xCu (by omega))) (by decide) (by decide)
      (by decide) (by decide), hrel.2.1]
    exact cu_refund_step st.vm.cu n
  · intro j
    by_cases eq : j.val = dst.toNat
    · have rg : j.val.toUInt8 = dst := by
        apply UInt8.toBitVec_inj.mp
        apply BitVec.eq_of_toNat_eq
        show (UInt8.ofNat j.val).toNat = dst.toNat
        rw [UInt8.toNat_ofNat', eq]; exact Nat.mod_eq_of_lt (by omega)
      rw [show sbpfGpr j.val = gprOf dst by rw [eq]; rfl, hval, rg]
      change x.toBitVec = (VmState.getReg (VmState.setReg _ dst x) dst).toBitVec
      rw [vmState_getReg_setReg_self _ dst x (by change dst.toNat < st.vm.regs.size; omega)]
    · have ne : j.val.toUInt8 ≠ dst := by
        intro e
        apply eq
        simpa [Nat.toUInt8, Nat.mod_eq_of_lt (show j.val < 256 by omega)] using congrArg UInt8.toNat e
      have n18 : ∀ k : Fin 11, sbpfGpr k.val ≠ 18#5 := by decide
      rw [keep _ (sbpfGpr_ne_of_ne j.isLt (by omega) eq) (sbpfGpr_ne_xTmp1 j.isLt)
        (sbpfGpr_ne_xTmp2 j.isLt) (sbpfGpr_ne_xTmp3 j.isLt) (n18 j), hrel.2.2 j]
      change _ = (VmState.getReg (VmState.setReg _ dst x) j.val.toUInt8).toBitVec
      rw [vmState_getReg_setReg_ne _ dst j.val.toUInt8 x ne]
      rfl

#trjitt_verify_axioms site
#trjitt_verify_axioms slot
end Trjitt.Backend.Arm64SlowMem.LazyReader
