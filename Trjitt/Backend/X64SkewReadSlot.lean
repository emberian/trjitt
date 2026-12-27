-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64SkewReadRun

/-! A compiled x86-64 load from the start of the slow site through the
destination write. The host call is part of the execution, and the next
site gets the opened physical layout and the live windows. -/
namespace Trjitt.Backend.X64ServingHost.LazyReader
open ZellicX86 Sbpf Ir Tactics Tactics.ZellicX86Sim Tactics.FrameSpec
open Emit.X64Encoder Emit.X64Step Emit.X64Stepper Emit.MemAndCallSim
open BitVecBridges X64IsaLemmas X64CodeBuf X64EmitOps X64Emit X64Proofs
open TargetCfgSim CodeSep X64Rel X64SliceSim X64XmmProofs X64HostOracle
open X64StoreFault X64SlowSite X64OpSimMem X64SlowExec X64OpSimSlow
open X64Lazy (memLoadWidth)
open X64StoreFaultLayout X64CallKit X64ColdOoc
open X64DriverTotal X64CompiledHelpers
open Arm64SliceSim (wrote)

variable {a : X64Arch} {env : HostEnv} {C : Capacity} {L : HostLayout}
  {sys : SyscallHandler} {ir : PackedIrProg} {plan : MachPlan} {st : PackedIrState}
  {site : X64Site} {top off hd fault : Nat} {n : Int} {ms : X64Arch.MachineState}

/-- A reachable native caller and an in-bounds guest read suffice. There
is no assumption about a native successor, host choice, or receipt. -/
theorem first_placed (hsys : MemorySyscalls sys) (g : HostSide)
    {w : MemWidth} {dst : Fin 10} {src : Sbpf.Reg} {delta : Int16} {acct : Nat} {v : UInt64}
    {img : ByteArray} {target refOff : Nat} {bRef : CodeBuf} {ver : Version} {cfg : AgaveConfig}
    (version : ir.version = ver) (config : cfg = ir.cfg) (gap : cfg.enableStackFrameGaps = false)
    (label : LoadTargetAt ver.lowerRodataVaddr img target
      (rel32Disp (target + (extFastBytes false).length + (loadExtOff ver.lowerRodataVaddr + 485)) refOff))
    (inside : refOff < img.size)
    (hem : EmittedAt bRef (emitRet (emitX64InitRegionTables ver cfg bRef rdi
      frameOffRoWinTbl frameOffWrWinTbl rsi)) img refOff)
    (hop : ir.getSlot st.vm.pc = .ldx w dst.val.toUInt8 src delta)
    (hsrc : src.toNat < 11) (funded : ¬ st.vm.cu ≤ 0) (pc : st.vm.pc < ir.numSlots)
    (hot : st.coldMidBlock = false)
    (inv : MemInv ver cfg a.profile.feat env L site top st ms.1 (ReadMap C))
    (rel : X64Boundary ms.1 st (n+1))
    (start : X64At a.profile.feat env.code.base img off ms.1)
    (place : Placed env img off hd target fault
      w src (Int32.ofInt delta.toInt) (memLoadWidth w (hostReg dst) rax 0))
    (good : st.vm.mem.loadWithCfg ir.cfg w (st.vm.getReg src + sextInt64 delta.toInt) = some v)
    (valid : SkewReadTrace.Access.Valid ⟨acct, st.vm.getReg src + sextInt64 delta.toInt, w.bytes.toNat⟩ st.vm.mem)
    (shut : ∀ i, i < L.count → L.home i = .ext acct → (L.ext i).len = 0) :
    let x : SkewReadTrace.Access := ⟨acct, st.vm.getReg src + sextInt64 delta.toInt, w.bytes.toNat⟩
    let u := wrote st dst.val.toUInt8 v (st.vm.pc + 1)
    stepPackedIr ir sys st = .cont u ∧
    ∃ j t, L.home j = .ext acct ∧ SkewReadTrace.Run C st.vm.mem L [x] (L.openRow C j) [j] ∧
      (∃ k, 0 < k ∧ StepN (a.oracleMachine (full C ver a.profile env hsys)) k (ms,g) (t,g)) ∧
      (∃ k b c r, StepN a.machine k ms b ∧
        (probes C st.vm.mem ver a env hsys).callback L x j (b,g) (c,g) ∧ StepN a.machine r c t) ∧
      X64Boundary t.1 u n ∧
      X64At a.profile.feat env.code.base img
        (off + hd + 28 + (alu64ri32 .add rsp 8).length + (memLoadWidth w (hostReg dst) rax 0).length) t.1 ∧
      MemInv ver cfg a.profile.feat env (L.openRow C j) site top u t.1 (ReadMap C) ∧
      Keep [rax,rcx,hostReg dst] ms.1.cpu.gpr t.1.cpu.gpr ∧
      (∀ z, xmmLo t.1 z = xmmLo ms.1 z) ∧
      ∀ va len wr p, WinPtr L st.vm.mem va len wr p → WinPtr (L.openRow C j) u.vm.mem va len wr p := by
  subst ver
  have guest := guest_ldx (sys := sys) funded pc hot hop good
  refine ⟨guest, ?_⟩
  rw [← guestAddr_off] at good valid ⊢
  let x : SkewReadTrace.Access := ⟨acct, guestAddr st src (Int32.ofInt delta.toInt), w.bytes.toNat⟩
  obtain ⟨hi, hhi, room, below, align⟩ := inv.rsp
  obtain ⟨k0, ⟨s,pos⟩, before, A⟩ := X64Adequacy.X64Arch.of_execReach a
    (site_call (st := st) hsrc inv rel hhi room below start.1 start.2 place.len place.size
      place.tIn place.site) ms.2
  have r232 : 232 ≤ hi - 16 := by unfold helperRoom at room; omega
  obtain ⟨j, m, owner, h⟩ := first_label (x := x) (C := C) (ver := ir.version) (cfg := cfg) a hsys g pos
    A.loaded place.len place.size label inside hem r232 A.entry (callbackReady_of inv hhi room below align A)
    A.rip A.raxV A.mapped valid
    (closed_of_shut valid (X64StoreFaultGuest.regions_of_mapped A.mapped) A.mapped.ext_ok shut)
  obtain ⟨⟨k1, pos1, middle⟩, trace⟩ := h.steps valid
  have tr := h.translated valid gap (w := w) rfl
  have hv : st.vm.mem.loadWithCfg cfg w x.addr = some v := by rw [config]; exact good
  obtain ⟨ne, perm, value⟩ := tr.hit v hv
  obtain ⟨⟨kf, b, c, kr, front, cb, back⟩, ret, vec, map, tables, _, serv⟩ := h
  have B := back_of_returned (prof := a.profile) (HL' := L.openRow C j) inv room below place.len A ret rfl
    (serv (inv.serv.frame A.pkru A.frame.check (fun _ => rfl) rfl)) map tables
  obtain ⟨k2, m2, after, inv2, rel2, at2, ha, mem, pk, vec2, keep2⟩ :=
    X64Adequacy.X64Arch.of_execReach a (site_hit inv rel hhi room below place.site B ne) m.2
  have bytes := bytesAt_of_sliceAt_x64 at2.2 (x64BytesAt_split place.site.hit).2
  have tail := slot_load (sys := sys) (ir := ir) (n := n) (ms := m2) (o := 0) (disp := 0)
    inv2 rel2 at2 bytes (spanPerm_frame pk (fun _ _ _ _ => by rw [mem]) perm)
    (Nat.le_of_eq (Nat.zero_add _)) (by rw [ha, addr_add_zero, sext_i32_0]; exact BitVec.add_zero _)
    (by rw [addr_add_zero, mem]; exact value) guest
  obtain ⟨u,t,k3,step,_,_,_,_,last,lastRel,endAt,inv3,keep3,vec3⟩ := tail
  rw [guest] at step
  cases step
  let H := full C ir.version a.profile env hsys
  exact ⟨j,t,owner,trace,⟨k0+k1+(k2+k3),by omega,
    ((a.stepN_oracle_of_machine H g before).trans middle).trans
      (a.stepN_oracle_of_machine H g (after.trans last))⟩,
    ⟨k0+kf,b,c,kr+(k2+k3),before.trans front,cb,back.trans (after.trans last)⟩,
    lastRel,endAt,inv3,(keep_mem keep2 (by simp)).trans (keep_mem keep3 (by simp)),
    fun z => (xmmLo_of_vec (vec3.trans vec2) z).trans ((vec z).trans (xmmLo_of_vec A.vec z)),
    fun _ _ _ _ ptr => ptr.openRow C j⟩

/-- In the compiled program the driver supplies both helper placements
and the relocation between the two. -/
theorem first_slot (hsys : MemorySyscalls sys) (g : HostSide)
    {w : MemWidth} {dst : Fin 10} {src : Sbpf.Reg} {delta : Int16} {acct : Nat} {v : UInt64}
    (fits : DriverFits ir plan) (cfg : plan.cfg = ir.cfg)
    (gap : plan.cfg.enableStackFrameGaps = false)
    (hop : ir.getSlot st.vm.pc = .ldx w dst.val.toUInt8 src delta)
    (hsrc : src.toNat < 11) (funded : ¬ st.vm.cu ≤ 0) (pc : st.vm.pc < ir.numSlots)
    (hot : st.coldMidBlock = false)
    (inv : MemInv ir.version plan.cfg a.profile.feat env L site top st ms.1 (ReadMap C))
    (rel : X64Boundary ms.1 st (n+1))
    (start : X64At a.profile.feat env.code.base (compileX64 ir plan).code off ms.1)
    (place : Placed env (compileX64 ir plan).code off hd (finalAt ir plan (ir.numSlots+1)) fault
      w src (Int32.ofInt delta.toInt) (memLoadWidth w (hostReg dst) rax 0))
    (good : st.vm.mem.loadWithCfg ir.cfg w (st.vm.getReg src + sextInt64 delta.toInt) = some v)
    (valid : SkewReadTrace.Access.Valid ⟨acct, st.vm.getReg src + sextInt64 delta.toInt, w.bytes.toNat⟩ st.vm.mem)
    (shut : ∀ i, i < L.count → L.home i = .ext acct → (L.ext i).len = 0) :
    let x : SkewReadTrace.Access := ⟨acct, st.vm.getReg src + sextInt64 delta.toInt, w.bytes.toNat⟩
    let u := wrote st dst.val.toUInt8 v (st.vm.pc + 1)
    stepPackedIr ir sys st = .cont u ∧
    ∃ j t, L.home j = .ext acct ∧ SkewReadTrace.Run C st.vm.mem L [x] (L.openRow C j) [j] ∧
      (∃ k, 0 < k ∧ StepN (a.oracleMachine (full C ir.version a.profile env hsys)) k (ms,g) (t,g)) ∧
      (∃ k b c r, StepN a.machine k ms b ∧
        (probes C st.vm.mem ir.version a env hsys).callback L x j (b,g) (c,g) ∧ StepN a.machine r c t) ∧
      X64Boundary t.1 u n ∧
      X64At a.profile.feat env.code.base (compileX64 ir plan).code
        (off + hd + 28 + (alu64ri32 .add rsp 8).length + (memLoadWidth w (hostReg dst) rax 0).length) t.1 ∧
      MemInv ir.version plan.cfg a.profile.feat env (L.openRow C j) site top u t.1 (ReadMap C) ∧
      Keep [rax,rcx,hostReg dst] ms.1.cpu.gpr t.1.cpu.gpr ∧
      (∀ z, xmmLo t.1 z = xmmLo ms.1 z) ∧
      ∀ va len wr p, WinPtr L st.vm.mem va len wr p → WinPtr (L.openRow C j) u.vm.mem va len wr p := by
  have items := X64OpSimCall.Emits.at_label fits (compiled_translateLoad fits)
    (loadTarget_emits _ _ _ _ gap) fun opc t h => by
      simp only [loadItems, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
        Item.rel.injEq] at h
      rw [h.2]
      exact (X64OpSimCall.fixedId_lt fits (by decide)).2
  have hat := loadAt_of_items items
  have resolve : land ir plan (drvTargets ir (drvInp plan)).refreshWinTables =
      finalAt ir plan (ir.numSlots + 18) := land_fixed fits (k := 18) (by decide)
  rw [resolve] at hat
  exact first_placed (a := a) (ms := ms) (dst := dst) (delta := delta) (ver := ir.version) (ir := ir) (acct := acct) hsys g rfl cfg gap hat (compiled_refresh fits).inside
    (compiled_refresh_emitted fits) hop hsrc funded pc hot inv rel start place good valid shut

#trjitt_verify_axioms first_placed
#trjitt_verify_axioms first_slot
end Trjitt.Backend.X64ServingHost.LazyReader
