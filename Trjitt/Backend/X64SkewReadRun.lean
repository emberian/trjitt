-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.SkewReadNative
import Trjitt.Backend.SkewNative

/-! A first external read at the production translateLoad label. Split the
actual run into ISA steps, one call of the combined host, and ISA steps
through refresh, retry and return. This retains the physical row, including
the fact that previously cached window pointers remain valid. -/

namespace Trjitt.Backend.X64ServingHost.LazyReader
open ZellicX86 ZellicX86.Decode Sbpf Ir
open Tactics Tactics.ZellicX86Sim Tactics.FrameSpec
open Emit.X64Encoder Emit.X64Step Emit.X64Stepper Emit.MemAndCallSim
open X64IsaLemmas X64CodeBuf X64EmitOps X64Emit X64Proofs TargetCfgSim CodeSep
open X64HostOracle X64StoreFault X64StoreFaultLayout X64XmmProofs
open X64DriverTotal X64CallKit X64ColdOoc X64CompiledHelpers
open SkewReadTrace (Run)
open X64OpSimMem (WinPtr)
open X64SliceSim
open X64OpSimSlow (xmmLo_of_vec)

variable {a : X64Arch} {env : HostEnv} {ver : Version} {C : Capacity} {L : HostLayout}
  {m : GuestMem} {sys : SyscallHandler} {cfg : AgaveConfig} {s : State}
  {x : SkewReadTrace.Access} {j off hi top : Nat} {img : ByteArray} {g : HostSide}

/-- A real callback of the combined host keeps the spare memory that a
subsequent store may need. This uses the exact reply, not just flatPtr. -/
theorem read_spares {u t : State} {cu : BitVec 64}
    (entry : LoadFaultEntry ver a.profile.feat env L m x.addr x.width cu u (ReadMap C))
    (hsys : MemorySyscalls sys)
    (call : (full C ver a.profile env hsys).call u g t g)
    (req : Opens C L x.addr x.width j) (sp : L.Servable a.profile.feat env m u) :
    (L.openRow C j).Servable a.profile.feat env m t := by
  rcases (call.2.1 entry.kind).1 _ _ _ _ _ entry with ⟨i, o, eq⟩ | ⟨no, _⟩
  · have same := o.cand.unique req.cand
    subst i t
    have hq := (patched entry.mapped entry.env_ok req.cand.lt).1
    have sv : (L.openRow C j).Servable a.profile.feat env m u := by
      obtain ⟨space, use, sep⟩ := sp
      refine ⟨space, fun i hi hp => ?_, sep⟩
      obtain ⟨e1,e2,e3,e4,e5,e6,e7⟩ := use i hi hp
      exact ⟨e1,e2,e3,e4,e5,e6,fun _ h => e7 _ (HostLayout.openRow_owns h)⟩
    exact sv.frame rfl (done_same (env := env) (s := u) hq.same).check (fun _ => rfl) rfl
  · exact (no ⟨_, _, _, _, _, j, entry, req⟩).elim

/-- Evidence attached to one native translation. The two unhosted
subruns exclude additional callbacks. The row index refers to the input
table and the oracle cursor is the same on both sides of the call. -/
def First (a : X64Arch) (ver : Version) (cfg : AgaveConfig) (env : HostEnv)
    (C : Capacity) (hsys : MemorySyscalls sys) (g : HostSide) (L : HostLayout)
    (m : GuestMem) (x : SkewReadTrace.Access) (j hi top : Nat) (s t : X64Arch.MachineState) : Prop :=
  (∃ n u v k, StepN a.machine n s u ∧
    (probes C m ver a env hsys).callback L x j (u, g) (v, g) ∧ StepN a.machine k v t) ∧
  Returned a.profile.feat env hi top s.1 (t.1.cpu.gpr.get rax) t.1 ∧
  (∀ z : Fin 16, xmmLo t.1 z = xmmLo s.1 z) ∧
  GuestMapped ver a.profile.feat env (L.openRow C j) m t.1 (ReadMap C) ∧
  TablesHold ver cfg env top t.1.proc.mm.mem ∧
  LoadOut (L.openRow C j) m x.addr x.width (t.1.cpu.gpr.get rax) ∧
  (L.Servable a.profile.feat env m s.1 → (L.openRow C j).Servable a.profile.feat env m t.1)

theorem First.steps {hsys : MemorySyscalls sys} {u t : X64Arch.MachineState}
    (h : First a ver cfg env C hsys g L m x j hi top u t) (valid : x.Valid m) :
    (∃ k, 1 ≤ k ∧ StepN (a.oracleMachine (full C ver a.profile env hsys)) k (u,g) (t,g)) ∧
    Run C m L [x] (L.openRow C j) [j] := by
  obtain ⟨n, b, c, k, front, request, back⟩ := h.1
  obtain ⟨call, miss, o, _⟩ := (probes C m ver a env hsys).sound request valid
  let H := full C ver a.profile env hsys
  have f := a.stepN_oracle_of_machine H g front
  have b' := a.stepN_oracle_of_machine H g back
  exact ⟨⟨n+(k+1), by omega, f.trans (.succ (ms₁ := (c,g)) call b')⟩,
    .openOne miss o (o.hit _) (.done _)⟩

theorem First.translated {hsys : MemorySyscalls sys} {u t : X64Arch.MachineState}
    (h : First a ver cfg env C hsys g L m x j hi top u t)
    (valid : x.Valid m) (gap : cfg.enableStackFrameGaps = false)
    {w : MemWidth} (size : x.width = w.bytes.toNat) :
    LoadTranslated ver a.profile.feat cfg env (L.openRow C j) m w x.addr
      (t.1.cpu.gpr.get rax) t.1 (ReadMap C) := by
  obtain ⟨_, _, _, _, _, request, _⟩ := h.1
  have req := ((probes C m ver a env hsys).sound request valid).2.2.1
  refine loadTranslated_of_settled h.2.2.2.1 gap (fun _ => ?_) ?_
  · rw [← size]; exact not_loadNeedsHost_of_loadHit (req.hit m)
  · rw [← size]; exact h.2.2.2.2.2.1

/-- Enter after the fast prefix. The checked physical miss forces the host
request, even if the block's prepaid meter is negative. -/
theorem first_slow (a : X64Arch) (hsys : MemorySyscalls sys) (g : HostSide) (pos : Nat)
    {refOff q : Nat} {disp : Int32} {bRef : CodeBuf}
    (hload : CodeBuf.LoadedX64 a.profile.feat s env.code.base img)
    (hlen : img.size ≤ env.code.len)
    (hat : LoadHelperAt ver.lowerRodataVaddr img off disp)
    (hem : EmittedAt bRef (emitRet (emitX64InitRegionTables ver cfg bRef rdi
      frameOffRoWinTbl frameOffWrWinTbl rsi)) img refOff)
    (hdisp : Addr.add env.code.base (off + (loadExtOff ver.lowerRodataVaddr + 485)) +
      disp.toBitVec.signExtend 64 = Addr.add env.code.base refOff)
    (hE : Entry a.profile.feat env s (q+232) x.width)
    (hR : CallbackReady a.profile.feat env (q+232) top s)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = x.addr.toBitVec)
    (hm : GuestMapped ver a.profile.feat env L m s (ReadMap C))
    (valid : x.Valid m) (miss : ¬ L.LoadHit m x.addr x.width) :
    ∃ j t, L.home j = .ext x.account ∧ First a ver cfg env C hsys g L m x j (q+232) top (s,pos) t := by
  let H := full C ver a.profile env hsys
  let reader := probes C m ver a env hsys
  obtain ⟨j, req, home⟩ := valid.row hm.ext_ok.skew
  have need : LoadNeedsHost L m x.addr x.width :=
    hm.ext_ok.skew.lazy_miss (X64StoreFaultGuest.regions_of_mapped hm) valid.ok miss
  have hbelow := hR.below
  have hroom := hR.room
  have henv := hE.env
  have htop := hE.top
  have hstkT : ∀ b, StackBelow env (q + 136) b ∨ TableBytes env top b →
      env.stack.base.toNat ≤ b.toNat ∧ b.toNat < env.stack.base.toNat + env.stack.len := by
    intro b hb
    unfold StackBelow TableBytes at hb
    omega
  obtain ⟨n, ⟨u,p⟩, front, hF, hAt, hA⟩ := X64Adequacy.X64Arch.of_execReach a
    (lazy_to_callee (prof := a.profile) hE hR hrip hrax
      (loadHelperCode_of_at hload hlen hat) (lazyCode_of_at hload hlen hat) hm need) pos
  obtain ⟨t, g', call⟩ := H.returns (g := g) (.inl (.inr ⟨_, _, _, _, _, hF⟩))
  obtain ⟨hres, hg⟩ := H.load_sound call hF
  subst g'
  have request : reader.callback L x j ((u,p),g) ((t,p),g) :=
    ⟨req.cand, ⟨_, hF⟩, hAt, call, rfl⟩
  have hmt : GuestMapped ver a.profile.feat env (L.openRow C j) m t (ReadMap C) :=
    (reader.sound request valid).2.2.2
  have hV := H.sysv call
  have henvt := hV.env_ok hF.env_ok
  have hec := H.load_live call hF valid.ok
  have hkeep : RegsKept env s.proc.mm.mem t.proc.mm.mem :=
    (regsKept_of_read henv fun a h1 h2 => hA.frame.read a fun hb => by
      have hd := henv.ctx_stack
      unfold HostSpan.disjoint HostEnv.ctxSpan at hd
      unfold CallbackW StackBelow at hb
      dsimp only at hd
      omega).trans hres.regs
  obtain ⟨n4, ⟨u4,p4⟩, restore, hr, hpk4, hf4, hT4⟩ := X64Adequacy.X64Arch.of_execReach a
    (lazy_served (prof := a.profile) (cfg := cfg) hload hlen hat hem hdisp hE hR hrip hA hV henvt hres.cu hec) p
  have hm4 := mapped_of_stackFrame (prof := a.profile) (s' := u4) hmt henvt hpk4 hf4 hstkT
  have hE4 := hr.toResumed.entry hE hbelow hroom
  have hload4 := loaded_kept hload hlen hr.pkru hr.code
  obtain ⟨n5, ⟨u5,p5⟩, retry, res, hx, hout⟩ := X64Adequacy.X64Arch.of_execReach a
    (load_helper_quiet a.profile ver env (L.openRow C j) m u4 off (q+232) x.width x.addr hE4
      (hr.rip.trans hrip) (by rw [hr.gpr]; exact hrax) (loadHelperCode_of_at hload4 hlen hat)
      hm4 (not_loadNeedsHost_of_loadHit (req.hit m))) p4
  obtain ⟨hpk5,hchk5,_,hrd5⟩ := exit_frame hx
  have hm5 : GuestMapped ver a.profile.feat env (L.openRow C j) m u5 (ReadMap C) :=
    mapped_of_stackFrame (prof := a.profile) hm4 hE4.env hpk5
      (by obtain ⟨_, _, _, _, his, _, _, _, hfr⟩ := hx; rw [his.mem]; exact hfr)
      (fun b hb => by unfold StackBelow at hb; omega)
  have hT5 : TablesHold ver cfg env top u5.proc.mm.mem :=
    hT4.of_bytes hr.env_ok hroom hm4 hm5 rfl rfl fun b hb =>
      hrd5 b (by unfold StackBelow; unfold TableBytes at hb; omega)
  have hvec5 : u5.cpu.vec = u4.cpu.vec := by
    obtain ⟨_, _, _, _, his, _, _, _, _⟩ := hx
    exact his.vec
  have ret := hr.toResumed.returned hE hbelow hroom
    (hkeep.trans (regsKept_of_stack henvt fun a ha => hf4.read a fun hb => ha (hstkT a hb))) hx
  refine ⟨j, (u5,p5), home, ⟨n, (u,p), (t,p), n4+n5, front, request, restore.trans retry⟩,
    ?_, fun z => (show xmmLo u5 z = xmmLo u4 z by unfold xmmLo; rw [hvec5]).trans (hr.xmms z),
    hm5, hT5, ?_, fun sv => ?_⟩
  · rw [show (u5,p5).1.cpu.gpr.get rax = res from ret.rax]; exact ret
  · rw [show (u5,p5).1.cpu.gpr.get rax = res from ret.rax]; exact hout
  · have sp := read_spares (a := a) (x := x) hF hsys call req
      (sv.frame hA.pkru hA.frame.check (fun _ => rfl) rfl)
    exact (sp.frame hpk4 hf4.check (fun _ => rfl) rfl).frame hpk5 hchk5 (fun _ => rfl) rfl

#trjitt_verify_axioms read_spares
#trjitt_verify_axioms First.steps
#trjitt_verify_axioms First.translated
#trjitt_verify_axioms first_slow

/-- A physical miss even at a guessed or overlapping row. This follows
from zero visible lengths for all pieces of the requested account. -/
def Closed (L : HostLayout) (x : SkewReadTrace.Access) : Prop :=
  ∀ i, i < L.count → (L.ext i).vmAddr.toNat ≤ x.addr.toNat →
    SkewReadTrace.Short L x i

theorem closed_of_shut (valid : x.Valid m) (regions : Regions m) (map : ReadMap C L m)
    (shut : ∀ i, i < L.count → L.home i = .ext x.account → (L.ext i).len = 0) :
    Closed L x := by
  intro i hi lo
  have pos := valid.1
  unfold SkewReadTrace.Short
  apply Nat.lt_of_not_le
  intro bound
  have p := map.skew.piece i hi
  have own : L.home i = .ext x.account :=
    regions.unique (o := L.home i) (o' := .ext x.account) (map.skew.home i hi) ⟨valid.2.2.1, by simp, by simp⟩
      (b := x.addr.toNat) ⟨Nat.le_trans p.lo lo, by have := p.hi; omega⟩
      ⟨valid.2.2.2.1, by
        change _ < (m.extRegions[x.account]!).vaddr.toNat + (m.extRegions[x.account]!).data.size
        have := valid.2.2.2.2
        omega⟩
  rw [shut i hi own] at bound
  have z : (0 : BitVec 64).toNat = 0 := rfl
  omega

theorem first_label (a : X64Arch) (hsys : MemorySyscalls sys) (g : HostSide) (pos : Nat)
    {refOff : Nat} {bRef : CodeBuf}
    (hload : CodeBuf.LoadedX64 a.profile.feat s env.code.base img)
    (hlen : img.size ≤ env.code.len) (small : img.size < 2 ^ 31)
    (hat : LoadTargetAt ver.lowerRodataVaddr img off
      (rel32Disp (off + (extFastBytes false).length + (loadExtOff ver.lowerRodataVaddr + 485)) refOff))
    (inside : refOff < img.size)
    (hem : EmittedAt bRef (emitRet (emitX64InitRegionTables ver cfg bRef rdi
      frameOffRoWinTbl frameOffWrWinTbl rsi)) img refOff)
    (room : 232 ≤ hi)
    (hE : Entry a.profile.feat env s hi x.width)
    (hR : CallbackReady a.profile.feat env hi top s)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = x.addr.toBitVec)
    (hm : GuestMapped ver a.profile.feat env L m s (ReadMap C))
    (valid : x.Valid m) (closed : Closed L x) :
    ∃ j t, L.home j = .ext x.account ∧ First a ver cfg env C hsys g L m x j hi top (s,pos) t := by
  obtain ⟨q, rfl⟩ : ∃ q, hi = q + 232 := ⟨hi - 232, by omega⟩
  obtain ⟨j, o, _⟩ := valid.row hm.ext_ok.skew
  have miss := valid.miss (X64StoreFaultGuest.regions_of_mapped hm) o.cand
    (closed _ o.cand.lt o.cand.le)
  obtain ⟨n, ⟨u,p⟩, pre, ans⟩ := X64Adequacy.X64Arch.of_execReach a
    (load_prefix a.profile ver env L m s img off _ _ x.addr hload hlen hat.1 hE hrip hrax hm) pos
  rcases ans with ⟨_, _, _, _, _, i, lt, lo, fits, _⟩ | ⟨fall, entry, map, loaded, pk, chk⟩
  · exact (Nat.not_le_of_lt (closed i lt lo) fits).elim
  · have hb := hat.2.bound
    rw [loadHelperBytes_length] at hb
    obtain ⟨c, t, own, ⟨n1, b, v, n2, front, request, back⟩, ret, vec, mapped, tables, out, sv⟩ :=
      first_slow (s := u) (x := x) a hsys g p loaded hlen hat.2 hem
        (X64SlowExec.relDisp_add _ (by omega) (by omega)) entry
        (callbackReady_of_fall fall hE hR) fall.rip (by rw [fall.gpr]; exact hrax) map valid miss
    exact ⟨c, t, own, ⟨n+n1, b, v, n2, pre.trans front, request, back⟩,
      returned_of_fall fall hE ret, fun z => (vec z).trans (xmmLo_of_vec fall.vec z),
      mapped, tables, out, fun sp => sv (sp.frame pk chk (fun _ => rfl) rfl)⟩

/-- A first read in the compiled image. The code position is the
compiler's relocated translateLoad label, including the fast prefix. -/
theorem first_compiled {ir : PackedIrProg} {plan : MachPlan}
    (a : X64Arch) (hsys : MemorySyscalls sys) (g : HostSide) (pos : Nat)
    (fits : DriverFits ir plan) (gap : plan.cfg.enableStackFrameGaps = false)
    (hload : CodeBuf.LoadedX64 a.profile.feat s env.code.base (compileX64 ir plan).code)
    (hlen : (compileX64 ir plan).code.size ≤ env.code.len)
    (small : (compileX64 ir plan).code.size < 2 ^ 31)
    (room : 232 ≤ hi) (hE : Entry a.profile.feat env s hi x.width)
    (hR : CallbackReady a.profile.feat env hi top s)
    (hrip : s.cpu.rip = Addr.add env.code.base (finalAt ir plan (ir.numSlots + 1)))
    (hrax : s.cpu.gpr.get rax = x.addr.toBitVec)
    (hm : GuestMapped ir.version a.profile.feat env L m s (ReadMap C))
    (valid : x.Valid m)
    (shut : ∀ i, i < L.count → L.home i = .ext x.account → (L.ext i).len = 0) :
    ∃ j t, L.home j = .ext x.account ∧
      First a ir.version plan.cfg env C hsys g L m x j hi top (s,pos) t := by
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
  exact first_label a hsys g pos hload hlen small hat (compiled_refresh fits).inside
    (compiled_refresh_emitted fits) room hE hR hrip hrax hm valid
    (closed_of_shut valid (X64StoreFaultGuest.regions_of_mapped hm) hm.ext_ok shut)

#trjitt_verify_axioms closed_of_shut
#trjitt_verify_axioms first_label
#trjitt_verify_axioms first_compiled
end Trjitt.Backend.X64ServingHost.LazyReader
