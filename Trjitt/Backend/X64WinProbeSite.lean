import Trjitt.Backend.X64WinProbeLayout
import Trjitt.Backend.X64JumpRun

/-!
# The call of the shared window probe

`sim_probeSite`: the code `emitProbeSite` writes for a slice's second window, or for a first window
whose span the inline guard cannot encode. It reaches the end of the site with the window register at
the host pointer (`WinAt`), or the miss label. The block invariant, the guest registers, the meter and
the sibling window register survive both ways.

`sim_externalMiss`: a first window that missed its inline guard asks the ext-region stub and goes back into
the slice, or on to the slice's cold replay.
-/

namespace Trjitt.Backend.X64WinProbeSite

open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64BranchSites Trjitt.Backend.X64RunKit
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64OpSimMem Trjitt.Backend.X64OpSimWinGuard
open Trjitt.Backend.X64WinProbeLayout
open Trjitt.Backend.X64CallKit (Item)
open Trjitt.Backend.X64StoreFault (Is St Keep FastW fastW_above fastW_other MemFrame ActOk
  ResolvesAt ProbeEntry ProbeRet probe_run external_run MissCode envOk_of_frame mapped_of_frame loaded_of_frame StackBelow
  stackBelow_push TablesHold.of_bytes TrampOk.of_eq CodeK)

/-- What `emitProbeSite` appends, with `tid` the stub's id. -/
def probeSiteBuf (b : CodeBuf) (g : WindowGuardPlan) (spill : Bool) (tid deopt : UInt32) : CodeBuf :=
  let b := emitJccFixup (emitCallFixup (emitX64WinStart b (winHostReg g.winSlot) g.baseReg g.minOff)
    tid) .e deopt
  if spill then emitMovqXmmFromGpr b (winSpillXmm g.winSlot) (winHostReg g.winSlot) else b

theorem emitProbeSite_cb (es : EmitState) (g : WindowGuardPlan) (spill : Bool) (deopt : UInt32) :
    (emitProbeSite es g spill deopt).cb = probeSiteBuf es.cb g spill
      (es.stubFor (.window g.winSlot g.writable g.span)).2 deopt := by
  have hs : (es.stubFor (.window g.winSlot g.writable g.span)).1.cb = es.cb := by
    unfold EmitState.stubFor
    split <;> rfl
  unfold emitProbeSite probeSiteBuf
  generalize es.stubFor (.window g.winSlot g.writable g.span) = q at hs ⊢
  obtain ⟨⟨tk, b⟩, t⟩ := q
  have hs' : b = es.cb := hs
  subst hs'
  rfl

section Frame

variable {ver : Version} {cfg : AgaveConfig} {feat : Features} {env : HostEnv} {HL : HostLayout}
  {L : X64Site} {top hi : Nat} {st : PackedIrState} {s t : State}

/-- The window tables survive a run that writes only below them and the remembered ext index. -/
theorem tables_of_fastFrame {m : GuestMem} (henv : EnvOk feat env s) (hle : hi ≤ top)
    (htop : top + 272 ≤ env.stack.len) (hm : GuestMapped ver feat env HL m s)
    (hpk : t.cpu.pkru = s.cpu.pkru) (hf : MemFrame (FastW env hi) s.proc.mm.mem t.proc.mm.mem)
    (h : X64StoreFault.TablesHold ver cfg env top s.proc.mm.mem) :
    X64StoreFault.TablesHold ver cfg env top t.proc.mm.mem := by
  have hdis := henv.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hdis
  dsimp only at hdis
  refine TablesHold.of_bytes henv htop hm
    (mapped_of_frame hm henv (show hi ≤ env.stack.len by omega) hpk hf) rfl (fun a ha => ?_) h
  unfold X64StoreFault.TableBytes at ha
  refine hf.read a ?_
  unfold FastW StackBelow
  omega

/-- A window the host can point at does not wrap. -/
theorem winPtr_nowrap {m : GuestMem} {va span : Nat} {wr : Bool} {p : Addr}
    (hm : GuestMapped ver feat env HL m s) (h : WinPtr HL m va span wr p) : va + span ≤ 2 ^ 64 := by
  cases h with
  | flat rid lo hi _ _ =>
    by_cases hr : rid = .rodata
    · subst hr
      have h1 : m.rodata.vaddr.toNat + m.rodata.data.size ≤ 2 ^ 64 := hm.rodata_nowrap
      have h2 : (getRegion m .rodata) = m.rodata := rfl
      rw [h2] at lo hi
      omega
    · have h1 := hm.flat_size rid hr
      have h2 : (getRegion m rid).vaddr.toNat ≤ 4 * 2 ^ 32 := by
        rw [hm.flat_vaddr rid hr]; cases rid <;> decide
      omega
  | ext i hi lo hb _ _ =>
    have h1 := hm.ext_nowrap i hi
    have h2 := (hm.ext_rel i hi).len_le
    have h3 := X64StoreFault.ext_vm hm hi
    omega

/-- A run that writes only below `rsp` and the remembered ext index keeps the block invariant. -/
theorem memInv_of_fastFrame (hI : MemInv ver cfg feat env HL L top st s)
    (hhi : s.cpu.gpr.get rsp = Addr.add env.stack.base hi) (hle : hi ≤ top)
    (hrsp : t.cpu.gpr.get rsp = s.cpu.gpr.get rsp) (hrbp : t.cpu.gpr.get rbp = s.cpu.gpr.get rbp)
    (hac : t.cpu.rflags.ac = false) (hdf : t.cpu.rflags.df = false) (hss : t.thread.shstk = none)
    (hpk : t.cpu.pkru = s.cpu.pkru) (hf : MemFrame (FastW env hi) s.proc.mm.mem t.proc.mm.mem) :
    MemInv ver cfg feat env HL L top st t := by
  have henv := hI.env_ok
  have htop := hI.topIn
  have hcs := henv.stack_canon
  have hdis := henv.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hdis
  dsimp only at hdis
  have hm := mapped_of_frame hI.mapped henv (show hi ≤ env.stack.len by omega) hpk hf
  have hout : ∀ a : Addr, env.stack.base.toNat + hi ≤ a.toNat →
      a.toNat < env.stack.base.toNat + top + 272 → ¬ FastW env hi a := by
    intro a h1 h2
    unfold FastW StackBelow
    omega
  refine hI.rebuild hrsp hrbp hac hdf hss (envOk_of_frame henv hpk hf) rfl rfl (fun a h1 h2 _ => ?_)
    (spanPerm_frame hpk hf.check hI.codeR) (fun _ => ⟨rfl, rfl⟩) hI.flat (hI.serv.frame hpk hf.check (fun _ => rfl) rfl) hm ?_ ?_
  · rw [hhi, span_add_toNat hcs (by omega)] at h1
    exact hf.read a (hout a h1 (by omega))
  · exact tables_of_fastFrame henv hle htop hI.mapped hpk hf hI.tables
  · refine TrampOk.of_eq (hf.rd64 fun i hi' => ?_) hI.tramp
    have hc := span_add_toNat (sp := env.ctxSpan) henv.ctx_canon (i := 0xB0 + i)
      (by show 0xB0 + i ≤ 0x918; omega)
    have e : (Addr.add env.ctx (0xB0 + i)).toNat = env.ctx.toNat + (0xB0 + i) := hc
    show ¬ FastW env hi (Addr.add (Addr.add env.ctx 0xB0) i)
    rw [addr_add_add]
    unfold FastW StackBelow
    omega

end Frame

section Site

variable {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {HL : HostLayout} {L : X64Site}
  {top : Nat} {st : PackedIrState} {a : X64Arch} {ms : X64Arch.MachineState} {b bs cb : CodeBuf}
  {offs : Array UInt32} {ptid tid deopt miss res : UInt32} {n : Nat} {g : WindowGuardPlan}
  {spill : Bool}

/-- The stub `tid` names is the probe of `g`, emitted at `bs`, and its resolver is at `res`. -/
structure ProbeBound (prof : Profile) (ver : Version) (env : HostEnv) (cb bs : CodeBuf)
    (offs : Array UInt32) (ptid tid miss res : UInt32) (g : WindowGuardPlan) : Prop where
  ext   : X64Ext (probeStub bs (winHostReg g.winSlot) (sib g.winSlot) (tblOf g.writable) g.span miss
            res) cb
  wf    : CodeBufFixupsWf bs
  tidLt : tid.toNat < offs.size
  tidAt : offs[tid.toNat]!.toNat = bs.bytes.size
  tidIn : x64RemapOff cb offs offs[tid.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size
  misLt : miss.toNat < offs.size
  misAt : offs[miss.toNat]!.toNat = (probeHead bs (winHostReg g.winSlot) (sib g.winSlot)
            (tblOf g.writable) g.span miss).bytes.size
  resLt : res.toNat < offs.size
  resLe : offs[res.toNat]!.toNat ≤ cb.bytes.size
  resIn : x64RemapOff cb offs offs[res.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size
  code  : ResolvesAt prof ver env (finalizeX64CodeBuf cb offs ptid).1
            (x64RemapOff cb offs offs[res.toNat]!.toNat) g.writable

theorem chunkCode_imp {P Q : Nat → List Byte → Prop} {D M : Nat} (hi : ∀ k bs, P k bs → Q k bs) :
    ∀ (cs : List Int32) (C : Nat), X64StoreFault.ChunkCode P D M cs C →
      X64StoreFault.ChunkCode Q D M cs C
  | [], _, h => h
  | _ :: cs, _, ⟨h1, E, h2, h3⟩ => ⟨hi _ _ h1, E, h2.imp hi, chunkCode_imp hi cs E h3⟩

theorem missCode_imp {P Q : Nat → List Byte → Prop} {w o : X64Reg} {span : UInt32} {T M : Nat}
    (hi : ∀ k bs, P k bs → Q k bs) (c : MissCode P w o span T M) : MissCode Q w o span T M where
  marg := hi _ _ c.marg
  mspan := hi _ _ c.mspan
  mcall := c.mcall.imp fun _ h => ⟨hi _ _ h.1, h.2⟩
  mpop := hi _ _ c.mpop
  mres := hi _ _ c.mres
  mtest := hi _ _ c.mtest
  mret := hi _ _ c.mret

theorem lookCode_imp {P Q : Nat → List Byte → Prop} {w o : X64Reg} {d : Int32} {span : UInt32}
    {A B D F M : Nat} (hi : ∀ k bs, P k bs → Q k bs)
    (c : X64StoreFault.LookCode P w o d span A B D F M) :
    X64StoreFault.LookCode Q w o d span A B D F M where
  push := hi _ _ c.push
  mov := hi _ _ c.mov
  shr := hi _ _ c.shr
  cmpT := hi _ _ c.cmpT
  ja1 := c.ja1.imp hi
  shl := hi _ _ c.shl
  ent := hi _ _ c.ent
  len := hi _ _ c.len
  chunk := chunkCode_imp hi _ _ c.chunk
  cmpL := hi _ _ c.cmpL
  ja2 := c.ja2.imp hi
  adj := hi _ _ c.adj
  hpop := hi _ _ c.hpop

theorem probeCode_imp {P Q : Nat → List Byte → Prop} {w o : X64Reg} {d : Int32} {span : UInt32}
    {T A B D F M : Nat} (hi : ∀ k bs, P k bs → Q k bs)
    (c : X64StoreFault.ProbeCode P w o d span T A B D F M) :
    X64StoreFault.ProbeCode Q w o d span T A B D F M where
  look := lookCode_imp hi c.look
  htest := hi _ _ c.htest
  hret := hi _ _ c.hret
  miss := missCode_imp hi c.miss

theorem codeK_at {feat : Features} {s : State} {hp k : Nat} {img : ByteArray} {bs : List Byte}
    (henv : EnvOk feat env s) (hhp : hp ≤ env.stack.len)
    (hload : CodeBuf.LoadedX64 feat s env.code.base img) (hlen : img.size ≤ env.code.len)
    (h : X64BytesAt img k (bs.map byteToU8)) :
    CodeK feat ⟨s, FastW env hp, env.stack⟩ (Addr.add env.code.base k) bs := by
  refine ⟨bytesAt_of_sliceAt_x64 hload h, ?_⟩
  have h1 := h.1
  rw [List.length_map] at h1
  exact fastW_other henv.code_canon (HostSpan.disjoint_symm henv.stack_code)
    (HostSpan.disjoint_symm henv.ctx_code) hhp (by omega)

/-- The code at image offset `T`, called with a window's guest address in `w`, returns its host pointer
    or 0 there with `ZF` telling which, and keeps the sibling. -/
def StubAt (prof : Profile) (ver : Version) (cfg : AgaveConfig) (env : HostEnv) (img : ByteArray) (T : Nat)
    (w : X64Reg) (span : Nat) (wr : Bool) : Prop :=
  ∀ (HL : HostLayout) (m : GuestMem) (s : State) (hp top : Nat) (va : UInt64),
    ProbeEntry ver cfg prof.feat env HL m s hp top → CodeBuf.LoadedX64 prof.feat s env.code.base img →
    s.cpu.rip = Addr.add env.code.base T → s.cpu.gpr.get w = va.toBitVec →
    ExecReach prof s (fun s' => ∃ res, ProbeRet env hp w s res s' ∧
      (res ≠ 0 → WinPtr HL m va.toNat span wr res))

/-- **The call of a shared stub** from a block, to the stub's first instruction. `hi` is where the block's
    `rsp` stands in the native stack. -/
theorem enter_stub {m1 : X64Arch.MachineState} {c1 c2 : CodeBuf}
    (hI1 : MemInv ver cfg a.profile.feat env HL L top st m1.1) (hrel : X64Boundary m1.1 st n)
    (ec : X64OpSimCall.Emits c1 c2 [.rel [0xE8#8] tid]) (w1 : CodeBufFixupsWf c1)
    (wf : X64RelaxFixupsWf cb) (hsize : cb.bytes.size < 2 ^ 31) (y2 : X64Ext c2 cb)
    (himg : (finalizeX64CodeBuf cb offs ptid).1.size ≤ env.code.len)
    (hc2in : x64RemapOff cb offs c2.bytes.size < (finalizeX64CodeBuf cb offs ptid).1.size)
    (hid : tid.toNat < offs.size) (hbsLe : offs[tid.toNat]!.toNat ≤ cb.bytes.size)
    (hin : x64RemapOff cb offs offs[tid.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs c1.bytes.size) m1.1) :
    ∃ (hi : Nat) (m2 : X64Arch.MachineState), StepN a.machine 1 m1 m2 ∧
      m1.1.cpu.gpr.get rsp = Addr.add env.stack.base hi ∧ helperRoom ≤ hi ∧ hi ≤ top ∧
      (env.stack.base.toNat + hi) % 16 = 0 ∧
      ProbeEntry ver cfg a.profile.feat env HL st.vm.mem m2.1 (hi - 8) top ∧
      CodeBuf.LoadedX64 a.profile.feat m2.1 env.code.base (finalizeX64CodeBuf cb offs ptid).1 ∧
      m2.1.cpu.rip = Addr.add env.code.base (x64RemapOff cb offs offs[tid.toNat]!.toNat) ∧
      m2.1.cpu.gpr = m1.1.cpu.gpr.set rsp (Addr.add env.stack.base (hi - 8)) ∧
      m2.1.cpu.vec = m1.1.cpu.vec ∧ m2.1.cpu.pkru = m1.1.cpu.pkru ∧
      m2.1.cpu.rflags.df = m1.1.cpu.rflags.df ∧
      MemFrame (FastW env hi) m1.1.proc.mm.mem m2.1.proc.mm.mem ∧
      rd64 m2.1.proc.mm.mem (Addr.add env.stack.base (hi - 8)) =
        Addr.add env.code.base (x64RemapOff cb offs c2.bytes.size) := by
  have hl1 := hat.2
  have hp1 := hI1.inv.proc
  obtain ⟨hi, hhi, hroom, hle, hal⟩ := hI1.rsp
  have henv := hI1.env_ok
  have htop := hI1.topIn
  have hroom' := hroom
  unfold helperRoom at hroom
  -- the call
  obtain ⟨icall, ocall⟩ := seg (offs := offs) (ptid := ptid) ec w1 wf y2 (fun opc t h => by
    simp only [List.mem_singleton, Item.rel.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨hid, hbsLe⟩)
  have ocall' : x64RemapOff cb offs c2.bytes.size = x64RemapOff cb offs c1.bytes.size + 5 := ocall
  have small : ∀ x, x64RemapOff cb offs x ≤ x := fun x => x64RemapOff_le_self _ _ _
  have hTid : Addr.canonical a.profile.feat.la57 (Addr.add env.code.base
      (x64RemapOff cb offs offs[tid.toNat]!.toNat)) = true := (hl1 _ hin).1
  have hX : ActOk a.profile.feat ⟨m1.1, FastW env hi, env.stack⟩ :=
    ⟨henv.stack_canon, henv.stack_read, henv.stack_write⟩
  have hs0 : X64StoreFault.Run ⟨m1.1, FastW env hi, env.stack⟩ m1.1
      ⟨Addr.add env.code.base (x64RemapOff cb offs c1.bytes.size), m1.1.cpu.gpr, m1.1.proc.mm.mem,
        m1.1.cpu.vec, m1.1.cpu.rflags.cf, m1.1.cpu.rflags.zf⟩ (hi - 8 + 8) [] := by
    refine ⟨⟨hat.1, rfl, rfl, rfl, rfl, rfl, hrel.1.1, hp1.ac, rfl, rfl, hp1.shstk⟩,
      MemFrame.refl henv.noalias, ?_, by show hi - 8 + 8 + 8 * 0 ≤ env.stack.len; omega,
      fun i hi' => absurd hi' (by simp)⟩
    rw [show hi - 8 + 8 = hi by omega]; exact hhi
  have hTlt : x64RemapOff cb offs offs[tid.toNat]!.toNat < 2 ^ 31 := by
    have h1 := small offs[tid.toNat]!.toNat
    omega
  obtain ⟨m2, run2, h2⟩ := a.of_execSteps (X64StoreFault.Run.call hX hs0 _ _
    (codeK_at henv (by omega) hl1 himg icall.1) (fun i hi' => Or.inl (stackBelow_push henv (by omega)
      (by omega) i hi')) (rel32_target_exact _ _ _ (by
        have := small c2.bytes.size
        have := y2.bytes.1
        show x64RemapOff cb offs c1.bytes.size + 5 < 2 ^ 31
        omega) hTlt) hTid) m1.2
  rw [show x64RemapOff cb offs c1.bytes.size + 5 = x64RemapOff cb offs c2.bytes.size from ocall'.symm] at h2
  have hf2 : MemFrame (FastW env hi) m1.1.proc.mm.mem m2.1.proc.mm.mem := by rw [h2.is.mem]; exact h2.frame
  have hkw : ∀ q, hi ≤ q → q + 8 ≤ env.stack.len →
      rd64 m2.1.proc.mm.mem (Addr.add env.stack.base q) =
        rd64 m1.1.proc.mm.mem (Addr.add env.stack.base q) :=
    fun q h1 h2 => hf2.rd64 (fastW_above henv h1 h2)
  have hret : rd64 m2.1.proc.mm.mem (Addr.add env.stack.base (hi - 8)) =
      Addr.add env.code.base (x64RemapOff cb offs c2.bytes.size) := by
    rw [h2.is.mem]; exact h2.words 0 (by simp)
  have hE2 : ProbeEntry ver cfg a.profile.feat env HL st.vm.mem m2.1 (hi - 8) top :=
    { tf := h2.is.tf
      ac := h2.is.ac
      df := h2.is.df.trans hI1.df
      shstk := h2.is.shstk
      rsp := by rw [h2.is.gpr]; exact h2.sp
      room := by omega
      below := by omega
      topIn := htop
      ctx := by
        rw [show hi - 8 + 16 = hi + 8 by omega, hkw _ (by omega) (by omega), ← addr_add_add, ← hhi, hI1.ctx]
        exact hI1.inv.header.ctx
      entry := by
        rw [show hi - 8 + 56 = hi + 48 by omega, hkw _ (by omega) (by omega), ← addr_add_add, ← hhi,
          ← hI1.entry]
        exact hI1.inv.header.entry
      ret := by rw [hret]; exact (hl1 _ hc2in).1
      env_ok := envOk_of_frame henv h2.is.pkru hf2
      mapped := mapped_of_frame hI1.mapped henv (by omega) h2.is.pkru hf2
      tables := tables_of_fastFrame henv hle htop hI1.mapped h2.is.pkru hf2 hI1.tables }
  exact ⟨hi, m2, run2, hhi, hroom', hle, hal, hE2, loaded_of_frame henv (by omega) himg h2.is.pkru hf2 hl1,
    h2.is.rip, h2.is.gpr, h2.is.vec, h2.is.pkru, h2.is.df, hf2, hret⟩

/-- **The call of a window stub** from a block, to the instruction after it. -/
theorem call_stub {m1 : X64Arch.MachineState} {c1 c2 : CodeBuf} {w : X64Reg} {span : Nat} {wr : Bool}
    {va : UInt64} (hwin : w = rdx ∨ w = rcx)
    (hI1 : MemInv ver cfg a.profile.feat env HL L top st m1.1) (hrel : X64Boundary m1.1 st n)
    (ec : X64OpSimCall.Emits c1 c2 [.rel [0xE8#8] tid]) (w1 : CodeBufFixupsWf c1)
    (wf : X64RelaxFixupsWf cb) (hsize : cb.bytes.size < 2 ^ 31) (y2 : X64Ext c2 cb)
    (himg : (finalizeX64CodeBuf cb offs ptid).1.size ≤ env.code.len)
    (hc2in : x64RemapOff cb offs c2.bytes.size < (finalizeX64CodeBuf cb offs ptid).1.size)
    (hid : tid.toNat < offs.size) (hbsLe : offs[tid.toNat]!.toNat ≤ cb.bytes.size)
    (hin : x64RemapOff cb offs offs[tid.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size)
    (hS : StubAt a.profile ver cfg env (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs offs[tid.toNat]!.toNat) w span wr)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs c1.bytes.size) m1.1) (hva : m1.1.cpu.gpr.get w = va.toBitVec) :
    ∃ (k : Nat) (m3 : X64Arch.MachineState) (res' : BitVec 64), StepN a.machine k m1 m3 ∧
      MemInv ver cfg a.profile.feat env HL L top st m3.1 ∧ X64Boundary m3.1 st n ∧
      X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs ptid).1
        (x64RemapOff cb offs c2.bytes.size) m3.1 ∧
      Keep [rax, w] m1.1.cpu.gpr m3.1.cpu.gpr ∧ m3.1.cpu.vec = m1.1.cpu.vec ∧
      m3.1.cpu.gpr.get w = res' ∧ m3.1.cpu.rflags.zf = (res' == 0) ∧
      (res' ≠ 0 → WinPtr HL st.vm.mem va.toNat span wr res') := by
  have wsp : w ≠ rsp := by rcases hwin with rfl | rfl <;> decide
  have wb : w ≠ rbp := by rcases hwin with rfl | rfl <;> decide
  have wc : w ≠ x64Cu := by rcases hwin with rfl | rfl <;> decide
  have wg : ∀ i : Fin 10, w ≠ hostReg i := by rcases hwin with rfl | rfl <;> decide
  have hl1 := hat.2
  have hp1 := hI1.inv.proc
  have henv := hI1.env_ok
  have htop := hI1.topIn
  obtain ⟨hi, m2, run2, hhi, hroom, hle, -, hE2, hl2, hrip2, hg2, hv2, hpk2, hdf2, hf2, hret⟩ :=
    enter_stub hI1 hrel ec w1 wf hsize y2 himg hc2in hid hbsLe hin hat
  unfold helperRoom at hroom
  -- the stub
  have hw2 : m2.1.cpu.gpr.get w = va.toBitVec := by
    rw [hg2]
    refine (gprs_get_set_ne _ (Ne.symm wsp) _).trans ?_
    exact hva
  obtain ⟨k3, m3, run3, res', ⟨g3, mem3, cf3, his, hgw, hgsp, hgk, hgf⟩, hwin⟩ :=
    X64Adequacy.X64Arch.of_execReach a (hS HL st.vm.mem m2.1 (hi - 8) top va hE2 hl2 hrip2 hw2) m2.2
  rw [hret, hv2, hpk2, hdf2] at his
  have hf3 : MemFrame (FastW env hi) m1.1.proc.mm.mem m3.1.proc.mm.mem := by
    rw [his.mem]
    exact hf2.trans (hgf.mono (X64StoreFault.fastW_mono (by omega)))
  have hr3 : ∀ r, r ≠ rax → r ≠ w → m3.1.cpu.gpr.get r = m1.1.cpu.gpr.get r := fun r n1 n2 => by
    rw [his.gpr]
    by_cases hs : r = rsp
    · subst hs
      refine hgsp.trans ?_
      rw [hhi, show hi - 8 + 8 = hi by omega]
    · refine (hgk r (by simp [n1, n2, hs])).trans ?_
      rw [hg2]; exact gprs_get_set_ne _ (Ne.symm hs) _
  have hI3 := memInv_of_fastFrame hI1 hhi hle (hr3 _ (by decide) (Ne.symm wsp))
    (hr3 _ (by decide) (Ne.symm wb)) his.ac (his.df.trans hI1.df) his.shstk his.pkru hf3
  have hl3 := loaded_of_frame henv (by omega) himg his.pkru hf3 hl1
  refine ⟨_, m3, res', run2.trans run3, hI3, ⟨⟨his.tf, hrel.1.2.1, fun i => ?_⟩, ?_⟩, ⟨his.rip, hl3⟩,
    fun r hr => ?_, his.vec, by rw [his.gpr]; exact hgw, his.zf, hwin⟩
  · rw [hr3 _ (hostReg_ne_rax i) (Ne.symm (wg i))]; exact hrel.1.2.2 i
  · rw [hr3 _ (by decide) (Ne.symm wc)]; exact hrel.2
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact hr3 r hr.1 hr.2

/-- The probe stub of a guard, where `ProbeBound` puts it. -/
theorem ProbeBound.stub {prof : Profile} (hP : ProbeBound prof ver env cb bs offs ptid tid miss res g)
    (hslot : g.winSlot = 0 ∨ g.winSlot = 1) (h0 : 0 < g.span.toNat) (wf : X64RelaxFixupsWf cb)
    (hsize : cb.bytes.size < 2 ^ 31) (hlen : (finalizeX64CodeBuf cb offs ptid).1.size ≤ env.code.len) :
    StubAt prof ver cfg env (finalizeX64CodeBuf cb offs ptid).1 (x64RemapOff cb offs offs[tid.toNat]!.toNat)
      (winHostReg g.winSlot) g.span.toNat g.writable := by
  intro HL m s hp top va hE hl hrip hw
  have hle : hp ≤ env.stack.len := by have := hE.below; have := hE.topIn; omega
  obtain ⟨B, D, F, C⟩ := probeCode_final (offs := offs) (ptid := ptid) hP.wf wf hsize hP.ext hP.misLt
    hP.misAt hP.resLt hP.resLe
  exact probe_run (pair_slot hslot) rfl hE h0 hlen hl
    (probeCode_imp (fun k bs h => codeK_at hE.env_ok hle hl hlen h) C) hP.code
    (hl _ hP.resIn).1 (by rw [← hP.tidAt]; exact hrip) hw

theorem ProbeBound.tidLe {prof : Profile} (hP : ProbeBound prof ver env cb bs offs ptid tid miss res g) :
    offs[tid.toNat]!.toNat ≤ cb.bytes.size := by
  have h2 : X64DriverWalk.Grew bs (probeStub bs (winHostReg g.winSlot) (sib g.winSlot) (tblOf g.writable)
      g.span miss res) := by
    unfold probeStub missPart probeHead hitPart lookStub foundPart rowPart tagPart; infer_instance
  have h3 := h2.le
  have h4 := hP.ext.bytes.1
  rw [hP.tidAt]
  omega

/-- A `jcc rel32` ends inside the image. -/
theorem jccFixup_in {b : CodeBuf} {cc : X64Cond} {t : UInt32} (hw : CodeBufFixupsWf b)
    (wf : X64RelaxFixupsWf cb) (ext : X64Ext (emitJccFixup b cc t) cb) (hid : t.toNat < offs.size)
    (hb : offs[t.toNat]!.toNat ≤ cb.bytes.size) :
    x64RemapOff cb offs b.bytes.size < (finalizeX64CodeBuf cb offs ptid).1.size := by
  obtain ⟨hJ, -⟩ := lay_jcc offs ptid hw wf ext hid hb
  rcases hJ with ⟨-, -, -, hb⟩ | ⟨-, hb⟩ <;>
    · have h1 := hb.1
      rw [List.length_map] at h1
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) h1

theorem sim_probeSite (hslot : g.winSlot = 0 ∨ g.winSlot = 1) (hr : g.baseReg.toNat < 11)
    (h0 : 0 < g.span.toNat)
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1) (hrel : X64Boundary ms.1 st n)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (hsize : cb.bytes.size < 2 ^ 31)
    (hlen : (finalizeX64CodeBuf cb offs ptid).1.size ≤ env.code.len)
    (ext : X64Ext (probeSiteBuf b g spill tid deopt) cb)
    (hP : ProbeBound a.profile ver env cb bs offs ptid tid miss res g)
    (hid : deopt.toNat < offs.size) (hbound : offs[deopt.toNat]!.toNat ≤ cb.bytes.size)
    (hin : x64RemapOff cb offs offs[deopt.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN a.machine k ms mt ∧
      MemInv ver cfg a.profile.feat env HL L top st mt.1 ∧ X64Boundary mt.1 st n ∧
      Keep [rax, winHostReg g.winSlot] ms.1.cpu.gpr mt.1.cpu.gpr ∧
      (∀ y, (spill = true → y ≠ mirror g.winSlot) → xmmLo mt.1 y = xmmLo ms.1 y) ∧
      ((X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs ptid).1
          (x64RemapOff cb offs (probeSiteBuf b g spill tid deopt).bytes.size) mt.1 ∧
        WinAt HL st mt.1 (winHostReg g.winSlot) g.baseReg g.minOff.toInt g.span.toNat g.writable ∧
        (spill = true →
          mt.1.cpu.gpr.get (winHostReg g.winSlot) = xmmLo mt.1 (mirror g.winSlot))) ∨
       X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs ptid).1
          (x64RemapOff cb offs offs[deopt.toNat]!.toNat) mt.1) := by
  obtain ⟨wa, wsp, wb, wc, -, -, -, -, -, wg, -⟩ := (pair_slot hslot).ne
  have hsz := ext.bytes.1
  have h32 := wf.sizeLt
  unfold probeSiteBuf at ext hsz ⊢
  dsimp only at ext hsz ⊢
  generalize hwe : winHostReg g.winSlot = w at *
  generalize hva : st.vm.getReg g.baseReg + sextInt64 g.minOff.toInt = va
  -- the buffers of the site
  generalize hc1 : emitX64WinStart b w g.baseReg g.minOff = c1 at ext hsz ⊢
  generalize hc2 : emitCallFixup c1 tid = c2 at ext hsz ⊢
  generalize hc3 : emitJccFixup c2 .e deopt = c3 at ext hsz ⊢
  have g1 : X64DriverWalk.Grew b c1 := by rw [← hc1]; infer_instance
  have g2 : X64DriverWalk.Grew c1 c2 := by rw [← hc2]; infer_instance
  have g3 : X64DriverWalk.Grew c2 c3 := by rw [← hc3]; infer_instance
  have g4 : X64DriverWalk.Grew c3 (if spill = true then emitMovqXmmFromGpr c3 (winSpillXmm g.winSlot) w
      else c3) := by split <;> infer_instance
  have l1 := g1.le; have l2 := g2.le; have l3 := g3.le; have l4 := g4.le
  have w1 := (g1.ext (by omega) hw).2
  obtain ⟨x2, w2⟩ := g2.ext (by omega) w1
  obtain ⟨x3, w3⟩ := g3.ext (by omega) w2
  obtain ⟨x4, -⟩ := g4.ext (by omega) w3
  have y3 := x4.trans ext
  have y2 := x3.trans y3
  have y1 := x2.trans y2
  -- the window's guest address
  have hp0 := hI.inv.proc
  obtain ⟨k0, r0, -⟩ := go_winStart (tid := ptid) (w := w) (mo := g.minOff) hI hrel.1 hr hw wf
    (by rw [hc1]; exact y1) hat.2 (Go.start hrel.1.1 hp0.ac hp0.shstk hat.1)
  rw [hva, hc1] at r0
  obtain ⟨m1, run1, cf1, zf1, h1⟩ := a.of_execSteps r0 ms.2
  have hk1 : ∀ r, r ≠ w → m1.1.cpu.gpr.get r = ms.1.cpu.gpr.get r := fun r hr' => by
    rw [h1.gpr]; exact gprs_get_set_ne _ (Ne.symm hr') _
  have hI1 : MemInv ver cfg a.profile.feat env HL L top st m1.1 :=
    hI.sameMem h1.mem h1.pkru (hk1 _ (Ne.symm wsp)) (hk1 _ (Ne.symm wb)) h1.ac (h1.df.trans hI.df)
      h1.shstk rfl rfl rfl
  have hl1 := loadedX64_of_same_mem_pkru hat.2 h1.mem h1.pkru
  have ec : X64OpSimCall.Emits c1 c2 [.rel [0xE8#8] tid] := by
    rw [← hc2]; exact X64OpSimCall.Emits.via rfl
  have hwin : w = rdx ∨ w = rcx := by
    rw [← hwe]; rcases hslot with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hrel1 : X64Boundary m1.1 st n :=
    ⟨⟨h1.tf, hrel.1.2.1, fun i => by rw [hk1 _ (Ne.symm (wg i))]; exact hrel.1.2.2 i⟩,
      by rw [hk1 _ (Ne.symm wc)]; exact hrel.2⟩
  have hS := hP.stub (cfg := cfg) hslot h0 wf hsize hlen
  rw [hwe] at hS
  obtain ⟨k3, m3, res', run3, hI3, hrel3, hat3, hk3, hv3, hgw, hzf, hwin'⟩ := call_stub (va := va) hwin hI1 hrel1 ec w1
    wf hsize y2 hlen (jccFixup_in w2 wf (by rw [hc3]; exact y3) hid hbound) hP.tidLt hP.tidLe hP.tidIn hS
    ⟨h1.rip, hl1⟩ (by rw [h1.gpr]; exact gprs_get_set_self _ _ _)
  have hp3 := hI3.inv.proc
  have hl3 := hat3.2
  have hall : ∀ r, r ≠ rax → r ≠ w → m3.1.cpu.gpr.get r = ms.1.cpu.gpr.get r :=
    fun r n1 n2 => (hk3 r (by simp [n1, n2])).trans (hk1 r n2)
  have hvec3 : m3.1.cpu.vec = ms.1.cpu.vec := hv3.trans h1.vec
  -- the test
  have rj := X64OpSimWinMacro.jeFixup_run (z := res' == 0) hrel3.1.1 hzf hat3.1 hl3 w2 wf
    (by rw [hc3]; exact y3) hsize hid hbound hin
  rw [hc3] at rj
  obtain ⟨m4, run4, h4⟩ := a.of_execSteps rj m3.2
  have hI4 : MemInv ver cfg a.profile.feat env HL L top st m4.1 :=
    hI3.sameMem (by rw [h4.proc_eq]) h4.pkru_eq (by rw [h4.gprs_eq]) (by rw [h4.gprs_eq])
      (h4.ac_eq.trans hp3.ac) (by rw [h4.df_eq]; exact hI3.df)
      (by rw [h4.thread_eq]; exact hp3.shstk) rfl rfl rfl
  have hrel4 : X64Boundary m4.1 st n := by
    refine ⟨⟨h4.tf_false, hrel.1.2.1, fun i => ?_⟩, ?_⟩
    · rw [h4.gprs_eq, hall _ (hostReg_ne_rax i) (Ne.symm (wg i))]; exact hrel.1.2.2 i
    · rw [h4.gprs_eq, hall _ (by decide) (Ne.symm wc)]; exact hrel.2
  have hkeep4 : Keep [rax, w] ms.1.cpu.gpr m4.1.cpu.gpr := fun r hr' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    rw [h4.gprs_eq]; exact hall r hr'.1 hr'.2
  have hx4 : ∀ y, xmmLo m4.1 y = xmmLo ms.1 y := fun y => by unfold xmmLo; rw [h4.vec_eq, hvec3]
  have hl4 := loadedX64_of_same_mem_pkru hl3 (by rw [h4.proc_eq]) h4.pkru_eq
  have runs := ((run1.trans run3).trans run4)
  by_cases hz : res' = 0
  · refine ⟨_, m4, runs, hI4, hrel4, hkeep4, fun y _ => hx4 y, Or.inr ⟨?_, hl4⟩⟩
    have := h4.rip_eq
    rw [show (res' == 0) = true from beq_iff_eq.mpr hz] at this
    exact this
  have hW := hwin' hz
  have hW4 : WinAt HL st m4.1 w g.baseReg g.minOff.toInt g.span.toNat g.writable := by
    unfold WinAt
    rw [hva]
    refine ⟨winPtr_nowrap hI1.mapped hW, ?_⟩
    rw [h4.gprs_eq, hgw]
    exact hW
  have hrip4 : m4.1.cpu.rip = Addr.add env.code.base (x64RemapOff cb offs c3.bytes.size) := by
    have := h4.rip_eq
    rw [show (res' == 0) = false from beq_eq_false_iff_ne.mpr hz] at this
    exact this
  cases spill
  · exact ⟨_, m4, runs, hI4, hrel4, hkeep4, fun y _ => hx4 y, Or.inl ⟨⟨hrip4, hl4⟩, hW4,
      fun h => nomatch h⟩⟩
  -- the mirror
  simp only [↓reduceIte] at ext ⊢
  have hm : (winSpillXmm g.winSlot).toNat < 16 := by
    rcases hslot with h | h <;> rw [h] <;> decide
  have hme : (⟨(winSpillXmm g.winSlot).toNat, hm⟩ : Fin 16) = mirror g.winSlot := by
    apply Fin.ext
    rcases hslot with h | h <;> simp only [h] <;> rfl
  obtain ⟨hb, ho⟩ := lay_bytes (b' := emitMovqXmmFromGpr c3 (winSpillXmm g.winSlot) w) offs ptid w3 wf (bs := movqXmmFromGprBytes (mirror g.winSlot) w)
    (by rw [← hme]; exact emitMovqXmmFromGpr_bytes _ _ _ hm) rfl ext
  have hp4 := hI4.inv.proc
  have hs4 := Is.of_state h4.tf_false hp4.ac hp4.shstk
  rw [hrip4] at hs4
  obtain ⟨m5, s5, h5⟩ := a.of_execSteps (X64StoreFault.K.movqXmmFromGpr hs4 _ _ _
    (zellic_bytesAt_of_x64BytesAt_enc hl4 hb) rfl) m4.2
  have hx : ∀ y, xmmLo m5.1 y = if y = mirror g.winSlot then m4.1.cpu.gpr.get w else xmmLo m4.1 y := by
    intro y
    unfold xmmLo
    rw [h5.vec]
    by_cases e : y = mirror g.winSlot
    · rw [ite_eq_left e, e]; exact X64StoreFault.vecSetXmmLo_self _ _ _
    · rw [ite_eq_right e, X64StoreFault.vecSetXmmLo_ne _ e]
  refine ⟨_, m5, runs.trans s5, hI4.sameMem h5.mem h5.pkru (by rw [h5.gpr]) (by rw [h5.gpr])
    h5.ac (h5.df.trans hI4.df) h5.shstk rfl rfl rfl,
    ⟨⟨h5.tf, hrel4.1.2.1, fun i => by rw [h5.gpr]; exact hrel4.1.2.2 i⟩, by rw [h5.gpr]; exact hrel4.2⟩,
    by rw [h5.gpr]; exact hkeep4, fun y hy => ?_, Or.inl ⟨⟨?_, ?_⟩, ?_, fun _ => ?_⟩⟩
  · rw [hx, ite_eq_right (hy trivial)]; exact hx4 y
  · rw [h5.rip, ho]; rfl
  · exact loadedX64_of_same_mem_pkru hl4 h5.mem h5.pkru
  · exact hW4.keep (by rw [h5.gpr]) rfl (extMemLayoutEq_refl _)
  · rw [hx, ite_eq_left rfl, h5.gpr]

/-! ## A missed first window -/

/-- What stands at the miss label of `firstProbe`: the call of the ext-region stub, and the way back to
    the slice when it finds the window. Behind it is the slice's cold replay. -/
def externalSite (b : CodeBuf) (tid after : UInt32) : CodeBuf :=
  emitJccRelaxFixup (emitCallFixup b tid) .ne after

/-- The stub `tid` names is the ext-region stub of `g`, emitted at `bs`, and its resolver is at `res`. -/
structure ExternalBound (prof : Profile) (ver : Version) (env : HostEnv) (cb bs : CodeBuf)
    (offs : Array UInt32) (ptid tid res : UInt32) (g : WindowGuardPlan) : Prop where
  ext   : X64Ext (missPart (emitPush64 bs (sib g.winSlot)) (winHostReg g.winSlot) (sib g.winSlot) g.span
            res) cb
  wf    : CodeBufFixupsWf bs
  tidLt : tid.toNat < offs.size
  tidAt : offs[tid.toNat]!.toNat = bs.bytes.size
  tidIn : x64RemapOff cb offs offs[tid.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size
  resLt : res.toNat < offs.size
  resLe : offs[res.toNat]!.toNat ≤ cb.bytes.size
  resIn : x64RemapOff cb offs offs[res.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size
  code  : ResolvesAt prof ver env (finalizeX64CodeBuf cb offs ptid).1
            (x64RemapOff cb offs offs[res.toNat]!.toNat) g.writable

/-- What the driver writes for the stub key `.external`. -/
theorem external_cb (es : EmitState) (slot : UInt8) (span res : UInt32) :
    (resolveExternal (es.withCb fun b => emitPush64 b (sib slot)) (winHostReg slot) (sib slot) span
      res).cb = missPart (emitPush64 es.cb (sib slot)) (winHostReg slot) (sib slot) span res := by
  rcases es with ⟨tk, b⟩; rfl

theorem ExternalBound.stub {prof : Profile} (hP : ExternalBound prof ver env cb bs offs ptid tid res g)
    (hslot : g.winSlot = 0 ∨ g.winSlot = 1) (h0 : 0 < g.span.toNat) (wf : X64RelaxFixupsWf cb)
    (hsize : cb.bytes.size < 2 ^ 31) (hlen : (finalizeX64CodeBuf cb offs ptid).1.size ≤ env.code.len) :
    offs[tid.toNat]!.toNat ≤ cb.bytes.size ∧
    StubAt prof ver cfg env (finalizeX64CodeBuf cb offs ptid).1 (x64RemapOff cb offs offs[tid.toNat]!.toNat)
      (winHostReg g.winSlot) g.span.toNat g.writable := by
  have g1 : X64DriverWalk.Grew bs (emitPush64 bs (sib g.winSlot)) := inferInstance
  have g2 : X64DriverWalk.Grew (emitPush64 bs (sib g.winSlot)) (missPart (emitPush64 bs (sib g.winSlot))
      (winHostReg g.winSlot) (sib g.winSlot) g.span res) := by unfold missPart; infer_instance
  have l1 := g1.le
  have l2 := g2.le
  have h1 := hP.ext.bytes.1
  have wp := (g1.ext (by omega) hP.wf).2
  have xp := (g2.ext (by omega) wp).1.trans hP.ext
  obtain ⟨hb, ho⟩ := lay_bytes offs ptid hP.wf wf (emitPush64_bytes bs (sib g.winSlot)) rfl xp
  have hm := missCode_final (offs := offs) (ptid := ptid) wp wf hsize hP.ext hP.resLt hP.resLe
  rw [ho] at hm
  refine ⟨by rw [hP.tidAt]; omega, fun HL m s hp top va hE hl hrip hw => ?_⟩
  have hle : hp ≤ env.stack.len := by have := hE.below; have := hE.topIn; omega
  have at' := fun (k : Nat) (bs : List Byte) (h : At (finalizeX64CodeBuf cb offs ptid).1 k bs) =>
    codeK_at (hp := hp) hE.env_ok hle hl hlen h
  exact external_run (pair_slot hslot) hE h0 hlen hl (at' _ _ hb) (missCode_imp at' hm) hP.code
    (hl _ hP.resIn).1 (by rw [← hP.tidAt]; exact hrip) hw

/-- **A first window that missed the inline guard.** From the miss label, with the guest address in the
    window register, the host is back in the slice with the window's host pointer, or at the slice's cold
    replay with the block state as it was. -/
theorem sim_externalMiss {after : UInt32} (hslot : g.winSlot = 0 ∨ g.winSlot = 1)
    (h0 : 0 < g.span.toNat)
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1) (hrel : X64Boundary ms.1 st n)
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb) (hsize : cb.bytes.size < 2 ^ 31)
    (hlen : (finalizeX64CodeBuf cb offs ptid).1.size ≤ env.code.len)
    (ext : X64Ext (externalSite b tid after) cb)
    (hP : ExternalBound a.profile ver env cb bs offs ptid tid res g)
    (hid : after.toNat < offs.size) (hv : ValidX64TargetOff cb offs[after.toNat]!.toNat)
    (hin : x64RemapOff cb offs offs[after.toNat]!.toNat < (finalizeX64CodeBuf cb offs ptid).1.size)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs ptid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (hva : ms.1.cpu.gpr.get (winHostReg g.winSlot) =
      (st.vm.getReg g.baseReg + sextInt64 g.minOff.toInt).toBitVec) :
    ∃ (k : Nat) (mt : X64Arch.MachineState), StepN a.machine k ms mt ∧
      MemInv ver cfg a.profile.feat env HL L top st mt.1 ∧ X64Boundary mt.1 st n ∧
      Keep [rax, winHostReg g.winSlot] ms.1.cpu.gpr mt.1.cpu.gpr ∧
      (∀ y, xmmLo mt.1 y = xmmLo ms.1 y) ∧
      ((X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs ptid).1
          (x64RemapOff cb offs offs[after.toNat]!.toNat) mt.1 ∧
        WinAt HL st mt.1 (winHostReg g.winSlot) g.baseReg g.minOff.toInt g.span.toNat g.writable) ∨
       X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs ptid).1
          (x64RemapOff cb offs (externalSite b tid after).bytes.size) mt.1) := by
  have hwin : winHostReg g.winSlot = rdx ∨ winHostReg g.winSlot = rcx := by
    rcases hslot with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr rfl
  unfold externalSite at ext ⊢
  generalize hc2 : emitCallFixup b tid = c2 at ext ⊢
  have ec : X64OpSimCall.Emits b c2 [.rel [0xE8#8] tid] := by
    rw [← hc2]; exact X64OpSimCall.Emits.via rfl
  have g2 : X64DriverWalk.Grew b c2 := by rw [← hc2]; infer_instance
  have g3 : X64DriverWalk.Grew c2 (emitJccRelaxFixup c2 .ne after) := inferInstance
  have hsz := ext.bytes.1
  have l2 := g2.le; have l3 := g3.le
  have w2 := (g2.ext (by omega) hw).2
  have y2 := (g3.ext (by omega) w2).1.trans ext
  have hJ := jccSite (offs := offs) (ptid := ptid) .ne w2 wf ext hid hv
  have hc2in : x64RemapOff cb offs c2.bytes.size < (finalizeX64CodeBuf cb offs ptid).1.size := by
    rcases hJ with ⟨-, -, -, hb⟩ | ⟨-, hb⟩ <;>
      · have h1 := hb.1
        rw [List.length_map] at h1
        exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) h1
  obtain ⟨hle, hS⟩ := hP.stub (cfg := cfg) hslot h0 wf hsize hlen
  obtain ⟨k3, m3, res', run3, hI3, hrel3, hat3, hk3, hv3, hgw, hzf, hwin'⟩ := call_stub
    (va := st.vm.getReg g.baseReg + sextInt64 g.minOff.toInt) hwin hI hrel ec hw wf hsize y2 hlen hc2in
    hP.tidLt hle hP.tidIn hS hat hva
  have small : ∀ o, x64RemapOff cb offs o ≤ o := fun o => x64RemapOff_le_self _ _ _
  have e1 := small (emitJccRelaxFixup c2 .ne after).bytes.size
  have e2 := small offs[after.toNat]!.toNat
  have e3 := hv.1
  have hp3 := hI3.inv.proc
  obtain ⟨m4, run4, h4'⟩ := a.of_execSteps (jcc_either_rel8_or_rel32_spec a.profile m3.1 env.code.base _ .ne
    _ _ _ hat3.2 hat3.1 hrel3.1.1 (fun _ => (hat3.2 _ hin).1) (by omega) (by omega) hJ) m3.2
  have h4 : StateAt m3.1 m4.1 (if ({ m3.1.cpu.rflags with rf := false } : Rflags).cond X64Cond.ne.code
    then env.code.base.add (x64RemapOff cb offs offs[after.toNat]!.toNat) else env.code.base.add _)
    m3.1.cpu.gpr := h4'
  have hc : ({ m3.1.cpu.rflags with rf := false } : Rflags).cond X64Cond.ne.code = !(res' == 0) := by
    rw [← hzf]; rfl
  rw [hc] at h4
  have hl4 := loadedX64_of_same_mem_pkru hat3.2 (by rw [h4.proc_eq]) h4.pkru_eq
  refine ⟨_, m4, run3.trans run4, hI3.sameMem (by rw [h4.proc_eq]) h4.pkru_eq (by rw [h4.gprs_eq])
    (by rw [h4.gprs_eq]) (h4.ac_eq.trans hp3.ac) (by rw [h4.df_eq]; exact hI3.df)
    (by rw [h4.thread_eq]; exact hp3.shstk) rfl rfl rfl,
    ⟨⟨h4.tf_false, hrel3.1.2.1, fun i => by rw [h4.gprs_eq]; exact hrel3.1.2.2 i⟩,
      by rw [h4.gprs_eq]; exact hrel3.2⟩, by rw [h4.gprs_eq]; exact hk3,
    fun y => by unfold xmmLo; rw [h4.vec_eq, hv3], ?_⟩
  have hr := h4.rip_eq
  by_cases hz : res' = 0
  · rw [show (res' == 0) = true from beq_iff_eq.mpr hz] at hr
    exact Or.inr ⟨hr, hl4⟩
  · rw [show (res' == 0) = false from beq_eq_false_iff_ne.mpr hz] at hr
    refine Or.inl ⟨⟨hr, hl4⟩, winPtr_nowrap hI3.mapped (hwin' hz), ?_⟩
    rw [h4.gprs_eq, hgw]
    exact hwin' hz

end Site

#trjitt_verify_axioms emitProbeSite_cb
#trjitt_verify_axioms enter_stub
#trjitt_verify_axioms call_stub
#trjitt_verify_axioms sim_probeSite
#trjitt_verify_axioms sim_externalMiss
#trjitt_verify_axioms external_cb

end Trjitt.Backend.X64WinProbeSite
