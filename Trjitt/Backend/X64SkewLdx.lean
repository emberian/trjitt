-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64OpSimRaw
import Trjitt.Backend.SkewTable

/-! Raw x86 load slots under a read policy. The signed block meter may be
negative before an access. The lazy helper then returns zero without asking
the host, just as it does for a store. -/
namespace Trjitt.Backend.X64OpSimRaw
open ZellicX86
open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.TargetCfgSim Trjitt.Backend.CodeSep
open Trjitt.Backend.X64Rel Trjitt.Backend.X64SliceSim Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64OpSimTrap (FaultStubEntry FixedSpan)
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64StoreFault Trjitt.Backend.X64SlowSite
open Trjitt.Backend.X64OpSimMem Trjitt.Backend.X64SlowExec Trjitt.Backend.X64OpSimSlow
open Trjitt.Backend.X64Lazy (memLoadWidth memStoreWidth)
open Trjitt.Backend.Arm64SliceSim (wrote)


variable {a : X64Arch} {ver : Version} {env : HostEnv} {sys : SyscallHandler}
  {policy : HostLayout → GuestMem → Prop} {H : HostCallContract ver a.profile env sys policy}
  {HL : HostLayout} {L : X64Site} {top : Nat} {n : Int} {cfg : AgaveConfig}
  {st : PackedIrState} {ms : X64Arch.MachineState} {ir : PackedIrProg} {g : HostSide}
  {b cb : CodeBuf} {offs : Array UInt32} {tid tl av : UInt32} {w0 w1 : Bool} {img : ByteArray}

def ReadEffect (policy : HostLayout → GuestMem → Prop) (ver : Version) (cfg : AgaveConfig)
    (feat : Features) (env : HostEnv) (L : X64Site) (top : Nat) (rs : List X64Reg) : Effect :=
  fun _ s st' t =>
    (∃ HL', MemInv ver cfg feat env HL' L top st' t policy) ∧ Keep rs s.cpu.gpr t.cpu.gpr ∧
    ∀ x, xmmLo t x = xmmLo s x

theorem read_back {w : MemWidth} {src : Sbpf.Reg} {disp : Int32} {tail : List Byte}
    {off Hd T F : Nat} {n : Int} {hi : Nat} (hsrc : src.toNat < 11)
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1 policy) (hrel : X64Boundary ms.1 st n)
    (hhi : ms.1.cpu.gpr.get rsp = Addr.add env.stack.base hi) (hroom : helperRoom ≤ hi)
    (hle : hi ≤ top) (hal : (env.stack.base.toNat + hi) % 16 = 0)
    (hat : X64At a.profile.feat env.code.base img off ms.1)
    (P : Placed env img off Hd T F w src disp tail) (hT : LoadsAt a H cfg img T) :
    Reach a H ms.1 (fun s' => ∃ HL' res,
      Back a.profile.feat ver cfg env HL' L top hi (off + Hd + 5) st img
        (guestAddr st src disp) res ms.1 s' policy ∧
      (LoadTranslated ver a.profile.feat cfg env HL' st.vm.mem w (guestAddr st src disp) res s' policy ∨
        (res = 0 ∧ (ms.1.cpu.gpr.get x64Cu).toInt < 0)) ∧
      ∀ x, xmmLo s' x = xmmLo ms.1 x) := by
  refine X64Arch.OReach.trans (oreach_of_exec (site_call (st := st) hsrc hI hrel hhi hroom hle hat.1
    hat.2 P.len P.size P.tIn P.site)) fun s1 A => ?_
  have tab1 : TablesHold ver cfg env top s1.proc.mm.mem :=
    TablesHold.of_bytes hI.env_ok hI.topIn hI.mapped A.mapped rfl rfl (fun x hx => by
      unfold TableBytes at hx
      exact A.frame.read x (by unfold StackBelow; omega)) hI.tables
  have h232 : 232 ≤ hi - 16 := by unfold helperRoom at hroom; omega
  refine X64Arch.OReach.mono (hT.scalar HL st.vm.mem s1 (hi - 16) top w _ h232 A.entry
    (callbackReady_of hI hhi hroom hle hal A) A.rip A.raxV A.loaded A.mapped
    (hI.serv.frame A.pkru A.frame.check (fun _ => rfl) rfl)) ?_
  rintro s' ⟨HL', res, R, xmm, hflat, hserv', hm', htab, out⟩
  refine ⟨HL', res, back_of_returned hI hroom hle P.len A R hflat hserv' hm' (htab tab1), ?_,
    fun x => (xmm x).trans (xmmLo_of_vec A.vec x)⟩
  have e : s1.cpu.gpr.get r15 = ms.1.cpu.gpr.get x64Cu := A.keep x64Cu (by decide)
  rw [e] at out
  exact out

theorem sim_read {w : MemWidth} {d : Fin 10} {src : Sbpf.Reg} {disp : Int32}
    {off Hd T F : Nat} {n : Int} (hsrc : src.toNat < 11)
    (hI : MemInv ver cfg a.profile.feat env HL L top st ms.1 policy) (hrel : X64Boundary ms.1 st (n + 1))
    (hat : X64At a.profile.feat env.code.base img off ms.1)
    (P : Placed env img off Hd T F w src disp (memLoadWidth w (hostReg d) rax 0))
    (hT : LoadsAt a H cfg img T)
    (ok : ∀ v, st.vm.mem.loadWithCfg cfg w (guestAddr st src disp) = some v →
      stepPackedIr ir sys st = .cont (wrote st d.val.toUInt8 v (st.vm.pc + 1)))
    {vmF : VmState} (hregs : vmF.regs = st.vm.regs) (hcuF : vmF.cu = st.vm.cu - 1)
    (bad : st.vm.mem.loadWithCfg cfg w (guestAddr st src disp) = none →
      stepPackedIr ir sys st = .halt .accessViolation vmF) :
    OSlotStep a H (ReadEffect policy ver cfg a.profile.feat env L top [rax, rcx, hostReg d]) img ir st ms g n
        (st.vm.pc + 1) (off + Hd + 28 + (alu64ri32 .add rsp 8).length +
          (memLoadWidth w (hostReg d) rax 0).length) ∨
    MemTrap a H cfg L top img ir st ms g vmF (guestAddr st src disp) n F ∨
    MemLost a H cfg L top img st ms g (n + 1) F := by
  obtain ⟨hi, hhi, hroom, hle, hal⟩ := hI.rsp
  obtain ⟨k1, ⟨m1, g'⟩, run1, ⟨HL', res, B, tr, xmm⟩, hg⟩ :=
    read_back (H := H) hsrc hI hrel hhi hroom hle hal hat P hT g ms.2
  subst hg
  rcases tr with LT | ⟨h0, low⟩
  · cases hl : st.vm.mem.loadWithCfg cfg w (guestAddr st src disp) with
    | some v =>
      left
      obtain ⟨hne, hperm, hval⟩ := LT.hit v hl
      obtain ⟨k2, m2, run2, hI2, hrel2, hat2, hrax, hmem, hpk, hv2, hk2⟩ :=
        X64Adequacy.X64Arch.of_execReach a (site_hit hI hrel hhi hroom hle P.site B hne) m1.2
      have hc := bytesAt_of_sliceAt_x64 hat2.2 (x64BytesAt_split P.site.hit).2
      have h := slot_load (sys := sys) (ir := ir) (n := n) (ms := m2) (o := 0) (disp := 0) hI2 hrel2 hat2 hc
        (spanPerm_frame hpk (fun _ _ _ _ => by rw [hmem]) hperm) (Nat.le_of_eq (Nat.zero_add _))
        (by rw [hrax, addr_add_zero, sext_i32_0]; exact BitVec.add_zero _)
        (by rw [addr_add_zero, hmem]; exact hval) (ok v hl)
      obtain ⟨st', mt, k3, g1, g2, g3, g4, g5, run3, g7, g8, e1, e2, e3⟩ := h
      refine ⟨st', mt, k1 + (k2 + k3), g1, g2, g3, g4, g5,
        run1.trans (X64Arch.stepN_oracle_of_machine a H g' (run2.trans run3)), g7, g8, ⟨HL', e1⟩,
        (keep_mem hk2 (by simp)).trans (keep_mem e2 (by simp)), fun x => (xmmLo_of_vec (e3.trans hv2) x).trans (xmm x)⟩
    | none =>
      right; left
      have h0 := LT.fault hl
      subst h0
      obtain ⟨k2, m2, run2, hI2, hrel2, hat2, hfv, -, -⟩ :=
        X64Adequacy.X64Arch.of_execReach a (site_miss hI hrel hhi hroom hle P.len P.size P.fIn P.site B)
          m1.2
      refine ⟨m2, k1 + k2, bad hl, run1.trans (X64Arch.stepN_oracle_of_machine a H g' run2),
        ⟨hat2, x64SimRel_of_regs hrel2.1 hregs, ?_⟩, ⟨HL', hI2⟩, hfv⟩
      rw [hrel2.2, hcuF]
      exact cu_debit_step st.vm.cu n

  · right; right
    subst h0
    obtain ⟨k2, m2, run2, hI2, hrel2, hat2, -, -, -⟩ :=
      X64Adequacy.X64Arch.of_execReach a (site_miss hI hrel hhi hroom hle P.len P.size P.fIn P.site B)
        m1.2
    refine ⟨m2, k1 + k2, run1.trans (X64Arch.stepN_oracle_of_machine a H g' run2), hrel2, ?_, hat2, ⟨HL', hI2⟩⟩
    rw [hrel2.2, ← hrel.2]
    exact low

def ReadReload (policy : HostLayout → GuestMem → Prop) (ver : Version) (cfg : AgaveConfig)
    (feat : Features) (env : HostEnv) (L : X64Site) (top : Nat) (w1 : Bool) (rs : List X64Reg) : Effect :=
  fun st s st' t => ReadEffect policy ver cfg feat env L top rs st s st' t ∧
    (w1 = true → t.cpu.gpr.get x64Win1 = xmmLo t 6)

theorem read_reload {rs : List X64Reg} {next : Nat} (hrs : rcx ∈ rs)
    (h : OSlotStep a H (ReadEffect policy ver ir.cfg a.profile.feat env L top rs)
      (finalizeX64CodeBuf cb offs tid).1 ir st ms g n next (x64RemapOff cb offs b.bytes.size))
    (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (reloadWindows b false true w0 w1) cb) :
    OSlotStep a H (ReadReload policy ver ir.cfg a.profile.feat env L top w1 rs)
      (finalizeX64CodeBuf cb offs tid).1 ir st ms g n next
      (x64RemapOff cb offs (reloadWindows b false true w0 w1).bytes.size) := by
  obtain ⟨st', mt, k, e1, e2, e3, e4, e5, run, hrel, hat, ⟨HL', hI⟩, hk, xmm⟩ := h
  obtain ⟨k2, m2, run2, hI2, hsim2, hat2, hwin, hk2, hv2⟩ :=
    reload_run (w0 := w0) hI hrel.1 hw wf ext hat
  refine ⟨st', m2, k + k2, e1, e2, e3, e4, e5,
    run.trans (X64Arch.stepN_oracle_of_machine a H g run2), ⟨hsim2, ?_⟩, hat2,
    ⟨⟨HL', hI2⟩, hk.trans (hk2.mono (fun r hr => by rw [List.mem_singleton.mp hr]; exact hrs)),
      fun x => (xmmLo_of_vec hv2 x).trans (xmm x)⟩,
    fun h => (hwin h).trans (xmmLo_of_vec hv2 6).symm⟩
  rw [hk2 x64Cu (by decide)]; exact hrel.2

theorem sim_read_raw {w : MemWidth} {d : Fin 10} {src : Sbpf.Reg} {off : Int16} (hsrc : src.toNat < 11)
    (hI : MemInv ver ir.cfg a.profile.feat env HL L top st ms.1 policy)
    (hrel : X64Boundary ms.1 st (n + 1)) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (reloadWindows (emitX64SlowLoad b w d.val.toUInt8 src off tl av) false true w0 w1) cb)
    (T : Targets env cb offs tid tl av)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (hT : LoadsAt a H ir.cfg (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs offs[tl.toNat]!.toNat))
    (ok : ∀ v, st.vm.mem.loadWithCfg ir.cfg w (st.vm.getReg src + sextInt64 off.toInt) = some v →
      stepPackedIr ir sys st = .cont (wrote st d.val.toUInt8 v (st.vm.pc + 1)))
    {vmF : VmState} (hregs : vmF.regs = st.vm.regs) (hcuF : vmF.cu = st.vm.cu - 1)
    (bad : st.vm.mem.loadWithCfg ir.cfg w (st.vm.getReg src + sextInt64 off.toInt) = none →
      stepPackedIr ir sys st = .halt .accessViolation vmF) :
    OSlotStep a H (ReadReload policy ver ir.cfg a.profile.feat env L top w1 [rax, rcx, hostReg d])
        (finalizeX64CodeBuf cb offs tid).1 ir st ms g n (st.vm.pc + 1)
        (x64RemapOff cb offs (reloadWindows (emitX64SlowLoad b w d.val.toUInt8 src off tl av)
          false true w0 w1).bytes.size) ∨
    MemTrap a H ir.cfg L top (finalizeX64CodeBuf cb offs tid).1 ir st ms g vmF
      (st.vm.getReg src + sextInt64 off.toInt) n (x64RemapOff cb offs offs[av.toNat]!.toNat) ∨
    MemLost a H ir.cfg L top (finalizeX64CodeBuf cb offs tid).1 st ms g (n + 1)
      (x64RemapOff cb offs offs[av.toNat]!.toNat) := by
  rw [slowLoad_eq b w (fin10_lt10 d)] at ext ⊢
  have htail : loadTail w d.val.toUInt8 = memLoadWidth w (hostReg d) rax 0 := by
    unfold loadTail; rw [hostRegOf_fin10]
  rw [htail] at ext ⊢
  obtain ⟨P, he, hw2⟩ := placed_of hw wf ((reload_ext _ w0 w1).1.trans ext) T
  rw [← guestAddr_off] at ok bad ⊢
  have h := sim_read (H := H) (sys := sys) (g := g) (ir := ir) hsrc hI hrel hat P hT ok hregs
    hcuF bad
  rw [he] at h
  exact h.imp (fun h => read_reload (by simp) h hw2 wf ext) id

/-- **`ldx`** at the bytes the emitter writes. -/
theorem sim_ldx_oracle {w : MemWidth} {d : Fin 10} {src : Sbpf.Reg} {off : Int16}
    (hop : ir.getSlot st.vm.pc = .ldx w d.val.toUInt8 src off) (hsrc : src.toNat < 11)
    (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    (hI : MemInv ver ir.cfg a.profile.feat env HL L top st ms.1 policy)
    (hrel : X64Boundary ms.1 st (n + 1)) (hw : CodeBufFixupsWf b) (wf : X64RelaxFixupsWf cb)
    (ext : X64Ext (reloadWindows (emitX64SlowLoad b w d.val.toUInt8 src off tl av) false true w0 w1) cb)
    (T : Targets env cb offs tid tl av)
    (hat : X64At a.profile.feat env.code.base (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs b.bytes.size) ms.1)
    (hT : LoadsAt a H ir.cfg (finalizeX64CodeBuf cb offs tid).1
      (x64RemapOff cb offs offs[tl.toNat]!.toNat)) :
    OSlotStep a H (ReadReload policy ver ir.cfg a.profile.feat env L top w1 [rax, rcx, hostReg d])
        (finalizeX64CodeBuf cb offs tid).1 ir st ms g n (st.vm.pc + 1)
        (x64RemapOff cb offs (reloadWindows (emitX64SlowLoad b w d.val.toUInt8 src off tl av)
          false true w0 w1).bytes.size) ∨
    MemTrap a H ir.cfg L top (finalizeX64CodeBuf cb offs tid).1 ir st ms g
      (loadFaultVm ir.cfg { st.vm with cu := st.vm.cu - 1 } w
        (st.vm.getReg src + sextInt64 off.toInt))
      (st.vm.getReg src + sextInt64 off.toInt) n (x64RemapOff cb offs offs[av.toNat]!.toNat) ∨
    MemLost a H ir.cfg L top (finalizeX64CodeBuf cb offs tid).1 st ms g (n + 1)
      (x64RemapOff cb offs offs[av.toNat]!.toNat) :=
  sim_read_raw hsrc hI hrel hw wf ext T hat hT (fun _ hv => guest_ldx hcu hpc hcold hop hv) rfl rfl
    (fun hv => guest_ldx_fault hcu hpc hcold hop hv)

#trjitt_verify_axioms sim_ldx_oracle
end Trjitt.Backend.X64OpSimRaw
