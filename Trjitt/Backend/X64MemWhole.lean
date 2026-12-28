import Trjitt.Backend.X64MemSpans

/-!
# The memory system calls, whole

`copy_whole`, `set_whole`, `cmp_whole`: from the first instruction of its code each call is
either refused, with the guest as it was, or answered: the slices it names were found in the
guest's memory, the bytes it writes are the ones the call writes, and nothing else changed.
-/

namespace Trjitt.Backend.X64MemRoutine
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64HostOracle
open Trjitt.Backend.X64StoreFault Trjitt.Backend.X64CallKit Trjitt.Backend.X64MemFill
open Trjitt.Backend.X64OpSimMem (WinPtr)

section
variable {prof : Profile} {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {HL : HostLayout} {m : GuestMem}
  {s0 s : State} {hp top J n : Nat} {img : ByteArray} {res : Bool → Nat} {k : Nat} {g : Gprs}

/-- What is known in a state the lookup reached. -/
structure Sees (prof : Profile) (ver : Version) (env : HostEnv) (HL : HostLayout) (m : GuestMem) (img : ByteArray) (s0 : State) (hp : Nat)
    (s : State) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  frame  : MemFrame (FastW env hp) s0.proc.mm.mem s.proc.mm.mem
  pkru   : s.cpu.pkru = s0.cpu.pkru
  df     : s.cpu.rflags.df = s0.cpu.rflags.df
  loaded : CodeBuf.LoadedX64 prof.feat s env.code.base img
  env_ok : EnvOk prof.feat env s
  mapped : GuestMapped ver prof.feat env HL m s

theorem sees (P : Placed prof ver env img J res s0) (hE : ProbeEntry ver cfg prof.feat env HL m s0 hp top)
    (h : At s0 (Addr.add env.code.base J) (Looks env s0 hp) k g s) : Sees prof ver env HL m img s0 hp s := by
  obtain ⟨mem, vec, cf, zf, is, fr, -⟩ := h
  have htop := hE.topIn
  have hbel := hE.below
  have fr' : MemFrame (FastW env hp) s0.proc.mm.mem s.proc.mm.mem := by rw [is.mem]; exact fr
  exact ⟨fr', is.pkru, is.df, loaded_of_frame (hi := hp) hE.env_ok (by omega) P.fits is.pkru fr' P.loaded, envOk_of_frame hE.env_ok is.pkru fr',
    mapped_of_frame hE.mapped hE.env_ok (by omega) is.pkru fr'⟩

/-- A state the lookup reached, as the start of a run that writes. -/
theorem fill_start (h : At s0 (Addr.add env.code.base J) (Looks env s0 hp) k g s) {D : Addr} {V : Nat → Byte} (hna : X86PrivNoAlias s.proc.mm.mem) :
    Fill s (Addr.add env.code.base J) D n V k g (fun _ => False) s := by
  obtain ⟨mem, vec, cf, zf, is, -⟩ := h
  exact ⟨s.proc.mm.mem, vec, cf, zf, ⟨is.rip, is.gpr, rfl, is.vec, is.cf, is.zf, is.tf, is.ac, rfl, rfl, is.shstk⟩, MemFrame.refl hna, fun _ _ h => h.elim⟩

theorem Entered.trans {g g' : Gprs} {rs : List X64Reg} (h : Entered env s0 hp g) (k' : Keep rs g g') (hr : ∀ r ∈ rs, r ∈ [rax, rcx, rdx, rbx]) :
    Entered env s0 hp g' :=
  ⟨h.1.trans (k'.mono fun r h => by have := hr r h; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢; rcases this with h | h | h | h <;> simp [h]),
    (k' rsp (fun h => by have := hr _ h; revert this; decide)).trans h.2⟩

theorem Entered.reg {g : Gprs} (h : Entered env s0 hp g) (r : X64Reg) (hr : r ∉ [rax, rcx, rdx, rbx, rsp]) : g.get r = s0.cpu.gpr.get r := h.1 r hr

theorem ofNat_toNat (v : UInt64) : BitVec.ofNat 64 v.toNat = v.toBitVec :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt v.toBitVec.isLt)

theorem regsDi : Regs rdi rdx := by constructor <;> decide
theorem regsSi : Regs rsi rbx := by constructor <;> decide

theorem lookC1 : LookAt 126 1123 178 rdi rdx 136 := by constructor <;> decide +kernel
theorem lookC2 : LookAt 178 1156 224 rsi rbx 56 := by constructor <;> decide +kernel
theorem lookD1 : LookAt 638 1189 684 rdi rdx 56 := by constructor <;> decide +kernel
theorem lookD2 : LookAt 684 1222 730 rsi rbx 56 := by constructor <;> decide +kernel
theorem lookS1 : LookAt 953 1255 1005 rdi rdx 136 := by constructor <;> decide +kernel
theorem extC1 : ExtAt 1123 178 rdi rdx := by constructor <;> decide +kernel
theorem extC2To : ExtToAt 1156 1304 224 rsi rbx := by constructor <;> decide +kernel
theorem lazyC2 : LazyHeadAt 1304 rsi rbx := by constructor <;> decide +kernel
theorem lookC2Re : LookAt 1344 1401 1396 rdi rdx 136 := by constructor <;> decide +kernel
theorem extC2Re : ExtAt 1401 224 rdi rdx := by constructor <;> decide +kernel
theorem extD1To : ExtToAt 1189 1434 684 rdi rdx := by constructor <;> decide +kernel
theorem extD2To : ExtToAt 1222 1499 730 rsi rbx := by constructor <;> decide +kernel
theorem lazyD1 : LazyHeadAt 1434 rdi rdx := by constructor <;> decide +kernel
theorem lazyD2 : LazyHeadAt 1499 rsi rbx := by constructor <;> decide +kernel
theorem lookD2Re : LookAt 1559 1610 1605 rdi rdx 56 := by constructor <;> decide +kernel
theorem extD2Re : ExtAt 1610 730 rdi rdx := by constructor <;> decide +kernel
theorem extS1 : ExtAt 1255 1005 rdi rdx := by constructor <;> decide +kernel
theorem enterC : EnterAt 48 := by constructor <;> decide +kernel
theorem enterD : EnterAt 539 := by constructor <;> decide +kernel
theorem enterS : EnterAt 904 := by constructor <;> decide +kernel

/-- `cmp r, r'; jb lMiss`. -/
theorem At.below (C : Code prof s0 (Addr.add env.code.base J) (Looks env s0 hp)) (h : At s0 (Addr.add env.code.base J) (Looks env s0 hp) k g s)
    (r r' : X64Reg) (c : Ins k (alu64rr .cmp r r')) (cj : Ins (k + 3) (jccRel32 .b (toward (k + 3 + 6) 1288)))
    (hd : BitVec.ofNat 64 (k + 3 + 6) + (toward (k + 3 + 6) 1288).toBitVec.signExtend 64 = BitVec.ofNat 64 1288) :
    ExecSteps prof 2 s (At s0 (Addr.add env.code.base J) (Looks env s0 hp) (if (g.get r).toNat < (g.get r').toNat then 1288 else k + 9) g) := by
  have := h.cmprr C r r' .b 1288 c cj hd (by decide +kernel) rfl
  simpa only [ccVal, decide_eq_true_eq] using this

/-- `sol_memcpy_` and `sol_memmove_`: what an answer says. -/
def Copied (prof : Profile) (ver : Version) (env : HostEnv) (HL : HostLayout) (m : GuestMem) (s0 : State) (hp : Nat) (a b : UInt64) (n : Nat) (s' : State) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  ∃ sC D S, GuestMapped ver prof.feat env HL m sC ∧ EnvOk prof.feat env sC ∧ WinPtr HL m a.toNat n true D ∧ WinPtr HL m b.toNat n false S ∧
    0 < n ∧ n < 2750 ∧ 10 ≤ (s0.cpu.gpr.get r15).toNat ∧ (a.toNat + n ≤ b.toNat ∨ b.toNat + n ≤ a.toNat) ∧
    Answered env s0 hp sC D n (fun i => sC.proc.mm.mem.readByte (S.add i)) s'

private theorem copy_tail {a b : UInt64} (P : Placed prof ver env img J res s0)
    (hE : ProbeEntry ver cfg prof.feat env HL m s0 hp top)
    (hn0 : 0 < n) (hlt : n < 2750) (hu : 10 ≤ (s0.cpu.gpr.get r15).toNat)
    (hap : a.toNat + n ≤ b.toNat ∨ b.toNat + n ≤ a.toNat)
    (e10 : Entered env s0 hp g) (h8 : g.get r8 = BitVec.ofNat 64 n)
    (h10 : At s0 (Addr.add env.code.base J) (Looks env s0 hp) 224 g s)
    (wD : WinPtr HL m a.toNat n true (g.get rdx))
    (wS : WinPtr HL m b.toNat n false (g.get rbx)) :
    ExecReach prof s (Copied prof ver env HL m s0 hp a b n) := by
  have S := sees P hE h10
  obtain ⟨wd, od, ld, sd⟩ := lies_of_winPtr wD S.mapped
  obtain ⟨ws, os, ls, ss⟩ := lies_of_winPtr wS S.mapped
  have z := fillOk_of_lies P S.loaded S.env_ok S.mapped ld
  have so : SrcOk prof s (g.get rdx) (g.get rbx) n
      (fun i => s.proc.mm.mem.readByte (Addr.add (g.get rbx) i)) :=
    ⟨ls.read, fun i hi => lies_apart ld ls sd ss S.mapped hap hi, fun _ _ => rfl⟩
  refine ExecReach.trans (copyMove_run z so hlt (fill_start h10 S.env_ok.noalias)
    (addr_add_zero _).symm (addr_add_zero _).symm h8) fun s11 h11 => ?_
  exact (leave_run hE S.frame S.pkru S.df z S.mapped ld h11 e10).mono fun s' h' =>
    ⟨s, _, _, S.mapped, S.env_ok, wD, wS, hn0, hlt, hu, hap, h'⟩

theorem copy_whole {arch : X64Arch} {sys : SyscallHandler}
    {H : HostCallContract ver arch.profile env sys} {tl : Nat}
    (LP : LazyPlaced arch H cfg img J res tl s0)
    (hE : ProbeEntry ver cfg arch.profile.feat env HL m s0 hp top)
    (hR : LazyReady arch.profile env HL m hp s0) {a b : UInt64}
    (ha : s0.cpu.gpr.get rdi = a.toBitVec) (hb : s0.cpu.gpr.get rsi = b.toBitVec)
    (hn : s0.cpu.gpr.get r8 = BitVec.ofNat 64 n) (hn64 : n < 2 ^ 64)
    (h0 : ∃ vec cf zf, Is s0.cpu.pkru s0.cpu.rflags.df s
      ⟨Addr.add (Addr.add env.code.base J) 48, s0.cpu.gpr, s0.proc.mm.mem, vec, cf, zf⟩) :
    X64Arch.OReach arch H s (fun s' => ∃ HL' s0',
      Rebased arch.profile ver cfg env img HL m hp top s0 HL' s0' ∧
      (Refused env J s0' hp s' ∨ Copied arch.profile ver env HL' m s0' hp a b n s')) := by
  have P := LP.toPlaced
  have R0 := Rebased.refl hE hR P.loaded
  have lift := fun {t : State} {Q : State → Prop} (h : ExecReach arch.profile t Q) =>
    X64OpSimSlow.oreach_of_exec (a := arch) (H := H) h
  have C : Code arch.profile s0 (Addr.add env.code.base J) (Looks env s0 hp) := placed_code P hE
  have no : ∀ {HL' : HostLayout} {s0' t : State} {q : Gprs},
      Rebased arch.profile ver cfg env img HL m hp top s0 HL' s0' →
      Entered env s0' hp q →
      At s0' (Addr.add env.code.base J) (Looks env s0' hp) 1288 q t →
      X64Arch.OReach arch H t (fun s' => ∃ HL' s0',
        Rebased arch.profile ver cfg env img HL m hp top s0 HL' s0' ∧
        (Refused env J s0' hp s' ∨ Copied arch.profile ver env HL' m s0' hp a b n s')) :=
    fun hReb hq ht => (lift (refuse_run (P.rebase hReb.loaded) hReb.probe hq ht)).mono
      fun _ hr => ⟨_, _, hReb, .inl hr⟩
  refine X64Arch.OReach.trans (lift (enter_run P hE enterC h0)) ?_
  rintro s1 ⟨g1, e1, ⟨h1, hT, hu, hlt⟩ | h1⟩
  case inr => exact no R0 e1 h1
  have hn8 : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn64
  rw [hn, hn8] at hlt
  have g8 : ∀ {s0' : State} {q : Gprs}, s0'.cpu = s0.cpu → Entered env s0' hp q →
      q.get r8 = BitVec.ofNat 64 n := fun hc h => (h.reg r8 (by decide)).trans (by rw [hc]; exact hn)
  have gd : ∀ {s0' : State} {q : Gprs}, s0'.cpu = s0.cpu → Entered env s0' hp q →
      q.get rdi = a.toBitVec := fun hc h => (h.reg rdi (by decide)).trans (by rw [hc]; exact ha)
  have gs : ∀ {s0' : State} {q : Gprs}, s0'.cpu = s0.cpu → Entered env s0' hp q →
      q.get rsi = b.toBitVec := fun hc h => (h.reg rsi (by decide)).trans (by rw [hc]; exact hb)
  -- an empty slice
  have t0 := h1.br C .e 1288 (k1 := 90) (g' := g1) (x := false)
    (y := g1.get r8 &&& g1.get r8 == 0)
    (fun mem vec cf zf is _ => K.test64rr is r8 r8 _ (C h1 (by decide +kernel)) rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
  refine X64Arch.OReach.trans (lift (ExecReach.of_steps t0)) fun s2 h2 => ?_
  rw [BitVec.and_self, g8 rfl e1] at h2
  by_cases h0n : n = 0
  · subst h0n; exact no R0 e1 h2
  rw [show (BitVec.ofNat 64 n == 0) = false from beq_eq_false_iff_ne.mpr fun h =>
    h0n (by have := congrArg BitVec.toNat h; rw [hn8] at this; exact this)] at h2
  replace h2 := h2.cast (k' := 96) rfl rfl
  -- the two differences
  have ax : ∀ {q : Gprs} (v : BitVec 64), Entered env s0 hp q → Entered env s0 hp (q.set rax v) :=
    fun v h => h.trans (rs := [rax]) (keep_set (Keep.refl _ _) (by simp)) (by simp)
  refine X64Arch.OReach.trans (lift (ExecReach.of_steps (h2.movrr C rax rdi (by decide +kernel))))
    fun s3 h3 => ?_
  have e3 := ax (g1.get rdi) e1
  refine X64Arch.OReach.trans (lift (ExecReach.of_steps (h3.subrr C rax rsi (by decide +kernel))))
    fun s4 h4 => ?_
  rw [gs rfl e3, gprs_get_set_self, gd rfl e1] at h4
  have e4 := ax (a.toBitVec - b.toBitVec) (ax (a.toBitVec) e1)
  refine X64Arch.OReach.trans (lift (ExecReach.of_steps
    (At.below C h4 rax r8 (by decide +kernel) (by decide +kernel) (by decide +kernel))))
    fun s5 h5 => ?_
  rw [g8 rfl e4, gprs_get_set_self, hn8] at h5
  by_cases o1 : (a.toBitVec - b.toBitVec).toNat < n
  · rw [ite_eq_left o1] at h5; exact no R0 e4 h5
  rw [ite_eq_right o1] at h5
  refine X64Arch.OReach.trans (lift (ExecReach.of_steps
    (At.movrr C (k := 111) h5 rax rsi (by decide +kernel)))) fun s6 h6 => ?_
  rw [gs rfl e4] at h6
  have e6 := ax b.toBitVec e4
  refine X64Arch.OReach.trans (lift (ExecReach.of_steps
    (h6.subrr C rax rdi (by decide +kernel)))) fun s7 h7 => ?_
  rw [gd rfl e6, gprs_get_set_self] at h7
  have e7 := ax (b.toBitVec - a.toBitVec) e6
  refine X64Arch.OReach.trans (lift (ExecReach.of_steps
    (At.below C h7 rax r8 (by decide +kernel) (by decide +kernel) (by decide +kernel))))
    fun s8 h8 => ?_
  rw [g8 rfl e7, gprs_get_set_self, hn8] at h8
  by_cases o2 : (b.toBitVec - a.toBitVec).toNat < n
  · rw [ite_eq_left o2] at h8; exact no R0 e7 h8
  rw [ite_eq_right o2] at h8
  have T8 : Gprs.get (((((g1.set rax a.toBitVec).set rax (a.toBitVec - b.toBitVec)).set rax
      b.toBitVec).set rax (b.toBitVec - a.toBitVec))) rcx = Addr.add env.stack.base top := by
    simp only [gprs_get_set_ne _ (show rax ≠ rcx by decide)]; exact hT
  generalize ((((g1.set rax a.toBitVec).set rax (a.toBitVec - b.toBitVec)).set rax b.toBitVec).set
      rax (b.toBitVec - a.toBitVec)) = g8' at h8 e7 T8
  have hap : a.toNat + n ≤ b.toNat ∨ b.toNat + n ≤ a.toNat := by
    have h1' : a.toBitVec.toNat = a.toNat := rfl
    have h2' : b.toBitVec.toNat = b.toNat := rfl
    have h3' := a.toNat_lt
    have h4' := b.toNat_lt
    rw [BitVec.toNat_sub, h1', h2'] at o1 o2
    omega
  -- destination and source
  refine X64Arch.OReach.trans (lift (find_run regsDi P hE (wr := true) rfl lookC1 extC1 (by simp)
    (by omega) hlt h8 (gd rfl e7) (g8 rfl e7) T8 e7.2)) ?_
  rintro s9 ⟨g9, k9, ⟨h9, w9, T9⟩ | h9⟩
  case inr => exact no R0 (e7.trans k9 (by simp)) h9
  have e9 := e7.trans k9 (by simp)
  refine X64Arch.OReach.trans (lift (findTo_run regsSi P hE (wr := false) rfl lookC2 extC2To
    (by simp) (by omega) hlt h9 (gs rfl e9) (g8 rfl e9) T9 e9.2)) ?_
  rintro s10 ⟨g10, k10, ⟨h10, w10, -⟩ | h10⟩
  · have e10 := e9.trans k10 (by simp)
    have d10 : g10.get rdx = g9.get rdx := k10 rdx (by decide)
    exact (lift (copy_tail P hE (by omega) hlt hu hap e10 (g8 rfl e10) h10
      (by rw [d10]; exact w9) w10)).mono fun _ hc' => ⟨HL, s0, R0, .inr hc'⟩
  -- cold lazy-read fallback at 1304: upgrade `rsi -> rbx`, then re-resolve `rdi -> rdx` on `HL'`
  have e10 := e9.trans k10 (by simp)
  refine X64Arch.OReach.trans (lazyHead_run regsSi LP hE hR (by simp) lazyC2 (by omega) hlt h10
    (gs rfl e10) (g8 rfl e10) e10.2) ?_
  rintro s11 ⟨HL', s0', g11, hReb, k11, ⟨h11, w11, T11⟩ | h11⟩
  case inr =>
    have e11 : Entered env s0' hp g11 := by
      unfold Entered; rw [hReb.cpu]; exact (e10.trans k11 (by simp))
    exact no hReb e11 h11
  have e11 : Entered env s0' hp g11 := by
    unfold Entered; rw [hReb.cpu]; exact (e10.trans k11 (by simp))
  have P' := P.rebase hReb.loaded
  have C' : Code arch.profile s0' (Addr.add env.code.base J) (Looks env s0' hp) :=
    placed_code P' hReb.probe
  have hu' : 10 ≤ (s0'.cpu.gpr.get r15).toNat := by rw [hReb.cpu]; exact hu
  refine X64Arch.OReach.trans (lift (look_run regsDi P' hReb.probe (wr := true) rfl lookC2Re
    (by omega) hlt h11 (gd hReb.cpu e11) (g8 hReb.cpu e11) T11)) ?_
  rintro s12 ⟨g12, k12, ⟨h12, w12⟩ | h12⟩
  · have e12 := e11.trans k12 (by simp)
    have b12 : g12.get rbx = g11.get rbx := k12 rbx (by decide)
    refine X64Arch.OReach.trans (lift (ExecReach.of_steps
      (At.jmp C' (k := 1396) h12 224 (by decide +kernel) (by decide +kernel) (by decide +kernel))))
      fun s13 h13 => ?_
    exact (lift (copy_tail P' hReb.probe (by omega) hlt hu' hap e12 (g8 hReb.cpu e12) h13 w12
      (by rw [b12]; exact w11))).mono fun _ hc' => ⟨HL', s0', hReb, .inr hc'⟩
  · have e12 := e11.trans k12 (by simp)
    have b12 : g12.get rbx = g11.get rbx := k12 rbx (by decide)
    refine X64Arch.OReach.trans (lift (ext_run regsDi P' hReb.probe (wr := true) (by simp) extC2Re (by omega)
      hlt h12 (gd hReb.cpu e12) (g8 hReb.cpu e12) e12.2)) ?_
    rintro s13 ⟨g13, k13, ⟨h13, w13, -⟩ | h13⟩
    case inr => exact no hReb (e12.trans k13 (by simp)) h13
    have e13 := e12.trans k13 (by simp)
    have b13 : g13.get rbx = g11.get rbx := (k13 rbx (by decide)).trans b12
    exact (lift (copy_tail P' hReb.probe (by omega) hlt hu' hap e13 (g8 hReb.cpu e13) h13 w13
      (by rw [b13]; exact w11))).mono fun _ hc' => ⟨HL', s0', hReb, .inr hc'⟩

/-- `sol_memset_`: what an answer says. -/
def Set (prof : Profile) (ver : Version) (env : HostEnv) (HL : HostLayout) (m : GuestMem) (s0 : State) (hp : Nat) (a b : UInt64) (n : Nat) (s' : State) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  ∃ sC D, GuestMapped ver prof.feat env HL m sC ∧ EnvOk prof.feat env sC ∧ WinPtr HL m a.toNat n true D ∧
    0 < n ∧ n < 2750 ∧ 10 ≤ (s0.cpu.gpr.get r15).toNat ∧ Answered env s0 hp sC D n (fun _ => b.toBitVec.setWidth 8) s'

theorem set_whole (P : Placed prof ver env img J res s0) (hE : ProbeEntry ver cfg prof.feat env HL m s0 hp top) {a b : UInt64}
    (ha : s0.cpu.gpr.get rdi = a.toBitVec) (hb : s0.cpu.gpr.get rsi = b.toBitVec) (hn : s0.cpu.gpr.get r8 = BitVec.ofNat 64 n) (hn64 : n < 2 ^ 64)
    (h0 : ∃ vec cf zf, Is s0.cpu.pkru s0.cpu.rflags.df s ⟨Addr.add (Addr.add env.code.base J) 904, s0.cpu.gpr, s0.proc.mm.mem, vec, cf, zf⟩) :
    ExecReach prof s (fun s' => Refused env J s0 hp s' ∨ Set prof ver env HL m s0 hp a b n s') := by
  have C : Code prof s0 (Addr.add env.code.base J) (Looks env s0 hp) := placed_code P hE
  have no : ∀ {t : State} {q : Gprs}, Entered env s0 hp q → At s0 (Addr.add env.code.base J) (Looks env s0 hp) 1288 q t →
      ExecReach prof t (fun s' => Refused env J s0 hp s' ∨ Set prof ver env HL m s0 hp a b n s') := fun hq ht =>
    (refuse_run P hE hq ht).mono fun _ => Or.inl
  refine ExecReach.trans (enter_run P hE enterS h0) ?_
  rintro s1 ⟨g1, e1, ⟨h1, hT, hu, hlt⟩ | h1⟩
  case inr => exact no e1 h1
  have hn8 : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn64
  rw [hn, hn8] at hlt
  have g8 : ∀ {q : Gprs}, Entered env s0 hp q → q.get r8 = BitVec.ofNat 64 n := fun h => (h.reg r8 (by decide)).trans hn
  have t2 := At.cmpri C (k := 943) h1 r8 8 .b 1288 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
  refine ExecReach.trans (ExecReach.of_steps t2) fun s2 h2 => ?_
  rw [g8 e1, X64MemRoutine.below (c := 8) 8 (by decide +kernel) hn64] at h2
  by_cases h8 : n < 8
  · simp only [ccVal, h8, decide_true, ↓reduceIte] at h2; exact no e1 h2
  simp only [ccVal, h8, decide_false, Bool.false_eq_true, ↓reduceIte] at h2
  replace h2 := h2.cast (k' := 953) (by decide +kernel) rfl
  refine ExecReach.trans (find_run regsDi P hE (wr := true) rfl lookS1 extS1 (by simp) (by omega) hlt h2 ((e1.reg rdi (by decide)).trans ha) (g8 e1) hT e1.2) ?_
  rintro s3 ⟨g3, k3, ⟨h3, w3, -⟩ | h3⟩
  case inr => exact no (e1.trans k3 (by simp)) h3
  have e3 := e1.trans k3 (by simp)
  have S := sees P hE h3
  obtain ⟨wd, od, ld, sd⟩ := lies_of_winPtr w3 S.mapped
  have z := fillOk_of_lies P S.loaded S.env_ok S.mapped ld
  have hsi : g3.rsi = b.toBitVec := (e3.reg rsi (by decide)).trans hb
  refine ExecReach.trans (setFill_run (val := fun _ => b.toBitVec.setWidth 8) z (fun _ _ => by rw [hsi]) (by omega) hlt
    (fill_start h3 S.env_ok.noalias) (addr_add_zero _).symm (g8 e3)) fun s4 h4 => ?_
  exact (leave_run hE S.frame S.pkru S.df z S.mapped ld h4 e3).mono fun s' h' =>
    .inr ⟨s3, _, S.mapped, S.env_ok, w3, by omega, hlt, hu, h'⟩

end

#trjitt_verify_axioms copy_whole
#trjitt_verify_axioms set_whole

end Trjitt.Backend.X64MemRoutine
