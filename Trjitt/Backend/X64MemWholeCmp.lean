import Trjitt.Backend.X64MemWhole

/-!
# `sol_memcmp_`, whole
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

/-- `sol_memcmp_`: what an answer says. The result goes to the stack, at a guest address that is a
    multiple of 4. -/
def Differed (prof : Profile) (ver : Version) (env : HostEnv) (HL : HostLayout) (m : GuestMem) (s0 : State) (hp : Nat) (a b c : UInt64) (n : Nat) (s' : State) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  ∃ sC A B D r, GuestMapped ver prof.feat env HL m sC ∧ EnvOk prof.feat env sC ∧ WinPtr HL m a.toNat n false A ∧ WinPtr HL m b.toNat n false B ∧
    WinPtr HL m c.toNat 4 true D ∧ c.toNat / 2 ^ 32 = 2 ∧ c.toNat % 2 ^ 32 + 4 ≤ m.stack.data.size ∧ c.toNat % 4 = 0 ∧
    0 < n ∧ n < 2750 ∧ 10 ≤ (s0.cpu.gpr.get r15).toNat ∧
    Diff (fun i => sC.proc.mm.mem.readByte (Addr.add A i)) (fun i => sC.proc.mm.mem.readByte (Addr.add B i)) n r ∧
    Answered env s0 hp sC D 4 (fun i => (r >>> (8 * i)).setWidth 8) s'

theorem Diff.congr {a b a' b' : Nat → Byte} {n : Nat} {r : BitVec 32} (h : Diff a b n r) (ha : ∀ i, i < n → a i = a' i) (hb : ∀ i, i < n → b i = b' i) :
    Diff a' b' n r := by
  rcases h with ⟨q, r⟩ | ⟨i, hi, q, r, t⟩
  · exact .inl ⟨fun i hi => by rw [← ha i hi, ← hb i hi]; exact q i hi, r⟩
  · exact .inr ⟨i, hi, fun j hj => by rw [← ha j (by omega), ← hb j (by omega)]; exact q j hj, by rw [← ha i hi, ← hb i hi]; exact r,
      by rw [← ha i hi, ← hb i hi]; exact t⟩

theorem Compared.rebase {s0 sC s : State} {e A B : Addr} {M : ZellicX86.Memory → VecRegs → Prop} {n : Nat} {g : Gprs}
    (h : Compared sC e (fun mem vec => mem = sC.proc.mm.mem ∧ M mem vec) A B n g s) (hpk : sC.cpu.pkru = s0.cpu.pkru) (hdf : sC.cpu.rflags.df = s0.cpu.rflags.df) :
    ∃ g', At s0 e M 882 g' s ∧ s.proc.mm.mem = sC.proc.mm.mem ∧ Keep [rax, rcx, rdx, rbx] g g' ∧
      Diff (fun i => sC.proc.mm.mem.readByte (A.add i)) (fun i => sC.proc.mm.mem.readByte (B.add i)) n (g'.rax.setWidth 32) := by
  obtain ⟨g', ⟨mem, vec, cf, zf, is, hm, hM⟩, k', d'⟩ := h
  rw [hpk, hdf] at is
  exact ⟨g', ⟨mem, vec, cf, zf, is, hM⟩, is.mem.trans hm, k', d'⟩

/-- The table row of the stack is the row of tag 2. -/
theorem stack_row {v : UInt64} (hE : ProbeEntry ver cfg prof.feat env HL m s0 hp top) (h2 : v.toNat / 2 ^ 32 = 2)
    (hle : v.toNat % 2 ^ 32 + 4 ≤ (rd64 s0.proc.mm.mem (Addr.add env.stack.base (top + 176))).toNat) :
    WinPtr HL m v.toNat 4 true (rd64 s0.proc.mm.mem (Addr.add env.stack.base (top + 168)) + v.toBitVec) := by
  have t1 := hE.tables 15 (by decide)
  have t0 := hE.tables 14 (by decide)
  have hW := X64OpSimWinGuard.table_hit (st := { (default : PackedIrState) with vm := { (default : VmState) with mem := m } })
    (cfg := cfg) hE.mapped (tag := 2) (lo := v.toNat % 2 ^ 32) (span := 4) (wr := true) (by decide) (by decide)
    (by rw [show X64OpSimWinGuard.entryWord true 2 1 = 15 from rfl, ← t1]; exact hle)
  rw [show X64OpSimWinGuard.entryWord true 2 0 = 14 from rfl, ← t0] at hW
  have e : 2 * 2 ^ 32 + v.toNat % 2 ^ 32 = v.toNat := by omega
  rw [e, ofNat_toNat, BitVec.add_comm] at hW
  exact hW

/-- The length in the stack's row of the write table is at most the stack's. -/
theorem stack_len (hE : ProbeEntry ver cfg prof.feat env HL m s0 hp top) :
    (rd64 s0.proc.mm.mem (Addr.add env.stack.base (top + 176))).toNat ≤ m.stack.data.size := by
  have t1 := hE.tables 15 (by decide)
  have hw := hE.mapped.flat_wlen .stack (by decide)
  rw [show top + 176 = top + (56 + 8 * 15) by omega, t1]
  have e : X64Adequacy.tblWords ver cfg (fun k => env.field64 s0.proc.mm.mem (8 * k)) 15 =
      if cfg.enableStackFrameGaps then 0 else X64Adequacy.effLenWord (env.field64 s0.proc.mm.mem 0xD0) := by
    cases hg : cfg.enableStackFrameGaps <;> cases hl : ver.lowerRodataVaddr <;>
      simp [X64Adequacy.tblWords, X64Adequacy.tblOver, X64Adequacy.upd, rodataTagOf, hg, hl]
  rw [e]
  split
  · exact Nat.zero_le _
  · rw [show env.field64 s0.proc.mm.mem 0xD0 = _ from hw]
    exact Nat.le_trans (X64OpSimWinGuard.effLen_le _) (hE.mapped.policy_ok.opened_le hE.mapped.ext_ok .stack)

/-- The instructions of `stackRecheck` from `kr` on (`20` bytes). -/
structure StackRecheckAt (kr : Nat) : Prop where
  i1 : Ins kr (mov32rr rax r9)
  l1 : (mov32rr rax r9).length = 3
  i2 : Ins (kr + 3) (alu64ri32 .add rax 4)
  l2 : (alu64ri32 .add rax 4).length = 4
  i3 : Ins (kr + 7) (cmp64rm rax rcx 176)
  l3 : (cmp64rm rax rcx 176).length = 7
  j3 : Ins (kr + 7 + (cmp64rm rax rcx 176).length)
    (jccRel32 .a (toward (kr + 7 + (cmp64rm rax rcx 176).length + 6) 1288))
  d3 : BitVec.ofNat 64 (kr + 7 + (cmp64rm rax rcx 176).length + 6) +
    (toward (kr + 7 + (cmp64rm rax rcx 176).length + 6) 1288).toBitVec.signExtend 64 =
      BitVec.ofNat 64 1288

theorem stackRecheck1 : StackRecheckAt 1474 := by constructor <;> decide +kernel
theorem stackRecheck2 : StackRecheckAt 1539 := by constructor <;> decide +kernel

private theorem stackRecheck_run {kr : Nat} {c : UInt64}
    (P : Placed prof ver env img J res s0)
    (hE : ProbeEntry ver cfg prof.feat env HL m s0 hp top)
    (S : StackRecheckAt kr) (q2 : c.toNat / 2 ^ 32 = 2)
    (h0 : At s0 (Addr.add env.code.base J) (Looks env s0 hp) kr g s)
    (hg9 : g.get r9 = c.toBitVec) (hT : g.get rcx = Addr.add env.stack.base top) :
    ExecReach prof s (fun s' => ∃ g', Keep [rax] g g' ∧
      ((At s0 (Addr.add env.code.base J) (Looks env s0 hp) (kr + 20) g' s' ∧
        WinPtr HL m c.toNat 4 true
          (rd64 s0.proc.mm.mem (Addr.add env.stack.base (top + 168)) + c.toBitVec) ∧
        c.toNat % 2 ^ 32 + 4 ≤ m.stack.data.size) ∨
        At s0 (Addr.add env.code.base J) (Looks env s0 hp) 1288 g' s')) := by
  have C : Code prof s0 (Addr.add env.code.base J) (Looks env s0 hp) := placed_code P hE
  have hbel := hE.below
  have htop := hE.topIn
  have hroom := hE.room
  have hcn : c.toBitVec.toNat = c.toNat := rfl
  refine ExecReach.trans (ExecReach.of_steps (h0.mov32 C rax r9 S.i1)) fun s1 h1 => ?_
  rw [S.l1, hg9] at h1
  refine ExecReach.trans (ExecReach.of_steps (h1.addri C rax 4 S.i2)) fun s2 h2 => ?_
  have ev : (c.toBitVec.setWidth 32).setWidth 64 + (4 : Int32).toBitVec.signExtend 64 =
      BitVec.ofNat 64 (c.toNat % 2 ^ 32 + 4) := by
    rw [show (4 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 4 by decide +kernel]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hcn]
    omega
  rw [S.l2, gprs_get_set_self, ev] at h2
  let g2 := (g.set rax ((c.toBitVec.setWidth 32).setWidth 64)).set rax
    (BitVec.ofNat 64 (c.toNat % 2 ^ 32 + 4))
  have k2 : Keep [rax] g g2 := keep_set (keep_set (Keep.refl _ _) (by simp)) (by simp)
  have a2 : g2.get rax = BitVec.ofNat 64 (c.toNat % 2 ^ 32 + 4) := gprs_get_set_self _ _ _
  have c2 : g2.get rcx = Addr.add env.stack.base top :=
    (k2 rcx (by decide)).trans hT
  have t3 := At.cmpStk P hE (k := kr + 7) h2 rax rcx 176 (top + 176) 1288 _ (by omega) (by omega)
    (by rw [c2]; exact addr_up (c := 176) (by decide +kernel) rfl) rfl S.i3 S.j3 S.d3
    (by decide +kernel)
  refine ExecReach.of_steps (t3.mono fun s3 h3 => ?_)
  rw [a2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c.toNat % 2 ^ 32 + 4 < 2 ^ 64 by omega),
    S.l3, show kr + 7 + 7 + 6 = kr + 20 by omega] at h3
  by_cases q3 : (rd64 s0.proc.mm.mem (Addr.add env.stack.base (top + 176))).toNat <
      c.toNat % 2 ^ 32 + 4
  · rw [ite_eq_left q3] at h3
    exact ⟨g2, k2, .inr h3⟩
  · rw [ite_eq_right q3] at h3
    exact ⟨g2, k2, .inl ⟨h3, stack_row hE q2 (Nat.not_lt.mp q3),
      Nat.le_trans (Nat.not_lt.mp q3) (stack_len hE)⟩⟩

private theorem cmp_tail {a b c : UInt64}
    (P : Placed prof ver env img J res s0)
    (hE : ProbeEntry ver cfg prof.feat env HL m s0 hp top)
    (hn8 : 8 ≤ n) (hlt : n < 2750) (hu : 10 ≤ (s0.cpu.gpr.get r15).toNat)
    (q2 : c.toNat / 2 ^ 32 = 2) (q3 : c.toNat % 2 ^ 32 + 4 ≤ m.stack.data.size)
    (q4 : c.toNat % 4 = 0)
    (wD : WinPtr HL m c.toNat 4 true
      (rd64 s0.proc.mm.mem (Addr.add env.stack.base (top + 168)) + c.toBitVec))
    (hc : s0.cpu.gpr.get r9 = c.toBitVec) (hn : s0.cpu.gpr.get r8 = BitVec.ofNat 64 n)
    (e11 : Entered env s0 hp g)
    (h11 : At s0 (Addr.add env.code.base J) (Looks env s0 hp) 730 g s)
    (w10 : WinPtr HL m a.toNat n false (g.get rdx))
    (w11 : WinPtr HL m b.toNat n false (g.get rbx)) :
    ExecReach prof s (Differed prof ver env HL m s0 hp a b c n) := by
  have C : Code prof s0 (Addr.add env.code.base J) (Looks env s0 hp) := placed_code P hE
  have hbel := hE.below
  have htop := hE.topIn
  have hroom := hE.room
  have g8 : ∀ {q : Gprs}, Entered env s0 hp q → q.get r8 = BitVec.ofNat 64 n :=
    fun h => (h.reg r8 (by decide)).trans hn
  have g9 : ∀ {q : Gprs}, Entered env s0 hp q → q.get r9 = c.toBitVec :=
    fun h => (h.reg r9 (by decide)).trans hc
  have st : ∀ {q : Gprs} {r : X64Reg} (v : BitVec 64), r ∈ [rax, rcx, rdx, rbx] →
      Entered env s0 hp q → Entered env s0 hp (q.set r v) := fun {q r} v hr h =>
    h.trans (rs := [r]) (keep_set (Keep.refl _ _) (by simp))
      (by intro q' hq'; rw [List.mem_singleton.mp hq']; exact hr)
  have S := sees P hE h11
  obtain ⟨wa, oa, l1, -⟩ := lies_of_winPtr w10 S.mapped
  obtain ⟨wb, ob, l2, -⟩ := lies_of_winPtr w11 S.mapped
  have h11' : At s (Addr.add env.code.base J)
      (fun mem vec => mem = s.proc.mm.mem ∧ Looks env s0 hp mem vec) 730 g s := by
    obtain ⟨mem, vec, cf, zf, is, hM⟩ := h11
    exact ⟨mem, vec, cf, zf, by rw [S.pkru, S.df]; exact is, is.mem.symm, hM⟩
  have Z : CmpOk prof s (Addr.add env.code.base J)
      (fun mem vec => mem = s.proc.mm.mem ∧ Looks env s0 hp mem vec) (g.get rdx) (g.get rbx) n :=
    { code := fun {t k g' o bs} ht hi => by
        obtain ⟨mem, vec, cf, zf, is, -, hM⟩ := ht
        exact C (k := k) (g := g') ⟨mem, vec, cf, zf, by rw [← S.pkru, ← S.df]; exact is, hM⟩ hi
      mem := fun h => h.1, readA := l1.read, readB := l2.read }
  refine ExecReach.trans (cmpDiff_run Z hn8 hlt h11' (addr_add_zero _).symm
    (addr_add_zero _).symm (g8 e11)) fun s12 h12 => ?_
  obtain ⟨g12, h12', em, k12, hdiff⟩ := h12.rebase S.pkru S.df
  have e12 := e11.trans k12 (by simp)
  refine ExecReach.trans (ExecReach.of_steps (h12'.loadStk P hE rcx rsp 64 (hp + 56) _
    (by omega) (by omega)
    (by rw [e12.2]; exact addr_up (c := 64) (by decide +kernel) (by omega)) hE.entry
    (by decide +kernel))) fun s13 h13 => ?_
  have e13 := st (Addr.add env.stack.base top) (r := rcx) (by simp) e12
  refine ExecReach.trans (ExecReach.of_steps (At.loadStk P hE (k := 887) h13 rcx rcx 168 (top + 168)
    _ (by omega) (by omega)
    (by rw [gprs_get_set_self]; exact addr_up (c := 168) (by decide +kernel) rfl) rfl
    (by decide +kernel))) fun s14 h14 => ?_
  have e14 := st (rd64 s0.proc.mm.mem (Addr.add env.stack.base (top + 168))) (r := rcx) (by simp) e13
  refine ExecReach.trans (ExecReach.of_steps (At.addrr C (k := 894) h14 rcx r9 (by decide +kernel)))
    fun s15 h15 => ?_
  rw [g9 e14, gprs_get_set_self] at h15
  have e15 := st (rd64 s0.proc.mm.mem (Addr.add env.stack.base (top + 168)) + c.toBitVec)
    (r := rcx) (by simp) e14
  have a15 : (((g12.set rcx (Addr.add env.stack.base top)).set rcx
      (rd64 s0.proc.mm.mem (Addr.add env.stack.base (top + 168)))).set rcx
      (rd64 s0.proc.mm.mem (Addr.add env.stack.base (top + 168)) + c.toBitVec)).get rax = g12.rax := by
    simp only [gprs_get_set_ne _ (show rcx ≠ rax by decide)]; rfl
  have c15 := gprs_get_set_self ((g12.set rcx (Addr.add env.stack.base top)).set rcx
    (rd64 s0.proc.mm.mem (Addr.add env.stack.base (top + 168)))) rcx
    (rd64 s0.proc.mm.mem (Addr.add env.stack.base (top + 168)) + c.toBitVec)
  generalize ((g12.set rcx (Addr.add env.stack.base top)).set rcx
    (rd64 s0.proc.mm.mem (Addr.add env.stack.base (top + 168)))).set rcx
    (rd64 s0.proc.mm.mem (Addr.add env.stack.base (top + 168)) + c.toBitVec) = g15 at h15 e15 a15 c15
  have S5 := sees P hE h15
  obtain ⟨wd, od, ld, sd⟩ := lies_of_winPtr wD S5.mapped
  have z := fillOk_of_lies P S5.loaded S5.env_ok S5.mapped ld
  have f0 := fill_start (n := 4) h15
    (D := rd64 s0.proc.mm.mem (Addr.add env.stack.base (top + 168)) + c.toBitVec)
    (V := fun i => ((g12.rax.setWidth 32) >>> (8 * i)).setWidth 8) S5.env_ok.noalias
  have hw := Fill.perm (prof := prof) f0 z.write
  have bw := Fill.bytes z f0 (k' := 897) (bs := mov32mr rcx 0 rax) (by decide +kernel)
  refine ExecReach.trans (ExecReach.of_steps (Fill.store z f0 (k' := 899) (o := 0) (m := 4)
    (by omega) fun mem vec cf zf is _ =>
      ⟨toBytesLE ((g15.get rax).setWidth 32) 4, zellicX86_toBytesLE_length _ _, fun j hj => ?_, ?_⟩))
    fun s16 h16 => ?_
  · rw [toBytesLE_getElem, a15, Nat.zero_add]
  · exact K.mov32mr is rcx 0 rax 899 ⟨_, 4⟩ 0 bw hw (by show 0 + 4 ≤ 4; omega)
      (by rw [c15]; exact (congrArg (· + (0 : Int32).toBitVec.signExtend 64)
        (addr_add_zero _).symm).trans (addr_up (c := 0) (by decide +kernel) rfl)) rfl
  refine ExecReach.trans (ExecReach.of_steps (At.jmp (fill_code z) h16 1112 (by decide +kernel)
    (by decide +kernel) (by decide +kernel))) fun s17 h17 => ?_
  have hF : Filled s15 (Addr.add env.code.base J)
      (rd64 s0.proc.mm.mem (Addr.add env.stack.base (top + 168)) + c.toBitVec) 4
      (fun i => ((g12.rax.setWidth 32) >>> (8 * i)).setWidth 8) g15 s17 :=
    ⟨g15, Fill.mono (k' := 1112) h17 rfl rfl fun j hj _ => .inr ⟨by omega, by omega⟩, Keep.refl _ _⟩
  have same_bytes : ∀ {va : Nat} {wr : Bool} {X : Addr} {w : Owner} {o : Nat},
      Lies prof.feat env HL m s va n wr X w o → ∀ i, i < n →
      s.proc.mm.mem.readByte (Addr.add X i) = s15.proc.mm.mem.readByte (Addr.add X i) := by
    intro va wr X w o hl i hi
    have hsep := S.mapped.owned_sep _ (owns_of_valid hl.valid)
    have hf := hl.fits
    have hW := fastW_other (hi := hp) (S.mapped.owned_canon _ (owns_of_valid hl.valid))
      hsep.2.1 hsep.1 (o := o) (n := n) (by omega) hf i hi
    rw [← hl.eq] at hW
    exact (S.frame.read _ hW).trans (S5.frame.read _ hW).symm
  have hdiff' : Diff (fun i => s15.proc.mm.mem.readByte (Addr.add (g.get rdx) i))
      (fun i => s15.proc.mm.mem.readByte (Addr.add (g.get rbx) i)) n (g12.rax.setWidth 32) :=
    hdiff.congr (same_bytes l1) (same_bytes l2)
  exact (leave_run hE S5.frame S5.pkru S5.df z S5.mapped ld hF e15).mono fun s' h' =>
    ⟨s15, _, _, _, _, S5.mapped, S5.env_ok, w10, w11, wD, q2, q3, q4, by omega, hlt, hu, hdiff', h'⟩

theorem cmp_whole {arch : X64Arch} {sys : SyscallHandler}
    {H : HostCallContract ver arch.profile env sys} {tl : Nat}
    (LP : LazyPlaced arch H cfg img J res tl s0)
    (hE : ProbeEntry ver cfg arch.profile.feat env HL m s0 hp top)
    (hR : LazyReady arch.profile env HL m hp s0) {a b c : UInt64}
    (ha : s0.cpu.gpr.get rdi = a.toBitVec) (hb : s0.cpu.gpr.get rsi = b.toBitVec)
    (hc : s0.cpu.gpr.get r9 = c.toBitVec)
    (hn : s0.cpu.gpr.get r8 = BitVec.ofNat 64 n) (hn64 : n < 2 ^ 64)
    (h0 : ∃ vec cf zf, Is s0.cpu.pkru s0.cpu.rflags.df s
      ⟨Addr.add (Addr.add env.code.base J) 539, s0.cpu.gpr, s0.proc.mm.mem, vec, cf, zf⟩) :
    X64Arch.OReach arch H s (fun s' => ∃ HL' s0',
      Rebased arch.profile ver cfg env img HL m hp top s0 HL' s0' ∧
      (Refused env J s0' hp s' ∨ Differed arch.profile ver env HL' m s0' hp a b c n s')) := by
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
        (Refused env J s0' hp s' ∨ Differed arch.profile ver env HL' m s0' hp a b c n s')) :=
    fun hReb hq ht => (lift (refuse_run (P.rebase hReb.loaded) hReb.probe hq ht)).mono
      fun _ hr => ⟨_, _, hReb, .inl hr⟩
  have hbel := hE.below
  have htop := hE.topIn
  have hroom := hE.room
  refine X64Arch.OReach.trans (lift (enter_run P hE enterD h0)) ?_
  rintro s1 ⟨g1, e1, ⟨h1, hT, hu, hlt⟩ | h1⟩
  case inr => exact no R0 e1 h1
  have hn8 : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn64
  rw [hn, hn8] at hlt
  have g8 : ∀ {s0' : State} {q : Gprs}, s0'.cpu = s0.cpu → Entered env s0' hp q →
      q.get r8 = BitVec.ofNat 64 n := fun hcp h => (h.reg r8 (by decide)).trans (by rw [hcp]; exact hn)
  have g9 : ∀ {s0' : State} {q : Gprs}, s0'.cpu = s0.cpu → Entered env s0' hp q →
      q.get r9 = c.toBitVec := fun hcp h => (h.reg r9 (by decide)).trans (by rw [hcp]; exact hc)
  have gd : ∀ {s0' : State} {q : Gprs}, s0'.cpu = s0.cpu → Entered env s0' hp q →
      q.get rdi = a.toBitVec := fun hcp h => (h.reg rdi (by decide)).trans (by rw [hcp]; exact ha)
  have gs : ∀ {s0' : State} {q : Gprs}, s0'.cpu = s0.cpu → Entered env s0' hp q →
      q.get rsi = b.toBitVec := fun hcp h => (h.reg rsi (by decide)).trans (by rw [hcp]; exact hb)
  have hc64 := c.toNat_lt
  have hcn : c.toBitVec.toNat = c.toNat := rfl
  have st : ∀ {q : Gprs} {r : X64Reg} (v : BitVec 64), r ∈ [rax, rcx, rdx, rbx] →
      Entered env s0 hp q → Entered env s0 hp (q.set r v) := fun {q r} v hr h =>
    h.trans (rs := [r]) (keep_set (Keep.refl _ _) (by simp))
      (by intro q' hq'; rw [List.mem_singleton.mp hq']; exact hr)
  -- eight bytes or more
  have t2 := At.cmpri C (k := 578) h1 r8 8 .b 1288 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl
  refine X64Arch.OReach.trans (lift (ExecReach.of_steps t2)) fun s2 h2 => ?_
  rw [g8 rfl e1, X64MemRoutine.below (c := 8) 8 (by decide +kernel) hn64] at h2
  by_cases h8 : n < 8
  · simp only [ccVal, h8, decide_true, ↓reduceIte] at h2; exact no R0 e1 h2
  simp only [ccVal, h8, decide_false, Bool.false_eq_true, ↓reduceIte] at h2
  -- the result's place
  refine X64Arch.OReach.trans (lift (ExecReach.of_steps
    (At.mov32 C (k := 588) h2 rax r9 (by decide +kernel)))) fun s3 h3 => ?_
  rw [g9 rfl e1] at h3
  have e3 := st ((c.toBitVec.setWidth 32).setWidth 64) (r := rax) (by simp) e1
  refine X64Arch.OReach.trans (lift (ExecReach.of_steps
    (At.addri C (k := 591) h3 rax 4 (by decide +kernel)))) fun s4 h4 => ?_
  have ev : (c.toBitVec.setWidth 32).setWidth 64 + (4 : Int32).toBitVec.signExtend 64 =
      BitVec.ofNat 64 (c.toNat % 2 ^ 32 + 4) := by
    rw [show (4 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 4 by decide +kernel]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hcn]
    omega
  rw [gprs_get_set_self, ev] at h4
  have e4 := st (BitVec.ofNat 64 (c.toNat % 2 ^ 32 + 4)) (r := rax) (by simp) e3
  refine X64Arch.OReach.trans (lift (ExecReach.of_steps
    (At.movrr C (k := 595) h4 rdx r9 (by decide +kernel)))) fun s5 h5 => ?_
  rw [g9 rfl e4] at h5
  have e5 := st c.toBitVec (r := rdx) (by simp) e4
  refine X64Arch.OReach.trans (lift (ExecReach.of_steps
    (At.shift C (k := 598) h5 .shr rdx 32 (by decide +kernel)))) fun s6 h6 => ?_
  have et : evalX64Shift .shr c.toBitVec ((32 : UInt8).toNat % 64) =
      BitVec.ofNat 64 (c.toNat / 2 ^ 32) := by
    rw [evalShr32]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, hcn]
    omega
  rw [gprs_get_set_self, et] at h6
  have e6 := st (BitVec.ofNat 64 (c.toNat / 2 ^ 32)) (r := rdx) (by simp) e5
  have o6 := gprs_get_set_self (((g1.set rax ((c.toBitVec.setWidth 32).setWidth 64)).set rax
    (BitVec.ofNat 64 (c.toNat % 2 ^ 32 + 4))).set rdx c.toBitVec) rdx
    (BitVec.ofNat 64 (c.toNat / 2 ^ 32))
  have a6 : ((((g1.set rax ((c.toBitVec.setWidth 32).setWidth 64)).set rax
      (BitVec.ofNat 64 (c.toNat % 2 ^ 32 + 4))).set rdx c.toBitVec).set rdx
      (BitVec.ofNat 64 (c.toNat / 2 ^ 32))).get rax = BitVec.ofNat 64 (c.toNat % 2 ^ 32 + 4) := by
    rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_self]
  have T6 : ((((g1.set rax ((c.toBitVec.setWidth 32).setWidth 64)).set rax
      (BitVec.ofNat 64 (c.toNat % 2 ^ 32 + 4))).set rdx c.toBitVec).set rdx
      (BitVec.ofNat 64 (c.toNat / 2 ^ 32))).get rcx = Addr.add env.stack.base top := by
    simp only [gprs_get_set_ne _ (show rax ≠ rcx by decide),
      gprs_get_set_ne _ (show rdx ≠ rcx by decide)]; exact hT
  generalize (((g1.set rax ((c.toBitVec.setWidth 32).setWidth 64)).set rax
    (BitVec.ofNat 64 (c.toNat % 2 ^ 32 + 4))).set rdx c.toBitVec).set rdx
    (BitVec.ofNat 64 (c.toNat / 2 ^ 32)) = g6 at h6 e6 o6 a6 T6
  have t7 := At.cmpri C (k := 602) h6 rdx 2 .ne 1288 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl
  refine X64Arch.OReach.trans (lift (ExecReach.of_steps t7)) fun s7 h7 => ?_
  rw [o6, same (c := 2) 2 (by decide +kernel) (by omega)] at h7
  by_cases q2 : c.toNat / 2 ^ 32 = 2
  case neg => simp only [ccVal, q2, decide_false, Bool.not_false, ↓reduceIte] at h7; exact no R0 e6 h7
  simp only [ccVal, q2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h7
  have t8 := At.cmpStk P hE (k := 612) h7 rax rcx 176 (top + 176) 1288 _ (by omega) (by omega)
    (by rw [T6]; exact addr_up (c := 176) (by decide +kernel) rfl) rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine X64Arch.OReach.trans (lift (ExecReach.of_steps t8)) fun s8 h8' => ?_
  rw [a6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c.toNat % 2 ^ 32 + 4 < 2 ^ 64 by omega)] at h8'
  by_cases q3 : (rd64 s0.proc.mm.mem (Addr.add env.stack.base (top + 176))).toNat <
      c.toNat % 2 ^ 32 + 4
  · rw [ite_eq_left q3] at h8'; exact no R0 e6 h8'
  rw [ite_eq_right q3] at h8'
  have wD0 := stack_row hE q2 (Nat.not_lt.mp q3)
  have q3_0 := Nat.le_trans (Nat.not_lt.mp q3) (stack_len hE)
  have t9 := At.br C (k := 625) h8' .ne 1288 (k1 := 632) (g' := g6) (x := false)
    (y := g6.get r9 &&& (3 : Int32).toBitVec.signExtend 64 == 0)
    (fun mem vec cf zf is _ => K.test64ri is r9 3 _ (C h8' (by decide +kernel)) rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
  refine X64Arch.OReach.trans (lift (ExecReach.of_steps t9)) fun s9 h9 => ?_
  rw [g9 rfl e6] at h9
  have hal : (c.toBitVec &&& (3 : Int32).toBitVec.signExtend 64).toNat = c.toNat % 4 := by
    rw [BitVec.toNat_and, show ((3 : Int32).toBitVec.signExtend 64).toNat = 2 ^ 2 - 1 by decide +kernel,
      Nat.and_two_pow_sub_one_eq_mod, hcn]
  by_cases q4 : c.toNat % 4 = 0
  case neg =>
    rw [show (c.toBitVec &&& (3 : Int32).toBitVec.signExtend 64 == 0) = false from
      beq_eq_false_iff_ne.mpr fun h => q4 (by rw [← hal, h]; rfl)] at h9
    exact no R0 e6 h9
  rw [show (c.toBitVec &&& (3 : Int32).toBitVec.signExtend 64 == 0) = true from
    beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by rw [hal, q4]; rfl))] at h9
  replace h9 := h9.cast (k' := 638) rfl rfl
  -- continuation from 684 (second operand `rsi -> rbx`, possibly after operand 1 rebased `HL`)
  have after1 : ∀ (HL₁ : HostLayout) (s0₁ t1 : State) (g10 : Gprs),
      Rebased arch.profile ver cfg env img HL m hp top s0 HL₁ s0₁ →
      Entered env s0₁ hp g10 →
      At s0₁ (Addr.add env.code.base J) (Looks env s0₁ hp) 684 g10 t1 →
      WinPtr HL₁ m a.toNat n false (g10.get rdx) →
      g10.get rcx = Addr.add env.stack.base top →
      WinPtr HL₁ m c.toNat 4 true
        (rd64 s0₁.proc.mm.mem (Addr.add env.stack.base (top + 168)) + c.toBitVec) →
      c.toNat % 2 ^ 32 + 4 ≤ m.stack.data.size →
      X64Arch.OReach arch H t1 (fun s' => ∃ HL' s0',
        Rebased arch.profile ver cfg env img HL m hp top s0 HL' s0' ∧
        (Refused env J s0' hp s' ∨ Differed arch.profile ver env HL' m s0' hp a b c n s')) := by
    intro HL₁ s0₁ t1 g10 R₁ e10 h10 w10 T10 wD₁ q3₁
    have LP₁ := LP.rebase R₁.loaded
    have P₁ := LP₁.toPlaced
    refine X64Arch.OReach.trans (lift (findTo_run regsSi P₁ R₁.probe (wr := false) rfl lookD2
      extD2To (by simp) (by omega) hlt h10 (gs R₁.cpu e10) (g8 R₁.cpu e10) T10 e10.2)) ?_
    rintro s11 ⟨g11, k11, ⟨h11, w11, -⟩ | h11⟩
    · have e11 := e10.trans k11 (by simp)
      have d11 : g11.get rdx = g10.get rdx := k11 rdx (by decide)
      exact (lift (cmp_tail P₁ R₁.probe (by omega) hlt (by rw [R₁.cpu]; exact hu) q2 q3₁ q4 wD₁
        (by rw [R₁.cpu]; exact hc) (by rw [R₁.cpu]; exact hn) e11 h11
        (by rw [d11]; exact w10) w11)).mono fun _ hd' => ⟨HL₁, s0₁, R₁, .inr hd'⟩
    -- cold lazy-read fallback at 1499 for operand 2 (`rsi -> rbx`)
    have e11 := e10.trans k11 (by simp)
    refine X64Arch.OReach.trans (lazyHead_run regsSi LP₁ R₁.probe R₁.ready (by simp) lazyD2
      (by omega) hlt h11 (gs R₁.cpu e11) (g8 R₁.cpu e11) e11.2) ?_
    rintro s12 ⟨HL₂, s0₂, g12, R₂', k12, ⟨h12, w12, T12⟩ | h12⟩
    case inr =>
      have R₂ := R₁.trans R₂'
      have e12 : Entered env s0₂ hp g12 := by
        unfold Entered; rw [R₂'.cpu]; exact (e11.trans k12 (by simp))
      exact no R₂ e12 h12
    have R₂ := R₁.trans R₂'
    have e12 : Entered env s0₂ hp g12 := by
      unfold Entered; rw [R₂'.cpu]; exact (e11.trans k12 (by simp))
    have P₂ := P.rebase R₂.loaded
    have C₂ : Code arch.profile s0₂ (Addr.add env.code.base J) (Looks env s0₂ hp) :=
      placed_code P₂ R₂.probe
    refine X64Arch.OReach.trans (lift (stackRecheck_run P₂ R₂.probe stackRecheck2 q2 h12
      (g9 R₂.cpu e12) T12)) ?_
    rintro s13 ⟨g13, k13, ⟨h13, wD₂, q3₂⟩ | h13⟩
    case inr => exact no R₂ (e12.trans k13 (by simp)) h13
    have e13 := e12.trans k13 (by simp)
    have b13 : g13.get rbx = g12.get rbx := k13 rbx (by decide)
    have T13 : g13.get rcx = Addr.add env.stack.base top := (k13 rcx (by decide)).trans T12
    refine X64Arch.OReach.trans (lift (look_run regsDi P₂ R₂.probe (wr := false) rfl lookD2Re
      (by omega) hlt h13 (gd R₂.cpu e13) (g8 R₂.cpu e13) T13)) ?_
    rintro s14 ⟨g14, k14, ⟨h14, w14⟩ | h14⟩
    · have e14 := e13.trans k14 (by simp)
      have b14 : g14.get rbx = g12.get rbx := (k14 rbx (by decide)).trans b13
      refine X64Arch.OReach.trans (lift (ExecReach.of_steps
        (At.jmp C₂ (k := 1605) h14 730 (by decide +kernel) (by decide +kernel) (by decide +kernel))))
        fun s15 h15 => ?_
      exact (lift (cmp_tail P₂ R₂.probe (by omega) hlt (by rw [R₂.cpu]; exact hu) q2 q3₂ q4 wD₂
        (by rw [R₂.cpu]; exact hc) (by rw [R₂.cpu]; exact hn) e14 h15 w14
        (by rw [b14]; exact w12))).mono fun _ hd' => ⟨HL₂, s0₂, R₂, .inr hd'⟩
    · have e14 := e13.trans k14 (by simp)
      have b14 : g14.get rbx = g12.get rbx := (k14 rbx (by decide)).trans b13
      refine X64Arch.OReach.trans (lift (ext_run regsDi P₂ R₂.probe (wr := false) (by simp) extD2Re (by omega)
        hlt h14 (gd R₂.cpu e14) (g8 R₂.cpu e14) e14.2)) ?_
      rintro s15 ⟨g15, k15, ⟨h15, w15, -⟩ | h15⟩
      case inr => exact no R₂ (e14.trans k15 (by simp)) h15
      have e15 := e14.trans k15 (by simp)
      have b15 : g15.get rbx = g12.get rbx := (k15 rbx (by decide)).trans b14
      exact (lift (cmp_tail P₂ R₂.probe (by omega) hlt (by rw [R₂.cpu]; exact hu) q2 q3₂ q4 wD₂
        (by rw [R₂.cpu]; exact hc) (by rw [R₂.cpu]; exact hn) e15 h15 w15
        (by rw [b15]; exact w12))).mono fun _ hd' => ⟨HL₂, s0₂, R₂, .inr hd'⟩
  -- first operand (`rdi -> rdx`)
  refine X64Arch.OReach.trans (lift (findTo_run regsDi P hE (wr := false) rfl lookD1 extD1To
    (by simp) (by omega) hlt h9 (gd rfl e6) (g8 rfl e6) T6 e6.2)) ?_
  rintro s10 ⟨g10, k10, ⟨h10, w10, T10⟩ | h10⟩
  · exact after1 HL s0 s10 g10 R0 (e6.trans k10 (by simp)) h10 w10 T10 wD0 q3_0
  -- cold lazy-read fallback at 1434 for operand 1 (`rdi -> rdx`)
  have e10 := e6.trans k10 (by simp)
  refine X64Arch.OReach.trans (lazyHead_run regsDi LP hE hR (by simp) lazyD1 (by omega) hlt h10
    (gd rfl e10) (g8 rfl e10) e10.2) ?_
  rintro s11 ⟨HL₁, s0₁, g11, R₁, k11, ⟨h11, w11, T11⟩ | h11⟩
  case inr =>
    have e11 : Entered env s0₁ hp g11 := by
      unfold Entered; rw [R₁.cpu]; exact (e10.trans k11 (by simp))
    exact no R₁ e11 h11
  have e11 : Entered env s0₁ hp g11 := by
    unfold Entered; rw [R₁.cpu]; exact (e10.trans k11 (by simp))
  have P₁ := P.rebase R₁.loaded
  have C₁ : Code arch.profile s0₁ (Addr.add env.code.base J) (Looks env s0₁ hp) :=
    placed_code P₁ R₁.probe
  refine X64Arch.OReach.trans (lift (stackRecheck_run P₁ R₁.probe stackRecheck1 q2 h11
    (g9 R₁.cpu e11) T11)) ?_
  rintro s12 ⟨g12, k12, ⟨h12, wD₁, q3₁⟩ | h12⟩
  case inr => exact no R₁ (e11.trans k12 (by simp)) h12
  have e12 := e11.trans k12 (by simp)
  have d12 : g12.get rdx = g11.get rdx := k12 rdx (by decide)
  have T12 : g12.get rcx = Addr.add env.stack.base top := (k12 rcx (by decide)).trans T11
  refine X64Arch.OReach.trans (lift (ExecReach.of_steps
    (At.jmp C₁ (k := 1494) h12 684 (by decide +kernel) (by decide +kernel) (by decide +kernel))))
    fun s13 h13 => ?_
  exact after1 HL₁ s0₁ s13 g12 R₁ e12 h13 (by rw [d12]; exact w11) T12 wD₁ q3₁

end

#trjitt_verify_axioms cmp_whole

end Trjitt.Backend.X64MemRoutine
