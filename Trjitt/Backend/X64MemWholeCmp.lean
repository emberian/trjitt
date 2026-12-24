import Trjitt.Backend.X64MemWhole

/-!
# `sol_memcmp_`, whole
-/

namespace Trjitt.Backend.X64MemRoutine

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
def Differed (prof : Profile) (ver : Version) (env : HostEnv) (HL : HostLayout) (m : GuestMem) (s0 : State) (hp : Nat) (a b c : UInt64) (n : Nat) (s' : State) : Prop :=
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
    ∃ g', At s0 e M 818 g' s ∧ s.proc.mm.mem = sC.proc.mm.mem ∧ Keep [rax, rcx, rdx, rbx] g g' ∧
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
    refine Nat.le_trans (X64OpSimWinGuard.effLen_le _) ?_
    show (if m.stack.writable then m.stack.data.size else 0) ≤ _
    split <;> omega

theorem cmp_whole (P : Placed prof ver env img J res s0) (hE : ProbeEntry ver cfg prof.feat env HL m s0 hp top) {a b c : UInt64}
    (ha : s0.cpu.gpr.get rdi = a.toBitVec) (hb : s0.cpu.gpr.get rsi = b.toBitVec) (hc : s0.cpu.gpr.get r9 = c.toBitVec)
    (hn : s0.cpu.gpr.get r8 = BitVec.ofNat 64 n) (hn64 : n < 2 ^ 64)
    (h0 : ∃ vec cf zf, Is s0.cpu.pkru s0.cpu.rflags.df s ⟨Addr.add (Addr.add env.code.base J) 539, s0.cpu.gpr, s0.proc.mm.mem, vec, cf, zf⟩) :
    ExecReach prof s (fun s' => Refused env J s0 hp s' ∨ Differed prof ver env HL m s0 hp a b c n s') := by
  have C : Code prof s0 (Addr.add env.code.base J) (Looks env s0 hp) := placed_code P hE
  have no : ∀ {t : State} {q : Gprs}, Entered env s0 hp q → At s0 (Addr.add env.code.base J) (Looks env s0 hp) 1214 q t →
      ExecReach prof t (fun s' => Refused env J s0 hp s' ∨ Differed prof ver env HL m s0 hp a b c n s') := fun hq ht =>
    (refuse_run P hE hq ht).mono fun _ => Or.inl
  have hbel := hE.below
  have htop := hE.topIn
  have hroom := hE.room
  refine ExecReach.trans (enter_run P hE enterD h0) ?_
  rintro s1 ⟨g1, e1, ⟨h1, hT, hu, hlt⟩ | h1⟩
  case inr => exact no e1 h1
  have hn8 : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn64
  rw [hn, hn8] at hlt
  have g8 : ∀ {q : Gprs}, Entered env s0 hp q → q.get r8 = BitVec.ofNat 64 n := fun h => (h.reg r8 (by decide)).trans hn
  have g9 : ∀ {q : Gprs}, Entered env s0 hp q → q.get r9 = c.toBitVec := fun h => (h.reg r9 (by decide)).trans hc
  have hc64 := c.toNat_lt
  have hcn : c.toBitVec.toNat = c.toNat := rfl
  have st : ∀ {q : Gprs} {r : X64Reg} (v : BitVec 64), r ∈ [rax, rcx, rdx, rbx] → Entered env s0 hp q → Entered env s0 hp (q.set r v) := fun {q r} v hr h =>
    h.trans (rs := [r]) (keep_set (Keep.refl _ _) (by simp)) (by intro q' hq'; rw [List.mem_singleton.mp hq']; exact hr)
  -- eight bytes or more
  have t2 := At.cmpri C (k := 578) h1 r8 8 .b 1214 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
  refine ExecReach.trans (ExecReach.of_steps t2) fun s2 h2 => ?_
  rw [g8 e1, X64MemRoutine.below (c := 8) 8 (by decide +kernel) hn64] at h2
  by_cases h8 : n < 8
  · simp only [ccVal, h8, decide_true, ↓reduceIte] at h2; exact no e1 h2
  simp only [ccVal, h8, decide_false, Bool.false_eq_true, ↓reduceIte] at h2
  -- the result's place
  refine ExecReach.trans (ExecReach.of_steps (At.mov32 C (k := 588) h2 rax r9 (by decide +kernel))) fun s3 h3 => ?_
  rw [g9 e1] at h3
  have e3 := st ((c.toBitVec.setWidth 32).setWidth 64) (r := rax) (by simp) e1
  refine ExecReach.trans (ExecReach.of_steps (At.addri C (k := 591) h3 rax 4 (by decide +kernel))) fun s4 h4 => ?_
  have ev : (c.toBitVec.setWidth 32).setWidth 64 + (4 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 (c.toNat % 2 ^ 32 + 4) := by
    rw [show (4 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 4 by decide +kernel]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hcn]
    omega
  rw [gprs_get_set_self, ev] at h4
  have e4 := st (BitVec.ofNat 64 (c.toNat % 2 ^ 32 + 4)) (r := rax) (by simp) e3
  refine ExecReach.trans (ExecReach.of_steps (At.movrr C (k := 595) h4 rdx r9 (by decide +kernel))) fun s5 h5 => ?_
  rw [g9 e4] at h5
  have e5 := st c.toBitVec (r := rdx) (by simp) e4
  refine ExecReach.trans (ExecReach.of_steps (At.shift C (k := 598) h5 .shr rdx 32 (by decide +kernel))) fun s6 h6 => ?_
  have et : evalX64Shift .shr c.toBitVec ((32 : UInt8).toNat % 64) = BitVec.ofNat 64 (c.toNat / 2 ^ 32) := by
    rw [evalShr32]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, hcn]
    omega
  rw [gprs_get_set_self, et] at h6
  have e6 := st (BitVec.ofNat 64 (c.toNat / 2 ^ 32)) (r := rdx) (by simp) e5
  have o6 := gprs_get_set_self (((g1.set rax ((c.toBitVec.setWidth 32).setWidth 64)).set rax (BitVec.ofNat 64 (c.toNat % 2 ^ 32 + 4))).set rdx c.toBitVec) rdx (BitVec.ofNat 64 (c.toNat / 2 ^ 32))
  have a6 : ((((g1.set rax ((c.toBitVec.setWidth 32).setWidth 64)).set rax (BitVec.ofNat 64 (c.toNat % 2 ^ 32 + 4))).set rdx c.toBitVec).set rdx (BitVec.ofNat 64 (c.toNat / 2 ^ 32))).get rax = BitVec.ofNat 64 (c.toNat % 2 ^ 32 + 4) := by
    rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide), gprs_get_set_self]
  have T6 : ((((g1.set rax ((c.toBitVec.setWidth 32).setWidth 64)).set rax (BitVec.ofNat 64 (c.toNat % 2 ^ 32 + 4))).set rdx c.toBitVec).set rdx (BitVec.ofNat 64 (c.toNat / 2 ^ 32))).get rcx = Addr.add env.stack.base top := by
    simp only [gprs_get_set_ne _ (show rax ≠ rcx by decide), gprs_get_set_ne _ (show rdx ≠ rcx by decide)]; exact hT
  generalize (((g1.set rax ((c.toBitVec.setWidth 32).setWidth 64)).set rax (BitVec.ofNat 64 (c.toNat % 2 ^ 32 + 4))).set rdx c.toBitVec).set rdx (BitVec.ofNat 64 (c.toNat / 2 ^ 32)) = g6 at h6 e6 o6 a6 T6
  have t7 := At.cmpri C (k := 602) h6 rdx 2 .ne 1214 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
  refine ExecReach.trans (ExecReach.of_steps t7) fun s7 h7 => ?_
  rw [o6, same (c := 2) 2 (by decide +kernel) (by omega)] at h7
  by_cases q2 : c.toNat / 2 ^ 32 = 2
  case neg => simp only [ccVal, q2, decide_false, Bool.not_false, ↓reduceIte] at h7; exact no e6 h7
  simp only [ccVal, q2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h7
  have t8 := At.cmpStk P hE (k := 612) h7 rax rcx 176 (top + 176) 1214 _ (by omega) (by omega)
    (by rw [T6]; exact addr_up (c := 176) (by decide +kernel) rfl) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ExecReach.trans (ExecReach.of_steps t8) fun s8 h8' => ?_
  rw [a6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c.toNat % 2 ^ 32 + 4 < 2 ^ 64 by omega)] at h8'
  by_cases q3 : (rd64 s0.proc.mm.mem (Addr.add env.stack.base (top + 176))).toNat < c.toNat % 2 ^ 32 + 4
  · rw [ite_eq_left q3] at h8'; exact no e6 h8'
  rw [ite_eq_right q3] at h8'
  have wD := stack_row hE q2 (Nat.not_lt.mp q3)
  have t9 := At.br C (k := 625) h8' .ne 1214 (k1 := 632) (g' := g6) (x := false) (y := g6.get r9 &&& (3 : Int32).toBitVec.signExtend 64 == 0)
    (fun mem vec cf zf is _ => K.test64ri is r9 3 _ (C h8' (by decide +kernel)) rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
  refine ExecReach.trans (ExecReach.of_steps t9) fun s9 h9 => ?_
  rw [g9 e6] at h9
  have hal : (c.toBitVec &&& (3 : Int32).toBitVec.signExtend 64).toNat = c.toNat % 4 := by
    rw [BitVec.toNat_and, show ((3 : Int32).toBitVec.signExtend 64).toNat = 2 ^ 2 - 1 by decide +kernel, Nat.and_two_pow_sub_one_eq_mod, hcn]
  by_cases q4 : c.toNat % 4 = 0
  case neg =>
    rw [show (c.toBitVec &&& (3 : Int32).toBitVec.signExtend 64 == 0) = false from beq_eq_false_iff_ne.mpr fun h => q4 (by rw [← hal, h]; rfl)] at h9
    exact no e6 h9
  rw [show (c.toBitVec &&& (3 : Int32).toBitVec.signExtend 64 == 0) = true from beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by rw [hal, q4]; rfl))] at h9
  replace h9 := h9.cast (k' := 638) rfl rfl
  -- the operands
  refine ExecReach.trans (find_run regsDi P hE (wr := false) rfl lookD1 extD1 (by simp) (by omega) hlt h9 ((e6.reg rdi (by decide)).trans ha) (g8 e6) T6 e6.2) ?_
  rintro s10 ⟨g10, k10, ⟨h10, w10, T10⟩ | h10⟩
  case inr => exact no (e6.trans k10 (by simp)) h10
  have e10 := e6.trans k10 (by simp)
  refine ExecReach.trans (find_run regsSi P hE (wr := false) rfl lookD2 extD2 (by simp) (by omega) hlt h10 ((e10.reg rsi (by decide)).trans hb) (g8 e10) T10 e10.2) ?_
  rintro s11 ⟨g11, k11, ⟨h11, w11, -⟩ | h11⟩
  case inr => exact no (e10.trans k11 (by simp)) h11
  have e11 := e10.trans k11 (by simp)
  have S := sees P hE h11
  obtain ⟨wa, oa, l1, -⟩ := lies_of_winPtr w10 S.mapped
  obtain ⟨wb, ob, l2, -⟩ := lies_of_winPtr w11 S.mapped
  -- the compare, from memory as it stands
  have h11' : At s11 (Addr.add env.code.base J) (fun mem vec => mem = s11.proc.mm.mem ∧ Looks env s0 hp mem vec) 730 g11 s11 := by
    obtain ⟨mem, vec, cf, zf, is, hM⟩ := h11
    exact ⟨mem, vec, cf, zf, by rw [S.pkru, S.df]; exact is, is.mem.symm, hM⟩
  have Z : CmpOk prof s11 (Addr.add env.code.base J) (fun mem vec => mem = s11.proc.mm.mem ∧ Looks env s0 hp mem vec) (g10.get rdx) (g11.get rbx) n :=
    { code := fun {t k g o bs} ht hi => by
        obtain ⟨mem, vec, cf, zf, is, -, hM⟩ := ht
        exact C (k := k) (g := g) ⟨mem, vec, cf, zf, by rw [← S.pkru, ← S.df]; exact is, hM⟩ hi
      mem := fun h => h.1, readA := l1.read, readB := l2.read }
  refine ExecReach.trans (cmpDiff_run Z (by omega) hlt h11' ((k11 rdx (by decide)).trans (addr_add_zero _).symm) (addr_add_zero _).symm (g8 e11)) fun s12 h12 => ?_
  obtain ⟨g12, h12', em, k12, hdiff⟩ := h12.rebase S.pkru S.df
  have e12 := e11.trans k12 (by simp)
  -- the result
  refine ExecReach.trans (ExecReach.of_steps (h12'.loadStk P hE rcx rsp 64 (hp + 56) _ (by omega) (by omega)
    (by rw [e12.2]; exact addr_up (c := 64) (by decide +kernel) (by omega)) hE.entry (by decide +kernel))) fun s13 h13 => ?_
  have e13 := st (Addr.add env.stack.base top) (r := rcx) (by simp) e12
  refine ExecReach.trans (ExecReach.of_steps (At.loadStk P hE (k := 823) h13 rcx rcx 168 (top + 168) _ (by omega) (by omega)
    (by rw [gprs_get_set_self]; exact addr_up (c := 168) (by decide +kernel) rfl) rfl (by decide +kernel))) fun s14 h14 => ?_
  have e14 := st (rd64 s0.proc.mm.mem (Addr.add env.stack.base (top + 168))) (r := rcx) (by simp) e13
  refine ExecReach.trans (ExecReach.of_steps (At.addrr C (k := 830) h14 rcx r9 (by decide +kernel))) fun s15 h15 => ?_
  rw [g9 e14, gprs_get_set_self] at h15
  have e15 := st (rd64 s0.proc.mm.mem (Addr.add env.stack.base (top + 168)) + c.toBitVec) (r := rcx) (by simp) e14
  have a15 : (((g12.set rcx (Addr.add env.stack.base top)).set rcx (rd64 s0.proc.mm.mem (Addr.add env.stack.base (top + 168)))).set rcx (rd64 s0.proc.mm.mem (Addr.add env.stack.base (top + 168)) + c.toBitVec)).get rax = g12.rax := by
    simp only [gprs_get_set_ne _ (show rcx ≠ rax by decide)]; rfl
  have c15 := gprs_get_set_self ((g12.set rcx (Addr.add env.stack.base top)).set rcx (rd64 s0.proc.mm.mem (Addr.add env.stack.base (top + 168)))) rcx (rd64 s0.proc.mm.mem (Addr.add env.stack.base (top + 168)) + c.toBitVec)
  generalize ((g12.set rcx (Addr.add env.stack.base top)).set rcx (rd64 s0.proc.mm.mem (Addr.add env.stack.base (top + 168)))).set rcx (rd64 s0.proc.mm.mem (Addr.add env.stack.base (top + 168)) + c.toBitVec) = g15 at h15 e15 a15 c15
  have S5 := sees P hE h15
  obtain ⟨wd, od, ld, sd⟩ := lies_of_winPtr wD S5.mapped
  have z := fillOk_of_lies P S5.loaded S5.env_ok S5.mapped ld
  have f0 := fill_start (n := 4) h15 (D := rd64 s0.proc.mm.mem (Addr.add env.stack.base (top + 168)) + c.toBitVec)
    (V := fun i => ((g12.rax.setWidth 32) >>> (8 * i)).setWidth 8) S5.env_ok.noalias
  have hw := Fill.perm (prof := prof) f0 z.write
  have bw := Fill.bytes z f0 (k' := 833) (bs := mov32mr rcx 0 rax) (by decide +kernel)
  refine ExecReach.trans (ExecReach.of_steps (Fill.store z f0 (k' := 835) (o := 0) (m := 4) (by omega) fun mem vec cf zf is _ =>
    ⟨toBytesLE ((g15.get rax).setWidth 32) 4, zellicX86_toBytesLE_length _ _, fun j hj => ?_, ?_⟩)) fun s16 h16 => ?_
  · rw [toBytesLE_getElem, a15, Nat.zero_add]
  · exact K.mov32mr is rcx 0 rax 835 ⟨_, 4⟩ 0 bw hw (by show 0 + 4 ≤ 4; omega)
      (by rw [c15]; exact (congrArg (· + _) (addr_add_zero _).symm).trans (addr_up (c := 0) (by decide +kernel) rfl)) rfl
  refine ExecReach.trans (ExecReach.of_steps (At.jmp (fill_code z) h16 1038 (by decide +kernel) (by decide +kernel) (by decide +kernel))) fun s17 h17 => ?_
  have hF : Filled s15 (Addr.add env.code.base J) (rd64 s0.proc.mm.mem (Addr.add env.stack.base (top + 168)) + c.toBitVec) 4
      (fun i => ((g12.rax.setWidth 32) >>> (8 * i)).setWidth 8) g15 s17 :=
    ⟨g15, Fill.mono (k' := 1038) h17 rfl rfl fun j hj _ => .inr ⟨by omega, by omega⟩, Keep.refl _ _⟩
  -- the operands, read in the state of the answer
  have same_bytes : ∀ {va : Nat} {wr : Bool} {X : Addr} {w : Owner} {o : Nat}, Lies prof.feat env HL m s11 va n wr X w o → ∀ i, i < n →
      s11.proc.mm.mem.readByte (Addr.add X i) = s15.proc.mm.mem.readByte (Addr.add X i) := by
    intro va wr X w o hl i hi
    have hsep := S.mapped.owned_sep _ (owns_of_valid hl.valid)
    have hf := hl.fits
    have hW := fastW_other (hi := hp) (S.mapped.owned_canon _ (owns_of_valid hl.valid)) hsep.2.1 hsep.1 (o := o) (n := n) (by omega) hf i hi
    rw [← hl.eq] at hW
    exact (S.frame.read _ hW).trans (S5.frame.read _ hW).symm
  have hdiff' : Diff (fun i => s15.proc.mm.mem.readByte (Addr.add (g10.get rdx) i)) (fun i => s15.proc.mm.mem.readByte (Addr.add (g11.get rbx) i)) n (g12.rax.setWidth 32) :=
    hdiff.congr (same_bytes l1) (same_bytes l2)
  exact (leave_run hE S5.frame S5.pkru S5.df z S5.mapped ld hF e15).mono fun s' h' =>
    .inr ⟨s15, _, _, _, _, S5.mapped, S5.env_ok, w10, w11, wD, q2, Nat.le_trans (Nat.not_lt.mp q3) (stack_len hE), q4, by omega, hlt, hu, hdiff', h'⟩

end

#trjitt_verify_axioms cmp_whole

end Trjitt.Backend.X64MemRoutine
