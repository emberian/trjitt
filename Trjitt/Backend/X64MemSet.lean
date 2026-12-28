import Trjitt.Backend.X64MemCopy

/-!
# The fill of `sol_memset_`

`setFill_run`: from the host address of a buffer of eight bytes or more, `setFill` writes the low
byte of `rsi` to every byte of it, and nothing else.
-/

namespace Trjitt.Backend.X64MemRoutine
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64HostOracle (rd64)
open Trjitt.Backend.X64StoreFault Trjitt.Backend.X64CallKit Trjitt.Backend.X64MemFill

section
variable {prof : Profile} {s0 s : State} {e D : Addr} {M : ZellicX86.Memory → VecRegs → Prop} {k n : Nat}
  {val : Nat → Byte} {g : Gprs} {done : Nat → Prop}

theorem At.and32 (C : Code prof s0 e M) (h : At s0 e M k g s) (d : X64Reg) (i : Int32) (c : Ins k (alu32ri32 .and d i)) :
    ExecSteps prof 1 s (At s0 e M (k + (alu32ri32 .and d i).length)
      (g.set d (((g.get d).setWidth 32 &&& i.toBitVec).setWidth 64))) :=
  h.reg fun _ _ _ _ is _ => (K.and32ri is d i _ (C h c) rfl).mono fun _ h' => ⟨_, _, h'⟩

theorem At.movabs (C : Code prof s0 e M) (h : At s0 e M k g s) (d : X64Reg) (v : UInt64) (c : Ins k (mov64ri d v)) :
    ExecSteps prof 1 s (At s0 e M (k + (mov64ri d v).length) (g.set d v.toBitVec)) :=
  h.reg fun _ _ _ _ is _ => (X64Adequacy.KX.mov64ri is d v _ (C h c) rfl).mono fun _ h' => ⟨_, _, h'⟩

theorem At.imul (C : Code prof s0 e M) (h : At s0 e M k g s) (d r : X64Reg) (c : Ins k (imul64rr d r)) :
    ExecSteps prof 1 s (At s0 e M (k + 4) (g.set d (g.get d * g.get r))) := by
  have hc := C h c
  refine h.reg fun mem vec cf zf is _ => ?_
  rw [← show s.cpu.rip = e.add k from is.rip] at hc
  refine (step_imul64rr prof s d r is.tf hc).mono fun s' h' => ⟨s'.cpu.rflags.cf, s'.cpu.rflags.zf, ?_⟩
  have hg : s.cpu.gpr = g := is.gpr
  have had := h'.acdf_eq
  simp only [Prod.mk.injEq] at had
  exact ⟨by rw [h'.rip_eq, is.rip]; exact addr_add_add _ _ _, by rw [h'.gprs_eq, hg], by rw [h'.proc_eq]; exact is.mem,
    h'.vec_eq.trans is.vec, rfl, rfl, h'.tf_false, had.1.trans is.ac, had.2.trans is.df, h'.pkru_eq.trans is.pkru,
    by rw [h'.thread_eq]; exact is.shstk⟩

/-- Eight copies of a byte, by one multiplication. -/
theorem splat_mul (x : BitVec 64) : Splat (x.setWidth 8)
    ((x.setWidth 32 &&& (255 : Int32).toBitVec).setWidth 64 * (0x0101010101010101 : UInt64).toBitVec) := by
  have h : ∀ b : BitVec 8, ∀ j : Fin 8, ((b.setWidth 64 * (0x0101010101010101 : UInt64).toBitVec) >>> (8 * j.val)).setWidth 8 = b := by
    decide +kernel
  have e : (x.setWidth 32 &&& (255 : Int32).toBitVec).setWidth 64 = (x.setWidth 8).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    have h255 : (255 : Int32).toBitVec.toNat = 2 ^ 8 - 1 := by decide +kernel
    rw [BitVec.toNat_setWidth, BitVec.toNat_and, h255, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    omega
  intro j hj
  rw [e]
  exact h _ ⟨j, hj⟩

variable {b : Byte}

/-- Blocks of 8 bytes, then the last 8. -/
theorem set_loop8 (z : FillOk prof s0 e Ins D n) (hv : ∀ i, i < n → val i = b) (h8 : 8 ≤ n) (hn : n < 2750) :
    ∀ m i s g, i + m = n → Fill s0 e D n val 1069 g (fun j => j < i) s → g.rdx = D.add i → g.rcx = BitVec.ofNat 64 m →
      Splat b g.rax → ExecReach prof s (Filled s0 e D n val g) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
  intro i s g hi h0 hd hc hb
  have t := At.cmpri (fill_code z) h0 rcx 8 .b 1095 (by mc) (by mc) (by mc) (by mc) rfl
  rw [show g.get rcx = BitVec.ofNat 64 m from hc, below (c := 8) 8 (by decide +kernel) (by omega)] at t
  by_cases hm : m < 8
  · simp only [ccVal, hm, decide_true, ↓reduceIte] at t
    frun t at 1095 => s1 h1
    have tail := At.cmpri (fill_code z) h1 rcx 0 .e 1112 (by mc) (by mc) (by mc) (by mc) rfl
    rw [show g.get rcx = BitVec.ofNat 64 m from hc, same (c := 0) 0 (by decide +kernel) (by omega)] at tail
    by_cases hz : m = 0
    · simp only [ccVal, hz, decide_true, ↓reduceIte] at tail
      frun tail at 1112 => sE hE
      exact ExecReach.refl ⟨_, hE.mono rfl rfl fun j hj _ => by omega, keep4 rfl⟩
    simp only [ccVal, hz, decide_false, Bool.false_eq_true, ↓reduceIte] at tail
    frun tail at 1105 => sT hT
    frun (At.addrr (fill_code z) hT rdx rcx (by mc)) at 1108 => s2 h2
    have ed : g.rdx + g.rcx = D.add n := by rw [hd, hc]; exact addr_plus hi
    frun (h2.set8 z rdx (-8) (n - 8) (b := b) hb hv (by omega)
      (by kit_norm_goal; rw [ed]; exact addr_down (c := 8) (by decide +kernel) (by omega)) (by mc)) at 1112 => s3 h3
    exact ExecReach.refl ⟨_, h3.mono rfl rfl fun j hj _ => by omega, keep4 rfl⟩
  · simp only [ccVal, hm, decide_false, Bool.false_eq_true, ↓reduceIte] at t
    frun t at 1079 => s1 h1
    frun (h1.set8 z rdx 0 i (b := b) hb hv (by omega)
      (by kit_norm_goal; rw [hd]; exact addr_up (c := 0) (by decide +kernel) rfl) (by mc)) at 1082 => s2 h2
    frun (At.addri (fill_code z) h2 rdx 8 (by mc)) at 1086 => s3 h3
    frun (At.subri (fill_code z) h3 rcx 8 (by mc)) at 1090 => s4 h4
    frun (At.jmp (fill_code z) h4 1069 (by mc) (by mc) (by mc)) at 1069 => s5 h5
    refine (ih (m - 8) (by omega) (i + 8) s5 _ (by omega) (h5.mono rfl rfl fun j _ hj => by omega)
      (by show g.rdx + _ = _; rw [hd]; exact addr_up (c := 8) (by decide +kernel) rfl)
      (by show g.rcx - _ = _; rw [hc]; exact ofNat_minus (c := 8) (by decide +kernel) (by omega)) hb).mono ?_
    rintro s' ⟨g', h', k'⟩
    exact ⟨g', h', (keep4 rfl).trans k'⟩

/-- Blocks of 32 bytes. -/
theorem set_loop32 (z : FillOk prof s0 e Ins D n) (hv : ∀ i, i < n → val i = b) (h8 : 8 ≤ n) (hn : n < 2750) :
    ∀ m i s g, i + m = n → Fill s0 e D n val 1031 g (fun j => j < i) s → g.rdx = D.add i → g.rcx = BitVec.ofNat 64 m →
      Splat b g.rax → ExecReach prof s (Filled s0 e D n val g) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
  intro i s g hi h0 hd hc hb
  have t := At.cmpri (fill_code z) h0 rcx 32 .b 1069 (by mc) (by mc) (by mc) (by mc) rfl
  rw [show g.get rcx = BitVec.ofNat 64 m from hc, below (c := 32) 32 (by decide +kernel) (by omega)] at t
  by_cases hm : m < 32
  · simp only [ccVal, hm, decide_true, ↓reduceIte] at t
    frun t at 1069 => s1 h1
    exact set_loop8 z hv h8 hn m i s1 g hi h1 hd hc hb
  · simp only [ccVal, hm, decide_false, Bool.false_eq_true, ↓reduceIte] at t
    frun t at 1041 => s1 h1
    frun (h1.set8 z rdx 0 i (b := b) hb hv (by omega)
      (by kit_norm_goal; rw [hd]; exact addr_up (c := 0) (by decide +kernel) rfl) (by mc)) at 1044 => s2 h2
    frun (h2.set8 z rdx 8 (i + 8) (b := b) hb hv (by omega)
      (by kit_norm_goal; rw [hd]; exact addr_up (c := 8) (by decide +kernel) rfl) (by mc)) at 1048 => s3 h3
    frun (h3.set8 z rdx 16 (i + 16) (b := b) hb hv (by omega)
      (by kit_norm_goal; rw [hd]; exact addr_up (c := 16) (by decide +kernel) rfl) (by mc)) at 1052 => s4 h4
    frun (h4.set8 z rdx 24 (i + 24) (b := b) hb hv (by omega)
      (by kit_norm_goal; rw [hd]; exact addr_up (c := 24) (by decide +kernel) rfl) (by mc)) at 1056 => s5 h5
    frun (At.addri (fill_code z) h5 rdx 32 (by mc)) at 1060 => s6 h6
    frun (At.subri (fill_code z) h6 rcx 32 (by mc)) at 1064 => s7 h7
    frun (At.jmp (fill_code z) h7 1031 (by mc) (by mc) (by mc)) at 1031 => s8 h9
    refine (ih (m - 32) (by omega) (i + 32) s8 _ (by omega) (h9.mono rfl rfl fun j _ hj => by omega)
      (by show g.rdx + _ = _; rw [hd]; exact addr_up (c := 32) (by decide +kernel) rfl)
      (by show g.rcx - _ = _; rw [hc]; exact ofNat_minus (c := 32) (by decide +kernel) (by omega)) hb).mono ?_
    rintro s' ⟨g', h', k'⟩
    exact ⟨g', h', (keep4 rfl).trans k'⟩

/-- **The fill.** Every byte of the buffer becomes the low byte of `rsi`. -/
theorem setFill_run (z : FillOk prof s0 e Ins D n) (hv : ∀ i, i < n → val i = g.rsi.setWidth 8) (h8 : 8 ≤ n) (hn : n < 2750)
    (h0 : Fill s0 e D n val 1005 g (fun _ => False) s) (hd : g.rdx = D.add 0) (hc : g.r8 = BitVec.ofNat 64 n) :
    ExecReach prof s (Filled s0 e D n val g) := by
  frun (At.movrr (fill_code z) h0 rax rsi (by mc)) at 1008 => s1 h1
  frun (At.and32 (fill_code z) h1 rax 255 (by mc)) at 1014 => s2 h2
  frun (At.movabs (fill_code z) h2 rcx 0x0101010101010101 (by mc)) at 1024 => s3 h3
  frun (At.imul (fill_code z) h3 rax rcx (by mc)) at 1028 => s4 h4
  frun (At.movrr (fill_code z) h4 rcx r8 (by mc)) at 1031 => s5 h5
  refine (set_loop32 z hv h8 hn n 0 s5 _ (by omega) (h5.mono rfl rfl fun j _ hj => by omega) hd hc (splat_mul _)).mono ?_
  rintro s' ⟨g', h', k'⟩
  exact ⟨g', h', (keep4 rfl).trans k'⟩

end

#trjitt_verify_axioms setFill_run

end Trjitt.Backend.X64MemRoutine
