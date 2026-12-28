import Trjitt.Backend.X64MemRun

/-!
# The copy of `sol_memcpy_`

`copyMove_run`: from the host addresses of two buffers that do not meet, `copyMove` writes the
source's bytes to the destination, whatever the length, and nothing else.
-/

namespace Trjitt.Backend.X64MemRoutine
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64StoreFault Trjitt.Backend.X64CallKit Trjitt.Backend.X64MemFill
open Trjitt.Backend.X64SsePubkey (movupsRm)

/-! ## Addresses -/

theorem addr_up {X : Addr} {p o c : Nat} {d : Int32} (hd : d.toBitVec.signExtend 64 = BitVec.ofNat 64 c)
    (ho : p + c = o) : X.add p + d.toBitVec.signExtend 64 = X.add o := by
  subst ho; exact tgt_fwd X p c _ hd

theorem addr_down {X : Addr} {p o c : Nat} {d : Int32} (hd : d.toBitVec.signExtend 64 = -(BitVec.ofNat 64 c))
    (ho : o + c = p) : X.add p + d.toBitVec.signExtend 64 = X.add o := by
  subst ho
  refine tgt_abs X _ _ _ ?_
  rw [hd, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_right_neg, BitVec.add_zero]

theorem addr_plus {X : Addr} {p c o : Nat} (ho : p + c = o) : X.add p + BitVec.ofNat 64 c = X.add o := by
  subst ho; exact addr_add_add X p c

theorem ofNat_minus {a c b : Nat} {d : Int32} (hd : d.toBitVec.signExtend 64 = BitVec.ofNat 64 c) (h : b + c = a) :
    BitVec.ofNat 64 a - d.toBitVec.signExtend 64 = BitVec.ofNat 64 b := by
  subst h
  rw [hd, BitVec.ofNat_add, BitVec.add_sub_cancel]

theorem below {n c : Nat} (d : Int32) (hd : (d.toBitVec.signExtend 64).toNat = c) (hn : n < 2 ^ 64) :
    decide ((BitVec.ofNat 64 n).toNat < (d.toBitVec.signExtend 64).toNat) = decide (n < c) := by
  rw [hd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem same {n c : Nat} (d : Int32) (hd : (d.toBitVec.signExtend 64).toNat = c) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == d.toBitVec.signExtend 64) = decide (n = c) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; rw [← hd, ← h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  · rintro rfl; apply BitVec.eq_of_toNat_eq; rw [hd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem ccA {n c : Nat} : ccVal .a (decide (n < c)) (decide (n = c)) = decide (c < n) := by
  unfold ccVal
  by_cases h1 : n < c <;> by_cases h2 : n = c <;> simp [h1, h2] <;> omega

/-! ## The run -/

section
variable {prof : Profile} {s0 s : State} {e D S : Addr} {n : Nat} {val : Nat → Byte} {g : Gprs} {done : Nat → Prop}

theorem fill_code (z : FillOk prof s0 e Ins D n) : Code prof s0 e
    (fun mem _ => MemFrame (InBuf D n) s0.proc.mm.mem mem ∧ ∀ i, i < n → done i → mem.readByte (D.add i) = val i) :=
  fun h c => Fill.bytes z (val := val) (done := done) h c

/-- `cmp r, imm; ja kt` with the length in `r`. -/
theorem len_ja (z : FillOk prof s0 e Ins D n) {k : Nat} (h : Fill s0 e D n val k g done s) (r : X64Reg) (i : Int32) (m c kt : Nat)
    (hr : g.get r = BitVec.ofNat 64 m) (hm : m < 2 ^ 64) (hi : (i.toBitVec.signExtend 64).toNat = c)
    (cc : Ins k (alu64ri32 .cmp r i))
    (cj : Ins (k + (alu64ri32 .cmp r i).length) (jccRel32 .a (toward (k + (alu64ri32 .cmp r i).length + 6) kt)))
    (hd : BitVec.ofNat 64 (k + (alu64ri32 .cmp r i).length + 6) +
      (toward (k + (alu64ri32 .cmp r i).length + 6) kt).toBitVec.signExtend 64 = BitVec.ofNat 64 kt)
    (ct : Tgt kt) :
    ExecSteps prof 2 s (Fill s0 e D n val (if c < m then kt else k + (alu64ri32 .cmp r i).length + 6) g done) := by
  have := At.cmpri (fill_code z) h r i .a kt cc cj hd ct rfl
  rw [hr, below i hi hm, same i hi hm, ccA] at this
  simp only [decide_eq_true_eq] at this
  exact this

/-- What the copy ends in: at `leave`, every byte written, the guest's registers kept but `r0`. -/
def Filled (s0 : State) (e D : Addr) (n : Nat) (val : Nat → Byte) (g : Gprs) (s : State) : Prop :=
  ∃ g', Fill s0 e D n val 1112 g' (fun _ => True) s ∧ Keep [rax, rcx, rdx, rbx] g g'

/-- One rule of a filling run; the new state is put at the literal offset. -/
macro "frun " t:term " at " n:num " => " s:ident h:ident : tactic =>
  `(tactic| (refine ExecReach.trans (ExecReach.of_steps $t) fun $s $h => ?_
             replace $h := Fill.mono (k' := $n) $h (by decide +kernel) rfl (fun _ _ hx => hx)
             kit_norm at $h))

macro "frunx " t:term " at " n:num " => " s:ident h:ident : tactic =>
  `(tactic| (refine ExecReach.trans (ExecReach.of_steps $t) ?_
             rintro $s ⟨_, $h⟩
             replace $h := Fill.mono (k' := $n) $h (by decide +kernel) rfl (fun _ _ hx => hx)
             kit_norm at $h))

theorem keep4 {g g' : Gprs} (h : g' = { g with rax := g'.rax, rcx := g'.rcx, rdx := g'.rdx, rbx := g'.rbx }) :
    Keep [rax, rcx, rdx, rbx] g g' := by
  rw [h]; kit_keep

theorem small_loop (z : FillOk prof s0 e Ins D n) (hs : SrcOk prof s0 D S n val) (hn : n < 2750) :
    ∀ m i s g, i + m = n → Fill s0 e D n val 280 g (fun j => j < i) s → g.rbx = S.add i → g.rdx = D.add i →
      g.rcx = BitVec.ofNat 64 m → ExecReach prof s (Filled s0 e D n val g) := by
  intro m
  induction m with
  | zero =>
    intro i s g hi h hb hd hc
    have h1 := At.subriJcc (fill_code z) h rcx 1 .b 1112 (by mc) (by mc) (by mc) (by mc) rfl
    refine ExecReach.mono (ExecReach.of_steps h1) fun s1 h1 => ?_
    rw [show g.get rcx = BitVec.ofNat 64 0 from hc] at h1
    exact ⟨_, Fill.mono (k' := 1112) h1 (by decide +kernel) rfl (fun j hj _ => by omega), keep4 rfl⟩
  | succ m ih =>
    intro i s g hi h hb hd hc
    have h1 := At.subriJcc (fill_code z) h rcx 1 .b 1112 (by mc) (by mc) (by mc) (by mc) rfl
    rw [show g.get rcx = BitVec.ofNat 64 (m + 1) from hc, below (c := 1) 1 (by decide +kernel) (by omega),
      same (c := 1) 1 (by decide +kernel) (by omega), ofNat_minus (c := 1) (b := m) (by decide +kernel) rfl] at h1
    simp only [ccVal, show ¬ (m + 1 < 1) by omega, decide_false, Bool.false_eq_true, ↓reduceIte] at h1
    frun h1 at 290 => s1 h1
    frunx (h1.copy1 z hs rbx rdx 0 i (by decide) (by omega) (by kit_norm_goal; rw [hb]; exact addr_up (c := 0) (by decide +kernel) rfl)
      (by kit_norm_goal; rw [hd]; exact addr_up (c := 0) (by decide +kernel) rfl) (by mc) (by mc)) at 296 => s2 h2
    frun (At.addri (fill_code z) h2 rbx 1 (by mc)) at 300 => s3 h3
    frun (At.addri (fill_code z) h3 rdx 1 (by mc)) at 304 => s4 h4
    frun (At.jmp (fill_code z) h4 280 (by mc) (by mc) (by mc)) at 280 => s5 h5
    refine (ih (i + 1) s5 _ (by omega) (h5.mono rfl rfl fun j _ hj => by omega) ?_ ?_ rfl).mono ?_
    · show g.rbx + _ = _
      rw [hb]; exact addr_up (c := 1) (by decide +kernel) rfl
    · show g.rdx + _ = _
      rw [hd]; exact addr_up (c := 1) (by decide +kernel) rfl
    · rintro s' ⟨g', h', k'⟩
      exact ⟨g', h', (keep4 rfl).trans k'⟩

theorem class8 (z : FillOk prof s0 e Ins D n) (hs : SrcOk prof s0 D S n val) (h1 : 8 ≤ n) (h2 : n ≤ 16)
    (h0 : Fill s0 e D n val 309 g (fun _ => False) s) (hb : g.rbx = S.add 0) (hd : g.rdx = D.add 0)
    (hc : g.r8 = BitVec.ofNat 64 n) : ExecReach prof s (Filled s0 e D n val g) := by
  frunx (h0.copy8 z hs rbx rdx 0 (0) (by decide) (by omega) (by kit_norm_goal; rw [hb]; exact addr_up (c := 0) (by decide +kernel) rfl) (by kit_norm_goal; rw [hd]; exact addr_up (c := 0) (by decide +kernel) rfl) (by mc) (by mc)) at 315 => s1 h1
  frun (At.addrr (fill_code z) h1 rbx r8 (by mc)) at 318 => s2 h2
  frun (At.addrr (fill_code z) h2 rdx r8 (by mc)) at 321 => s3 h3
  have eb : g.rbx + g.r8 = S.add n := by rw [hb, hc]; exact addr_plus (Nat.zero_add n)
  have ed : g.rdx + g.r8 = D.add n := by rw [hd, hc]; exact addr_plus (Nat.zero_add n)
  frunx (h3.copy8 z hs rbx rdx (-8) (n - 8) (by decide) (by omega) (by kit_norm_goal; rw [eb]; exact addr_down (c := 8) (by decide +kernel) (by omega)) (by kit_norm_goal; rw [ed]; exact addr_down (c := 8) (by decide +kernel) (by omega)) (by mc) (by mc)) at 329 => s4 h4
  frun (At.jmp (fill_code z) h4 1112 (by mc) (by mc) (by mc)) at 1112 => sE hE
  exact ExecReach.refl ⟨_, hE.mono rfl rfl fun j hj _ => by omega, keep4 rfl⟩

theorem class16 (z : FillOk prof s0 e Ins D n) (hs : SrcOk prof s0 D S n val) (h1 : 16 ≤ n) (h2 : n ≤ 32)
    (h0 : Fill s0 e D n val 334 g (fun _ => False) s) (hb : g.rbx = S.add 0) (hd : g.rdx = D.add 0)
    (hc : g.r8 = BitVec.ofNat 64 n) : ExecReach prof s (Filled s0 e D n val g) := by
  frun (h0.copy16 z hs rbx rdx 0 (0) (by decide) (by decide) (by omega) (by kit_norm_goal; rw [hb]; exact addr_up (c := 0) (by decide +kernel) rfl) (by kit_norm_goal; rw [hd]; exact addr_up (c := 0) (by decide +kernel) rfl) (by mc) (by mc)) at 340 => s1 h1
  frun (At.addrr (fill_code z) h1 rbx r8 (by mc)) at 343 => s2 h2
  frun (At.addrr (fill_code z) h2 rdx r8 (by mc)) at 346 => s3 h3
  have eb : g.rbx + g.r8 = S.add n := by rw [hb, hc]; exact addr_plus (Nat.zero_add n)
  have ed : g.rdx + g.r8 = D.add n := by rw [hd, hc]; exact addr_plus (Nat.zero_add n)
  frun (h3.copy16 z hs rbx rdx (-16) (n - 16) (by decide) (by decide) (by omega) (by kit_norm_goal; rw [eb]; exact addr_down (c := 16) (by decide +kernel) (by omega)) (by kit_norm_goal; rw [ed]; exact addr_down (c := 16) (by decide +kernel) (by omega)) (by mc) (by mc)) at 354 => s4 h4
  frun (At.jmp (fill_code z) h4 1112 (by mc) (by mc) (by mc)) at 1112 => sE hE
  exact ExecReach.refl ⟨_, hE.mono rfl rfl fun j hj _ => by omega, keep4 rfl⟩

theorem class32 (z : FillOk prof s0 e Ins D n) (hs : SrcOk prof s0 D S n val) (h1 : 32 ≤ n) (h2 : n ≤ 64)
    (h0 : Fill s0 e D n val 359 g (fun _ => False) s) (hb : g.rbx = S.add 0) (hd : g.rdx = D.add 0)
    (hc : g.r8 = BitVec.ofNat 64 n) : ExecReach prof s (Filled s0 e D n val g) := by
  frun (h0.copy16 z hs rbx rdx 0 (0) (by decide) (by decide) (by omega) (by kit_norm_goal; rw [hb]; exact addr_up (c := 0) (by decide +kernel) rfl) (by kit_norm_goal; rw [hd]; exact addr_up (c := 0) (by decide +kernel) rfl) (by mc) (by mc)) at 365 => s1 h1
  frun (h1.copy16 z hs rbx rdx 16 (16) (by decide) (by decide) (by omega) (by kit_norm_goal; rw [hb]; exact addr_up (c := 16) (by decide +kernel) rfl) (by kit_norm_goal; rw [hd]; exact addr_up (c := 16) (by decide +kernel) rfl) (by mc) (by mc)) at 373 => s2 h2
  frun (At.addrr (fill_code z) h2 rbx r8 (by mc)) at 376 => s3 h3
  frun (At.addrr (fill_code z) h3 rdx r8 (by mc)) at 379 => s4 h4
  have eb : g.rbx + g.r8 = S.add n := by rw [hb, hc]; exact addr_plus (Nat.zero_add n)
  have ed : g.rdx + g.r8 = D.add n := by rw [hd, hc]; exact addr_plus (Nat.zero_add n)
  frun (h4.copy16 z hs rbx rdx (-32) (n - 32) (by decide) (by decide) (by omega) (by kit_norm_goal; rw [eb]; exact addr_down (c := 32) (by decide +kernel) (by omega)) (by kit_norm_goal; rw [ed]; exact addr_down (c := 32) (by decide +kernel) (by omega)) (by mc) (by mc)) at 387 => s5 h5
  frun (h5.copy16 z hs rbx rdx (-16) (n - 16) (by decide) (by decide) (by omega) (by kit_norm_goal; rw [eb]; exact addr_down (c := 16) (by decide +kernel) (by omega)) (by kit_norm_goal; rw [ed]; exact addr_down (c := 16) (by decide +kernel) (by omega)) (by mc) (by mc)) at 395 => s6 h6
  frun (At.jmp (fill_code z) h6 1112 (by mc) (by mc) (by mc)) at 1112 => sE hE
  exact ExecReach.refl ⟨_, hE.mono rfl rfl fun j hj _ => by omega, keep4 rfl⟩

theorem class64 (z : FillOk prof s0 e Ins D n) (hs : SrcOk prof s0 D S n val) (h1 : 64 ≤ n) (h2 : n ≤ 128)
    (h0 : Fill s0 e D n val 400 g (fun _ => False) s) (hb : g.rbx = S.add 0) (hd : g.rdx = D.add 0)
    (hc : g.r8 = BitVec.ofNat 64 n) : ExecReach prof s (Filled s0 e D n val g) := by
  frun (h0.copy16 z hs rbx rdx 0 (0) (by decide) (by decide) (by omega) (by kit_norm_goal; rw [hb]; exact addr_up (c := 0) (by decide +kernel) rfl) (by kit_norm_goal; rw [hd]; exact addr_up (c := 0) (by decide +kernel) rfl) (by mc) (by mc)) at 406 => s1 h1
  frun (h1.copy16 z hs rbx rdx 16 (16) (by decide) (by decide) (by omega) (by kit_norm_goal; rw [hb]; exact addr_up (c := 16) (by decide +kernel) rfl) (by kit_norm_goal; rw [hd]; exact addr_up (c := 16) (by decide +kernel) rfl) (by mc) (by mc)) at 414 => s2 h2
  frun (h2.copy16 z hs rbx rdx 32 (32) (by decide) (by decide) (by omega) (by kit_norm_goal; rw [hb]; exact addr_up (c := 32) (by decide +kernel) rfl) (by kit_norm_goal; rw [hd]; exact addr_up (c := 32) (by decide +kernel) rfl) (by mc) (by mc)) at 422 => s3 h3
  frun (h3.copy16 z hs rbx rdx 48 (48) (by decide) (by decide) (by omega) (by kit_norm_goal; rw [hb]; exact addr_up (c := 48) (by decide +kernel) rfl) (by kit_norm_goal; rw [hd]; exact addr_up (c := 48) (by decide +kernel) rfl) (by mc) (by mc)) at 430 => s4 h4
  frun (At.addrr (fill_code z) h4 rbx r8 (by mc)) at 433 => s5 h5
  frun (At.addrr (fill_code z) h5 rdx r8 (by mc)) at 436 => s6 h6
  have eb : g.rbx + g.r8 = S.add n := by rw [hb, hc]; exact addr_plus (Nat.zero_add n)
  have ed : g.rdx + g.r8 = D.add n := by rw [hd, hc]; exact addr_plus (Nat.zero_add n)
  frun (h6.copy16 z hs rbx rdx (-64) (n - 64) (by decide) (by decide) (by omega) (by kit_norm_goal; rw [eb]; exact addr_down (c := 64) (by decide +kernel) (by omega)) (by kit_norm_goal; rw [ed]; exact addr_down (c := 64) (by decide +kernel) (by omega)) (by mc) (by mc)) at 444 => s7 h7
  frun (h7.copy16 z hs rbx rdx (-48) (n - 48) (by decide) (by decide) (by omega) (by kit_norm_goal; rw [eb]; exact addr_down (c := 48) (by decide +kernel) (by omega)) (by kit_norm_goal; rw [ed]; exact addr_down (c := 48) (by decide +kernel) (by omega)) (by mc) (by mc)) at 452 => s8 h8
  frun (h8.copy16 z hs rbx rdx (-32) (n - 32) (by decide) (by decide) (by omega) (by kit_norm_goal; rw [eb]; exact addr_down (c := 32) (by decide +kernel) (by omega)) (by kit_norm_goal; rw [ed]; exact addr_down (c := 32) (by decide +kernel) (by omega)) (by mc) (by mc)) at 460 => s9 h9
  frun (h9.copy16 z hs rbx rdx (-16) (n - 16) (by decide) (by decide) (by omega) (by kit_norm_goal; rw [eb]; exact addr_down (c := 16) (by decide +kernel) (by omega)) (by kit_norm_goal; rw [ed]; exact addr_down (c := 16) (by decide +kernel) (by omega)) (by mc) (by mc)) at 468 => s10 h10
  frun (At.jmp (fill_code z) h10 1112 (by mc) (by mc) (by mc)) at 1112 => sE hE
  exact ExecReach.refl ⟨_, hE.mono rfl rfl fun j hj _ => by omega, keep4 rfl⟩

/-- Blocks of 32 bytes, then the last 32. -/
theorem big_loop (z : FillOk prof s0 e Ins D n) (hs : SrcOk prof s0 D S n val) (hn : n < 2750) :
    ∀ m i s g, i + m = n → 32 < m → Fill s0 e D n val 476 g (fun j => j < i) s → g.rbx = S.add i → g.rdx = D.add i →
      g.rcx = BitVec.ofNat 64 m → ExecReach prof s (Filled s0 e D n val g) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
  intro i s g hi hm h0 hb hd hc
  frun (h0.copy16 z hs rbx rdx 0 (i) (by decide) (by decide) (by omega) (by kit_norm_goal; rw [hb]; exact addr_up (c := 0) (by decide +kernel) rfl) (by kit_norm_goal; rw [hd]; exact addr_up (c := 0) (by decide +kernel) rfl) (by mc) (by mc)) at 482 => s1 h1
  frun (h1.copy16 z hs rbx rdx 16 (i + 16) (by decide) (by decide) (by omega) (by kit_norm_goal; rw [hb]; exact addr_up (c := 16) (by decide +kernel) rfl) (by kit_norm_goal; rw [hd]; exact addr_up (c := 16) (by decide +kernel) rfl) (by mc) (by mc)) at 490 => s2 h2
  frun (At.addri (fill_code z) h2 rbx 32 (by mc)) at 494 => s3 h3
  frun (At.addri (fill_code z) h3 rdx 32 (by mc)) at 498 => s4 h4
  frun (At.subri (fill_code z) h4 rcx 32 (by mc)) at 502 => s5 h5
  have eb : g.rbx + (32 : Int32).toBitVec.signExtend 64 = S.add (i + 32) := by
    rw [hb]; exact addr_up (c := 32) (by decide +kernel) rfl
  have ed : g.rdx + (32 : Int32).toBitVec.signExtend 64 = D.add (i + 32) := by
    rw [hd]; exact addr_up (c := 32) (by decide +kernel) rfl
  have ec : g.rcx - (32 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 (m - 32) := by
    rw [hc]; exact ofNat_minus (c := 32) (by decide +kernel) (by omega)
  have h6 := len_ja z h5 rcx 32 (m - 32) 32 476 ec (by omega) (by decide +kernel) (by mc) (by mc) (by mc) (by mc)
  by_cases hm' : 32 < m - 32
  · rw [ite_eq_left hm'] at h6
    frun h6 at 476 => s6 h6
    refine (ih (m - 32) (by omega) (i + 32) s6 _ (by omega) hm' (h6.mono rfl rfl fun j _ hj => by omega) eb ed ec).mono ?_
    rintro s' ⟨g', h', k'⟩
    exact ⟨g', h', (keep4 rfl).trans k'⟩
  · rw [ite_eq_right hm'] at h6
    frun h6 at 512 => s6 h6
    frun (At.addrr (fill_code z) h6 rbx rcx (by mc)) at 515 => s7 h7
    frun (At.addrr (fill_code z) h7 rdx rcx (by mc)) at 518 => s8 h8
    have fb : g.rbx + (32 : Int32).toBitVec.signExtend 64 + (g.rcx - (32 : Int32).toBitVec.signExtend 64) = S.add n := by
      rw [eb, ec]; exact addr_plus (by omega)
    have fd : g.rdx + (32 : Int32).toBitVec.signExtend 64 + (g.rcx - (32 : Int32).toBitVec.signExtend 64) = D.add n := by
      rw [ed, ec]; exact addr_plus (by omega)
    frun (h8.copy16 z hs rbx rdx (-32) (n - 32) (by decide) (by decide) (by omega) (by kit_norm_goal; rw [fb]; exact addr_down (c := 32) (by decide +kernel) (by omega)) (by kit_norm_goal; rw [fd]; exact addr_down (c := 32) (by decide +kernel) (by omega)) (by mc) (by mc)) at 526 => s9 h9
    frun (h9.copy16 z hs rbx rdx (-16) (n - 16) (by decide) (by decide) (by omega) (by kit_norm_goal; rw [fb]; exact addr_down (c := 16) (by decide +kernel) (by omega)) (by kit_norm_goal; rw [fd]; exact addr_down (c := 16) (by decide +kernel) (by omega)) (by mc) (by mc)) at 534 => s10 h10
    frun (At.jmp (fill_code z) h10 1112 (by mc) (by mc) (by mc)) at 1112 => sE hE
    exact ExecReach.refl ⟨_, hE.mono rfl rfl fun j hj _ => by omega, keep4 rfl⟩

/-- **The copy.** From the host addresses of source and destination, which do not meet, every byte
    of the destination is written with the source's, and nothing else in memory changes. -/
theorem copyMove_run (z : FillOk prof s0 e Ins D n) (hs : SrcOk prof s0 D S n val) (hn : n < 2750)
    (h0 : Fill s0 e D n val 224 g (fun _ => False) s) (hb : g.rbx = S.add 0) (hd : g.rdx = D.add 0)
    (hc : g.r8 = BitVec.ofNat 64 n) : ExecReach prof s (Filled s0 e D n val g) := by
  have t1 := len_ja z h0 r8 128 n 128 473 hc (by omega) (by decide +kernel) (by mc) (by mc) (by mc) (by mc)
  by_cases n1 : 128 < n
  · rw [ite_eq_left n1] at t1
    frun t1 at 473 => s1 h1
    frun (At.movrr (fill_code z) h1 rcx r8 (by mc)) at 476 => s2 h2
    refine (big_loop z hs hn n 0 s2 _ (by omega) (by omega) (h2.mono rfl rfl fun j _ hj => by omega) hb hd hc).mono ?_
    rintro s' ⟨g', h', k'⟩
    exact ⟨g', h', (keep4 rfl).trans k'⟩
  rw [ite_eq_right n1] at t1
  frun t1 at 237 => s1 h1
  have t2 := len_ja z h1 r8 64 n 64 400 hc (by omega) (by decide +kernel) (by mc) (by mc) (by mc) (by mc)
  by_cases n2 : 64 < n
  · rw [ite_eq_left n2] at t2
    frun t2 at 400 => s2 h2
    exact class64 z hs (by omega) (by omega) h2 hb hd hc
  rw [ite_eq_right n2] at t2
  frun t2 at 247 => s2 h2
  have t3 := len_ja z h2 r8 32 n 32 359 hc (by omega) (by decide +kernel) (by mc) (by mc) (by mc) (by mc)
  by_cases n3 : 32 < n
  · rw [ite_eq_left n3] at t3
    frun t3 at 359 => s3 h3
    exact class32 z hs (by omega) (by omega) h3 hb hd hc
  rw [ite_eq_right n3] at t3
  frun t3 at 257 => s3 h3
  have t4 := len_ja z h3 r8 16 n 16 334 hc (by omega) (by decide +kernel) (by mc) (by mc) (by mc) (by mc)
  by_cases n4 : 16 < n
  · rw [ite_eq_left n4] at t4
    frun t4 at 334 => s4 h4
    exact class16 z hs (by omega) (by omega) h4 hb hd hc
  rw [ite_eq_right n4] at t4
  frun t4 at 267 => s4 h4
  have t5 := At.cmpri (fill_code z) h4 r8 8 .ae 309 (by mc) (by mc) (by mc) (by mc) rfl
  rw [show g.get r8 = BitVec.ofNat 64 n from hc, below (c := 8) 8 (by decide +kernel) (by omega)] at t5
  by_cases n5 : n < 8
  · simp only [ccVal, n5, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at t5
    frun t5 at 277 => s5 h5
    frun (At.movrr (fill_code z) h5 rcx r8 (by mc)) at 280 => s6 h6
    refine (small_loop z hs hn n 0 s6 _ (by omega) (h6.mono rfl rfl fun j _ hj => by omega) hb hd hc).mono ?_
    rintro s' ⟨g', h', k'⟩
    exact ⟨g', h', (keep4 rfl).trans k'⟩
  · simp only [ccVal, n5, decide_false, Bool.not_false, ↓reduceIte] at t5
    frun t5 at 309 => s5 h5
    exact class8 z hs (by omega) (by omega) h5 hb hd hc

end

#trjitt_verify_axioms small_loop
#trjitt_verify_axioms big_loop
#trjitt_verify_axioms copyMove_run

end Trjitt.Backend.X64MemRoutine
