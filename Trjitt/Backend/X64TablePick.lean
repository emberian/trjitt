import Trjitt.Backend.X64ExtFastProofs

/-!
# The ext-region table lookup shared by the helpers

`emitX64TranslateHelper` and `emitX64ResolveWindowExtHelper` find the table entry of an access with
the same instructions: read the count and the table pointer from the context, search, and test
`[rax, rax + rcx)` against the candidate. `pick_run`: control is at `hit` with `r11` at the entry
that holds the access and `r12` the offset in it, or at `bad` when no entry does.
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64StoreFault
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86 ZellicX86.Decode
open Trjitt.Sbpf Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.MemAndCallSim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step
open Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64HostOracle Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64StoreFaultLayout

/-- The lookup at `k`, entered with the context pointer in `r11`. -/
structure PickCode (P : Nat → List Byte → Prop) (k hit bad : Nat) : Prop where
  count    : P k (Trjitt.Emit.X64Encoder.mov64rm r12 r11 0x110)
  test_cnt : P (k + 7) (Trjitt.Emit.X64Encoder.test64rr r12 r12)
  je_cnt   : JccP P (k + 10) .e (k + 16) bad
  ptr      : P (k + 16) (Trjitt.Emit.X64Encoder.mov64rm r11 r11 0x108)
  test_ptr : P (k + 23) (Trjitt.Emit.X64Encoder.test64rr r11 r11)
  je_ptr   : JccP P (k + 26) .e (k + 32) bad
  zero_lo  : P (k + 32) (alu32rr .xor r13 r13)
  loop     : LoopCode P (k + 35) (k + 44) (k + 90)
  test_lo  : P (k + 90) (Trjitt.Emit.X64Encoder.test64rr r13 r13)
  je_lo    : JccP P (k + 93) .e (k + 99) bad
  dec      : P (k + 99) (alu64ri32 .sub r13 1)
  shl_ix   : P (k + 103) (Trjitt.Emit.X64Encoder.shift64imm .shl r13 5)
  add_ix   : P (k + 107) (alu64rr .add r11 r13)
  mov_off  : P (k + 110) (Trjitt.Emit.X64Encoder.mov64rr r12 rax)
  load_vm  : P (k + 113) (Trjitt.Emit.X64Encoder.mov64rm r13 r11 0)
  sub_off  : P (k + 116) (alu64rr .sub r12 r13)
  jb_low   : JccP P (k + 119) .b (k + 125) bad
  load_ln  : P (k + 125) (Trjitt.Emit.X64Encoder.mov64rm r13 r11 8)
  sub_ln   : P (k + 129) (alu64rr .sub r13 rcx)
  jb_ln    : JccP P (k + 132) .b (k + 138) bad
  cmp_off  : P (k + 138) (alu64rr .cmp r12 r13)
  ja_off   : JccP P (k + 141) .a hit bad

theorem PickCode.imp {P Q : Nat → List Byte → Prop} {k hit bad : Nat}
    (hi : ∀ k bs, P k bs → Q k bs) (c : PickCode P k hit bad) : PickCode Q k hit bad := by
  cases c
  constructor <;> first
    | (apply hi; assumption) | (apply JccP.imp hi; assumption) | (apply LoopCode.imp hi; assumption)

/-- The context words and the table the lookup reads. -/
structure PickFrame (feat : Features) (X : Act) (ctx : Addr) (n : Nat) (tab : Addr)
    (ext : Nat → ExtEntry) : Prop where
  ctxR   : X86SpanPerm feat X.s0 ⟨ctx, 0x918⟩ .read
  countK : ∀ i, i < 8 → ¬ X.W (Addr.add (Addr.add ctx 0x110) i)
  ptrK   : ∀ i, i < 8 → ¬ X.W (Addr.add (Addr.add ctx 0x108) i)
  count  : rd64 X.s0.proc.mm.mem (Addr.add ctx 0x110) = BitVec.ofNat 64 n
  ptr    : rd64 X.s0.proc.mm.mem (Addr.add ctx 0x108) = tab
  table  : TabFrame feat X n tab ext
  tab_ne : n ≠ 0 → tab ≠ 0

section Pick

variable {prof : Profile} {X : Act} {s : State} {e : Addr} {ctx : Addr} {o n : Nat} {tab : Addr}
  {ext : Nat → ExtEntry} {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}
  {k0 hit bad : Nat} {vs : List (BitVec 64)}

/-- No entry holds the access. The candidate is the last entry that starts at or below it. -/
def NoEntry (g : Gprs) (n : Nat) (ext : Nat → ExtEntry) : Prop :=
  ∀ i, i < n → (∀ j, i < j → j < n → (g.get rax).toNat < (ext j).vmAddr.toNat) → ¬ InEntry g (ext i)

theorem pick_run (F : PickFrame prof.feat X ctx n tab ext)
    (C : PickCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k0 hit bad)
    (hcan : Addr.canonical prof.feat.la57 (Addr.add e bad) = true)
    (hmono : ∀ i j, i ≤ j → j < n → (ext i).vmAddr.toNat ≤ (ext j).vmAddr.toNat)
    {sp r10v r12v r13v r14v : BitVec 64}
    (h : Run X s ⟨Addr.add e k0, searchRegs g sp r10v ctx r12v r13v r14v, mem, vec, cf, zf⟩ o vs) :
    ExecReach prof s (fun s' =>
      (∃ i r10v' r13v' r14v' cf' zf', i < n ∧ InEntry g (ext i) ∧
        Run X s' ⟨Addr.add e hit, searchRegs g sp r10v' (Addr.add tab (32 * i))
          (g.get rax - (ext i).vmAddr) r13v' r14v', mem, vec, cf', zf'⟩ o vs) ∨
      (NoEntry g n ext ∧ ∃ r10v' r11v' r12v' r13v' r14v' cf' zf',
        Run X s' ⟨Addr.add e bad, searchRegs g sp r10v' r11v' r12v' r13v' r14v', mem, vec, cf',
          zf'⟩ o vs)) := by
  have hn := table_bound F.table.canon
  have hpre0 : ExecSteps prof 2 s (fun s' => Run X s' ⟨Addr.add e (k0 + 10),
      searchRegs g sp r10v ctx (BitVec.ofNat 64 n) r13v r14v, mem, vec, false,
      BitVec.ofNat 64 n &&& BitVec.ofNat 64 n == 0⟩ o vs) := by
    dsimp only [searchRegs] at h
    kstep (Run.load64 h r12 r11 0x110 (k0 + 7) ⟨ctx, 0x918⟩ 0x110 (BitVec.ofNat 64 n) C.count
      F.ctxR (show 0x110 + 8 ≤ 0x918 by decide) (ea_base rfl sext_i32_0x110)
      ((h.kept64 F.countK).trans F.count)) => s1 h1
    refine (Run.reg h1 (K.test64rr h1.is r12 r12 (k0 + 10) (h1.code C.test_cnt)) rfl).mono ?_
    intro s2 h2
    dsimp only [searchRegs]
    kit_norm_goal
    exact h2
  refine ExecReach.trans (ExecReach.of_steps hpre0) ?_
  intro s7 h7
  by_cases hn0 : n = 0
  · have hz : (BitVec.ofNat 64 n &&& BitVec.ofNat 64 n == 0) = true := by subst hn0; rfl
    refine (ExecReach.of_steps (Run.jcc_taken h7 C.je_cnt rfl (cc_e_t hz) hcan)).mono ?_
    intro s8 h8
    exact Or.inr ⟨fun i hi => absurd hi (by omega), _, _, _, _, _, _, _, h8⟩
  have hz0 := ofNat_and_self_ne hn0 (by omega)
  have htz := and_self_ne (F.tab_ne hn0)
  have hpre1 : ExecSteps prof 5 s7 (fun s' => ∃ cf' zf', Run X s' ⟨Addr.add e (k0 + 35),
      searchRegs g sp r10v tab (BitVec.ofNat 64 n) (BitVec.ofNat 64 0) r14v, mem, vec, cf', zf'⟩
      o vs) := by
    dsimp only [searchRegs] at h7
    kstep (Run.jcc_fall h7 C.je_cnt rfl (cc_e_f hz0)) => s8 h8
    kstep (Run.load64 h8 r11 r11 0x108 (k0 + 23) ⟨ctx, 0x918⟩ 0x108 tab C.ptr F.ctxR
      (show 0x108 + 8 ≤ 0x918 by decide) (ea_base rfl sext_i32_0x108)
      ((h8.kept64 F.ptrK).trans F.ptr)) => s9 h9
    kreg h9 (K.test64rr h9.is r11 r11 (k0 + 26) (h9.code C.test_ptr)) => s10 h10
    kstep (Run.jcc_fall h10 C.je_ptr rfl (cc_e_f htz)) => s11 h11
    refine (Run.reg h11 (K.xor32rr h11.is r13 r13 (k0 + 35) (h11.code C.zero_lo))
      (by kit_rsp)).mono ?_
    intro s12 h12
    kit_norm at h12
    rw [xor_self_zext] at h12
    exact ⟨_, _, by dsimp only [searchRegs]; kit_norm_goal; exact h12⟩
  refine ExecReach.trans (ExecReach.of_steps hpre1) ?_
  rintro s1 ⟨cf1, zf1, h1⟩
  refine ExecReach.trans (table_loop F.table C.loop (C.test_lo.canon (by decide +kernel)) hmono
    n 0 n (by omega) (Nat.zero_le _) (Nat.le_refl _) (fun j hj => absurd hj (Nat.not_lt_zero _))
    (fun j hj hjn => absurd hjn (by omega)) s1 _ _ mem _ _ h1) ?_
  rintro s2 ⟨c, r10v, r12v, r14v', cf2, zf2, hcn, hbelow, habove, h2⟩
  rcases Nat.eq_zero_or_pos c with hc0 | hcpos
  · subst hc0
    dsimp only [searchRegs] at h2
    refine ExecReach.trans (ExecReach.of_steps
      (Run.reg h2 (K.test64rr h2.is r13 r13 (k0 + 93) (h2.code C.test_lo)) rfl)) ?_
    intro s3 h3
    refine ExecReach.trans (ExecReach.of_steps (Run.jcc_taken h3 C.je_lo rfl
      (cc_e_t (show (BitVec.ofNat 64 0 &&& BitVec.ofNat 64 0 == 0) = true from rfl)) hcan)) ?_
    intro s4 h4
    refine ExecReach.refl (Or.inr ⟨fun i hi _ hin => ?_, _, _, _, _, _, _, _, h4⟩)
    have := habove i (Nat.zero_le _) hi
    have := hin.1
    omega
  obtain ⟨i, rfl⟩ : ∃ i, c = i + 1 := ⟨c - 1, by omega⟩
  have hi : i < n := by omega
  have hle : (ext i).vmAddr.toNat ≤ (g.get rax).toNat := hbelow i (Nat.lt_succ_self i)
  have huniq : ¬ InEntry g (ext i) → ∀ j, j < n →
      (∀ q, j < q → q < n → (g.get rax).toNat < (ext q).vmAddr.toNat) → ¬ InEntry g (ext j) := by
    intro hno j hj hlast hin
    rcases Nat.lt_trichotomy j i with hlt | heq | hgt
    · have := hlast i hlt hi; omega
    · subst heq; exact hno hin
    · have := habove j (by omega) hj
      have := hin.1
      omega
  have hz := ofNat_and_self_ne (x := i + 1) (by omega) (by omega)
  have hpre : ExecSteps prof 11 s2 (fun s' => Run X s' ⟨Addr.add e (k0 + 132),
      searchRegs g sp r10v (Addr.add tab (32 * i))
        (g.get rax - (ext i).vmAddr) ((ext i).len - g.get rcx) r14v', mem, vec,
      decide ((ext i).len.toNat < (g.get rcx).toNat), (ext i).len == g.get rcx⟩ o vs) := by
    dsimp only [searchRegs] at h2
    kit_norm at hle
    kreg h2 (K.test64rr h2.is r13 r13 (k0 + 93) (h2.code C.test_lo)) => s3 h3
    kstep (Run.jcc_fall h3 C.je_lo rfl (cc_e_f hz)) => s4 h4
    kreg h4 (K.sub64ri h4.is r13 1 (k0 + 103) (h4.code C.dec)) => s5 h5
    rw [sext_i32_1, ofNat_sub_ofNat (by omega) (by omega), show i + 1 - 1 = i by omega] at h5
    kregx h5 (K.shift64imm h5.is .shl r13 5 (k0 + 107) (h5.code C.shl_ix)) => s6 h6
    rw [evalShl5, ofNat_shl5] at h6
    kreg h6 (K.add64rr h6.is r11 r13 (k0 + 110) (h6.code C.add_ix)) => s7 h7
    kreg h7 (K.mov64rr h7.is r12 rax (k0 + 113) (h7.code C.mov_off)) => s8 h8
    kstep (Run.load64 h8 r13 r11 0 (k0 + 116) ⟨tab, 32 * n⟩ (32 * i) (ext i).vmAddr C.load_vm F.table.read
      (show 32 * i + 8 ≤ 32 * n by omega) (ea_tab' tab _) (F.table.load_vm h8 hi)) => s9 h9
    kreg h9 (K.sub64rr h9.is r12 r13 (k0 + 119) (h9.code C.sub_off)) => s10 h10
    kstep (Run.jcc_fall h10 C.jb_low rfl (cc_b_f (decide_eq_false (by omega)))) => s11 h11
    kstep (Run.load64 h11 r13 r11 8 (k0 + 129) ⟨tab, 32 * n⟩ (32 * i + 8) (ext i).len C.load_ln
      F.table.read (show 32 * i + 8 + 8 ≤ 32 * n by omega) (ea_off (sp := ⟨tab, 32 * n⟩) rfl sext_i32_8)
      (F.table.load_len h11 hi)) => s12 h12
    refine (Run.reg h12 (K.sub64rr h12.is r13 rcx (k0 + 132) (h12.code C.sub_ln))
      (by kit_rsp)).mono ?_
    intro s13 h13
    dsimp only [searchRegs]
    kit_norm_goal
    exact h13
  refine ExecReach.trans (ExecReach.of_steps hpre) ?_
  intro s3 h3
  by_cases hb : (ext i).len.toNat < (g.get rcx).toNat
  · refine ExecReach.trans (ExecReach.of_steps
      (Run.jcc_taken h3 C.jb_ln rfl (cc_b_t (decide_eq_true hb)) hcan)) ?_
    intro s4 h4
    exact ExecReach.refl (Or.inr ⟨huniq (fun hin => absurd hin.2.1 (Nat.not_le_of_lt hb)), _, _, _, _, _, _, _, h4⟩)
  have hpre2 : ExecSteps prof 2 s3 (fun s' => Run X s' ⟨Addr.add e (k0 + 141),
      searchRegs g sp r10v (Addr.add tab (32 * i))
        (g.get rax - (ext i).vmAddr) ((ext i).len - g.get rcx) r14v', mem, vec,
      decide ((g.get rax - (ext i).vmAddr).toNat < ((ext i).len - g.get rcx).toNat),
      g.get rax - (ext i).vmAddr == (ext i).len - g.get rcx⟩ o vs) := by
    dsimp only [searchRegs] at h3
    kstep (Run.jcc_fall h3 C.jb_ln rfl (cc_b_f (decide_eq_false hb))) => s4 h4
    exact (Run.reg h4 (K.cmp64rr h4.is r12 r13 (k0 + 141) (h4.code C.cmp_off)) rfl).mono
      fun s5 h5 => h5
  refine ExecReach.trans (ExecReach.of_steps hpre2) ?_
  intro s5 h5
  by_cases ha : ((ext i).len - g.get rcx).toNat < (g.get rax - (ext i).vmAddr).toNat
  · have hcf : decide ((g.get rax - (ext i).vmAddr).toNat <
        ((ext i).len - g.get rcx).toNat) = false := decide_eq_false (by omega)
    have hzf : (g.get rax - (ext i).vmAddr == (ext i).len - g.get rcx) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro heq
      rw [heq] at ha
      exact Nat.lt_irrefl _ ha
    refine ExecReach.trans (ExecReach.of_steps
      (Run.jcc_taken h5 C.ja_off rfl (cc_a_t hcf hzf) hcan)) ?_
    intro s6 h6
    exact ExecReach.refl (Or.inr ⟨huniq (fun hin => absurd hin.2.2 (Nat.not_le_of_lt ha)), _, _, _, _, _, _, _, h6⟩)
  · have hbe : decide ((g.get rax - (ext i).vmAddr).toNat <
        ((ext i).len - g.get rcx).toNat) = true ∨
        (g.get rax - (ext i).vmAddr == (ext i).len - g.get rcx) = true := by
      by_cases hlt : (g.get rax - (ext i).vmAddr).toNat < ((ext i).len - g.get rcx).toNat
      · exact Or.inl (decide_eq_true hlt)
      · exact Or.inr (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by omega)))
    refine ExecReach.trans (ExecReach.of_steps (Run.jcc_fall h5 C.ja_off rfl (cc_a_f hbe))) ?_
    intro s6 h6
    exact ExecReach.refl (Or.inl ⟨i, _, _, _, _, _, hi, ⟨hle, by omega, by omega⟩, h6⟩)

end Pick

#trjitt_verify_axioms pick_run

end Trjitt.Backend.X64StoreFault
