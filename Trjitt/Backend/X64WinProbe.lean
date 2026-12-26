import Trjitt.Backend.X64WinProbeMiss

/-!
# The shared window probe on x86-64

`probe_run`: called with a window's guest address in the window register, `emitProbe`'s stub returns
the window's host pointer (`WinPtr`) or 0 there, with `ZF` telling which. It looks in the region
table of the entry frame first and asks the window resolver when the table does not hold the window.
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64StoreFault

open ZellicX86 ZellicX86.Decode
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.MemAndCallSim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step
open Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64HostOracle Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64StoreFaultLayout

open Trjitt.Backend.X64OpSimMem

open Trjitt.Backend.X64OpSimWinGuard (is_of_stateAt table_hit entryWord entryLen_le bv_beq tagOff)
open Trjitt.Backend.X64Adequacy (tblWords)

section Probe

variable {prof : Profile} {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {HL : HostLayout}
  {m : GuestMem} {s : State} {hp top : Nat}

theorem low32_toNat (x : BitVec 64) : (x.setWidth 32).toNat = x.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_setWidth]

/-- **The table lookup.** The stub stands at the miss label with the sibling saved, or behind the
    restored sibling with the window's host pointer in the window register. -/
theorem lookup_run {policy : HostLayout → GuestMem → Prop} [X64OpSimWinGuard.WindowBounds policy]
    {w o : X64Reg} {d : Int32} {span : UInt32} {A B D F M : Nat} {va : UInt64} {wr : Bool} (hwo : Pair w o)
    (hd : d = if wr then frameOffWrWinTbl else frameOffRoWinTbl)
    (hE : ProbeEntry ver cfg prof.feat env HL m s hp top policy)
    (hs0 : 0 < span.toNat)
    (C : LookCode (fun k bs => CodeK prof.feat ⟨s, FastW env hp, env.stack⟩
      (Addr.add env.code.base k) bs) w o d span A B D F M)
    (hM : Addr.canonical prof.feat.la57 (Addr.add env.code.base M) = true)
    (hrip : s.cpu.rip = Addr.add env.code.base A) (hw : s.cpu.gpr.get w = va.toBitVec) :
    ExecReach prof s (fun s' =>
      (∃ ov av mem cf zf, Run ⟨s, FastW env hp, env.stack⟩ s' ⟨Addr.add env.code.base M,
        pr w o s.cpu.gpr (Addr.add env.stack.base (hp - 8)) ov av va.toBitVec, mem, s.cpu.vec, cf, zf⟩
        (hp - 8) [s.cpu.gpr.get o]) ∨
      ∃ av res mem cf zf, Run ⟨s, FastW env hp, env.stack⟩ s' ⟨Addr.add env.code.base
          (F + (add64rm w o d).length + (Trjitt.Emit.X64Encoder.pop64 o).length),
        pr w o s.cpu.gpr (Addr.add env.stack.base hp) (s.cpu.gpr.get o) av res, mem, s.cpu.vec, cf, zf⟩
        hp [] ∧ WinPtr HL m va.toNat span.toNat wr res) := by
  have henv := hE.env_ok
  have hroom := hE.room
  have hbel := hE.below
  have htop := hE.topIn
  have hX : ActOk prof.feat ⟨s, FastW env hp, env.stack⟩ :=
    ⟨henv.stack_canon, henv.stack_read, henv.stack_write⟩
  obtain ⟨wa, wsp, -, -, oa, osp, -, -, wo, -, -⟩ := hwo.ne
  have h0 : Run ⟨s, FastW env hp, env.stack⟩ s ⟨Addr.add env.code.base A, s.cpu.gpr,
      s.proc.mm.mem, s.cpu.vec, s.cpu.rflags.cf, s.cpu.rflags.zf⟩ (hp - 8 + 8) [] := by
    refine ⟨⟨hrip, rfl, rfl, rfl, rfl, rfl, hE.tf, hE.ac, rfl, rfl, hE.shstk⟩,
      MemFrame.refl henv.noalias, ?_, by show hp - 8 + 8 + 8 * 0 ≤ env.stack.len; omega,
      fun i hi => absurd hi (by simp)⟩
    rw [show hp - 8 + 8 = hp by omega]; exact hE.rsp
  -- save the sibling
  refine ExecReach.trans (ExecReach.of_steps (Run.push hX h0 o _ C.push
    (fun i hi => Or.inl (stackBelow_push henv (by omega) (by omega) i hi)) rfl)) fun s1 h1 => ?_
  dsimp only at h1
  rw [pr_init hwo, hw] at h1
  generalize wr64 s.proc.mm.mem _ _ = mem at h1
  have key : ∀ {t : State} {σ : St} {o' : Nat} {vs : List (BitVec 64)} (_ : Run ⟨s, FastW env hp,
      env.stack⟩ t σ o' vs) (q : Nat), hp ≤ q → q + 8 ≤ env.stack.len →
      rd64 σ.mem (Addr.add env.stack.base q) = rd64 s.proc.mm.mem (Addr.add env.stack.base q) :=
    fun ht q h1 h2 => ht.kept64 (fastW_above henv h1 h2)
  -- the tag
  have st2 := K.mov64rr h1.is o w _ (h1.code C.mov) rfl
  rw [pr_w hwo, pr_set_o hwo] at st2
  refine ExecReach.trans (ExecReach.of_steps (Run.reg h1 st2 (by rw [pr_sp hwo, pr_sp hwo])))
    fun s2 h2 => ?_
  have st3 := K.shift64imm h2.is .shr o 32 _ (h2.code C.shr) rfl
  simp only [pr_o hwo, pr_set_o hwo, evalShr32] at st3
  refine ExecReach.trans (ExecReach.of_steps (Run.regFl h2 st3 (by rw [pr_sp hwo, pr_sp hwo]))) ?_
  rintro s3 ⟨_, _, h3⟩
  have htagN : ((va.toBitVec >>> 32).setWidth 32).toNat = va.toNat / 2 ^ 32 := by
    have h64 : va.toBitVec.toNat < 2 ^ 64 := va.toBitVec.isLt
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    show va.toBitVec.toNat / 2 ^ 32 % 2 ^ 32 = va.toBitVec.toNat / 2 ^ 32
    omega
  have st4 := K.cmp32ri h3.is o 4 _ (h3.code C.cmpT) rfl
  rw [pr_o hwo, htagN, bv_beq, htagN, show (4 : Int32).toBitVec.toNat = 4 from rfl] at st4
  refine ExecReach.trans (ExecReach.of_steps (Run.reg h3 st4 rfl)) fun s4 h4 => ?_
  by_cases hbig : 4 < va.toNat / 2 ^ 32
  · refine ExecReach.trans (ExecReach.of_steps (Run.jcc_taken h4 C.ja1 rfl
      (cc_a_t (decide_eq_false (by omega)) (decide_eq_false (by omega))) hM)) fun s5 h5 => ?_
    exact ExecReach.refl (Or.inl ⟨_, _, _, _, _, h5⟩)
  have ht5 : va.toNat / 2 ^ 32 < 5 := by omega
  refine ExecReach.trans (ExecReach.of_steps (Run.jcc_fall h4 C.ja1 rfl (cc_a_f (by
    by_cases h : va.toNat / 2 ^ 32 < 4
    · exact Or.inl (decide_eq_true h)
    · exact Or.inr (decide_eq_true (by omega)))))) fun s5 h5 => ?_
  -- the entry's address
  have st6 := K.shl32imm h5.is o 4 (h5.code C.shl)
  simp only [pr_o hwo, pr_set_o hwo, tagOff (x := va.toBitVec) ht5] at st6
  refine ExecReach.trans (ExecReach.of_steps (Run.regFl h5 st6 (by rw [pr_sp hwo, pr_sp hwo]))) ?_
  rintro s6 ⟨_, _, h6⟩
  have st7 := K.add64rm h6.is o rsp 64 env.stack (hp - 8 + 64) (h6.code C.ent) (h6.perm hX.read)
    (by omega) (by rw [pr_sp hwo, sext_i32_64]; exact addr_add_add _ _ _)
  simp only [pr_o hwo, pr_set_o hwo] at st7
  have hent := key h6 (hp + 56) (by omega) (by omega)
  dsimp only at hent
  rw [show hp - 8 + 64 = hp + 56 by omega, hent, hE.entry,
    show BitVec.ofNat 64 (16 * (va.toBitVec.toNat / 2 ^ 32)) + Addr.add env.stack.base top =
      Addr.add env.stack.base (top + 16 * (va.toNat / 2 ^ 32)) by
        rw [← addr_add_add]; exact BitVec.add_comm _ _] at st7
  refine ExecReach.trans (ExecReach.of_steps (Run.regFl h6 st7 (by rw [pr_sp hwo, pr_sp hwo]))) ?_
  rintro s7 ⟨_, _, h7⟩
  -- the entry's words
  have hword : ∀ i, i < 2 → rd64 s.proc.mm.mem (Addr.add env.stack.base
      (top + 16 * (va.toNat / 2 ^ 32) + ((if wr then 136 else 56) + 8 * i))) =
      tblWords ver cfg (fun k => env.field64 s.proc.mm.mem (8 * k))
        (entryWord wr (va.toNat / 2 ^ 32) i) := by
    intro i hi2
    rw [← hE.tables _ (by unfold entryWord; split <;> omega)]
    unfold entryWord
    congr 2
    split <;> omega
  generalize hEw : tblWords ver cfg (fun k => env.field64 s.proc.mm.mem (8 * k))
    (entryWord wr (va.toNat / 2 ^ 32) 1) = E
  generalize hAw : tblWords ver cfg (fun k => env.field64 s.proc.mm.mem (8 * k))
    (entryWord wr (va.toNat / 2 ^ 32) 0) = Aw
  have hEle : E.toNat ≤ 2 ^ 32 := by rw [← hEw]; exact entryLen_le ht5
  have hd1 : (d + 8).toBitVec.signExtend 64 = BitVec.ofNat 64 ((if wr then 136 else 56) + 8 * 1) := by
    rw [hd]; cases wr <;> decide
  have hd0 : d.toBitVec.signExtend 64 = BitVec.ofNat 64 ((if wr then 136 else 56) + 8 * 0) := by
    rw [hd]; cases wr <;> decide
  have hdle : (if wr = true then 136 else 56) ≤ 136 := by split <;> omega
  have hrow : ∀ i, i < 2 → hp ≤ top + 16 * (va.toNat / 2 ^ 32) + ((if wr then 136 else 56) + 8 * i) ∧
      top + 16 * (va.toNat / 2 ^ 32) + ((if wr then 136 else 56) + 8 * i) + 8 ≤ env.stack.len :=
    fun i hi => ⟨by omega, by omega⟩
  have st8 := K.mov64rm h7.is rax o (d + 8) _ env.stack
    (top + 16 * (va.toNat / 2 ^ 32) + ((if wr then 136 else 56) + 8 * 1)) (h7.code C.len)
    (h7.perm hX.read) (hrow 1 (by decide)).2 (by rw [pr_o hwo, hd1]; exact addr_add_add _ _ _) rfl
  have hk8 := key h7 _ (hrow 1 (by decide)).1 (hrow 1 (by decide)).2
  dsimp only at hk8
  rw [hk8, hword 1 (by decide), hEw, pr_set_a hwo] at st8
  refine ExecReach.trans (ExecReach.of_steps (Run.reg h7 st8 (by rw [pr_sp hwo, pr_sp hwo])))
    fun s8 h8 => ?_
  have hEn : E = BitVec.ofNat 64 E.toNat := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt E.isLt).symm
  rw [hEn] at h8
  -- the span
  refine ExecReach.trans (chunk_run hwo hM _ _ _ _ _ _ E.isLt
    (Trjitt.Backend.IndexedWinGuard.x64SpanSubChunks_nonneg span) C.chunk h8) ?_
  rintro s9 (⟨hle, _, _, h9⟩ | ⟨_, _, _, h9⟩)
  rotate_left
  · exact ExecReach.refl (Or.inl ⟨_, _, _, _, _, h9⟩)
  rw [chunks_sum] at hle h9
  have hlow : ((BitVec.ofNat 64 (E.toNat - span.toNat)).setWidth 32).toNat = E.toNat - span.toNat := by
    rw [low32_toNat, BitVec.toNat_ofNat]; omega
  have hlv : (va.toBitVec.setWidth 32).toNat = va.toNat % 2 ^ 32 := low32_toNat _
  have st10 := K.cmp32rr h9.is w rax (h9.code C.cmpL)
  rw [pr_w hwo, pr_a hwo, hlow, bv_beq, hlow, hlv] at st10
  refine ExecReach.trans (ExecReach.of_steps (Run.reg h9 st10 rfl)) fun s10 h10 => ?_
  by_cases hover : E.toNat - span.toNat < va.toNat % 2 ^ 32
  · refine ExecReach.trans (ExecReach.of_steps (Run.jcc_taken h10 C.ja2 rfl
      (cc_a_t (decide_eq_false (by omega)) (decide_eq_false (by omega))) hM)) fun s11 h11 => ?_
    exact ExecReach.refl (Or.inl ⟨_, _, _, _, _, h11⟩)
  refine ExecReach.trans (ExecReach.of_steps (Run.jcc_fall h10 C.ja2 rfl (cc_a_f (by
    by_cases h : va.toNat % 2 ^ 32 < E.toNat - span.toNat
    · exact Or.inl (decide_eq_true h)
    · exact Or.inr (decide_eq_true (by omega)))))) fun s11 h11 => ?_
  -- the hit
  have st12 := K.add64rm h11.is w o d env.stack
    (top + 16 * (va.toNat / 2 ^ 32) + ((if wr then 136 else 56) + 8 * 0)) (h11.code C.adj)
    (h11.perm hX.read) (hrow 0 (by decide)).2 (by rw [pr_o hwo, hd0]; exact addr_add_add _ _ _)
  have hk12 := key h11 _ (hrow 0 (by decide)).1 (hrow 0 (by decide)).2
  dsimp only at hk12
  simp only [hk12, hword 0 (by decide), hAw, pr_w hwo, pr_set_w hwo] at st12
  refine ExecReach.trans (ExecReach.of_steps (Run.regFl h11 st12 (by rw [pr_sp hwo, pr_sp hwo]))) ?_
  rintro s12 ⟨_, _, h12⟩
  refine ExecReach.trans (ExecReach.of_steps (Run.pop hX h12 o _ C.hpop osp rfl)) fun s13 h13 => ?_
  dsimp only at h13
  rw [pr_set_sp hwo, pr_set_o hwo] at h13
  rw [show hp - 8 + 8 = hp by omega] at h13
  refine ExecReach.refl (Or.inr ⟨_, _, _, _, _, h13, ?_⟩)
  have hW := table_hit (st := { (default : PackedIrState) with vm := { (default : VmState) with mem := m } })
    (cfg := cfg) hE.mapped (tag := va.toNat / 2 ^ 32) (lo := va.toNat % 2 ^ 32) (span := span.toNat)
    (wr := wr) ht5 hs0 (by rw [hEw]; omega)
  rw [← X64OpSimWinGuard.split_va, hAw] at hW
  have e : BitVec.ofNat 64 va.toNat = va.toBitVec :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt va.toBitVec.isLt)
  rw [e] at hW
  exact hW

/-- **The tightened 1-branch `lo32 + span` table lookup of `emitProbe`.** Stands at the miss label
    with the sibling saved, or behind the restored sibling with the window's host pointer `res` in
    the window register and `ZF = (res == 0)`. -/
theorem probe_lookup_run {w o : X64Reg} {d : Int32} {span : UInt32} {A B D F M : Nat} {va : UInt64} {wr : Bool} (hwo : Pair w o)
    (hd : d = if wr then frameOffWrWinTbl else frameOffRoWinTbl)
    (hE : ProbeEntry ver cfg prof.feat env HL m s hp top)
    (hs0 : 0 < span.toNat)
    (C : ProbeLookCode (fun k bs => CodeK prof.feat ⟨s, FastW env hp, env.stack⟩
      (Addr.add env.code.base k) bs) w o d span A B D F M)
    (hM : Addr.canonical prof.feat.la57 (Addr.add env.code.base M) = true)
    (hrip : s.cpu.rip = Addr.add env.code.base A) (hw : s.cpu.gpr.get w = va.toBitVec) :
    ExecReach prof s (fun s' =>
      (∃ ov av mem cf zf, Run ⟨s, FastW env hp, env.stack⟩ s' ⟨Addr.add env.code.base M,
        pr w o s.cpu.gpr (Addr.add env.stack.base (hp - 8)) ov av va.toBitVec, mem, s.cpu.vec, cf, zf⟩
        (hp - 8) [s.cpu.gpr.get o]) ∨
      ∃ av res mem cf, Run ⟨s, FastW env hp, env.stack⟩ s' ⟨Addr.add env.code.base
          (F + (add64rm w o d).length + (Trjitt.Emit.X64Encoder.pop64 o).length),
        pr w o s.cpu.gpr (Addr.add env.stack.base hp) (s.cpu.gpr.get o) av res, mem, s.cpu.vec, cf, res == 0⟩
        hp [] ∧ WinPtr HL m va.toNat span.toNat wr res) := by
  have henv := hE.env_ok
  have hroom := hE.room
  have hbel := hE.below
  have htop := hE.topIn
  have hX : ActOk prof.feat ⟨s, FastW env hp, env.stack⟩ :=
    ⟨henv.stack_canon, henv.stack_read, henv.stack_write⟩
  obtain ⟨wa, wsp, -, -, oa, osp, -, -, wo, -, -⟩ := hwo.ne
  have h0 : Run ⟨s, FastW env hp, env.stack⟩ s ⟨Addr.add env.code.base A, s.cpu.gpr,
      s.proc.mm.mem, s.cpu.vec, s.cpu.rflags.cf, s.cpu.rflags.zf⟩ (hp - 8 + 8) [] := by
    refine ⟨⟨hrip, rfl, rfl, rfl, rfl, rfl, hE.tf, hE.ac, rfl, rfl, hE.shstk⟩,
      MemFrame.refl henv.noalias, ?_, by show hp - 8 + 8 + 8 * 0 ≤ env.stack.len; omega,
      fun i hi => absurd hi (by simp)⟩
    rw [show hp - 8 + 8 = hp by omega]; exact hE.rsp
  refine ExecReach.trans (ExecReach.of_steps (Run.push hX h0 o _ C.push
    (fun i hi => Or.inl (stackBelow_push henv (by omega) (by omega) i hi)) rfl)) fun s1 h1 => ?_
  dsimp only at h1
  rw [pr_init hwo, hw] at h1
  generalize wr64 s.proc.mm.mem _ _ = mem at h1
  have key : ∀ {t : State} {σ : St} {o' : Nat} {vs : List (BitVec 64)} (_ : Run ⟨s, FastW env hp,
      env.stack⟩ t σ o' vs) (q : Nat), hp ≤ q → q + 8 ≤ env.stack.len →
      rd64 σ.mem (Addr.add env.stack.base q) = rd64 s.proc.mm.mem (Addr.add env.stack.base q) :=
    fun ht q h1 h2 => ht.kept64 (fastW_above henv h1 h2)
  have st2 := K.mov64rr h1.is o w _ (h1.code C.mov) rfl
  rw [pr_w hwo, pr_set_o hwo] at st2
  refine ExecReach.trans (ExecReach.of_steps (Run.reg h1 st2 (by rw [pr_sp hwo, pr_sp hwo])))
    fun s2 h2 => ?_
  have st3 := K.shift64imm h2.is .shr o 32 _ (h2.code C.shr) rfl
  simp only [pr_o hwo, pr_set_o hwo, evalShr32] at st3
  refine ExecReach.trans (ExecReach.of_steps (Run.regFl h2 st3 (by rw [pr_sp hwo, pr_sp hwo]))) ?_
  rintro s3 ⟨_, _, h3⟩
  have htagN : ((va.toBitVec >>> 32).setWidth 32).toNat = va.toNat / 2 ^ 32 := by
    have h64 : va.toBitVec.toNat < 2 ^ 64 := va.toBitVec.isLt
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    show va.toBitVec.toNat / 2 ^ 32 % 2 ^ 32 = va.toBitVec.toNat / 2 ^ 32
    omega
  have st4 := K.cmp32ri h3.is o 4 _ (h3.code C.cmpT) rfl
  rw [pr_o hwo, htagN, bv_beq, htagN, show (4 : Int32).toBitVec.toNat = 4 from rfl] at st4
  refine ExecReach.trans (ExecReach.of_steps (Run.reg h3 st4 rfl)) fun s4 h4 => ?_
  by_cases hbig : 4 < va.toNat / 2 ^ 32
  · refine ExecReach.trans (ExecReach.of_steps (Run.jcc_taken h4 C.ja1 rfl
      (cc_a_t (decide_eq_false (by omega)) (decide_eq_false (by omega))) hM)) fun s5 h5 => ?_
    exact ExecReach.refl (Or.inl ⟨_, _, _, _, _, h5⟩)
  have ht5 : va.toNat / 2 ^ 32 < 5 := by omega
  refine ExecReach.trans (ExecReach.of_steps (Run.jcc_fall h4 C.ja1 rfl (cc_a_f (by
    by_cases h : va.toNat / 2 ^ 32 < 4
    · exact Or.inl (decide_eq_true h)
    · exact Or.inr (decide_eq_true (by omega)))))) fun s5 h5 => ?_
  -- lo32 + shl + span chunks + entry_rsp
  have st5a := K.mov32rr h5.is rax w _ (h5.code C.lo32) rfl
  have hlo_bv : (va.toBitVec.setWidth 32).setWidth 64 = BitVec.ofNat 64 (va.toNat % 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, low32_toNat, BitVec.toNat_ofNat]
    have : va.toBitVec.toNat = va.toNat := rfl
    rw [this, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  rw [pr_w hwo, hlo_bv, pr_set_a hwo] at st5a
  refine ExecReach.trans (ExecReach.of_steps (Run.reg h5 st5a (by rw [pr_sp hwo, pr_sp hwo])))
    fun s5a h5a => ?_
  have st6 := K.shl32imm h5a.is o 4 (h5a.code C.shl)
  simp only [pr_o hwo, pr_set_o hwo, tagOff (x := va.toBitVec) ht5] at st6
  refine ExecReach.trans (ExecReach.of_steps (Run.regFl h5a st6 (by rw [pr_sp hwo, pr_sp hwo]))) ?_
  rintro s6 ⟨_, _, h6⟩
  have hsum_lt : va.toNat % 2 ^ 32 + ((x64SpanSubChunks span).map fun c => c.toInt.toNat).sum < 2 ^ 64 := by
    rw [chunks_sum]
    have h1 : va.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have h2 : span.toNat < 2 ^ 32 := span.toNat_lt
    omega
  refine ExecReach.trans (addChunk_run hwo (x64SpanSubChunks span) _ (va.toNat % 2 ^ 32) _ _ _ hsum_lt
    (Trjitt.Backend.IndexedWinGuard.x64SpanSubChunks_nonneg span) C.chunk h6) ?_
  rintro s6a ⟨_, _, h6a⟩
  rw [chunks_sum] at h6a
  have st7 := K.add64rm h6a.is o rsp 64 env.stack (hp - 8 + 64) (h6a.code C.ent) (h6a.perm hX.read)
    (by omega) (by rw [pr_sp hwo, sext_i32_64]; exact addr_add_add _ _ _)
  simp only [pr_o hwo, pr_set_o hwo] at st7
  have hent := key h6a (hp + 56) (by omega) (by omega)
  dsimp only at hent
  rw [show hp - 8 + 64 = hp + 56 by omega, hent, hE.entry,
    show BitVec.ofNat 64 (16 * (va.toBitVec.toNat / 2 ^ 32)) + Addr.add env.stack.base top =
      Addr.add env.stack.base (top + 16 * (va.toNat / 2 ^ 32)) by
        rw [← addr_add_add]; exact BitVec.add_comm _ _] at st7
  refine ExecReach.trans (ExecReach.of_steps (Run.regFl h6a st7 (by rw [pr_sp hwo, pr_sp hwo]))) ?_
  rintro s7 ⟨_, _, h7⟩
  have hword : ∀ i, i < 2 → rd64 s.proc.mm.mem (Addr.add env.stack.base
      (top + 16 * (va.toNat / 2 ^ 32) + ((if wr then 136 else 56) + 8 * i))) =
      tblWords ver cfg (fun k => env.field64 s.proc.mm.mem (8 * k))
        (entryWord wr (va.toNat / 2 ^ 32) i) := by
    intro i hi2
    rw [← hE.tables _ (by unfold entryWord; split <;> omega)]
    unfold entryWord
    congr 2
    split <;> omega
  generalize hEw : tblWords ver cfg (fun k => env.field64 s.proc.mm.mem (8 * k))
    (entryWord wr (va.toNat / 2 ^ 32) 1) = E
  generalize hAw : tblWords ver cfg (fun k => env.field64 s.proc.mm.mem (8 * k))
    (entryWord wr (va.toNat / 2 ^ 32) 0) = Aw
  have hEle : E.toNat ≤ 2 ^ 32 := by rw [← hEw]; exact entryLen_le ht5
  have hd1 : (d + 8).toBitVec.signExtend 64 = BitVec.ofNat 64 ((if wr then 136 else 56) + 8 * 1) := by
    rw [hd]; cases wr <;> decide
  have hd0 : d.toBitVec.signExtend 64 = BitVec.ofNat 64 ((if wr then 136 else 56) + 8 * 0) := by
    rw [hd]; cases wr <;> decide
  have hdle : (if wr = true then 136 else 56) ≤ 136 := by split <;> omega
  have hrow : ∀ i, i < 2 → hp ≤ top + 16 * (va.toNat / 2 ^ 32) + ((if wr then 136 else 56) + 8 * i) ∧
      top + 16 * (va.toNat / 2 ^ 32) + ((if wr then 136 else 56) + 8 * i) + 8 ≤ env.stack.len :=
    fun i hi => ⟨by omega, by omega⟩
  have st10 := K.cmp64rm h7.is rax o (d + 8) _ env.stack
    (top + 16 * (va.toNat / 2 ^ 32) + ((if wr then 136 else 56) + 8 * 1)) (h7.code C.cmpL)
    (h7.perm hX.read) (hrow 1 (by decide)).2 (by rw [pr_o hwo, hd1]; exact addr_add_add _ _ _) rfl
  have hk8 := key h7 _ (hrow 1 (by decide)).1 (hrow 1 (by decide)).2
  dsimp only at hk8
  have hsum_toNat : (BitVec.ofNat 64 (va.toNat % 2 ^ 32 + span.toNat)).toNat =
      va.toNat % 2 ^ 32 + span.toNat := by
    rw [BitVec.toNat_ofNat]
    have h1 : va.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have h2 : span.toNat < 2 ^ 32 := span.toNat_lt
    exact Nat.mod_eq_of_lt (by omega)
  rw [hk8, hword 1 (by decide), hEw, pr_a hwo, hsum_toNat] at st10
  refine ExecReach.trans (ExecReach.of_steps (Run.reg h7 st10 rfl)) fun s10 h10 => ?_
  by_cases hover : E.toNat < va.toNat % 2 ^ 32 + span.toNat
  · have hzf10 : (BitVec.ofNat 64 (va.toNat % 2 ^ 32 + span.toNat) == E) = false :=
      beq_eq_false_iff_ne.mpr fun heq => by
        have := congrArg BitVec.toNat heq; rw [hsum_toNat] at this; omega
    refine ExecReach.trans (ExecReach.of_steps (Run.jcc_taken h10 C.ja2 rfl
      (cc_a_t (decide_eq_false (by omega)) hzf10) hM)) fun s11 h11 => ?_
    exact ExecReach.refl (Or.inl ⟨_, _, _, _, _, h11⟩)
  have hbe10 : decide (va.toNat % 2 ^ 32 + span.toNat < E.toNat) = true ∨
      (BitVec.ofNat 64 (va.toNat % 2 ^ 32 + span.toNat) == E) = true := by
    by_cases h : va.toNat % 2 ^ 32 + span.toNat < E.toNat
    · exact Or.inl (decide_eq_true h)
    · exact Or.inr (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by rw [hsum_toNat]; omega)))
  refine ExecReach.trans (ExecReach.of_steps (Run.jcc_fall h10 C.ja2 rfl (cc_a_f hbe10))) fun s11 h11 => ?_
  -- the hit: add64rm_zf sets ZF = (res == 0), pop preserves ZF!
  have st12 := K.add64rm_zf h11.is w o d _ env.stack
    (top + 16 * (va.toNat / 2 ^ 32) + ((if wr then 136 else 56) + 8 * 0)) (h11.code C.adj)
    (h11.perm hX.read) (hrow 0 (by decide)).2 (by rw [pr_o hwo, hd0]; exact addr_add_add _ _ _) rfl
  have hk12 := key h11 _ (hrow 0 (by decide)).1 (hrow 0 (by decide)).2
  dsimp only at hk12
  simp only [hk12, hword 0 (by decide), hAw, pr_w hwo, pr_set_w hwo] at st12
  refine ExecReach.trans (ExecReach.of_steps (Run.regZ h11 st12 (by rw [pr_sp hwo, pr_sp hwo]))) ?_
  rintro s12 ⟨_, h12⟩
  refine ExecReach.trans (ExecReach.of_steps (Run.pop hX h12 o _ C.hpop osp rfl)) fun s13 h13 => ?_
  dsimp only at h13
  rw [pr_set_sp hwo, pr_set_o hwo] at h13
  rw [show hp - 8 + 8 = hp by omega] at h13
  refine ExecReach.refl (Or.inr ⟨_, _, _, _, h13, ?_⟩)
  have hW := table_hit (st := { (default : PackedIrState) with vm := { (default : VmState) with mem := m } })
    (cfg := cfg) hE.mapped (tag := va.toNat / 2 ^ 32) (lo := va.toNat % 2 ^ 32) (span := span.toNat)
    (wr := wr) ht5 hs0 (by rw [hEw]; omega)
  rw [← X64OpSimWinGuard.split_va, hAw] at hW
  have e : BitVec.ofNat 64 va.toNat = va.toBitVec :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt va.toBitVec.isLt)
  rw [e] at hW
  exact hW

theorem probe_run {w o : X64Reg} {d : Int32} {span : UInt32} {T A B D F M : Nat} {img : ByteArray}
    {va : UInt64} {wr : Bool} (hwo : Pair w o)
    (hd : d = if wr then frameOffWrWinTbl else frameOffRoWinTbl)
    (hE : ProbeEntry ver cfg prof.feat env HL m s hp top)
    (hs0 : 0 < span.toNat) (hlen : img.size ≤ env.code.len)
    (hload : CodeBuf.LoadedX64 prof.feat s env.code.base img)
    (C : ProbeCode (fun k bs => CodeK prof.feat ⟨s, FastW env hp, env.stack⟩
      (Addr.add env.code.base k) bs) w o d wr span T A B D F M)
    (hR : ResolvesAt prof ver env img T wr)
    (hT : Addr.canonical prof.feat.la57 (Addr.add env.code.base T) = true)
    (hrip : s.cpu.rip = Addr.add env.code.base A) (hw : s.cpu.gpr.get w = va.toBitVec) :
    ExecReach prof s (fun s' => ∃ res, ProbeRet env hp w s res s' ∧
      (res ≠ 0 → WinPtr HL m va.toNat span.toNat wr res)) := by
  have henv := hE.env_ok
  have hbel := hE.below
  have htop := hE.topIn
  have hX : ActOk prof.feat ⟨s, FastW env hp, env.stack⟩ :=
    ⟨henv.stack_canon, henv.stack_read, henv.stack_write⟩
  refine ExecReach.trans (probe_lookup_run hwo hd hE hs0 C.look (by have := C.tries.ctx0.canon (by rcases hwo with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide +kernel); rwa [Nat.add_zero] at this) hrip hw) ?_
  rintro s1 (⟨_, _, _, _, _, h⟩ | ⟨_, res, _, _, h, hW⟩)
  · obtain ⟨q, rfl⟩ : ∃ q, hp = q + 8 := ⟨hp - 8, by have := hE.room; omega⟩
    rw [Nat.add_sub_cancel] at h
    have T := C.tries.imp (Q := fun k bs => CodeK prof.feat ⟨s, FastW env (q + 8), env.stack⟩
      (Addr.add (Addr.add env.code.base M) k) bs) (fun k bs h => by rw [addr_add_add]; exact h)
    refine ExecReach.trans (try_run (HL := HL) hwo henv (by omega) hE.ctx hE.ret hE.mapped
      (by rw [addr_add_add]; exact C.miss.marg.canon (by show 0 < 3; decide)) T (by rw [addr_add_zero]; exact h)) ?_
    rintro s2 (⟨av, res, cf', ht, hf, hW⟩ | ⟨cx, av, cf', zf', h2⟩)
    · exact ExecReach.refl ⟨res, ⟨_, _, _, ht, pr_w hwo, pr_sp hwo, pr_keep hwo, hf⟩, fun _ => hW⟩
    · rw [addr_add_add] at h2
      exact probe_miss hwo hE hs0 hlen hload C.miss hR hT h2
  refine (ExecReach.of_steps (Run.ret hX h C.hret (show hp + 8 ≤ env.stack.len by omega)
    (fastW_above henv (Nat.le_refl _) (by omega)) hE.ret)).mono ?_
  rintro s15 ⟨h15, hf⟩
  dsimp only at h15
  rw [pr_set_sp hwo] at h15
  exact ⟨res, ⟨_, _, _, h15, pr_w hwo, pr_sp hwo, pr_keep hwo, hf⟩, fun _ => hW⟩

end Probe

#trjitt_verify_axioms lookup_run
#trjitt_verify_axioms probe_run

end Trjitt.Backend.X64StoreFault
