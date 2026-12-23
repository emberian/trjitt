import Trjitt.Backend.X64WinProbeSite

/-!
# A shared check tries the guessed region entry on x86-64

`emitGuessTry` stands at the miss label of the shared check of a lone access (`emitSingleton`). It tries
the `ext_regions` entry that the guess table names for the page of the address. `try_run`: the stub
returns the host pointer of the window (`WinPtr`), or control is behind the block with the address in
`rdx` and the stack as they were. Nothing is assumed of the guess table, and nothing is written.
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
open Trjitt.Backend.X64Adequacy (KX.mov32ri)
open Trjitt.Backend.X64CallKit (Item ItemsAt)

/-! ## 1. The code -/

/-- `emitGuessTry` as a run of instructions. -/
def tryItems (wr : Bool) (span : UInt32) : List Item :=
  [.ins (Trjitt.Emit.X64Encoder.mov64rm rcx rsp (frameOffCtx + 16)), .ins (Trjitt.Emit.X64Encoder.mov64rr rax rdx),
   .ins (Trjitt.Emit.X64Encoder.shift64imm .shr rax guessShift), .ins (alu32ri32 .and rax guessMask),
   .ins (alu64rr .add rax rcx), .ins (Trjitt.Emit.X64Encoder.mov32rm rax rax ctxOffRegionGuess),
   .ins (cmp64rm rax rcx ctxOffExtRegionsCount), .ins (jccRel8 .ae (if wr then 55 else 44)),
   .ins (Trjitt.Emit.X64Encoder.shift64imm .shl rax 5), .ins (add64rm rax rcx ctxOffExtRegionsPtr),
   .ins (cmp64rm rdx rax 0), .ins (jccRel8 .b (if wr then 39 else 28)),
   .ins (Trjitt.Emit.X64Encoder.mov32ri rcx span), .ins (alu64rr .add rcx rdx),
   .ins (jccRel8 .b (if wr then 29 else 18)), .ins (sub64rm rcx rax 0), .ins (cmp64rm rcx rax 8),
   .ins (jccRel8 .a (if wr then 20 else 9))] ++
  ((if wr then [.ins (Trjitt.Emit.X64Encoder.mov32rm rcx rax 24), .ins (alu32ri32 .and rcx 3),
      .ins (alu32ri32 .cmp rcx 1), .ins (jccRel8 .ne 9)] else []) ++
  [.ins (sub64rm rdx rax 0), .ins (add64rm rdx rax 16), .ins (Trjitt.Emit.X64Encoder.pop64 rcx),
   .ins Trjitt.Emit.X64Encoder.ret])

/-- Offset of the return for a guess that serves the access, and of the end. -/
def tryTail (wr : Bool) : Nat := if wr then 82 else 71
def tryEnd (wr : Bool) : Nat := if wr then 91 else 80

/-- Every instruction of the block, at its offset. -/
structure TryCode (P : Nat → List Byte → Prop) (wr : Bool) (span : UInt32) : Prop where
  ctx0   : P 0 (Trjitt.Emit.X64Encoder.mov64rm rcx rsp 24)
  mov_a  : P 5 (Trjitt.Emit.X64Encoder.mov64rr rax rdx)
  shr_a  : P 8 (Trjitt.Emit.X64Encoder.shift64imm .shr rax 11)
  and_a  : P 12 (alu32ri32 .and rax 0x7FC)
  add_a  : P 18 (alu64rr .add rax rcx)
  guess  : P 21 (Trjitt.Emit.X64Encoder.mov32rm rax rax 0x118)
  cmp_g  : P 27 (cmp64rm rax rcx 0x110)
  jae_g  : JccP P 34 .ae 36 (tryEnd wr)
  shl_g  : P 36 (Trjitt.Emit.X64Encoder.shift64imm .shl rax 5)
  add_g  : P 40 (add64rm rax rcx 0x108)
  low_g  : P 47 (cmp64rm rdx rax 0)
  jb_g   : JccP P 50 .b 52 (tryEnd wr)
  span_g : P 52 (Trjitt.Emit.X64Encoder.mov32ri rcx span)
  end_g  : P 57 (alu64rr .add rcx rdx)
  jc_g   : JccP P 60 .b 62 (tryEnd wr)
  sub_g  : P 62 (sub64rm rcx rax 0)
  len_g  : P 65 (cmp64rm rcx rax 8)
  ja_g   : JccP P 69 .a 71 (tryEnd wr)
  fl_g   : wr = true → P 71 (Trjitt.Emit.X64Encoder.mov32rm rcx rax 24)
  and_g  : wr = true → P 74 (alu32ri32 .and rcx 3)
  one_g  : wr = true → P 77 (alu32ri32 .cmp rcx 1)
  jne_g  : wr = true → JccP P 80 .ne 82 (tryEnd wr)
  rsub   : P (tryTail wr) (sub64rm rdx rax 0)
  radd   : P (tryTail wr + 3) (add64rm rdx rax 16)
  rpop   : P (tryTail wr + 7) (Trjitt.Emit.X64Encoder.pop64 rcx)
  rret   : P (tryTail wr + 8) Trjitt.Emit.X64Encoder.ret

theorem tryItems_len (wr : Bool) (span : UInt32) : X64CallKit.itemsLen (tryItems wr span) = tryEnd wr := by
  cases wr <;> rfl

theorem tryCode_of_items {img : ByteArray} {off : UInt32 → Nat} {M : Nat} {wr : Bool} {span : UInt32}
    (h : ItemsAt img off M (tryItems wr span)) :
    TryCode (fun k bs => CodeBuf.SliceAt img (M + k) (bs.map byteToU8)) wr span := by
  cases wr
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, -⟩ := h
    exact
      { ctx0 := h1, mov_a := h2, shr_a := h3, and_a := h4, add_a := h5, guess := h6, cmp_g := h7
        jae_g := jcc8P 44 h8 rfl (by decide +kernel), shl_g := h9, add_g := h10, low_g := h11
        jb_g := jcc8P 28 h12 rfl (by decide +kernel), span_g := h13, end_g := h14
        jc_g := jcc8P 18 h15 rfl (by decide +kernel), sub_g := h16, len_g := h17
        ja_g := jcc8P 9 h18 rfl (by decide +kernel)
        fl_g := fun h => by cases h
        and_g := fun h => by cases h
        one_g := fun h => by cases h
        jne_g := fun h => by cases h
        rsub := h19, radd := h20, rpop := h21, rret := h22 }
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, f1, f2, f3, f4, h19, h20, h21, h22, -⟩ := h
    exact
      { ctx0 := h1, mov_a := h2, shr_a := h3, and_a := h4, add_a := h5, guess := h6, cmp_g := h7
        jae_g := jcc8P 55 h8 rfl (by decide +kernel), shl_g := h9, add_g := h10, low_g := h11
        jb_g := jcc8P 39 h12 rfl (by decide +kernel), span_g := h13, end_g := h14
        jc_g := jcc8P 29 h15 rfl (by decide +kernel), sub_g := h16, len_g := h17
        ja_g := jcc8P 20 h18 rfl (by decide +kernel)
        fl_g := fun _ => f1
        and_g := fun _ => f2
        one_g := fun _ => f3
        jne_g := fun _ => jcc8P 9 f4 rfl (by decide +kernel)
        rsub := h19, radd := h20, rpop := h21, rret := h22 }

theorem TryCode.imp {P Q : Nat → List Byte → Prop} {wr : Bool} {span : UInt32} (hi : ∀ k bs, P k bs → Q k bs)
    (c : TryCode P wr span) : TryCode Q wr span := by
  cases c
  constructor <;> first
    | (apply hi; assumption)
    | (apply JccP.imp hi; assumption)
    | (intro hw; apply hi; solve_by_elim)
    | (intro hw; apply JccP.imp hi; solve_by_elim)

/-! ## 2. The run -/

section Run

variable {prof : Profile} {ver : Version} {env : HostEnv} {HL : HostLayout} {m : GuestMem} {s s1 : State}
  {e : Addr} {q : Nat} {wr : Bool} {span : UInt32} {va : UInt64} {mem : ZellicX86.Memory} {cf zf : Bool}

/-- The block's register file: `rdx`, `rcx` and `rax` are its own. -/
abbrev tryRegs (env : HostEnv) (s : State) (o : Nat) (cx ax dx : BitVec 64) : Gprs :=
  pr rdx rcx s.cpu.gpr (Addr.add env.stack.base o) cx ax dx

/-- Not served: the address and the stack are as they were. -/
def TryMiss (env : HostEnv) (s : State) (e : Addr) (q : Nat) (wr : Bool) (va : UInt64)
    (mem : ZellicX86.Memory) (t : State) : Prop :=
  ∃ cx ax cf' zf', Run ⟨s, FastW env (q + 8), env.stack⟩ t ⟨Addr.add e (tryEnd wr), tryRegs env s q cx ax va.toBitVec,
    mem, s.cpu.vec, cf', zf'⟩ q [s.cpu.gpr.get rcx]

/-- Served: back at the caller with the window's pointer. -/
def TryHit (env : HostEnv) (HL : HostLayout) (m : GuestMem) (s : State) (q : Nat) (wr : Bool) (span : UInt32)
    (va : UInt64) (mem : ZellicX86.Memory) (t : State) : Prop :=
  ∃ ax res cf' zf', Is s.cpu.pkru s.cpu.rflags.df t
      ⟨rd64 s.proc.mm.mem (Addr.add env.stack.base (q + 8)), tryRegs env s (q + 16) (s.cpu.gpr.get rcx) ax res,
        mem, s.cpu.vec, cf', zf'⟩ ∧
    MemFrame (FastW env (q + 8)) s.proc.mm.mem mem ∧ WinPtr HL m va.toNat span.toNat wr res

/-- The return for an entry that serves the access. -/
theorem try_ret (henv : EnvOk prof.feat env s) (hq : q + 40 ≤ env.stack.len)
    (hret : Addr.canonical prof.feat.la57 (rd64 s.proc.mm.mem (Addr.add env.stack.base (q + 8))) = true)
    (hm : GuestMapped ver prof.feat env HL m s)
    (C : TryCode (fun k bs => CodeK prof.feat ⟨s, FastW env (q + 8), env.stack⟩ (Addr.add e k) bs) wr span)
    {i : Nat} (hi : i < m.extRegions.size) (hle : (HL.ext i).vmAddr.toNat ≤ va.toNat)
    (hb : va.toNat - (HL.ext i).vmAddr.toNat + span.toNat ≤ (HL.ext i).len.toNat)
    (hfl : wr = true → (HL.ext i).flags &&& 3 = 1) {cx : BitVec 64}
    (h : Run ⟨s, FastW env (q + 8), env.stack⟩ s1 ⟨Addr.add e (tryTail wr),
      tryRegs env s q cx (Addr.add HL.extPtr (32 * i)) va.toBitVec, mem, s.cpu.vec, cf, zf⟩ q [s.cpu.gpr.get rcx]) :
    ExecReach prof s1 (TryHit env HL m s q wr span va mem) := by
  have hX : ActOk prof.feat ⟨s, FastW env (q + 8), env.stack⟩ := ⟨henv.stack_canon, henv.stack_read, henv.stack_write⟩
  have F := tabFrame_of_mapped (hi := q + 8) (by omega) hm
  unfold tryRegs pr at h
  kit_norm at h
  refine ExecReach.of_steps (n := 4) ?_
  have k1 := K.sub64rm h.is rdx rax 0 (tryTail wr + 3) ⟨HL.extPtr, 32 * m.extRegions.size⟩ (32 * i) (h.code C.rsub)
    (h.perm F.read) (show 32 * i + 8 ≤ 32 * m.extRegions.size by omega) (ea_tab' HL.extPtr _)
  have v1 := F.load_vm h hi
  dsimp only at v1 k1
  rw [v1] at k1
  kreg h k1 => s2 h2
  have k2 := K.add64rm_at h2.is rdx rax 16 (tryTail wr + 7) ⟨HL.extPtr, 32 * m.extRegions.size⟩ (32 * i + 16)
    (h2.code C.radd) (h2.perm F.read) (show 32 * i + 16 + 8 ≤ 32 * m.extRegions.size by omega)
    (ea_off (sp := ⟨HL.extPtr, 32 * m.extRegions.size⟩) rfl sext_i32_16)
  have v2 := F.load_ptr h2 hi
  dsimp only at v2 k2
  rw [v2] at k2
  kregx h2 k2 => s3 h3
  rw [BitVec.add_comm (_ - _) _] at h3
  kstep (Run.pop hX h3 rcx (tryTail wr + 8) C.rpop) => s4 h4
  refine (Run.ret hX h4 C.rret (show q + 8 + 8 ≤ env.stack.len by omega) (fastW_above henv (Nat.le_refl _) (by omega)) hret).mono ?_
  rintro s5 ⟨h5, hf⟩
  kit_norm at h5
  exact ⟨_, _, _, _, by unfold tryRegs pr; kit_norm_goal; exact h5, hf, winPtr_ext hi hle hb hfl⟩

/-- **The block.** Entered at the miss label, it returns the window's pointer or falls through. -/
theorem try_run (henv : EnvOk prof.feat env s) (hq : q + 40 ≤ env.stack.len)
    (hctx : rd64 s.proc.mm.mem (Addr.add env.stack.base (q + 24)) = env.ctx)
    (hret : Addr.canonical prof.feat.la57 (rd64 s.proc.mm.mem (Addr.add env.stack.base (q + 8))) = true)
    (hm : GuestMapped ver prof.feat env HL m s) (hend : Addr.canonical prof.feat.la57 (Addr.add e (tryEnd wr)) = true)
    (C : TryCode (fun k bs => CodeK prof.feat ⟨s, FastW env (q + 8), env.stack⟩ (Addr.add e k) bs) wr span)
    {cx ax : BitVec 64}
    (h : Run ⟨s, FastW env (q + 8), env.stack⟩ s1 ⟨Addr.add e 0, tryRegs env s q cx ax va.toBitVec, mem, s.cpu.vec,
      cf, zf⟩ q [s.cpu.gpr.get rcx]) :
    ExecReach prof s1 (fun t => TryHit env HL m s q wr span va mem t ∨ TryMiss env s e q wr va mem t) := by
  have hX : ActOk prof.feat ⟨s, FastW env (q + 8), env.stack⟩ := ⟨henv.stack_canon, henv.stack_read, henv.stack_write⟩
  have F := tabFrame_of_mapped (hi := q + 8) (by omega) hm
  have hn := table_bound F.canon
  have hspan : (span.toBitVec.setWidth 64).toNat = span.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans span.toNat_lt (by decide))
  obtain ⟨j, hj, hslot⟩ := guess_slot va.toBitVec
  have hpre : ExecSteps prof 7 s1 (fun t => ∃ i zf', i < 2 ^ 32 ∧ Run ⟨s, FastW env (q + 8), env.stack⟩ t
      ⟨Addr.add e 34, tryRegs env s q env.ctx (BitVec.ofNat 64 i) va.toBitVec, mem, s.cpu.vec,
        decide ((BitVec.ofNat 64 i).toNat < (BitVec.ofNat 64 m.extRegions.size).toNat), zf'⟩ q
      [s.cpu.gpr.get rcx]) := by
    unfold tryRegs pr at h ⊢
    kit_norm at h
    kstep (Run.load64 h rcx rsp 24 5 env.stack (q + 24) env.ctx C.ctx0 hX.read (by omega)
      (ea_off (sp := env.stack) rfl sext_i32_24) ((h.kept64 (fastW_above henv (by omega) (by omega))).trans hctx)) => s2 h2
    kreg h2 (K.mov64rr h2.is rax rdx 8 (h2.code C.mov_a)) => s3 h3
    kregx h3 (K.shift64imm h3.is .shr rax 11 12 (h3.code C.shr_a)) => s4 h4
    rw [evalShr11] at h4
    kreg h4 (K.and32ri h4.is rax 0x7FC 18 (h4.code C.and_a)) => s5 h5
    rw [hslot] at h5
    kreg h5 (K.add64rr h5.is rax rcx 21 (h5.code C.add_a)) => s6 h6
    rw [ofNat_add_tab] at h6
    kstep (Run.load32 h6 rax rax 0x118 27 env.ctxSpan (4 * j + 0x118) _ C.guess henv.ctx_read
      (show 4 * j + 0x118 + 4 ≤ 0x918 by omega) (ea_off (sp := env.ctxSpan) rfl sext_i32_0x118) rfl) => s7 h7
    rw [zext_ofNat] at h7
    have k8 := K.cmp64rm h7.is rax rcx 0x110 34 env.ctxSpan 0x110 (h7.code C.cmp_g)
      (h7.perm henv.ctx_read) (show 0x110 + 8 ≤ 0x918 by decide) (ea_base rfl sext_i32_0x110)
    have v8 := (h7.kept64 (ctx_kept (hi := q + 8) (by omega) henv 0x110 8 (by decide))).trans hm.ext_count
    dsimp only at v8 k8
    rw [show rd64 mem (Addr.add env.ctxSpan.base 0x110) = _ from v8] at k8
    refine (Run.reg h7 k8 rfl).mono ?_
    intro s8 h8
    exact ⟨_, _, BitVec.isLt _, by kit_norm_goal; exact h8⟩
  refine ExecReach.trans (ExecReach.of_steps hpre) ?_
  rintro s2 ⟨i, zf2, hi32, h2⟩
  by_cases hlt : i < m.extRegions.size
  case neg =>
    have hcf : decide ((BitVec.ofNat 64 i).toNat < (BitVec.ofNat 64 m.extRegions.size).toNat) = false := by
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      exact decide_eq_false (by omega)
    exact (ExecReach.of_steps (Run.jcc_taken h2 C.jae_g rfl (cc_ae_t hcf) hend)).mono fun t ht => Or.inr ⟨_, _, _, _, ht⟩
  have hcf : decide ((BitVec.ofNat 64 i).toNat < (BitVec.ofNat 64 m.extRegions.size).toNat) = true := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    exact decide_eq_true (by omega)
  have hpre2 : ExecSteps prof 4 s2 (fun t => ∃ zf', Run ⟨s, FastW env (q + 8), env.stack⟩ t
      ⟨Addr.add e 50, tryRegs env s q env.ctx (Addr.add HL.extPtr (32 * i)) va.toBitVec, mem, s.cpu.vec,
        decide (va.toBitVec.toNat < (HL.ext i).vmAddr.toNat), zf'⟩ q [s.cpu.gpr.get rcx]) := by
    unfold tryRegs pr at h2 ⊢
    kit_norm at h2
    kstep (Run.jcc_fall h2 C.jae_g rfl (cc_ae_f hcf)) => s3 h3
    kregx h3 (K.shift64imm h3.is .shl rax 5 40 (h3.code C.shl_g)) => s4 h4
    rw [evalShl5, ofNat_shl5] at h4
    have k5 := K.add64rm_at h4.is rax rcx 0x108 47 env.ctxSpan 0x108 (h4.code C.add_g)
      (h4.perm henv.ctx_read) (show 0x108 + 8 ≤ 0x918 by decide) (ea_base rfl sext_i32_0x108)
    have v5 := (h4.kept64 (ctx_kept (hi := q + 8) (by omega) henv 0x108 8 (by decide))).trans hm.ext_ptr
    dsimp only at v5 k5
    rw [show rd64 mem (Addr.add env.ctxSpan.base 0x108) = _ from v5] at k5
    kregx h4 k5 => s5 h5
    rw [ofNat_add_tab] at h5
    have k6 := K.cmp64rm h5.is rdx rax 0 50 ⟨HL.extPtr, 32 * m.extRegions.size⟩ (32 * i) (h5.code C.low_g)
      (h5.perm F.read) (show 32 * i + 8 ≤ 32 * m.extRegions.size by omega) (ea_tab' HL.extPtr _)
    have v6 := F.load_vm h5 hlt
    dsimp only at v6 k6
    rw [v6] at k6
    refine (Run.reg h5 k6 rfl).mono ?_
    intro s6 h6
    exact ⟨_, by kit_norm_goal; exact h6⟩
  refine ExecReach.trans (ExecReach.of_steps hpre2) ?_
  rintro s6 ⟨zf6, h6⟩
  by_cases c1 : va.toBitVec.toNat < (HL.ext i).vmAddr.toNat
  · exact (ExecReach.of_steps (Run.jcc_taken h6 C.jb_g rfl (cc_b_t (decide_eq_true c1)) hend)).mono
      fun t ht => Or.inr ⟨_, _, _, _, ht⟩
  have hpre3 : ExecSteps prof 3 s6 (fun t => ∃ zf', Run ⟨s, FastW env (q + 8), env.stack⟩ t
      ⟨Addr.add e 60, tryRegs env s q (span.toBitVec.setWidth 64 + va.toBitVec) (Addr.add HL.extPtr (32 * i))
        va.toBitVec, mem, s.cpu.vec,
        decide (2 ^ 64 ≤ (span.toBitVec.setWidth 64).toNat + va.toBitVec.toNat), zf'⟩ q [s.cpu.gpr.get rcx]) := by
    unfold tryRegs pr at h6 ⊢
    kit_norm at h6
    kstep (Run.jcc_fall h6 C.jb_g rfl (cc_b_f (decide_eq_false c1))) => s7 h7
    kreg h7 (KX.mov32ri h7.is rcx span 57 (h7.code C.span_g) rfl) => s8 h8
    refine (Run.reg h8 (K.add64rr h8.is rcx rdx 60 (h8.code C.end_g)) (by kit_rsp)).mono ?_
    intro s9 h9
    kit_norm at h9
    exact ⟨_, by kit_norm_goal; exact h9⟩
  refine ExecReach.trans (ExecReach.of_steps hpre3) ?_
  rintro s9 ⟨zf9, h9⟩
  by_cases c2 : 2 ^ 64 ≤ (span.toBitVec.setWidth 64).toNat + va.toBitVec.toNat
  · exact (ExecReach.of_steps (Run.jcc_taken h9 C.jc_g rfl (cc_b_t (decide_eq_true c2)) hend)).mono
      fun t ht => Or.inr ⟨_, _, _, _, ht⟩
  have hva : va.toBitVec.toNat = va.toNat := rfl
  have hsum : (span.toBitVec.setWidth 64 + va.toBitVec - (HL.ext i).vmAddr).toNat =
      va.toNat - (HL.ext i).vmAddr.toNat + span.toNat := by
    have h1 : (span.toBitVec.setWidth 64 + va.toBitVec).toNat = span.toNat + va.toNat := by
      rw [BitVec.toNat_add, hspan, hva]; exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), h1]
    omega
  have hpre4 : ExecSteps prof 3 s9 (fun t => ∃ cx, Run ⟨s, FastW env (q + 8), env.stack⟩ t
      ⟨Addr.add e 69, tryRegs env s q cx (Addr.add HL.extPtr (32 * i)) va.toBitVec, mem, s.cpu.vec,
        decide ((span.toBitVec.setWidth 64 + va.toBitVec - (HL.ext i).vmAddr).toNat < (HL.ext i).len.toNat),
        span.toBitVec.setWidth 64 + va.toBitVec - (HL.ext i).vmAddr == (HL.ext i).len⟩ q [s.cpu.gpr.get rcx]) := by
    unfold tryRegs pr at h9 ⊢
    kit_norm at h9
    kstep (Run.jcc_fall h9 C.jc_g rfl (cc_b_f (decide_eq_false c2))) => s10 h10
    have k11 := K.sub64rm h10.is rcx rax 0 65 ⟨HL.extPtr, 32 * m.extRegions.size⟩ (32 * i) (h10.code C.sub_g)
      (h10.perm F.read) (show 32 * i + 8 ≤ 32 * m.extRegions.size by omega) (ea_tab' HL.extPtr _)
    have v11 := F.load_vm h10 hlt
    dsimp only at v11 k11
    rw [v11] at k11
    kreg h10 k11 => s11 h11
    have k12 := K.cmp64rm h11.is rcx rax 8 69 ⟨HL.extPtr, 32 * m.extRegions.size⟩ (32 * i + 8) (h11.code C.len_g)
      (h11.perm F.read) (show 32 * i + 8 + 8 ≤ 32 * m.extRegions.size by omega)
      (ea_off (sp := ⟨HL.extPtr, 32 * m.extRegions.size⟩) rfl sext_i32_8)
    have v12 := F.load_len h11 hlt
    dsimp only at v12 k12
    rw [v12] at k12
    refine (Run.reg h11 k12 rfl).mono ?_
    intro s12 h12
    kit_norm at h12
    exact ⟨_, by kit_norm_goal; exact h12⟩
  refine ExecReach.trans (ExecReach.of_steps hpre4) ?_
  rintro s12 ⟨cx12, h12⟩
  by_cases c3 : (HL.ext i).len.toNat < (span.toBitVec.setWidth 64 + va.toBitVec - (HL.ext i).vmAddr).toNat
  · have hc : decide ((span.toBitVec.setWidth 64 + va.toBitVec - (HL.ext i).vmAddr).toNat < (HL.ext i).len.toNat) = false :=
      decide_eq_false (by omega)
    have hz : (span.toBitVec.setWidth 64 + va.toBitVec - (HL.ext i).vmAddr == (HL.ext i).len) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro heq
      rw [heq] at c3
      exact Nat.lt_irrefl _ c3
    exact (ExecReach.of_steps (Run.jcc_taken h12 C.ja_g rfl (cc_a_t hc hz) hend)).mono
      fun t ht => Or.inr ⟨_, _, _, _, ht⟩
  have hbe : decide ((span.toBitVec.setWidth 64 + va.toBitVec - (HL.ext i).vmAddr).toNat < (HL.ext i).len.toNat) = true ∨
      (span.toBitVec.setWidth 64 + va.toBitVec - (HL.ext i).vmAddr == (HL.ext i).len) = true := by
    by_cases hl : (span.toBitVec.setWidth 64 + va.toBitVec - (HL.ext i).vmAddr).toNat < (HL.ext i).len.toNat
    · exact Or.inl (decide_eq_true hl)
    · exact Or.inr (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by omega)))
  have hle : (HL.ext i).vmAddr.toNat ≤ va.toNat := by omega
  have hb : va.toNat - (HL.ext i).vmAddr.toNat + span.toNat ≤ (HL.ext i).len.toNat := by omega
  refine ExecReach.trans (ExecReach.of_steps (Run.jcc_fall h12 C.ja_g rfl (cc_a_f hbe))) ?_
  intro s13 h13
  cases wr with
  | false => exact (try_ret henv hq hret hm C hlt hle hb (fun h => by cases h) h13).mono fun _ h => Or.inl h
  | true =>
    have hpre5 : ExecSteps prof 3 s13 (fun t => ∃ cx cf', Run ⟨s, FastW env (q + 8), env.stack⟩ t
        ⟨Addr.add e 80, tryRegs env s q cx (Addr.add HL.extPtr (32 * i)) va.toBitVec, mem, s.cpu.vec, cf',
          (HL.ext i).flags &&& 3 == 1⟩ q [s.cpu.gpr.get rcx]) := by
      unfold tryRegs pr at h13 ⊢
      kit_norm at h13
      kstep (Run.load32 h13 rcx rax 24 74 ⟨HL.extPtr, 32 * m.extRegions.size⟩ (32 * i + 24) (HL.ext i).flags (C.fl_g rfl)
        F.read (show 32 * i + 24 + 4 ≤ 32 * m.extRegions.size by omega)
        (ea_off (sp := ⟨HL.extPtr, 32 * m.extRegions.size⟩) rfl sext_i32_24) (F.load_flags h13 hlt)) => s14 h14
      kreg h14 (K.and32ri h14.is rcx 3 77 (h14.code (C.and_g rfl))) => s15 h15
      simp only [zext_trunc32, i32_bv_3] at h15
      refine (Run.reg h15 (K.cmp32ri h15.is rcx 1 80 (h15.code (C.one_g rfl))) rfl).mono ?_
      intro s16 h16
      kit_norm at h16
      simp only [zext_trunc32, i32_bv_1] at h16
      exact ⟨_, _, by kit_norm_goal; exact h16⟩
    refine ExecReach.trans (ExecReach.of_steps hpre5) ?_
    rintro s16 ⟨cx16, cf16, h16⟩
    by_cases hf : (HL.ext i).flags &&& 3 = 1
    · refine ExecReach.trans (ExecReach.of_steps
        (Run.jcc_fall h16 (C.jne_g rfl) rfl (cc_ne_f (beq_iff_eq.mpr hf)))) ?_
      intro s17 h17
      exact (try_ret henv hq hret hm C hlt hle hb (fun _ => hf) h17).mono fun _ h => Or.inl h
    · exact (ExecReach.of_steps (Run.jcc_taken h16 (C.jne_g rfl) rfl
        (cc_ne_t (beq_eq_false_iff_ne.mpr hf)) hend)).mono fun t ht => Or.inr ⟨_, _, _, _, ht⟩

end Run

#trjitt_verify_axioms tryCode_of_items
#trjitt_verify_axioms try_run

end Trjitt.Backend.X64StoreFault
