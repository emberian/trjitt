import Trjitt.Backend.SkewPatch
import Trjitt.Backend.X64LoadHelperCode
import Trjitt.Backend.X64TablePick
import Trjitt.Backend.X64LoadGuest
import Trjitt.Backend.X64StoreCallback

/-!
# The load translation helper and its `EXT_REGION_LAZY_READ` callback

`emitX64TranslateHelper ver cfg false b (some refTgt)` translates a guest load address in `rax`
(width in `rcx`) to a host pointer, or returns `rax = 0`. It has the wrap guard of the store helper,
tries the stack, input and heap regions against their load views, then `rodata` (by region tag when
the version lowers `rodata` to address 0, by subtracting `ctx.rodata_vaddr` otherwise), then
searches the ext-region table.

When the candidate entry is out of bounds (`len < width` or `offset > len - width`, e.g., an
unopened `ro_len = 0` account) and carries `TRJITT_EXT_REGION_LAZY_READ` (`flags & 8 != 0`), it
saves the volatile GPRs and the low 64 bits of all 16 vector registers (`xmm0 .. xmm15`), stores
`fault_vaddr = addr`, `fault_len = width`, `fault_kind = TRJITT_FAULT_LOAD_AV` (`1`), `exit_code = 0`,
invokes `ctx.syscall_trampoline(ctx)`, restores `xmm15 .. xmm0`, refreshes the entry frame's window
tables via `refreshWinTables`, and retries from the top once.

* Sections 2 to 4: the paths through one region attempt, the `rodata` block, and the table
  (including the `flags & 8` check at `K + 523`).
* Section 5: `load_helper_quiet` (when `¬ LoadNeedsHost`) and `load_to_lazy` (when `LoadNeedsHost`).
* Section 6: the 16-XMM save/restore callback sequence (`lazy_to_callee`, `lazy_failed`,
  `lazy_served`) and `load_helper_host`.
* Section 7: `load_target_translate_hit`, `load_target_translate_host`, `store_prefix`, and
  the store and load translations. Section 8 proves the lazy retry in `openLazyEntry_loadHit`.
-/

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Trjitt.Backend.X64StoreFault

open ZellicX86 ZellicX86.Decode
open Trjitt.Sbpf Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.MemAndCallSim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step
open Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64HostOracle Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64StoreFaultLayout

/-! ## 2. One region attempt -/

theorem sext_i32_0xA8 : (0xA8 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 0xA8 := by
  decide +kernel

theorem i32_bv_8 : (8 : Int32).toBitVec = 8 := by decide +kernel

/-- Relative jump target inside a block at symbolic offset `k0`. -/
theorem tgt_rel (e : Addr) (k0 a b : Nat) (x : BitVec 64)
    (h : BitVec.ofNat 64 a + x = BitVec.ofNat 64 b) :
    Addr.add e (k0 + a) + x = Addr.add e (k0 + b) := by
  apply tgt_abs
  rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc, h]

/-- Lengths and displacement values of a `TailCode` at `a`, `u`, `v` whose pointer and length
    fields are at context offsets `dp` and `dl`. -/
structure TailParams (a u v : Nat) (ptrOff lenOff : Int32) (dp dl : Nat) : Prop where
  len_k   : a + 5 + (Trjitt.Emit.X64Encoder.mov64rm r11 r11 lenOff).length = u
  ptr_k   : u + 15 + (Trjitt.Emit.X64Encoder.mov64rm r11 r11 ptrOff).length = v
  len_val : lenOff.toBitVec.signExtend 64 = BitVec.ofNat 64 dl
  ptr_val : ptrOff.toBitVec.signExtend 64 = BitVec.ofNat 64 dp
  len_fit : dl + 8 ≤ 0x918
  ptr_fit : dp + 8 ≤ 0x918

/-- A region attempt returned `res`: `rsp` was `stack.base + (o + 8)` with the saved `r11` on
    top. -/
def RegRet (X : Act) (o : Nat) (g : Gprs) (vec : VecRegs) (v11 res : BitVec 64) (s' : State) :
    Prop :=
  ∃ mem' cf' zf',
    Is X.s0.cpu.pkru X.s0.cpu.rflags.df s'
      ⟨rd64 X.s0.proc.mm.mem (Addr.add X.stack.base (o + 16)),
        ((g.set rax res).set r11 v11).set rsp (Addr.add X.stack.base (o + 24)),
        mem', vec, cf', zf'⟩ ∧
    MemFrame X.W X.s0.proc.mm.mem mem'

/-- The return slot of a region attempt. -/
structure RetSlot (feat : Features) (X : Act) (o : Nat) : Prop where
  fit   : o + 24 ≤ X.stack.len
  keep  : ∀ i, i < 8 → ¬ X.W (Addr.add (Addr.add X.stack.base (o + 16)) i)
  canon : Addr.canonical feat.la57
    (rd64 X.s0.proc.mm.mem (Addr.add X.stack.base (o + 16))) = true

section Region

variable {prof : Profile} {X : Act} {s : State} {e : Addr} {ctx : Addr} {o : Nat}
  {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool} {a u v : Nat}
  {ptrOff lenOff : Int32} {dp dl : Nat} {v11 : BitVec 64}

/-- The miss landing: the address and the context pointer are back in `rax` and `r11`. -/
theorem tail_land (F : RegionFrame prof.feat X ctx o)
    (C : TailCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) a u v ptrOff lenOff)
    (hsp : g.get rsp = Addr.add X.stack.base (o + 8)) (hr11 : g.get r11 = ctx)
    {x y : BitVec 64}
    (h : Run X s ⟨Addr.add e (v + 10),
      ((g.set rsp (Addr.add X.stack.base o)).set rax x).set r11 y, mem, vec, cf, zf⟩ o
      [g.get rax, v11]) :
    ExecReach prof s (fun s' => ∃ mem' cf' zf',
      Run X s' ⟨Addr.add e (v + 16), g, mem', vec, cf', zf'⟩ (o + 8) [v11]) := by
  have hX := F.act
  have hin := F.slotIn
  kit_norm at h
  refine ExecReach.of_steps (n := 2) ?_
  kstep (Run.pop hX h rax (v + 11) C.pop3) => s1 h1
  refine (Run.load64 h1 r11 rsp 32 (v + 16) X.stack (o + 40) ctx C.ctx3 hX.read (by omega)
    (ea_off (o := o + 8) (d := 32) rfl sext_i32_32) ((h1.kept64 F.slotK).trans F.slot)).mono ?_
  intro s2 h2
  kit_norm at h2
  refine ⟨_, _, _, h2.congr_g ?_⟩
  rw [← hsp, ← hr11]
  kit_gext rfl

/-- The bounds test of an offset `x` against the length field `wl`, and its outcomes: the return
    of `x + wp`, or the instruction after the block with every register as before it. -/
theorem tail_run (P : TailParams a u v ptrOff lenOff dp dl) (F : RegionFrame prof.feat X ctx o)
    (R : RetSlot prof.feat X o)
    (C : TailCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) a u v ptrOff lenOff)
    (hsp : g.get rsp = Addr.add X.stack.base (o + 8)) (hr11 : g.get r11 = ctx)
    {wl wp : BitVec 64} (hwl : rd64 X.s0.proc.mm.mem (Addr.add ctx dl) = wl)
    (hwp : rd64 X.s0.proc.mm.mem (Addr.add ctx dp) = wp) {x y : BitVec 64}
    (h : Run X s ⟨Addr.add e a,
      ((g.set rsp (Addr.add X.stack.base o)).set rax x).set r11 y, mem, vec, cf, zf⟩ o
      [g.get rax, v11]) :
    ExecReach prof s (fun s' =>
      (((g.get rcx).toNat ≤ wl.toNat ∧ x.toNat ≤ (wl - g.get rcx).toNat) ∧
        RegRet X o g vec v11 (x + wp) s') ∨
      (¬ ((g.get rcx).toNat ≤ wl.toNat ∧ x.toNat ≤ (wl - g.get rcx).toNat) ∧
        ∃ mem' cf' zf',
          Run X s' ⟨Addr.add e (v + 16), g, mem', vec, cf', zf'⟩ (o + 8) [v11])) := by
  have hX := F.act
  have hin := F.slotIn
  have hland : Addr.canonical prof.feat.la57 (Addr.add e (v + 10)) = true :=
    C.pop3.canon (by decide +kernel)
  have hpre : ExecSteps prof 3 s (fun s' => Run X s' ⟨Addr.add e (u + 3),
      ((g.set rsp (Addr.add X.stack.base o)).set rax x).set r11 (wl - g.get rcx), mem, vec,
      decide (wl.toNat < (g.get rcx).toNat), wl == g.get rcx⟩ o [g.get rax, v11]) := by
    kit_norm at h
    kstep (Run.load64 h r11 rsp 40 (a + 5) X.stack (o + 40) ctx C.ctx1 hX.read (by omega)
      (ea_off rfl sext_i32_40) ((h.kept64 F.slotK).trans F.slot)) => s1 h1
    kstep (Run.load64 h1 r11 r11 lenOff u ⟨ctx, 0x918⟩ dl wl C.len F.ctxR P.len_fit
      (ea_base rfl P.len_val) ((h1.kept64 (F.ctxK dl 8 P.len_fit)).trans hwl) P.len_k) => s2 h2
    refine (Run.reg h2 (K.sub64rr h2.is r11 rcx (u + 3) (h2.code C.sub)) (by kit_rsp)).mono ?_
    intro s3 h3
    kit_norm_goal
    exact h3
  refine ExecReach.trans (ExecReach.of_steps hpre) ?_
  intro s3 h3
  by_cases hb : wl.toNat < (g.get rcx).toNat
  · refine ExecReach.trans (ExecReach.of_steps
      (Run.jcc_taken h3 C.jb rfl (cc_b_t (decide_eq_true hb)) hland)) ?_
    intro s4 h4
    exact (tail_land F C hsp hr11 h4).mono fun s' h' =>
      Or.inr ⟨fun hc => absurd hc.1 (Nat.not_le_of_lt hb), h'⟩
  have hpre2 : ExecSteps prof 2 s3 (fun s' => Run X s' ⟨Addr.add e (u + 8),
      ((g.set rsp (Addr.add X.stack.base o)).set rax x).set r11 (wl - g.get rcx), mem, vec,
      decide (x.toNat < (wl - g.get rcx).toNat), x == wl - g.get rcx⟩ o [g.get rax, v11]) := by
    kit_norm at h3
    kstep (Run.jcc_fall h3 C.jb rfl (cc_b_f (decide_eq_false hb))) => s4 h4
    refine (Run.reg h4 (K.cmp64rr h4.is rax r11 (u + 8) (h4.code C.cmpb)) rfl).mono ?_
    intro s5 h5
    kit_norm_goal
    exact h5
  refine ExecReach.trans (ExecReach.of_steps hpre2) ?_
  intro s5 h5
  by_cases ha : (wl - g.get rcx).toNat < x.toNat
  · have hcf : decide (x.toNat < (wl - g.get rcx).toNat) = false := decide_eq_false (by omega)
    have hzf : (x == wl - g.get rcx) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro heq
      rw [← heq] at ha
      exact Nat.lt_irrefl _ ha
    refine ExecReach.trans (ExecReach.of_steps
      (Run.jcc_taken h5 C.ja rfl (cc_a_t hcf hzf) hland)) ?_
    intro s6 h6
    exact (tail_land F C hsp hr11 h6).mono fun s' h' =>
      Or.inr ⟨fun hc => absurd hc.2 (Nat.not_le_of_lt ha), h'⟩
  have hbe : decide (x.toNat < (wl - g.get rcx).toNat) = true ∨ (x == wl - g.get rcx) = true := by
    by_cases hlt : x.toNat < (wl - g.get rcx).toNat
    · exact Or.inl (decide_eq_true hlt)
    · exact Or.inr (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by omega)))
  refine ExecReach.of_steps (n := 7) ?_
  kit_norm at h5
  kstep (Run.jcc_fall h5 C.ja rfl (cc_a_f hbe)) => s6 h6
  kstep (Run.load64 h6 r11 rsp 40 (u + 15) X.stack (o + 40) ctx C.ctx2 hX.read (by omega)
    (ea_off rfl sext_i32_40) ((h6.kept64 F.slotK).trans F.slot)) => s7 h7
  kstep (Run.load64 h7 r11 r11 ptrOff v ⟨ctx, 0x918⟩ dp wp C.ptr F.ctxR P.ptr_fit
    (ea_base rfl P.ptr_val) ((h7.kept64 (F.ctxK dp 8 P.ptr_fit)).trans hwp) P.ptr_k) => s8 h8
  kreg h8 (K.add64rr h8.is rax r11 (v + 3) (h8.code C.add)) => s9 h9
  kstepx (Run.drop h9 (v + 7) C.drop) => s10 h10
  kstep (Run.pop hX h10 r11 (v + 9) C.pop2) => s11 h11
  refine (Run.ret hX h11 C.ret R.fit R.keep R.canon).mono ?_
  rintro s12 ⟨h12, hf⟩
  kit_norm at h12
  exact Or.inl ⟨⟨by omega, by omega⟩, _, _, _, by kit_norm_goal; exact h12, hf⟩

/-- The tag test of a region attempt. -/
theorem tag_step {k t k' : Nat} {vs : List (BitVec 64)}
    (C : TagP (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k t k')
    (h : Run X s ⟨Addr.add e k, g, mem, vec, cf, zf⟩ o vs) :
    ExecSteps prof 1 s (fun s' => ∃ cf',
      Run X s' ⟨Addr.add e k', g, mem, vec, cf', g.get rax == BitVec.ofNat 64 t⟩ o vs) := by
  rcases C with ⟨imm, c, hk, hv⟩ | ⟨h0, c, hk⟩
  · refine (Run.reg h (K.cmp64ri h.is rax imm k' (h.code c) hk) rfl).mono ?_
    intro s1 h1
    rw [hv] at h1
    exact ⟨_, h1⟩
  · subst h0
    refine (Run.reg h (K.test64rr h.is rax rax k' (h.code c) hk) rfl).mono ?_
    intro s1 h1
    rw [BitVec.and_self] at h1
    exact ⟨_, h1⟩

/-- One region attempt: the return of `wp` plus the low 32 bits of the address when the tag and
    the bounds match, otherwise the next block with every register as before. -/
theorem lregion_run {k0 p t : Nat} (P : TailParams (p + 6) u v ptrOff lenOff dp dl)
    (F : RegionFrame prof.feat X ctx o) (R : RetSlot prof.feat X o)
    (C : LRegionCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k0 p u v t ptrOff lenOff)
    (hr11 : g.get r11 = ctx)
    {wl wp : BitVec 64} (hwl : rd64 X.s0.proc.mm.mem (Addr.add ctx dl) = wl)
    (hwp : rd64 X.s0.proc.mm.mem (Addr.add ctx dp) = wp)
    (hnext : Addr.canonical prof.feat.la57 (Addr.add e (v + 16)) = true)
    (h : Run X s ⟨Addr.add e k0, g, mem, vec, cf, zf⟩ (o + 8) [v11]) :
    ExecReach prof s (fun s' =>
      ((g.get rax >>> 32 = BitVec.ofNat 64 t ∧ (g.get rcx).toNat ≤ wl.toNat ∧
          (((g.get rax).setWidth 32).setWidth 64).toNat ≤ (wl - g.get rcx).toNat) ∧
        RegRet X o g vec v11 (((g.get rax).setWidth 32).setWidth 64 + wp) s') ∨
      (¬ (g.get rax >>> 32 = BitVec.ofNat 64 t ∧ (g.get rcx).toNat ≤ wl.toNat ∧
          (((g.get rax).setWidth 32).setWidth 64).toNat ≤ (wl - g.get rcx).toNat) ∧
        ∃ mem' cf' zf',
          Run X s' ⟨Addr.add e (v + 16), g, mem', vec, cf', zf'⟩ (o + 8) [v11])) := by
  have hX := F.act
  have hsp := h.sp
  dsimp only at hsp
  have hpre : ExecSteps prof 4 s (fun s' => ∃ mem' cf', Run X s' ⟨Addr.add e (p + 1), g,
      mem', vec, cf', g.get rax >>> 32 == BitVec.ofNat 64 t⟩ (o + 8) [v11]) := by
    kstep (Run.push hX h rax (k0 + 1) C.push1 F.pushW) => s1 h1
    kregx h1 (K.shift64imm h1.is .shr rax 32 (k0 + 5) (h1.code C.shr)) => s2 h2
    refine ExecSteps.step (tag_step C.tag h2) ?_
    rintro s3 ⟨cf3, h3⟩
    kit_norm at h3
    rw [evalShr32] at h3
    refine (Run.pop hX h3 rax (p + 1) C.pop1).mono ?_
    intro s4 h4
    kit_norm at h4
    exact ⟨_, _, by kit_norm_goal; exact h4.congr_g (by kit_gext hsp)⟩
  refine ExecReach.trans (ExecReach.of_steps hpre) ?_
  rintro s4 ⟨m4, cf4, h4⟩
  by_cases htag : g.get rax >>> 32 = BitVec.ofNat 64 t
  · have hpre2 : ExecSteps prof 3 s4 (fun s' => ∃ mem' cf' zf', Run X s' ⟨Addr.add e (p + 6),
        ((g.set rsp (Addr.add X.stack.base o)).set rax (((g.get rax).setWidth 32).setWidth 64)).set
          r11 (g.get r11), mem', vec, cf', zf'⟩ o [g.get rax, v11]) := by
      kstep (Run.jcc_fall h4 C.jne rfl (cc_ne_f (beq_iff_eq.mpr htag))) => s5 h5
      kstep (Run.push hX h5 rax (p + 4) C.push2 F.pushW) => s6 h6
      refine (Run.reg h6 (K.mov32rr h6.is rax rax (p + 6) (h6.code C.zext)) (by kit_rsp)).mono ?_
      intro s7 h7
      kit_norm at h7
      exact ⟨_, _, _, by kit_norm_goal; exact h7⟩
    refine ExecReach.trans (ExecReach.of_steps hpre2) ?_
    rintro s7 ⟨m7, cf7, zf7, h7⟩
    refine (tail_run P F R C.tail hsp hr11 hwl hwp h7).mono ?_
    rintro s' (⟨hb, hr⟩ | ⟨hb, hr⟩)
    · exact Or.inl ⟨⟨htag, hb⟩, hr⟩
    · exact Or.inr ⟨fun hc => hb hc.2, hr⟩
  · refine (ExecReach.of_steps
      (Run.jcc_taken h4 C.jne rfl (cc_ne_t (beq_eq_false_iff_ne.mpr htag)) hnext)).mono ?_
    intro s5 h5
    exact Or.inr ⟨fun hc => htag hc.1, _, _, _, h5⟩

/-- The attempt on `rodata` at `ctx.rodata_vaddr = rv`. -/
theorem rodata_run {k0 : Nat} (P : TailParams (k0 + 18) u v 0x68 0x70 0x68 0x70)
    (F : RegionFrame prof.feat X ctx o) (R : RetSlot prof.feat X o)
    (C : RodataCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k0 u v)
    (hr11 : g.get r11 = ctx)
    {rv wl wp : BitVec 64} (hrv : rd64 X.s0.proc.mm.mem (Addr.add ctx 0xA8) = rv)
    (hwl : rd64 X.s0.proc.mm.mem (Addr.add ctx 0x70) = wl)
    (hwp : rd64 X.s0.proc.mm.mem (Addr.add ctx 0x68) = wp)
    (h : Run X s ⟨Addr.add e k0, g, mem, vec, cf, zf⟩ (o + 8) [v11]) :
    ExecReach prof s (fun s' =>
      ((rv.toNat ≤ (g.get rax).toNat ∧ (g.get rcx).toNat ≤ wl.toNat ∧
          (g.get rax - rv).toNat ≤ (wl - g.get rcx).toNat) ∧
        RegRet X o g vec v11 (g.get rax - rv + wp) s') ∨
      (¬ (rv.toNat ≤ (g.get rax).toNat ∧ (g.get rcx).toNat ≤ wl.toNat ∧
          (g.get rax - rv).toNat ≤ (wl - g.get rcx).toNat) ∧
        ∃ mem' cf' zf',
          Run X s' ⟨Addr.add e (v + 16), g, mem', vec, cf', zf'⟩ (o + 8) [v11])) := by
  have hX := F.act
  have hin := F.slotIn
  have hsp := h.sp
  dsimp only at hsp
  have hpre : ExecSteps prof 4 s (fun s' => ∃ mem' zf', Run X s' ⟨Addr.add e (k0 + 16),
      ((g.set rsp (Addr.add X.stack.base o)).set rax (g.get rax - rv)).set r11 rv, mem', vec,
      decide ((g.get rax).toNat < rv.toNat), zf'⟩ o [g.get rax, v11]) := by
    kstep (Run.push hX h rax (k0 + 1) C.push F.pushW) => s1 h1
    kstep (Run.load64 h1 r11 rsp 40 (k0 + 6) X.stack (o + 40) ctx C.ctx0 hX.read (by omega)
      (ea_off rfl sext_i32_40) ((h1.kept64 F.slotK).trans F.slot)) => s2 h2
    kstep (Run.load64 h2 r11 r11 0xA8 (k0 + 13) ⟨ctx, 0x918⟩ 0xA8 rv C.base F.ctxR
      (show 0xA8 + 8 ≤ 0x918 by decide) (ea_base rfl sext_i32_0xA8)
      ((h2.kept64 (F.ctxK 0xA8 8 (by decide))).trans hrv)) => s3 h3
    refine (Run.reg h3 (K.sub64rr h3.is rax r11 (k0 + 16) (h3.code C.sub0)) (by kit_rsp)).mono ?_
    intro s4 h4
    kit_norm at h4
    exact ⟨_, _, by kit_norm_goal; exact h4⟩
  refine ExecReach.trans (ExecReach.of_steps hpre) ?_
  rintro s4 ⟨m4, zf4, h4⟩
  by_cases hb : (g.get rax).toNat < rv.toNat
  · refine ExecReach.trans (ExecReach.of_steps
      (Run.jcc_taken h4 C.jb0 rfl (cc_b_t (decide_eq_true hb))
        (C.tail.pop3.canon (by decide +kernel)))) ?_
    intro s5 h5
    exact (tail_land F C.tail hsp hr11 h5).mono fun s' h' =>
      Or.inr ⟨fun hc => absurd hc.1 (Nat.not_le_of_lt hb), h'⟩
  · refine ExecReach.trans (ExecReach.of_steps
      (Run.jcc_fall h4 C.jb0 rfl (cc_b_f (decide_eq_false hb)))) ?_
    intro s5 h5
    refine (tail_run P F R C.tail hsp hr11 hwl hwp h5).mono ?_
    rintro s' (⟨hb', hr⟩ | ⟨hb', hr⟩)
    · exact Or.inl ⟨⟨by omega, hb'⟩, hr⟩
    · exact Or.inr ⟨fun hc => hb' hc.2, hr⟩

end Region

#trjitt_verify_axioms lregion_run
#trjitt_verify_axioms rodata_run

/-! ## 3. The table and the `EXT_REGION_LAZY_READ` (`flags & 8`) check -/

section Ext

variable {prof : Profile} {X : Act} {s : State} {e : Addr} {ctx : Addr} {lo n : Nat} {tab : Addr}
  {ext : Nat → ExtEntry} {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}
  {k0 : Nat}

theorem ExtFrame.table (F : ExtFrame prof.feat X ctx lo n tab ext) :
    TabFrame prof.feat X n tab ext :=
  ⟨F.tabCanon, F.tabR, F.tabK, F.entries⟩

/-- The fail return. -/
theorem lext_fail (F : ExtFrame prof.feat X ctx lo n tab ext)
    (C : LExtCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k0)
    {r10v r11v r12v r13v r14v v11 : BitVec 64}
    (h : Run X s ⟨Addr.add e (k0 + 178),
      searchRegs g (Addr.add X.stack.base lo) r10v r11v r12v r13v r14v, mem, vec, cf, zf⟩ lo
      [g.get r14, g.get r13, g.get r12, g.get r10, v11]) :
    ExecReach prof s (ExtExit X lo g vec v11 0) := by
  have hX := F.act
  have hin := F.slotIn
  dsimp only [searchRegs] at h
  refine ExecReach.of_steps (n := 7) ?_
  kstep (Run.pop hX h r14 (k0 + 180) C.fpop14) => s1 h1
  kstep (Run.pop hX h1 r13 (k0 + 182) C.fpop13) => s2 h2
  kstep (Run.pop hX h2 r12 (k0 + 184) C.fpop12) => s3 h3
  kstep (Run.pop hX h3 r10 (k0 + 186) C.fpop10) => s4 h4
  kstep (Run.pop hX h4 r11 (k0 + 188) C.fpop11) => s5 h5
  kreg h5 (K.xor32rr h5.is rax rax (k0 + 190) (h5.code C.fxor)) => s6 h6
  rw [xor_self_zext] at h6
  refine (Run.ret hX h6 C.fret (by omega) F.retK F.retCanon).mono ?_
  rintro s7 ⟨h7, hf⟩
  kit_norm at h7
  exact ⟨_, _, _, by kit_norm_goal; exact h7, hf⟩

/-- The hit return: `r11` points at entry `i` and `r12` is the offset in it. -/
theorem lext_hit (F : ExtFrame prof.feat X ctx lo n tab ext)
    (C : LExtCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k0)
    {r10v r12v r13v r14v v11 : BitVec 64} {i : Nat} (hi : i < n)
    (h : Run X s ⟨Addr.add e (k0 + 160),
      searchRegs g (Addr.add X.stack.base lo) r10v (Addr.add tab (32 * i)) r12v r13v r14v,
      mem, vec, cf, zf⟩ lo [g.get r14, g.get r13, g.get r12, g.get r10, v11]) :
    ExecReach prof s (ExtExit X lo g vec v11 ((ext i).hostPtr + r12v)) := by
  have hX := F.act
  have hin := F.slotIn
  dsimp only [searchRegs] at h
  refine ExecReach.of_steps (n := 8) ?_
  kstep (Run.load64 h rax r11 16 (k0 + 164) ⟨tab, 32 * n⟩ (32 * i + 16) (ext i).hostPtr C.load_hp
    F.tabR (show 32 * i + 16 + 8 ≤ 32 * n by omega)
    (ea_off (sp := ⟨tab, 32 * n⟩) rfl sext_i32_16) (F.table.load_ptr h hi)) => s1 h1
  kreg h1 (K.add64rr h1.is rax r12 (k0 + 167) (h1.code C.add_hp)) => s2 h2
  kstep (Run.pop hX h2 r14 (k0 + 169) C.hpop14) => s3 h3
  kstep (Run.pop hX h3 r13 (k0 + 171) C.hpop13) => s4 h4
  kstep (Run.pop hX h4 r12 (k0 + 173) C.hpop12) => s5 h5
  kstep (Run.pop hX h5 r10 (k0 + 175) C.hpop10) => s6 h6
  kstep (Run.pop hX h6 r11 (k0 + 177) C.hpop11) => s7 h7
  refine (Run.ret hX h7 C.hret (by omega) F.retK F.retCanon).mono ?_
  rintro s8 ⟨h8, hf⟩
  kit_norm at h8
  exact ⟨_, _, _, by kit_norm_goal; exact h8, hf⟩

/-- The `flags & 8` check at `k0 + 531` on an out-of-bounds candidate entry `i`:
    when `(ext i).flags &&& 8 = 0` it jumps to `k0 + 178` (`lext_fail`); otherwise it jumps to
    the callback block at `k0 + 191`. -/
theorem lext_grow_check (F : ExtFrame prof.feat X ctx lo n tab ext)
    (C : LExtCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k0)
    {r10v r12v r13v r14v v11 : BitVec 64} {i : Nat} (hi : i < n)
    (hlazy : (ext i).flags &&& 8 ≠ 0 →
      Addr.canonical prof.feat.la57 (Addr.add e (k0 + 191)) = true)
    (h : Run X s ⟨Addr.add e (k0 + 531),
      searchRegs g (Addr.add X.stack.base lo) r10v (Addr.add tab (32 * i)) r12v r13v r14v,
      mem, vec, cf, zf⟩ lo [g.get r14, g.get r13, g.get r12, g.get r10, v11]) :
    ExecReach prof s (fun s' =>
      ((ext i).flags &&& 8 = 0 ∧ ExtExit X lo g vec v11 0 s') ∨
      ((ext i).flags &&& 8 ≠ 0 ∧ ∃ r13v' cf' zf',
        Run X s' ⟨Addr.add e (k0 + 191),
          searchRegs g (Addr.add X.stack.base lo) r10v (Addr.add tab (32 * i)) r12v r13v' r14v,
          mem, vec, cf', zf'⟩ lo [g.get r14, g.get r13, g.get r12, g.get r10, v11])) := by
  have hn := table_bound F.tabCanon
  have hfail : Addr.canonical prof.feat.la57 (Addr.add e (k0 + 178)) = true :=
    C.fpop14.canon (by decide +kernel)
  have hpre : ExecSteps prof 2 s (fun s' =>
      Run X s' ⟨Addr.add e (k0 + 539),
        searchRegs g (Addr.add X.stack.base lo) r10v (Addr.add tab (32 * i)) r12v
          (((ext i).flags &&& 8).setWidth 64) r14v,
        mem, vec, false, (ext i).flags &&& 8 == 0⟩ lo
        [g.get r14, g.get r13, g.get r12, g.get r10, v11]) := by
    dsimp only [searchRegs] at h
    kstep (Run.load32 h r13 r11 24 (k0 + 535) ⟨tab, 32 * n⟩ (32 * i + 24) (ext i).flags C.g_load
      F.tabR (show 32 * i + 24 + 4 ≤ 32 * n by omega)
      (ea_off (sp := ⟨tab, 32 * n⟩) rfl sext_i32_24)
      ((h.kept32 (F.tabK (32 * i + 24) 4 (by omega))).trans
        (by have := (F.entries i hi).2.2.2; rwa [addr_add_add] at this))) => s1 h1
    have h2 := K.and32ri h1.is r13 8 (k0 + 539) (h1.code C.g_and)
    refine (Run.reg h1 h2 (by kit_rsp)).mono ?_
    intro s2 h2
    kit_norm at h2
    simp only [zext_trunc32, i32_bv_8] at h2
    dsimp only [searchRegs]
    exact h2
  refine ExecReach.trans (ExecReach.of_steps hpre) ?_
  intro s2 h2
  by_cases hfl : (ext i).flags &&& 8 = 0
  · have hz : ((ext i).flags &&& 8 == 0) = true := by rw [hfl]; rfl
    have hpre2 : ExecSteps prof 2 s2 (fun s' =>
        Run X s' ⟨Addr.add e (k0 + 178),
          searchRegs g (Addr.add X.stack.base lo) r10v (Addr.add tab (32 * i)) r12v
            (((ext i).flags &&& 8).setWidth 64) r14v,
          mem, vec, false, (ext i).flags &&& 8 == 0⟩ lo
          [g.get r14, g.get r13, g.get r12, g.get r10, v11]) := by
      kstep (Run.jcc_fall h2 C.g_jne rfl (cc_ne_f hz)) => s3 h3
      dsimp only [searchRegs] at h3
      have h4 := K.jmp32 h3.is (-372) (k0 + 550) (k0 + 178) (h3.code C.g_jmp)
        (tgt_rel _ k0 550 178 _ (by decide +kernel)) hfail (by omega)
      refine (Run.reg h3 h4 rfl).mono ?_
      intro s4 h4
      dsimp only [searchRegs]
      exact h4
    refine ExecReach.trans (ExecReach.of_steps hpre2) ?_
    intro s4 h4
    exact (lext_fail F C h4).mono fun s' hs => Or.inl ⟨hfl, hs⟩
  · have hz : ((ext i).flags &&& 8 == 0) = false := beq_eq_false_iff_ne.mpr hfl
    refine (ExecReach.of_steps (Run.jcc_taken h2 C.g_jne rfl (cc_ne_t hz) (hlazy hfl))).mono ?_
    intro s3 h3
    exact Or.inr ⟨hfl, _, _, _, h3⟩

/-- `i` is the last table entry starting at or below `g.get rax`. -/
def IsCand (g : Gprs) (n : Nat) (ext : Nat → ExtEntry) (i : Nat) : Prop :=
  i < n ∧ (ext i).vmAddr.toNat ≤ (g.get rax).toNat ∧
    ∀ j, i < j → j < n → (g.get rax).toNat < (ext j).vmAddr.toNat

/-- The table part of the load helper:
    1. an in-bounds candidate hits (`ExtExit ... (hostPtr + off)`), or
    2. no entry holds the access and any candidate has `flags & 8 = 0` (`ExtExit ... 0`), or
    3. an out-of-bounds candidate carries `flags & 8 ≠ 0` (`TRJITT_EXT_REGION_LAZY_READ`) and
       control reaches the callback block at `k0 + 191`. -/
theorem lext_search (F : ExtFrame prof.feat X ctx lo n tab ext)
    (C : LExtCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k0)
    (hmono : ∀ i j, i ≤ j → j < n → (ext i).vmAddr.toNat ≤ (ext j).vmAddr.toNat)
    (hlazy : (∃ i, IsCand g n ext i ∧ ¬ InEntry g (ext i) ∧ (ext i).flags &&& 8 ≠ 0) →
      Addr.canonical prof.feat.la57 (Addr.add e (k0 + 191)) = true)
    {v11 : BitVec 64}
    (h : Run X s ⟨Addr.add e k0, g, mem, vec, cf, zf⟩ (lo + 32) [v11]) :
    ExecReach prof s (fun s' =>
      (∃ i, IsCand g n ext i ∧ InEntry g (ext i) ∧
        ExtExit X lo g vec v11 ((ext i).hostPtr + (g.get rax - (ext i).vmAddr)) s') ∨
      (NoEntry g n ext ∧ (∀ i, IsCand g n ext i → (ext i).flags &&& 8 = 0) ∧
        ExtExit X lo g vec v11 0 s') ∨
      ((∃ i, IsCand g n ext i ∧ ¬ InEntry g (ext i) ∧ (ext i).flags &&& 8 ≠ 0) ∧
        ∃ r10v r11v r12v r13v r14v mem' cf' zf',
          Run X s' ⟨Addr.add e (k0 + 191),
            searchRegs g (Addr.add X.stack.base lo) r10v r11v r12v r13v r14v,
            mem', vec, cf', zf'⟩ lo [g.get r14, g.get r13, g.get r12, g.get r10, v11])) := by
  have hX := F.act
  have hin := F.slotIn
  have hn := table_bound F.tabCanon
  have hfail : Addr.canonical prof.feat.la57 (Addr.add e (k0 + 178)) = true :=
    C.fpop14.canon (by decide +kernel)
  have hgrow : Addr.canonical prof.feat.la57 (Addr.add e (k0 + 531)) = true :=
    C.g_load.canon (by decide +kernel)
  have hpre : ExecSteps prof 5 s (fun s' => ∃ mem', Run X s' ⟨Addr.add e (k0 + 13),
      searchRegs g (Addr.add X.stack.base lo) (g.get r10) ctx (g.get r12) (g.get r13) (g.get r14),
      mem', vec, cf, zf⟩ lo [g.get r14, g.get r13, g.get r12, g.get r10, v11]) := by
    kstep (Run.push hX h r10 (k0 + 2) C.push10 (F.pushW (lo + 24) (by omega) (by omega))) => s1 h1
    kstep (Run.push hX h1 r12 (k0 + 4) C.push12 (F.pushW (lo + 16) (by omega) (by omega))) => s2 h2
    kstep (Run.push hX h2 r13 (k0 + 6) C.push13 (F.pushW (lo + 8) (by omega) (by omega))) => s3 h3
    kstep (Run.push hX h3 r14 (k0 + 8) C.push14 (F.pushW lo (by omega) (by omega))) => s4 h4
    refine (Run.load64 h4 r11 rsp 64 (k0 + 13) X.stack (lo + 64) ctx C.ctx hX.read (by omega)
      (ea_off rfl sext_i32_64) ((h4.kept64 F.slotK).trans F.slot)).mono ?_
    intro s5 h5
    kit_norm at h5
    exact ⟨_, by dsimp only [searchRegs]; kit_norm_goal; exact h5⟩
  refine ExecReach.trans (ExecReach.of_steps hpre) ?_
  rintro s0 ⟨m1, h0⟩
  have hcnt : ExecSteps prof 2 s0 (fun s' => Run X s' ⟨Addr.add e (k0 + 23),
      searchRegs g (Addr.add X.stack.base lo) (g.get r10) ctx (BitVec.ofNat 64 n) (g.get r13)
        (g.get r14),
      m1, vec, false, BitVec.ofNat 64 n &&& BitVec.ofNat 64 n == 0⟩ lo
      [g.get r14, g.get r13, g.get r12, g.get r10, v11]) := by
    dsimp only [searchRegs] at h0
    kstep (Run.load64 h0 r12 r11 0x110 (k0 + 20) ⟨ctx, 0x918⟩ 0x110 (BitVec.ofNat 64 n) C.count
      F.ctxR (show 0x110 + 8 ≤ 0x918 by decide) (ea_base rfl sext_i32_0x110)
      ((h0.kept64 (F.ctxK 0x110 8 (by decide))).trans F.count)) => s1 h1
    refine (Run.reg h1 (K.test64rr h1.is r12 r12 (k0 + 23) (h1.code C.test_cnt)) rfl).mono ?_
    intro s2 h2
    dsimp only [searchRegs]
    kit_norm_goal
    exact h2
  refine ExecReach.trans (ExecReach.of_steps hcnt) ?_
  intro s7 h7
  by_cases hn0 : n = 0
  · have hz : (BitVec.ofNat 64 n &&& BitVec.ofNat 64 n == 0) = true := by subst hn0; rfl
    refine ExecReach.trans (ExecReach.of_steps (Run.jcc_taken h7 C.je_cnt rfl (cc_e_t hz) hfail)) ?_
    intro s8 h8
    exact (lext_fail F C h8).mono fun s' hs =>
      Or.inr (Or.inl ⟨fun i hi => absurd hi (by omega), fun i hc => absurd hc.1 (by omega), hs⟩)
  have hz0 := ofNat_and_self_ne hn0 (by omega)
  have htz := and_self_ne (F.tab_ne hn0)
  have hpre1 : ExecSteps prof 5 s7 (fun s' => ∃ cf' zf', Run X s' ⟨Addr.add e (k0 + 48),
      searchRegs g (Addr.add X.stack.base lo) (g.get r10) tab (BitVec.ofNat 64 n)
        (BitVec.ofNat 64 0) (g.get r14), m1, vec, cf', zf'⟩ lo
      [g.get r14, g.get r13, g.get r12, g.get r10, v11]) := by
    dsimp only [searchRegs] at h7
    kstep (Run.jcc_fall h7 C.je_cnt rfl (cc_e_f hz0)) => s8 h8
    kstep (Run.load64 h8 r11 r11 0x108 (k0 + 36) ⟨ctx, 0x918⟩ 0x108 tab C.ptr F.ctxR
      (show 0x108 + 8 ≤ 0x918 by decide) (ea_base rfl sext_i32_0x108)
      ((h8.kept64 (F.ctxK 0x108 8 (by decide))).trans F.ptr)) => s9 h9
    kreg h9 (K.test64rr h9.is r11 r11 (k0 + 39) (h9.code C.test_ptr)) => s10 h10
    kstep (Run.jcc_fall h10 C.je_ptr rfl (cc_e_f htz)) => s11 h11
    refine (Run.reg h11 (K.xor32rr h11.is r13 r13 (k0 + 48) (h11.code C.zero_lo))
      (by kit_rsp)).mono ?_
    intro s12 h12
    kit_norm at h12
    rw [xor_self_zext] at h12
    exact ⟨_, _, by dsimp only [searchRegs]; kit_norm_goal; exact h12⟩
  refine ExecReach.trans (ExecReach.of_steps hpre1) ?_
  rintro s1 ⟨cf1, zf1, h1⟩
  refine ExecReach.trans (table_loop F.table C.loop (C.test_lo.canon (by decide +kernel)) hmono
    n 0 n (by omega) (Nat.zero_le _) (Nat.le_refl _) (fun j hj => absurd hj (Nat.not_lt_zero _))
    (fun j hj hjn => absurd hjn (by omega)) s1 _ _ m1 _ _ h1) ?_
  rintro s2 ⟨c, r10v, r12v, r14v', cf2, zf2, hcn, hbelow, habove, h2⟩
  rcases Nat.eq_zero_or_pos c with hc0 | hcpos
  · subst hc0
    dsimp only [searchRegs] at h2
    refine ExecReach.trans (ExecReach.of_steps
      (Run.reg h2 (K.test64rr h2.is r13 r13 (k0 + 106) (h2.code C.test_lo)) rfl)) ?_
    intro s3 h3
    refine ExecReach.trans (ExecReach.of_steps (Run.jcc_taken h3 C.je_lo rfl
      (cc_e_t (show (BitVec.ofNat 64 0 &&& BitVec.ofNat 64 0 == 0) = true from rfl)) hfail)) ?_
    intro s4 h4
    refine (lext_fail F C h4).mono fun s' hs => Or.inr (Or.inl ⟨fun i hi _ hin => ?_, fun i hc => ?_, hs⟩)
    · have := habove i (Nat.zero_le _) hi; have := hin.1; omega
    · have := habove i (Nat.zero_le _) hc.1; have := hc.2.1; omega
  obtain ⟨i, rfl⟩ : ∃ i, c = i + 1 := ⟨c - 1, by omega⟩
  have hi : i < n := by omega
  have hle : (ext i).vmAddr.toNat ≤ (g.get rax).toNat := hbelow i (Nat.lt_succ_self i)
  have hcand : IsCand g n ext i := ⟨hi, hle, fun j hj hjn => habove j (by omega) hjn⟩
  have hcand_uniq : ∀ j, IsCand g n ext j → j = i := fun j hj => by
    rcases Nat.lt_trichotomy j i with hlt | heq | hgt
    · have := hj.2.2 i hlt hi; omega
    · exact heq
    · have := habove j (by omega) hj.1; have := hj.2.1; omega
  have huniq : ¬ InEntry g (ext i) → NoEntry g n ext := by
    intro hno j hj hlast hin
    have := hcand_uniq j ⟨hj, hin.1, hlast⟩
    subst this
    exact hno hin
  have hz := ofNat_and_self_ne (x := i + 1) (by omega) (by omega)
  have hpre2 : ExecSteps prof 11 s2 (fun s' => Run X s' ⟨Addr.add e (k0 + 145),
      searchRegs g (Addr.add X.stack.base lo) r10v (Addr.add tab (32 * i))
        (g.get rax - (ext i).vmAddr) ((ext i).len - g.get rcx) r14v', m1, vec,
      decide ((ext i).len.toNat < (g.get rcx).toNat), (ext i).len == g.get rcx⟩ lo
      [g.get r14, g.get r13, g.get r12, g.get r10, v11]) := by
    dsimp only [searchRegs] at h2
    kit_norm at hle
    kreg h2 (K.test64rr h2.is r13 r13 (k0 + 106) (h2.code C.test_lo)) => s3 h3
    kstep (Run.jcc_fall h3 C.je_lo rfl (cc_e_f hz)) => s4 h4
    kreg h4 (K.sub64ri h4.is r13 1 (k0 + 116) (h4.code C.dec)) => s5 h5
    rw [sext_i32_1, ofNat_sub_ofNat (by omega) (by omega), show i + 1 - 1 = i by omega] at h5
    kregx h5 (K.shift64imm h5.is .shl r13 5 (k0 + 120) (h5.code C.shl_ix)) => s6 h6
    rw [evalShl5, ofNat_shl5] at h6
    kreg h6 (K.add64rr h6.is r11 r13 (k0 + 123) (h6.code C.add_ix)) => s7 h7
    kreg h7 (K.mov64rr h7.is r12 rax (k0 + 126) (h7.code C.mov_off)) => s8 h8
    kstep (Run.load64 h8 r13 r11 0 (k0 + 129) ⟨tab, 32 * n⟩ (32 * i) (ext i).vmAddr C.load_vm
      F.table.read (show 32 * i + 8 ≤ 32 * n by omega) (ea_tab' tab _) (F.table.load_vm h8 hi)) => s9 h9
    kreg h9 (K.sub64rr h9.is r12 r13 (k0 + 132) (h9.code C.sub_off)) => s10 h10
    kstep (Run.jcc_fall h10 C.jb_low rfl (cc_b_f (decide_eq_false (by omega)))) => s11 h11
    kstep (Run.load64 h11 r13 r11 8 (k0 + 142) ⟨tab, 32 * n⟩ (32 * i + 8) (ext i).len C.load_ln
      F.table.read (show 32 * i + 8 + 8 ≤ 32 * n by omega)
      (ea_off (sp := ⟨tab, 32 * n⟩) rfl sext_i32_8) (F.table.load_len h11 hi)) => s12 h12
    refine (Run.reg h12 (K.sub64rr h12.is r13 rcx (k0 + 145) (h12.code C.sub_ln))
      (by kit_rsp)).mono ?_
    intro s13 h13
    dsimp only [searchRegs]
    kit_norm_goal
    exact h13
  refine ExecReach.trans (ExecReach.of_steps hpre2) ?_
  intro s3 h3
  let Post : State → Prop := fun s' =>
    (∃ i, IsCand g n ext i ∧ InEntry g (ext i) ∧
      ExtExit X lo g vec v11 ((ext i).hostPtr + (g.get rax - (ext i).vmAddr)) s') ∨
    (NoEntry g n ext ∧ (∀ i, IsCand g n ext i → (ext i).flags &&& 8 = 0) ∧
      ExtExit X lo g vec v11 0 s') ∨
    ((∃ i, IsCand g n ext i ∧ ¬ InEntry g (ext i) ∧ (ext i).flags &&& 8 ≠ 0) ∧
      ∃ r10v r11v r12v r13v r14v mem' cf' zf',
        Run X s' ⟨Addr.add e (k0 + 191),
          searchRegs g (Addr.add X.stack.base lo) r10v r11v r12v r13v r14v,
          mem', vec, cf', zf'⟩ lo [g.get r14, g.get r13, g.get r12, g.get r10, v11])
  have finish_oob : ∀ (s4 : State) (r13v cf4 zf4 : _), ¬ InEntry g (ext i) →
      Run X s4 ⟨Addr.add e (k0 + 531),
        searchRegs g (Addr.add X.stack.base lo) r10v (Addr.add tab (32 * i))
          (g.get rax - (ext i).vmAddr) r13v r14v', m1, vec, cf4, zf4⟩ lo
        [g.get r14, g.get r13, g.get r12, g.get r10, v11] →
      ExecReach prof s4 Post := by
    intro s4 r13v cf4 zf4 hno h4
    refine (lext_grow_check F C hi (fun hfl => hlazy ⟨i, hcand, hno, hfl⟩) h4).mono ?_
    rintro s' (⟨hfl0, hs⟩ | ⟨hfl1, r13v', cf', zf', hs⟩)
    · exact Or.inr (Or.inl ⟨huniq hno, fun j hj => by rw [hcand_uniq j hj]; exact hfl0, hs⟩)
    · exact Or.inr (Or.inr ⟨⟨i, hcand, hno, hfl1⟩, _, _, _, _, _, _, _, _, hs⟩)
  by_cases hb : (ext i).len.toNat < (g.get rcx).toNat
  · refine ExecReach.trans (ExecReach.of_steps
      (Run.jcc_taken h3 C.jb_ln rfl (cc_b_t (decide_eq_true hb)) hgrow)) ?_
    intro s4 h4
    exact finish_oob s4 _ _ _ (fun hin => absurd hin.2.1 (Nat.not_le_of_lt hb)) h4
  have hpre3 : ExecSteps prof 2 s3 (fun s' => Run X s' ⟨Addr.add e (k0 + 154),
      searchRegs g (Addr.add X.stack.base lo) r10v (Addr.add tab (32 * i))
        (g.get rax - (ext i).vmAddr) ((ext i).len - g.get rcx) r14v', m1, vec,
      decide ((g.get rax - (ext i).vmAddr).toNat < ((ext i).len - g.get rcx).toNat),
      g.get rax - (ext i).vmAddr == (ext i).len - g.get rcx⟩ lo
      [g.get r14, g.get r13, g.get r12, g.get r10, v11]) := by
    dsimp only [searchRegs] at h3
    kstep (Run.jcc_fall h3 C.jb_ln rfl (cc_b_f (decide_eq_false hb))) => s4 h4
    exact (Run.reg h4 (K.cmp64rr h4.is r12 r13 (k0 + 154) (h4.code C.cmp_off)) rfl).mono
      fun s5 h5 => h5
  refine ExecReach.trans (ExecReach.of_steps hpre3) ?_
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
      (Run.jcc_taken h5 C.ja_off rfl (cc_a_t hcf hzf) hgrow)) ?_
    intro s6 h6
    exact finish_oob s6 _ _ _ (fun hin => absurd hin.2.2 (Nat.not_le_of_lt ha)) h6
  · have hbe : decide ((g.get rax - (ext i).vmAddr).toNat <
        ((ext i).len - g.get rcx).toNat) = true ∨
        (g.get rax - (ext i).vmAddr == (ext i).len - g.get rcx) = true := by
      by_cases hlt : (g.get rax - (ext i).vmAddr).toNat < ((ext i).len - g.get rcx).toNat
      · exact Or.inl (decide_eq_true hlt)
      · exact Or.inr (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by omega)))
    refine ExecReach.trans (ExecReach.of_steps (Run.jcc_fall h5 C.ja_off rfl (cc_a_f hbe))) ?_
    intro s6 h6
    exact (lext_hit F C hi h6).mono fun s' hs => Or.inl ⟨i, hcand, ⟨hle, by omega, by omega⟩, hs⟩

end Ext

#trjitt_verify_axioms lext_grow_check
#trjitt_verify_axioms lext_search

/-! ## 4. The surroundings of a load -/

/-- The tag and bounds test of a region attempt, in arithmetic. -/
theorem tag_bounds_iff {va : BitVec 64} {t width size : Nat} (hsz : size ≤ 2 ^ 32)
    (hw : width < 2 ^ 32) (ht : t < 2 ^ 32) :
    (va >>> 32 = BitVec.ofNat 64 t ∧
      (BitVec.ofNat 64 width).toNat ≤ (BitVec.ofNat 64 size).toNat ∧
      ((va.setWidth 32).setWidth 64).toNat ≤
        (BitVec.ofNat 64 size - BitVec.ofNat 64 width).toNat) ↔
    va.toNat / 2 ^ 32 = t ∧ va.toNat % 2 ^ 32 + width ≤ size := by
  have hva := va.isLt
  have htag : va >>> 32 = BitVec.ofNat 64 t ↔ va.toNat / 2 ^ 32 = t := by
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at this
      omega
    · intro h
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
      omega
  rw [htag, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth]
  omega

theorem low32_eq (va : BitVec 64) :
    (va.setWidth 32).setWidth 64 = BitVec.ofNat 64 (va.toNat % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]

open X64StoreFaultGuest (Within) in
/-- What the load helper's result is, by where the access lies. -/
def LoadOut (L : HostLayout) (m : GuestMem) (addr : UInt64) (width : Nat) (res : BitVec 64) :
    Prop :=
  (∃ rid, Within (getRegion m rid) addr width ∧
    res = L.flatPtr rid + BitVec.ofNat 64 (addr.toNat - (getRegion m rid).vaddr.toNat)) ∨
  (∃ i, i < L.count ∧ (L.ext i).vmAddr.toNat ≤ addr.toNat ∧
    addr.toNat - (L.ext i).vmAddr.toNat + width ≤ (L.ext i).len.toNat ∧
    res = (L.ext i).hostPtr + (addr.toBitVec - (L.ext i).vmAddr)) ∨
  (res = 0 ∧ (∀ rid, ¬ Within (getRegion m rid) addr width) ∧
    ∀ i, Candidate L addr i → ¬ addr.toNat - (L.ext i).vmAddr.toNat + width ≤ (L.ext i).len.toNat)

open X64StoreFaultGuest (Within) in
/-- When a load reaches the `FAULT_LOAD_AV` host callback: it does not wrap 64 bits, misses every
    flat region, and its candidate ext-region entry is out of bounds while carrying
    `TRJITT_EXT_REGION_LAZY_READ` (`flags & 8 != 0`). -/
def LoadNeedsHost (L : HostLayout) (m : GuestMem) (addr : UInt64) (width : Nat) : Prop :=
  addr.toNat + (width - 1) < 2 ^ 64 ∧
  (∀ rid, ¬ Within (getRegion m rid) addr width) ∧
  ∃ c, Candidate L addr c ∧
    ¬ (addr.toNat - (L.ext c).vmAddr.toNat + width ≤ (L.ext c).len.toNat) ∧
    (L.ext c).flags &&& 8 ≠ 0

theorem not_loadNeedsHost_of_loadHit {L : HostLayout} {m : GuestMem} {addr : UInt64} {width : Nat}
    (h : L.LoadHit m addr width) : ¬ LoadNeedsHost L m addr width := by
  rintro ⟨_, hflat, c, hc, hnotb, _⟩
  rcases h with ⟨rid, h1, h2⟩ | ⟨k, hk, hb⟩
  · exact hflat rid ⟨h1, h2⟩
  · have := hk.unique hc
    subst this
    exact hnotb hb

theorem winPtr_of_loadOut {L : HostLayout} {m : GuestMem} {addr : UInt64} {width : Nat}
    {res : BitVec 64} (h : LoadOut L m addr width res) (hne : res ≠ 0) :
    X64OpSimMem.WinPtr L m addr.toNat width false res := by
  rcases h with ⟨rid, hin, rfl⟩ | ⟨i, hi, hle, hb, rfl⟩ | ⟨rfl, _, _⟩
  · exact .flat rid hin.1 hin.2 (fun h => by cases h) rfl
  · rw [toBitVec_sub_eq hle]
    exact .ext i hi hle hb (fun h => by cases h) rfl
  · exact absurd rfl hne

section Guest

variable {ver : Version} {feat : Features} {cfg : AgaveConfig} {env : HostEnv} {L : HostLayout}
  {m : GuestMem} {s : State} {addr : UInt64} {width : Nat}

/-- Under `GuestMapped`, any `1..8`-byte load that `m.loadWithCfg` accepts is already covered by a
    flat region or by `TableOk.covers`, so it never enters the lazy-read callback. -/
theorem not_loadNeedsHost_of_loadWithCfg (hm : GuestMapped ver feat env L m s)
    (hcfg : cfg.enableStackFrameGaps = false) {w : MemWidth} {v : UInt64}
    (hl : m.loadWithCfg cfg w addr = some v) :
    ¬ LoadNeedsHost L m addr w.bytes.toNat := by
  rintro ⟨_, hflat, c, hc, hnotb, _⟩
  by_cases hext : ∀ i, i < m.extRegions.size → ¬ X64StoreFaultGuest.Within (m.extRegions[i]!) addr w.bytes.toNat
  · have hnone := X64StoreFaultGuest.load_none (m := m) hcfg hflat hext
    rw [hnone] at hl
    cases hl
  · obtain ⟨i, hi⟩ := Classical.not_forall.mp hext
    have hi1 : i < m.extRegions.size := Classical.byContradiction fun h => hi (fun h' => False.elim (h h'))
    have hin : X64StoreFaultGuest.Within (m.extRegions[i]!) addr w.bytes.toNat :=
      Classical.byContradiction fun h => hi (fun _ => h)
    obtain ⟨c', hc', -, hb⟩ := X64StoreFaultGuest.candidate_holds hm
      (X64StoreFaultGuest.memWidth_bytes_pos w) (X64StoreFaultGuest.memWidth_bytes_le w) hi1 hin
    have := hc'.unique hc
    subst this
    exact hnotb hb

/-- The native test of a flat region with a tag, against its load view. -/
theorem flat_load_iff {P : HostLayout → GuestMem → Prop} (hm : GuestMapped ver feat env L m s P) {rid : MemRegionId}
    (hrid : rid ≠ .rodata) (hw1 : 1 ≤ width) (hw2 : width < 2 ^ 32) :
    (addr.toBitVec >>> 32 = BitVec.ofNat 64 (X64StoreFaultGuest.flatTag rid) ∧
      (BitVec.ofNat 64 width).toNat ≤
        (BitVec.ofNat 64 (getRegion m rid).data.size).toNat ∧
      ((addr.toBitVec.setWidth 32).setWidth 64).toNat ≤
        (BitVec.ofNat 64 (getRegion m rid).data.size - BitVec.ofNat 64 width).toNat) ↔
    X64StoreFaultGuest.Within (getRegion m rid) addr width := by
  rw [X64StoreFaultGuest.flat_within_iff hm hrid hw1,
    tag_bounds_iff (hm.flat_size rid hrid) hw2 (by cases rid <;> decide)]
  exact Iff.rfl

/-- The result of a tag hit is the host address of the access. -/
theorem flat_load_res {P : HostLayout → GuestMem → Prop} (hm : GuestMapped ver feat env L m s P) {rid : MemRegionId}
    (hrid : rid ≠ .rodata) (hw1 : 1 ≤ width)
    (hin : X64StoreFaultGuest.Within (getRegion m rid) addr width) :
    (addr.toBitVec.setWidth 32).setWidth 64 + L.flatPtr rid =
      L.flatPtr rid + BitVec.ofNat 64 (addr.toNat - (getRegion m rid).vaddr.toNat) := by
  rw [X64StoreFaultGuest.flat_within_off hm hrid hw1 hin, low32_eq, BitVec.add_comm]
  rfl

theorem loadTranslated_flat {P : HostLayout → GuestMem → Prop} (hm : GuestMapped ver feat env L m s P)
    (hcfg : cfg.enableStackFrameGaps = false) {rid : MemRegionId} {w : MemWidth}
    (hin : X64StoreFaultGuest.Within (getRegion m rid) addr w.bytes.toNat) :
    LoadTranslated ver feat cfg env L m w addr
      (L.flatPtr rid + BitVec.ofNat 64 (addr.toNat - (getRegion m rid).vaddr.toNat)) s P := by
  have hg := X64StoreFaultGuest.load_flat hm hcfg hin
  have hb := hin.2
  have hpos := X64StoreFaultGuest.memWidth_bytes_pos w
  refine ⟨hm, fun h => (by rw [hg] at h; cases h), fun v h => ?_, fun _ => .flat rid hin.1 hin.2 (fun h => by cases h) rfl⟩
  rw [hg] at h
  obtain rfl := Option.some.inj h
  refine ⟨span_add_ne_zero (hm.owned_canon _ (.flat rid))
      (hm.owned_nonnull _ (.flat rid) (by show (getRegion m rid).data.size ≠ 0; omega))
      (by show _ ≤ (getRegion m rid).data.size; omega),
    subspan_perm (hm.owned_read _ (.flat rid)) hb, ?_⟩
  refine zellicX86_ofBytesLE_eq_readRegionBytes _ w _ _ (by simp [readBytes, byteAddrs]) ?_
  intro k hk
  simp only [readBytes, byteAddrs, List.getElem_map, List.getElem_range]
  have := hm.flat_sync rid (addr.toNat - (getRegion m rid).vaddr.toNat + k) (by omega)
  rw [← addr_add_add] at this
  exact this

theorem loadTranslated_ext {P : HostLayout → GuestMem → Prop} [X64HostOracle.ReadableTable P] (hm : GuestMapped ver feat env L m s P)
    (hcfg : cfg.enableStackFrameGaps = false) {i : Nat}
    (hi : i < L.count) {w : MemWidth} (hle : (L.ext i).vmAddr.toNat ≤ addr.toNat)
    (hb : addr.toNat - (L.ext i).vmAddr.toNat + w.bytes.toNat ≤ (L.ext i).len.toNat) :
    LoadTranslated ver feat cfg env L m w addr
      ((L.ext i).hostPtr + (addr.toBitVec - (L.ext i).vmAddr)) s P := by
  have hin : X64StoreFaultGuest.Within (regionOf m (L.home i)) addr w.bytes.toNat := by
    have p := ReadableTable.piece hm.ext_ok i hi
    have := p.lo
    have := p.hi
    unfold X64StoreFaultGuest.Within
    omega
  have hh := (X64HostOracle.ReadableTable.home hm.ext_ok) i hi
  have hg := X64StoreFaultGuest.load_owner hm hcfg hh.1 hh.2.1 hin
  have hpos := X64StoreFaultGuest.memWidth_bytes_pos w
  obtain ⟨how, hat, hfit⟩ := (X64HostOracle.ReadableTable.owned hm.ext_ok) hi hle hb
  rw [toBitVec_sub_eq hle]
  refine ⟨hm, fun h => (by rw [hg] at h; cases h), fun v h => ?_, fun _ => .ext i hi hle hb (fun h => by cases h) rfl⟩
  rw [hg] at h
  obtain rfl := Option.some.inj h
  have hperm : X86SpanPerm feat s ⟨Addr.add (span L m (L.home i)).base (addr.toNat - (regionOf m (L.home i)).vaddr.toNat), w.bytes.toNat⟩ .read :=
    subspan_perm (hm.owned_read _ how) hfit
  rw [← hat] at hperm
  refine ⟨fun e => span_add_ne_zero (hm.owned_canon _ how) (hm.owned_nonnull _ how (by omega))
      (o := addr.toNat - (regionOf m (L.home i)).vaddr.toNat) (by omega) (hat.symm.trans e), hperm, ?_⟩
  refine zellicX86_ofBytesLE_eq_readRegionBytes _ w _ _ (by simp [readBytes, byteAddrs]) ?_
  intro k hk
  simp only [readBytes, byteAddrs, List.getElem_map, List.getElem_range]
  have := X64StoreFaultGuest.owner_sync hm hh.1 (addr.toNat - (regionOf m (L.home i)).vaddr.toNat + k) (by have := hin.2; omega)
  rw [← addr_add_add, ← ((X64HostOracle.ReadableTable.piece hm.ext_ok) i hi).at_ hle] at this
  exact this

theorem loadTranslated_of_settled {P : HostLayout → GuestMem → Prop} [X64HostOracle.ReadableTable P]
    (hm : GuestMapped ver feat env L m s P)
    (hcfg : cfg.enableStackFrameGaps = false) {w : MemWidth} {res : BitVec 64}
    (settled : GuestLoadOk m addr w.bytes.toNat → ¬ LoadNeedsHost L m addr w.bytes.toNat)
    (h : LoadOut L m addr w.bytes.toNat res) :
    LoadTranslated ver feat cfg env L m w addr res s P := by
  rcases h with ⟨rid, hin, rfl⟩ | ⟨i, hi, hle, hb, rfl⟩ | ⟨rfl, hflat, hext⟩
  · exact loadTranslated_flat hm hcfg hin
  · exact loadTranslated_ext hm hcfg hi hle hb
  · have hg : m.loadWithCfg cfg w addr = none :=
      X64StoreFaultGuest.load_none hcfg hflat fun i hi hin => by
        exact settled ⟨X64StoreFaultGuest.memWidth_bytes_pos w, X64StoreFaultGuest.memWidth_bytes_le w, .inr ⟨i, hi, hin⟩⟩
          (by
            have := X64StoreFaultGuest.memWidth_bytes_pos w
            have := hm.ext_nowrap i hi
            have := hin.1
            have := hin.2
            obtain ⟨c, hc, _, hb⟩ := ReadableTable.covers hm.ext_ok i hi addr _ (X64StoreFaultGuest.memWidth_bytes_pos w)
              (X64StoreFaultGuest.memWidth_bytes_le w) hin.1 (by omega)
            exact ⟨by omega, hflat, c, hc, hext c hc, hb.resolve_left (by have := hc.le; have := hext c hc; omega)⟩)
    exact ⟨hm, fun _ => rfl, (fun v h => by rw [hg] at h; cases h), fun h => absurd rfl h⟩

theorem loadTranslated_of_out (hm : GuestMapped ver feat env L m s)
    (hcfg : cfg.enableStackFrameGaps = false) {w : MemWidth} {res : BitVec 64}
    (h : LoadOut L m addr w.bytes.toNat res) :
    LoadTranslated ver feat cfg env L m w addr res s :=
  loadTranslated_of_settled hm hcfg (fun ok => not_loadNeedsHost_of_loadHit (hm.ext_ok.loadHit ok)) h

#trjitt_verify_axioms loadTranslated_of_settled

end Guest

#trjitt_verify_axioms flat_load_iff
#trjitt_verify_axioms loadTranslated_of_out
#trjitt_verify_axioms not_loadNeedsHost_of_loadWithCfg

/-! ## 5. The load helper up to return or `lazyOff` -/

theorem tailParams_stack : TailParams 41 53 72 0x78 0x80 0x78 0x80 := by
  constructor <;> decide +kernel
theorem tailParams_input : TailParams 103 115 137 0x98 0xA0 0x98 0xA0 := by
  constructor <;> decide +kernel
theorem tailParams_heap : TailParams 168 180 202 0x88 0x90 0x88 0x90 := by
  constructor <;> decide +kernel
theorem tailParams_ro0 : TailParams 232 241 260 0x68 0x70 0x68 0x70 := by
  constructor <;> decide +kernel
theorem tailParams_roV : TailParams 236 245 264 0x68 0x70 0x68 0x70 := by
  constructor <;> decide +kernel

/-- Single pass through the load helper up to either its return (` ¬ LoadNeedsHost`) or the
    callback block at `loadExtOff + 191` (`LoadNeedsHost`). -/
theorem load_helper_step {P : HostLayout → GuestMem → Prop} [X64HostOracle.ReadableTable P] (prof : Profile) (ver : Version) (env : HostEnv) (L : HostLayout)
    (m : GuestMem) (s : State) (off lo width : Nat) (addr : UInt64)
    (hE : Entry prof.feat env s (lo + 40) width)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = addr.toBitVec)
    (hC : LoadHelperCode (InsnAt prof.feat s env off) ver.lowerRodataVaddr)
    (hlazy : LoadNeedsHost L m addr width →
      Addr.canonical prof.feat.la57
        (Addr.add (Addr.add env.code.base off) (loadExtOff ver.lowerRodataVaddr + 191)) = true)
    (hm : GuestMapped ver prof.feat env L m s P) :
    ExecReach prof s (fun s' =>
      (¬ LoadNeedsHost L m addr width ∧
        ∃ res, Exit env (lo + 40) s res s' ∧ LoadOut L m addr width res) ∨
      (LoadNeedsHost L m addr width ∧
        ∃ r10v r11v r12v r13v r14v mem' cf' zf',
          Run ⟨s, StackBelow env (lo + 40), env.stack⟩ s'
            ⟨Addr.add (Addr.add env.code.base off) (loadExtOff ver.lowerRodataVaddr + 191),
              searchRegs ((s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 32))).set r11 env.ctx)
                (Addr.add env.stack.base lo) r10v r11v r12v r13v r14v,
              mem', s.cpu.vec, cf', zf'⟩ lo
            [s.cpu.gpr.get r14, s.cpu.gpr.get r13, s.cpu.gpr.get r12, s.cpu.gpr.get r10,
              s.cpu.gpr.get r11])) := by
  have henv := hE.env
  have htop := hE.top
  have hw1 := hE.wpos
  have hw2 := hE.wlt
  have hrcx : s.cpu.gpr.get rcx = BitVec.ofNat 64 width := hE.rcx
  have hvn : (s.cpu.gpr.get rax).toNat = addr.toNat := by rw [hrax]; rfl
  by_cases hwrap : 2 ^ 64 ≤ addr.toNat + (width - 1)
  · refine (ExecReach.of_steps (wrap_guard prof env s off _ width hE hrip hC.wrap
      (by rw [hvn]; exact hwrap))).mono fun s' hx =>
        Or.inl ⟨fun hn => absurd hn.1 (by omega), 0, hx, Or.inr (Or.inr ⟨rfl, ?_, ?_⟩)⟩
    · intro rid hin
      have := X64StoreFaultGuest.within_nowrap hin (by
        by_cases hr : rid = .rodata
        · subst hr; exact hm.rodata_nowrap
        · have h1 := hm.flat_size rid hr
          have h2 := X64StoreFaultGuest.flatBase_toNat rid
          have h3 : X64StoreFaultGuest.flatTag rid ≤ 4 := by cases rid <;> decide
          rw [hm.flat_vaddr rid hr, h2]
          omega) hw1
      omega
    · rintro i hi h2
      have h1 := hi.le
      have h3 := ((X64HostOracle.ReadableTable.piece hm.ext_ok) i hi.lt).hi
      have h4 := X64StoreFaultGuest.region_nowrap hm ((X64HostOracle.ReadableTable.home hm.ext_ok) i hi.lt).1
      omega
  have hnowrap : addr.toNat + (width - 1) < 2 ^ 64 := by omega
  have C := hC.imp (codeK_of_insnAt (hi := lo + 40) henv (by omega))
  have F : RegionFrame prof.feat ⟨s, StackBelow env (lo + 40), env.stack⟩ env.ctx (lo + 24) :=
    regionFrame_of_entry (lo := lo + 24) hE
  have R : RetSlot prof.feat ⟨s, StackBelow env (lo + 40), env.stack⟩ (lo + 24) :=
    { fit := show lo + 24 + 24 ≤ env.stack.len by omega
      keep := stackBelow_above henv (Nat.le_refl (lo + 40))
        (show lo + 40 + 8 ≤ env.stack.len by omega)
      canon := hE.ret }
  have fin : ∀ {s' : State} {res res' : BitVec 64}, res = res' →
      RegRet ⟨s, StackBelow env (lo + 40), env.stack⟩ (lo + 24)
        ((s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 32))).set r11 env.ctx) s.cpu.vec
        (s.cpu.gpr.get r11) res s' → Exit env (lo + 40) s res' s' := by
    rintro s' res _ rfl h
    exact exit_of_region_hit (lo := lo + 24) h
  have tagged : ∀ (rid : MemRegionId), rid ≠ .rodata →
      ((s.cpu.gpr.get rax >>> 32 = BitVec.ofNat 64 (X64StoreFaultGuest.flatTag rid) ∧
        (s.cpu.gpr.get rcx).toNat ≤ (BitVec.ofNat 64 (getRegion m rid).data.size).toNat ∧
        (((s.cpu.gpr.get rax).setWidth 32).setWidth 64).toNat ≤
          (BitVec.ofNat 64 (getRegion m rid).data.size - s.cpu.gpr.get rcx).toNat) ↔
      X64StoreFaultGuest.Within (getRegion m rid) addr width) := by
    intro rid hr
    rw [hrax, hrcx]
    exact flat_load_iff hm hr hw1 hw2
  have hit : ∀ (rid : MemRegionId), rid ≠ .rodata →
      X64StoreFaultGuest.Within (getRegion m rid) addr width → ∀ s',
      RegRet ⟨s, StackBelow env (lo + 40), env.stack⟩ (lo + 24)
        ((s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 32))).set r11 env.ctx) s.cpu.vec
        (s.cpu.gpr.get r11)
        (((s.cpu.gpr.get rax).setWidth 32).setWidth 64 + L.flatPtr rid) s' →
      ¬ LoadNeedsHost L m addr width ∧
        ∃ res, Exit env (lo + 40) s res s' ∧ LoadOut L m addr width res := by
    intro rid hr hin s' h
    exact ⟨fun hn => hn.2.1 rid hin, _, fin (by rw [hrax]; exact flat_load_res hm hr hw1 hin) h,
      Or.inl ⟨rid, hin, rfl⟩⟩
  let StepPost : State → Prop := fun s' =>
    (¬ LoadNeedsHost L m addr width ∧
      ∃ res, Exit env (lo + 40) s res s' ∧ LoadOut L m addr width res) ∨
    (LoadNeedsHost L m addr width ∧
      ∃ r10v r11v r12v r13v r14v mem' cf' zf',
        Run ⟨s, StackBelow env (lo + 40), env.stack⟩ s'
          ⟨Addr.add (Addr.add env.code.base off) (loadExtOff ver.lowerRodataVaddr + 191),
            searchRegs ((s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 32))).set r11 env.ctx)
              (Addr.add env.stack.base lo) r10v r11v r12v r13v r14v,
            mem', s.cpu.vec, cf', zf'⟩ lo
          [s.cpu.gpr.get r14, s.cpu.gpr.get r13, s.cpu.gpr.get r12, s.cpu.gpr.get r10,
            s.cpu.gpr.get r11])
  have table : ∀ (s1 : State) (m1 : ZellicX86.Memory) (c1 z1 : Bool),
      (∀ rid, ¬ X64StoreFaultGuest.Within (getRegion m rid) addr width) →
      Run ⟨s, StackBelow env (lo + 40), env.stack⟩ s1
        ⟨Addr.add (Addr.add env.code.base off) (loadExtOff ver.lowerRodataVaddr),
          (s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 32))).set r11 env.ctx,
          m1, s.cpu.vec, c1, z1⟩ (lo + 32) [s.cpu.gpr.get r11] →
      ExecReach prof s1 StepPost := by
    intro s1 m1 c1 z1 hflat h1
    let g1 := (s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 32))).set r11 env.ctx
    have hG : ∀ i, InEntry g1 (L.ext i) ↔
        ((L.ext i).vmAddr.toNat ≤ addr.toNat ∧
          addr.toNat - (L.ext i).vmAddr.toNat + width ≤ (L.ext i).len.toNat) := by
      intro i
      show ((L.ext i).vmAddr.toNat ≤ (s.cpu.gpr.get rax).toNat ∧
        (s.cpu.gpr.get rcx).toNat ≤ (L.ext i).len.toNat ∧
        (s.cpu.gpr.get rax - (L.ext i).vmAddr).toNat ≤
          ((L.ext i).len - s.cpu.gpr.get rcx).toNat) ↔ _
      rw [hvn, hrax, hrcx]
      exact and_congr_right fun hle => ext_inbounds_iff hw2 hle
    have hCand : ∀ i, IsCand g1 L.count L.ext i ↔ Candidate L addr i := by
      intro i
      unfold IsCand
      have hrax1 : g1.get rax = s.cpu.gpr.get rax := rfl
      rw [hrax1, hvn]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩
    refine (lext_search (extFrame_of_entry hE hm) C.ext (ext_mono hm)
      (fun ⟨i, hc, hno, hfl⟩ => hlazy ⟨hnowrap, hflat, i, (hCand i).mp hc,
        fun hb => hno ((hG i).mpr ⟨((hCand i).mp hc).le, hb⟩), hfl⟩) h1).mono ?_
    rintro s' (⟨i, hc, hin, hx⟩ | ⟨hno, hfl0, hx⟩ | ⟨⟨i, hc, hno, hfl1⟩, r10v, r11v, r12v, r13v, r14v, mm, cf', zf', hr⟩)
    · obtain ⟨h2, h3⟩ := (hG i).mp hin
      have hci := (hCand i).mp hc
      refine Or.inl ⟨fun ⟨_, _, c, hc', hnotb, _⟩ => hnotb (hci.unique hc' ▸ h3), _,
        exit_of_extExit hx, Or.inr (Or.inl ⟨i, hci.lt, h2, h3, ?_⟩)⟩
      show (L.ext i).hostPtr + (s.cpu.gpr.get rax - (L.ext i).vmAddr) = _
      rw [hrax]
    · refine Or.inl ⟨fun ⟨_, _, c, hc', _, hfl⟩ => hfl (hfl0 c ((hCand c).mpr hc')), 0,
        exit_of_extExit hx, Or.inr (Or.inr ⟨rfl, hflat, fun i hi hin => ?_⟩)⟩
      refine hno i hi.lt (fun j hij hj => ?_) ((hG i).mpr ⟨hi.le, hin⟩)
      show (s.cpu.gpr.get rax).toNat < _
      rw [hvn]
      exact hi.last j hij hj
    · have hci := (hCand i).mp hc
      refine Or.inr ⟨⟨hnowrap, hflat, i, hci, fun hb => hno ((hG i).mpr ⟨hci.le, hb⟩), hfl1⟩, ?_⟩
      exact ⟨r10v, r11v, r12v, r13v, r14v, mm, cf', zf', hr⟩
  refine ExecReach.trans (ExecReach.of_steps (prologue (lo := lo + 24) hE hrip C.wrap
    (by rw [hvn]; omega))) ?_
  rintro s1 ⟨m1, c1, z1, h1⟩
  refine ExecReach.trans (lregion_run tailParams_stack F R C.stack rfl (hm.flat_len .stack)
    (hm.flat_ptr .stack) (C.input.push1.canon (by decide +kernel)) h1) ?_
  rintro s2 (⟨hb, hr⟩ | ⟨hb2, m2, c2, z2, h2⟩)
  · exact ExecReach.refl (Or.inl (hit .stack (by decide) ((tagged .stack (by decide)).mp hb) s2 hr))
  refine ExecReach.trans (lregion_run tailParams_input F R C.input rfl (hm.flat_len .input)
    (hm.flat_ptr .input) (C.heap.push1.canon (by decide +kernel)) h2) ?_
  rintro s3 (⟨hb, hr⟩ | ⟨hb3, m3, c3, z3, h3⟩)
  · exact ExecReach.refl (Or.inl (hit .input (by decide) ((tagged .input (by decide)).mp hb) s3 hr))
  have hro : Addr.canonical prof.feat.la57 (Addr.add (Addr.add env.code.base off) 218) = true := by
    cases hv : ver.lowerRodataVaddr with
    | true => exact (C.ro0 hv).push1.canon (by decide +kernel)
    | false => exact (C.roV hv).push.canon (by decide +kernel)
  refine ExecReach.trans (lregion_run tailParams_heap F R C.heap rfl (hm.flat_len .heap)
    (hm.flat_ptr .heap) hro h3) ?_
  rintro s4 (⟨hb, hr⟩ | ⟨hb4, m4, c4, z4, h4⟩)
  · exact ExecReach.refl (Or.inl (hit .heap (by decide) ((tagged .heap (by decide)).mp hb) s4 hr))
  have hmiss : ¬ X64StoreFaultGuest.Within (getRegion m .rodata) addr width →
      ∀ rid, ¬ X64StoreFaultGuest.Within (getRegion m rid) addr width := by
    intro h rid
    cases rid with
    | rodata => exact h
    | stack => exact fun hin => hb2 ((tagged .stack (by decide)).mpr hin)
    | input => exact fun hin => hb3 ((tagged .input (by decide)).mpr hin)
    | heap => exact fun hin => hb4 ((tagged .heap (by decide)).mpr hin)
  have hrosz := hm.rodata_size
  have hrov := hm.rodata_vaddr
  show ExecReach prof s4 StepPost
  cases hv : ver.lowerRodataVaddr with
  | true =>
    rw [hv] at hrov
    simp only [↓reduceIte] at hrov
    have hv0 : m.rodata.vaddr.toNat = 0 := by rw [hrov]; rfl
    have hiff : (s.cpu.gpr.get rax >>> 32 = BitVec.ofNat 64 0 ∧
        (s.cpu.gpr.get rcx).toNat ≤ (BitVec.ofNat 64 (getRegion m .rodata).data.size).toNat ∧
        (((s.cpu.gpr.get rax).setWidth 32).setWidth 64).toNat ≤
          (BitVec.ofNat 64 (getRegion m .rodata).data.size - s.cpu.gpr.get rcx).toNat) ↔
        X64StoreFaultGuest.Within (getRegion m .rodata) addr width := by
      rw [hrax, hrcx, tag_bounds_iff (size := (getRegion m .rodata).data.size) hrosz hw2
        (by decide)]
      show (addr.toNat / 2 ^ 32 = 0 ∧ addr.toNat % 2 ^ 32 + width ≤ m.rodata.data.size) ↔
        (m.rodata.vaddr.toNat ≤ addr.toNat ∧
          addr.toNat - m.rodata.vaddr.toNat + width ≤ m.rodata.data.size)
      omega
    have hK : loadExtOff ver.lowerRodataVaddr = 276 := by rw [hv]; rfl
    refine ExecReach.trans (lregion_run tailParams_ro0 F R (C.ro0 hv) rfl (hm.flat_len .rodata)
      (hm.flat_ptr .rodata)
      (by have := C.ext.push10.canon (by decide +kernel); rwa [hK] at this) h4) ?_
    rintro s5 (⟨hb, hr⟩ | ⟨hb5, m5, c5, z5, h5⟩)
    · have hin := hiff.mp hb
      refine ExecReach.refl (Or.inl ⟨fun hn => hn.2.1 .rodata hin, _, fin ?_ hr,
        Or.inl ⟨.rodata, hin, rfl⟩⟩)
      have h1 : addr.toNat - m.rodata.vaddr.toNat + width ≤ m.rodata.data.size := hin.2
      show ((s.cpu.gpr.get rax).setWidth 32).setWidth 64 + _ = _ + BitVec.ofNat 64
        (addr.toNat - m.rodata.vaddr.toNat)
      rw [low32_eq, hvn, BitVec.add_comm,
        show addr.toNat % 2 ^ 32 = addr.toNat - m.rodata.vaddr.toNat by omega]
    · exact table s5 m5 c5 z5 (hmiss fun hin => hb5 (hiff.mpr hin)) (by rw [hK]; exact h5)
  | false =>
    rw [hv] at hrov
    simp only [Bool.false_eq_true, ↓reduceIte] at hrov
    have hle_iff : (m.rodata.vaddr.toBitVec.toNat ≤ (s.cpu.gpr.get rax).toNat ∧
        (s.cpu.gpr.get rcx).toNat ≤ (BitVec.ofNat 64 (getRegion m .rodata).data.size).toNat ∧
        (s.cpu.gpr.get rax - m.rodata.vaddr.toBitVec).toNat ≤
          (BitVec.ofNat 64 (getRegion m .rodata).data.size - s.cpu.gpr.get rcx).toNat) ↔
        X64StoreFaultGuest.Within (getRegion m .rodata) addr width := by
      have hsz : (BitVec.ofNat 64 (getRegion m .rodata).data.size).toNat = m.rodata.data.size := by
        show (BitVec.ofNat 64 m.rodata.data.size).toNat = _
        rw [BitVec.toNat_ofNat]; omega
      rw [hvn, hrax, hrcx]
      refine and_congr_right fun hle => ?_
      have := ext_inbounds_iff (va := addr.toBitVec) (vm := m.rodata.vaddr.toBitVec)
        (len := BitVec.ofNat 64 (getRegion m .rodata).data.size) hw2 hle
      rw [hsz] at this ⊢
      exact this
    have hK : loadExtOff ver.lowerRodataVaddr = 280 := by rw [hv]; rfl
    refine ExecReach.trans (rodata_run tailParams_roV F R (C.roV hv) rfl hrov
      (hm.flat_len .rodata) (hm.flat_ptr .rodata) h4) ?_
    rintro s5 (⟨hb, hr⟩ | ⟨hb5, m5, c5, z5, h5⟩)
    · have hin := hle_iff.mp hb
      refine ExecReach.refl (Or.inl ⟨fun hn => hn.2.1 .rodata hin, _, fin ?_ hr,
        Or.inl ⟨.rodata, hin, rfl⟩⟩)
      show s.cpu.gpr.get rax - m.rodata.vaddr.toBitVec + _ = _ + BitVec.ofNat 64
        (addr.toNat - m.rodata.vaddr.toNat)
      rw [hrax, toBitVec_sub_eq (show m.rodata.vaddr.toBitVec.toNat ≤ addr.toNat from hin.1),
        BitVec.add_comm]
      rfl
    · exact table s5 m5 c5 z5 (hmiss fun hin => hb5 (hle_iff.mpr hin)) (by rw [hK]; exact h5)

/-- The load helper when `¬ LoadNeedsHost L m addr width`: returns in pure `ExecReach` with `LoadOut`. -/
theorem load_helper_quiet {P : HostLayout → GuestMem → Prop} [X64HostOracle.ReadableTable P] (prof : Profile) (ver : Version) (env : HostEnv) (L : HostLayout)
    (m : GuestMem) (s : State) (off hi width : Nat) (addr : UInt64)
    (hE : Entry prof.feat env s hi width)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = addr.toBitVec)
    (hC : LoadHelperCode (InsnAt prof.feat s env off) ver.lowerRodataVaddr)
    (hm : GuestMapped ver prof.feat env L m s P)
    (hquiet : ¬ LoadNeedsHost L m addr width) :
    ExecReach prof s (fun s' => ∃ res, Exit env hi s res s' ∧ LoadOut L m addr width res) := by
  obtain ⟨lo, rfl⟩ : ∃ lo, hi = lo + 40 := ⟨hi - 40, by have := hE.room; omega⟩
  refine (load_helper_step prof ver env L m s off lo width addr hE hrip hrax hC
    (fun hn => absurd hn hquiet) hm).mono ?_
  rintro s' (⟨_, hx⟩ | ⟨hn, _⟩)
  · exact hx
  · exact absurd hn hquiet

/-- A load that needs the host reaches the callback block at `loadExtOff + 191`. -/
theorem load_to_lazy {P : HostLayout → GuestMem → Prop} [X64HostOracle.ReadableTable P] {prof : Profile} {ver : Version} {env : HostEnv} {L : HostLayout}
    {m : GuestMem} {s : State} {off lo width : Nat} {addr : UInt64}
    (hE : Entry prof.feat env s (lo + 40) width)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = addr.toBitVec)
    (hC : LoadHelperCode (InsnAt prof.feat s env off) ver.lowerRodataVaddr)
    (hK : LazyCodeP (InsnAt prof.feat s env off) (loadExtOff ver.lowerRodataVaddr))
    (hm : GuestMapped ver prof.feat env L m s P)
    (hneed : LoadNeedsHost L m addr width) :
    ExecReach prof s (fun s' => ∃ r10v r11v r12v r13v r14v mem' cf' zf',
      Run ⟨s, StackBelow env (lo + 40), env.stack⟩ s'
        ⟨Addr.add (Addr.add env.code.base off) (loadExtOff ver.lowerRodataVaddr + 191),
          searchRegs ((s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 32))).set r11 env.ctx)
            (Addr.add env.stack.base lo) r10v r11v r12v r13v r14v,
          mem', s.cpu.vec, cf', zf'⟩ lo
        [s.cpu.gpr.get r14, s.cpu.gpr.get r13, s.cpu.gpr.get r12, s.cpu.gpr.get r10,
          s.cpu.gpr.get r11]) := by
  have henv := hE.env
  have htop := hE.top
  have hcan : Addr.canonical prof.feat.la57
      (Addr.add (Addr.add env.code.base off) (loadExtOff ver.lowerRodataVaddr + 191)) = true :=
    (codeK_of_insnAt (hi := lo + 40) henv (by omega) _ _ hK.ctx).canon (by decide +kernel)
  refine (load_helper_step prof ver env L m s off lo width addr hE hrip hrax hC (fun _ => hcan) hm).mono ?_
  rintro s' (⟨hno, _⟩ | ⟨_, hx⟩)
  · exact absurd hneed hno
  · exact hx

#trjitt_verify_axioms load_helper_step
#trjitt_verify_axioms load_helper_quiet
#trjitt_verify_axioms load_to_lazy

/-! ## 6. The `FAULT_LOAD_AV` callback block and 16-XMM save/restore -/

/-- The load-fault arguments in the context (`fault_kind = 1`). -/
structure LoadCtxArgs (ctx : Addr) (mem : ZellicX86.Memory) (cu va : BitVec 64) (len : BitVec 32) :
    Prop where
  cu    : rd64 mem (Addr.add ctx 0x58) = cu
  vaddr : rd64 mem (Addr.add ctx 0xF8) = va
  len   : rd32 mem (Addr.add ctx 0x100) = len
  kind  : rd32 mem (Addr.add ctx 0x104) = 1
  exit0 : rd32 mem (Addr.add ctx 0x60) = 0

/-- Low 64 bits of `xmm0 .. xmm(n-1)` pushed most-recent-first: `[xmmLo s (n-1), ..., xmmLo s 0]`. -/
def savedXmms (s : State) : (n : Nat) → n ≤ 16 → List (BitVec 64)
  | 0, _ => []
  | k + 1, hk => xmmLo s ⟨k, hk⟩ :: savedXmms s k (Nat.le_of_lt hk)

theorem savedXmms_length (s : State) (n : Nat) (hn : n ≤ 16) :
    (savedXmms s n hn).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [savedXmms, ih (Nat.le_of_lt hn)]

/-- Words on the native stack when the `FAULT_LOAD_AV` callee is entered, from `rsp` up:
    return address, `xmm15 .. xmm0`, and the 12 saved GPRs (`29` words = `232` bytes). -/
def lazyCalleeWords (s : State) (ret : Addr) : List (BitVec 64) :=
  ret :: (savedXmms s 16 (by decide) ++ savedRegs s)

theorem lazyCalleeWords_length (s : State) (ret : Addr) :
    (lazyCalleeWords s ret).length = 29 := by
  unfold lazyCalleeWords savedRegs
  rw [List.length_cons, List.length_append, savedXmms_length]
  rfl

/-- State at the `FAULT_LOAD_AV` callee's first instruction, seen from helper entry `s` at `q + 232`. -/
structure LazyAtCallee (env : HostEnv) (q : Nat) (ret : Addr) (s s1 : State) : Prop where
  pkru  : s1.cpu.pkru = s.cpu.pkru
  shstk : s1.thread.shstk = none
  rsp   : s1.cpu.gpr.get rsp = Addr.add env.stack.base q
  r13   : s1.cpu.gpr.get r13 = env.ctx
  rbx   : s1.cpu.gpr.get rbx = s.cpu.gpr.get rbx
  rbp   : s1.cpu.gpr.get rbp = s.cpu.gpr.get rbp
  words : ∀ i (hi : i < (lazyCalleeWords s ret).length),
            rd64 s1.proc.mm.mem (Addr.add env.stack.base (q + 8 * i)) = (lazyCalleeWords s ret)[i]
  frame : MemFrame (CallbackW env (q + 232)) s.proc.mm.mem s1.proc.mm.mem
  tramp : env.tramp s1.proc.mm.mem = env.tramp s.proc.mm.mem

/-- Helper back at its first byte after a served `FAULT_LOAD_AV` callback, with ALL 16 `xmm` low
    qwords restored. -/
structure LazyResumed (feat : Features) (env : HostEnv) (hi top : Nat) (s s' : State) : Prop where
  rip    : s'.cpu.rip = s.cpu.rip
  gpr    : s'.cpu.gpr = s.cpu.gpr
  xmms   : ∀ x : Fin 16, xmmLo s' x = xmmLo s x
  tf     : s'.cpu.rflags.tf = false
  ac     : s'.cpu.rflags.ac = false
  df     : s'.cpu.rflags.df = false
  pkru   : s'.cpu.pkru = s.cpu.pkru
  shstk  : s'.thread.shstk = none
  env_ok : EnvOk feat env s'
  tramp  : TrampOk feat env s.proc.mm.mem → TrampOk feat env s'.proc.mm.mem
  code   : SpanKept env.code s.proc.mm.mem s'.proc.mm.mem
  frames : ∀ a : Addr, env.stack.base.toNat + hi ≤ a.toNat →
             a.toNat < env.stack.base.toNat + env.stack.len → ¬ TableBytes env top a →
             s'.proc.mm.mem.readByte a = s.proc.mm.mem.readByte a

theorem LazyResumed.toResumed {feat : Features} {env : HostEnv} {hi top : Nat} {s s' : State}
    (h : LazyResumed feat env hi top s s') : Resumed feat env hi top s s' :=
  { rip := h.rip
    gpr := h.gpr
    xmm5 := h.xmms 5
    xmm6 := h.xmms 6
    tf := h.tf
    ac := h.ac
    df := h.df
    pkru := h.pkru
    shstk := h.shstk
    env_ok := h.env_ok
    tramp := h.tramp
    code := h.code
    frames := h.frames }

section LazyBlock

variable {prof : Profile} {X : Act} {st : State} {e ctx : Addr} {k0 q : Nat}
  {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool} {vs : List (BitVec 64)}

theorem lazy_head {lo n : Nat} {tab : Addr} {ext : Nat → ExtEntry}
    (F : ExtFrame prof.feat X ctx lo n tab ext)
    (C : LazyCodeP (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k0)
    {r10v r11v r12v r13v r14v tr : BitVec 64}
    (htr : rd64 X.s0.proc.mm.mem (Addr.add ctx 0xB0) = tr)
    (h : Run X st ⟨Addr.add e (k0 + 191),
      searchRegs g (Addr.add X.stack.base lo) r10v r11v r12v r13v r14v,
      mem, vec, cf, zf⟩ lo vs) :
    ExecReach prof st (fun s' => Run X s' ⟨Addr.add e (k0 + 214),
      searchRegs g (Addr.add X.stack.base lo) r10v r11v r12v ctx (gated (g.get r15) tr),
      mem, vec, false, gated (g.get r15) tr &&& gated (g.get r15) tr == 0⟩ lo vs) := by
  have hX := F.act
  have hin := F.slotIn
  dsimp only [searchRegs] at h
  have hpre : ExecSteps prof 2 st (fun s2 => Run X s2 ⟨Addr.add e (k0 + 203),
      searchRegs g (Addr.add X.stack.base lo) r10v r11v r12v ctx tr, mem, vec, cf, zf⟩ lo vs) := by
    kstep (Run.load64 h r13 rsp 64 (k0 + 196) X.stack (lo + 64) ctx C.ctx hX.read (by omega)
      (ea_off rfl sext_i32_64) ((h.kept64 F.slotK).trans F.slot)) => s1 h1
    exact Run.load64 h1 r14 r13 0xB0 (k0 + 203) ⟨ctx, 0x918⟩ 0xB0 tr C.tramp F.ctxR
      (show 0xB0 + 8 ≤ 0x918 by decide) (ea_base rfl sext_i32_0xB0)
      ((h1.kept64 (F.ctxK 0xB0 8 (by decide))).trans htr)
  refine ExecReach.trans (ExecReach.of_steps hpre) ?_
  intro s2 h2
  have hcu : (searchRegs g (Addr.add X.stack.base lo) r10v r11v r12v ctx tr).get r15 = g.get r15 := rfl
  have h3 := K.test_jge8 h2.is r15 3 (k0 + 206) (k0 + 208) (k0 + 211)
    (fun s1 e1 e2 => ⟨(h2.code C.testCu).of_same_mem_pkru e1 e2, (h2.code C.jgeCu).of_same_mem_pkru e1 e2⟩)
    (tgt_fwd _ _ 3 _ (by decide +kernel)) (C.test.canon (by decide +kernel))
  rw [hcu] at h3
  refine ExecReach.trans (ExecReach.of_steps h3) fun s3 i3 => ?_
  have h3 : Run X s3 ⟨_, _, _, _, _, _⟩ lo vs := ⟨i3, h2.frame, h2.sp, h2.fit, h2.words⟩
  unfold gated
  by_cases hlow : (g.get r15).toInt < 0
  · simp only [hlow, ↓reduceIte] at h3 ⊢
    refine ExecReach.trans (ExecReach.of_steps (Run.reg h3 (K.xor32rr h3.is r14 r14 (k0 + 211) (h3.code C.drop)) rfl))
      fun s4 h4 => ?_
    rw [xor_self_zext] at h4
    exact (ExecReach.of_steps (Run.reg h4 (K.test64rr h4.is r14 r14 (k0 + 214) (h4.code C.test)) rfl)).mono
      fun s5 h5 => h5
  · simp only [hlow, ↓reduceIte] at h3 ⊢
    exact (ExecReach.of_steps (Run.reg h3 (K.test64rr h3.is r14 r14 (k0 + 214) (h3.code C.test)) rfl)).mono
      fun s5 h5 => h5

theorem lazy_saves (hX : ActOk prof.feat X)
    (C : LazyCodeP (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k0)
    (hW : ∀ o, q ≤ o → o + 8 ≤ q + 192 → ∀ i, i < 8 → X.W (Addr.add (Addr.add X.stack.base o) i))
    (h13 : g.get r13 = ctx)
    (h : Run X st ⟨Addr.add e (k0 + 220), g, mem, vec, cf, zf⟩ (q + 192) vs) :
    ExecSteps prof 8 st (fun s' => ∃ mem',
      Run X s' ⟨Addr.add e (k0 + 232), (g.set rsp (Addr.add X.stack.base (q + 136))).set rdi ctx,
        mem', vec, cf, zf⟩ (q + 136)
        (g.get r9 :: g.get r8 :: g.get rdi :: g.get rsi :: g.get rdx :: g.get rcx ::
          g.get rax :: vs)) := by
  kstep (Run.push hX h rax (k0 + 221) C.pushRax (hW (q + 184) (by omega) (by omega))) => s1 h1
  kstep (Run.push hX h1 rcx (k0 + 222) C.pushRcx (hW (q + 176) (by omega) (by omega))) => s2 h2
  kstep (Run.push hX h2 rdx (k0 + 223) C.pushRdx (hW (q + 168) (by omega) (by omega))) => s3 h3
  kstep (Run.push hX h3 rsi (k0 + 224) C.pushRsi (hW (q + 160) (by omega) (by omega))) => s4 h4
  kstep (Run.push hX h4 rdi (k0 + 225) C.pushRdi (hW (q + 152) (by omega) (by omega))) => s5 h5
  kstep (Run.push hX h5 r8 (k0 + 227) C.pushR8 (hW (q + 144) (by omega) (by omega))) => s6 h6
  kstep (Run.push hX h6 r9 (k0 + 229) C.pushR9 (hW (q + 136) (by omega) (by omega))) => s7 h7
  have h8 := K.mov64rr h7.is rdi r13 (k0 + 232) (h7.code C.arg)
  refine (Run.reg h7 h8 (by kit_rsp)).mono ?_
  intro s8 h8
  kit_norm at h8
  exact ⟨_, h8.congr_g (by kit_gext h13)⟩

theorem loadCtxArgs_stored {W : Addr → Prop} {s0 : State} {feat : Features}
    (hcan : (⟨ctx, 0x918⟩ : HostSpan).canonicalLa48)
    (hwr : X86SpanPerm feat s0 ⟨ctx, 0x918⟩ .write)
    (h : MemFrame W s0.proc.mm.mem mem) (cu va : BitVec 64) (len : BitVec 32) :
    LoadCtxArgs ctx (wr32 (wr32 (wr32 (wr64 (wr64 mem (Addr.add ctx 0x58) cu) (Addr.add ctx 0xF8) va)
      (Addr.add ctx 0x100) len) (Addr.add ctx 0x104) 1) (Addr.add ctx 0x60) 0) cu va len := by
  have hb : ctx.toNat + 0x918 < 2 ^ 47 := hcan
  have f0 : MemFrame (fun _ => True) s0.proc.mm.mem mem := h.mono fun _ _ => trivial
  have f1 := f0.wr64 (Addr.add ctx 0x58) cu fun _ _ => trivial
  have f2 := f1.wr64 (Addr.add ctx 0xF8) va fun _ _ => trivial
  have f3 := f2.wr32 (Addr.add ctx 0x100) len fun _ _ => trivial
  have f4 := f3.wr32 (Addr.add ctx 0x104) 1 fun _ _ => trivial
  have nw : ∀ o' n, o' + n ≤ 0x918 → (Addr.add ctx o').toNat + n ≤ 2 ^ 64 := fun o' n h1 => by
    have := span_add_toNat hcan (i := o') (by show o' ≤ 0x918; omega)
    dsimp only at this
    omega
  have sp : ∀ (o1 n1 o2 n2 : Nat), o1 + n1 ≤ o2 ∨ o2 + n2 ≤ o1 → o1 + n1 ≤ 0x918 →
      o2 + n2 ≤ 0x918 → Sep (Addr.add ctx o1) n1 (Addr.add ctx o2) n2 :=
    fun o1 n1 o2 n2 h1 h2 h3 => sep_span (sp := ⟨ctx, 0x918⟩) hcan h1 h2 h3
  have mp : ∀ {m' : ZellicX86.Memory}, MemFrame (fun _ => True) s0.proc.mm.mem m' →
      ∀ o' n, o' + n ≤ 0x918 → ∀ k, k < n →
        (m'.map (pageOf (Addr.add (Addr.add ctx o') k))).isSome = true :=
    fun hr o' n h1 k hk => by
      rw [addr_add_add]
      exact hr.mapped (sp := ⟨ctx, 0x918⟩) hwr (show o' + k < 0x918 by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [rd64_wr32_other f4.noalias (sp 0x58 8 0x60 4 (by decide) (by decide) (by decide)),
      rd64_wr32_other f3.noalias (sp 0x58 8 0x104 4 (by decide) (by decide) (by decide)),
      rd64_wr32_other f2.noalias (sp 0x58 8 0x100 4 (by decide) (by decide) (by decide)),
      rd64_wr64_other f1.noalias (sp 0x58 8 0xF8 8 (by decide) (by decide) (by decide)),
      rd64_wr64_same f0.noalias (nw 0x58 8 (by decide)) (mp f0 0x58 8 (by decide))]
  · rw [rd64_wr32_other f4.noalias (sp 0xF8 8 0x60 4 (by decide) (by decide) (by decide)),
      rd64_wr32_other f3.noalias (sp 0xF8 8 0x104 4 (by decide) (by decide) (by decide)),
      rd64_wr32_other f2.noalias (sp 0xF8 8 0x100 4 (by decide) (by decide) (by decide)),
      rd64_wr64_same f1.noalias (nw 0xF8 8 (by decide)) (mp f1 0xF8 8 (by decide))]
  · rw [rd32_wr32_other f4.noalias (sp 0x100 4 0x60 4 (by decide) (by decide) (by decide)),
      rd32_wr32_other f3.noalias (sp 0x100 4 0x104 4 (by decide) (by decide) (by decide)),
      rd32_wr32_same f2.noalias (nw 0x100 4 (by decide)) (mp f2 0x100 4 (by decide))]
  · rw [rd32_wr32_other f4.noalias (sp 0x104 4 0x60 4 (by decide) (by decide) (by decide)),
      rd32_wr32_same f3.noalias (nw 0x104 4 (by decide)) (mp f3 0x104 4 (by decide))]
  · rw [rd32_wr32_same f4.noalias (nw 0x60 4 (by decide)) (mp f4 0x60 4 (by decide))]

theorem LoadCtxArgs.push (hX : ActOk prof.feat X) (F : CtxFrame prof.feat X ctx)
    {cu va v : BitVec 64} {len : BitVec 32} {o : Nat} (h : LoadCtxArgs ctx mem cu va len)
    (hna : X86PrivNoAlias mem) (ho : o + 8 ≤ X.stack.len) :
    LoadCtxArgs ctx (wr64 mem (Addr.add X.stack.base o) v) cu va len := by
  have sp : ∀ o' n, o' + n ≤ 0x918 → Sep (Addr.add ctx o') n (Addr.add X.stack.base o) 8 :=
    fun o' n h1 i hi j hj => by
      rw [addr_add_add X.stack.base]; exact F.sep hX h1 i hi _ (by omega)
  exact ⟨(rd64_wr64_other hna (sp _ _ (by decide))).trans h.cu,
    (rd64_wr64_other hna (sp _ _ (by decide))).trans h.vaddr,
    (rd32_wr64_other hna (sp _ _ (by decide))).trans h.len,
    (rd32_wr64_other hna (sp _ _ (by decide))).trans h.kind,
    (rd32_wr64_other hna (sp _ _ (by decide))).trans h.exit0⟩

theorem lazy_args (hX : ActOk prof.feat X) (F : CtxFrame prof.feat X ctx)
    (C : LazyCodeP (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k0) {o : Nat}
    (hdi : g.get rdi = ctx)
    (h : Run X st ⟨Addr.add e (k0 + 232), g, mem, vec, cf, zf⟩ o vs) :
    ExecSteps prof 5 st (fun s' => ∃ mem',
      Run X s' ⟨Addr.add e (k0 + 266), g, mem', vec, cf, zf⟩ o vs ∧
      LoadCtxArgs ctx mem' (g.get r15) (g.get rax) ((g.get rcx).setWidth 32)) := by
  have low : ∀ o' n, 0x58 ≤ o' → o' + n ≤ 0x64 → ∀ i, i < n →
      X.W (Addr.add (Addr.add ctx o') i) := fun o' n h1 h2 i hi => by
    rw [addr_add_add]; exact F.lowW _ (by omega) (by omega)
  have high : ∀ o' n, 0xF8 ≤ o' → o' + n ≤ 0x108 → ∀ i, i < n →
      X.W (Addr.add (Addr.add ctx o') i) := fun o' n h1 h2 i hi => by
    rw [addr_add_add]; exact F.highW _ (by omega) (by omega)
  have t1 := K.mov64mr h.is rdi 0x58 r15 (k0 + 236) ⟨ctx, 0x918⟩ 0x58 (h.code C.stCu) (h.perm F.write)
    (by show 0x58 + 8 ≤ 0x918; decide) (ea_base hdi sext_i32_0x58)
  refine ExecSteps.step (Run.ctx64 F hX (d := 0x58) (by decide)
    (low 0x58 8 (by decide) (by decide)) h t1) ?_
  intro s1 h1
  have t2 := K.mov64mr h1.is rdi 0xF8 rax (k0 + 243) ⟨ctx, 0x918⟩ 0xF8 (h1.code C.stVaddr)
    (h1.perm F.write) (by show 0xF8 + 8 ≤ 0x918; decide) (ea_base hdi sext_i32_0xF8)
  refine ExecSteps.step (Run.ctx64 F hX (d := 0xF8) (by decide)
    (high 0xF8 8 (by decide) (by decide)) h1 t2) ?_
  intro s2 h2
  have t3 := K.mov32mr h2.is rdi 0x100 rcx (k0 + 249) ⟨ctx, 0x918⟩ 0x100 (h2.code C.stLen)
    (h2.perm F.write) (by show 0x100 + 4 ≤ 0x918; decide) (ea_base hdi sext_i32_0x100)
  refine ExecSteps.step (Run.ctx32 F hX (d := 0x100) (by decide)
    (high 0x100 4 (by decide) (by decide)) h2 t3) ?_
  intro s3 h3
  have t4 := K.mov32mi h3.is rdi 0x104 1 (k0 + 259) ⟨ctx, 0x918⟩ 0x104 (h3.code C.stKind)
    (h3.perm F.write) (by show 0x104 + 4 ≤ 0x918; decide) (ea_base hdi sext_i32_0x104)
  refine ExecSteps.step (Run.ctx32 F hX (d := 0x104) (by decide)
    (high 0x104 4 (by decide) (by decide)) h3 t4) ?_
  intro s4 h4
  have t5 := K.mov32mi h4.is rdi 0x60 0 (k0 + 266) ⟨ctx, 0x918⟩ 0x60 (h4.code C.stExit)
    (h4.perm F.write) (by show 0x60 + 4 ≤ 0x918; decide) (ea_base hdi sext_i32_0x60)
  refine (Run.ctx32 F hX (d := 0x60) (by decide)
    (low 0x60 4 (by decide) (by decide)) h4 t5).mono ?_
  intro s5 h5
  exact ⟨_, h5, loadCtxArgs_stored F.canon F.write h.frame _ _ _⟩

/-- Spill the low 64 bits of `xmm0 .. xmm(n-1)` onto the stack. -/
theorem lazy_save_xmms {s0 : State} (hX : ActOk prof.feat X) (F : CtxFrame prof.feat X ctx)
    (C : LazyCodeP (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k0)
    (hW : ∀ o, q ≤ o → o + 8 ≤ q + 192 → ∀ i, i < 8 → X.W (Addr.add (Addr.add X.stack.base o) i))
    {cu va : BitVec 64} {len : BitVec 32} (ha : LoadCtxArgs ctx mem cu va len)
    (h : Run X st ⟨Addr.add e (k0 + 266), g, mem, s0.cpu.vec, cf, zf⟩ (q + 136) vs) :
    ∀ (n : Nat) (hn : n ≤ 16),
      ExecReach prof st (fun s' => ∃ g' mem',
        Run X s' ⟨Addr.add e (k0 + 266 + 6 * n), g', mem', s0.cpu.vec, cf, zf⟩ (q + 136 - 8 * n)
          (savedXmms s0 n hn ++ vs) ∧
        LoadCtxArgs ctx mem' cu va len ∧ Keep [rax, rsp] g g') := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ExecReach.refl ⟨g, mem, h, ha, fun _ _ => rfl⟩
  | succ k ih =>
    intro hk
    refine ExecReach.trans (ih (Nat.le_of_lt hk)) ?_
    rintro s1 ⟨g1, m1, h1, ha1, hk1⟩
    let x : Fin 16 := ⟨k, hk⟩
    have hx : x.val = k := rfl
    have hsp_eq : q + 136 - 8 * k = (q + 136 - 8 * (k + 1)) + 8 := by omega
    rw [hsp_eq] at h1
    have hfit1 := h1.fit
    have t1 := K.movqGprFromXmm h1.is rax x (k0 + 266 + 6 * k + 5) (h1.code (C.getX x))
      (by show k0 + 266 + 6 * k + 5 = k0 + 266 + 6 * k + 5; rfl)
    refine ExecReach.trans (ExecReach.of_steps
      (Run.reg h1 t1 (gprs_get_set_ne _ (by decide) _))) ?_
    intro s2 h2
    have t2 := Run.push hX h2 rax (k0 + 266 + 6 * (k + 1))
      (by
        have hc := C.pushX x
        rw [hx] at hc
        exact hc)
      (hW (q + 136 - 8 * (k + 1)) (by omega) (by omega))
      (by show (k0 + 266 + 6 * k + 5) + 1 = k0 + 266 + 6 * (k + 1); omega)
    refine (ExecReach.of_steps t2).mono ?_
    intro s3 h3
    have hax : (g1.set rax ((s0.cpu.vec.zmm (xmmOf x.val)).setWidth 64)).get rax = xmmLo s0 x :=
      gprs_get_set_self _ _ _
    rw [hax] at h3
    have ha3 := ha1.push hX F (o := q + 136 - 8 * (k + 1)) (v := xmmLo s0 x) h2.frame.noalias
      (by omega)
    refine ⟨_, _, h3, ha3, fun r hr => ?_⟩
    have hr1 : r ≠ rax := fun e => hr (by simp [e])
    have hr2 : r ≠ rsp := fun e => hr (by simp [e])
    rw [gprs_get_set_ne _ (Ne.symm hr2), gprs_get_set_ne _ (Ne.symm hr1)]
    exact hk1 r hr

/-- The block from `k0 + 220` (past the null test) to the trampoline entry at `g.get r14`. -/
theorem lazy_block {s0 : State} (hX : ActOk prof.feat X) (F : CtxFrame prof.feat X ctx)
    (C : LazyCodeP (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k0)
    (hW : ∀ o, q ≤ o → o + 8 ≤ q + 192 → ∀ i, i < 8 → X.W (Addr.add (Addr.add X.stack.base o) i))
    (h13 : g.get r13 = ctx)
    (hcan : Addr.canonical prof.feat.la57 (g.get r14) = true)
    (h : Run X st ⟨Addr.add e (k0 + 220), g, mem, s0.cpu.vec, cf, zf⟩ (q + 192) vs) :
    ExecReach prof st (fun s' => ∃ g' mem',
      Run X s' ⟨g.get r14, g', mem', s0.cpu.vec, cf, zf⟩ q
        (Addr.add e (k0 + 365) :: (savedXmms s0 16 (by decide) ++
          (g.get r9 :: g.get r8 :: g.get rdi :: g.get rsi :: g.get rdx :: g.get rcx ::
            g.get rax :: vs))) ∧
      LoadCtxArgs ctx mem' (g.get r15) (g.get rax) ((g.get rcx).setWidth 32) ∧
      g'.get rdi = ctx ∧ g'.get r13 = g.get r13 ∧ g'.get rbx = g.get rbx ∧
      g'.get rbp = g.get rbp) := by
  refine ExecReach.trans (ExecReach.of_steps (lazy_saves hX C hW h13 h)) ?_
  rintro s4 ⟨m4, h4⟩
  refine ExecReach.trans (ExecReach.of_steps (lazy_args hX F C rfl h4)) ?_
  rintro s5 ⟨m5, h5, a5⟩
  refine ExecReach.trans (lazy_save_xmms hX F C hW a5 h5 16 (by decide)) ?_
  rintro s6 ⟨g6, m6, h6, a6, hk6⟩
  rw [show k0 + 266 + 6 * 16 = k0 + 362 by omega, show q + 136 - 8 * 16 = q + 8 by omega] at h6
  have hfit6 := h6.fit
  have hr14 : g6.get r14 = g.get r14 := by
    rw [hk6 r14 (by decide)]
    rfl
  have tc := K.callReg h6.is r14 (k0 + 365) X.stack q (h6.code C.call) (h6.perm hX.write)
    (by omega) h6.sp (by rw [hr14]; exact hcan)
    (by show (k0 + 362) + (callReg r14).length = k0 + 365; rw [show (callReg r14).length = 3 by decide])
  refine (ExecReach.of_steps (Run.pushed hX h6 tc (hW q (by omega) (by omega)))).mono ?_
  intro s7 h7
  rw [hr14] at h7
  have hdi : (g6.set rsp (Addr.add X.stack.base q)).get rdi = ctx := by
    rw [gprs_get_set_ne _ (by decide), hk6 rdi (by decide)]
    exact gprs_get_set_self _ _ _
  have hr13' : (g6.set rsp (Addr.add X.stack.base q)).get r13 = g.get r13 := by
    rw [gprs_get_set_ne _ (by decide), hk6 r13 (by decide)]
    rfl
  have hbx : (g6.set rsp (Addr.add X.stack.base q)).get rbx = g.get rbx := by
    rw [gprs_get_set_ne _ (by decide), hk6 rbx (by decide)]
    rfl
  have hbp : (g6.set rsp (Addr.add X.stack.base q)).get rbp = g.get rbp := by
    rw [gprs_get_set_ne _ (by decide), hk6 rbp (by decide)]
    rfl
  have ha7 := a6.push hX F (o := q) (v := Addr.add e (k0 + 365)) h6.frame.noalias (by omega)
  have hcu_eq : ((g.set rsp (Addr.add X.stack.base (q + 136))).set rdi ctx).get r15 = g.get r15 :=
    rfl
  have hax_eq : ((g.set rsp (Addr.add X.stack.base (q + 136))).set rdi ctx).get rax = g.get rax :=
    rfl
  have hcx_eq : ((g.set rsp (Addr.add X.stack.base (q + 136))).set rdi ctx).get rcx = g.get rcx :=
    rfl
  rw [hcu_eq, hax_eq, hcx_eq] at ha7
  exact ⟨_, _, h7, ha7, hdi, hr13', hbx, hbp⟩

/-- Restore the low 64 bits of `xmm(n-1) .. xmm0` from the stack. -/
theorem lazy_restore_xmms {s0 : State} (hX : ActOk prof.feat X)
    (C : LazyCodeP (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k0) :
    ∀ (n : Nat) (hn : n ≤ 16) (st0 : State) (g0 : Gprs) (v0 : VecRegs) (cf0 zf0 : Bool),
      (∀ y : Fin 16, n ≤ y.val → (v0.zmm (xmmOf y.val)).setWidth 64 = xmmLo s0 y) →
      Run X st0 ⟨Addr.add e (k0 + 365 + 6 * (16 - n)), g0, mem, v0, cf0, zf0⟩ (q + 136 - 8 * n)
        (savedXmms s0 n hn ++ vs) →
      ExecReach prof st0 (fun s' => ∃ g' vec' cf' zf',
        Run X s' ⟨Addr.add e (k0 + 461), g', mem, vec', cf', zf'⟩ (q + 136) vs ∧
        (∀ y : Fin 16, (vec'.zmm (xmmOf y.val)).setWidth 64 = xmmLo s0 y) ∧
        Keep [rax, rsp] g0 g') := by
  intro n
  induction n with
  | zero =>
    intro _ st0 g0 v0 cf0 zf0 hv h0
    rw [show k0 + 365 + 6 * (16 - 0) = k0 + 461 by omega, show q + 136 - 8 * 0 = q + 136 by omega] at h0
    exact ExecReach.refl ⟨g0, v0, cf0, zf0, h0, fun y => hv y (Nat.zero_le _), fun _ _ => rfl⟩
  | succ k ih =>
    intro hk st0 g0 v0 cf0 zf0 hv h0
    let x : Fin 16 := ⟨k, hk⟩
    have hx : x.val = k := rfl
    have hsp : q + 136 - 8 * k = (q + 136 - 8 * (k + 1)) + 8 := by omega
    have hip1 : k0 + 365 + 6 * (16 - (k + 1)) = k0 + 365 + 6 * (15 - x.val) := by rw [hx]; omega
    rw [hip1] at h0
    have t1 := Run.pop hX h0 rax (k0 + 365 + 6 * (15 - x.val) + 1) (C.popX x) (hk := rfl)
    refine ExecReach.trans (ExecReach.of_steps t1) ?_
    intro s1 h1
    rw [← hsp] at h1
    have t2 := K.movqXmmFromGpr h1.is x rax (k0 + 365 + 6 * (16 - k)) (h1.code (C.setX x))
      (by rw [hx]; omega)
    refine ExecReach.trans (ExecReach.of_steps (Run.reg h1 t2 rfl)) ?_
    intro s2 h2
    have hax : ((g0.set rsp (Addr.add X.stack.base (q + 136 - 8 * k))).set rax (xmmLo s0 x)).get rax =
        xmmLo s0 x :=
      gprs_get_set_self _ _ _
    rw [hax] at h2
    refine (ih (Nat.le_of_lt hk) s2 _ _ _ _ (fun y hy => ?_) h2).mono ?_
    · rcases Nat.eq_or_lt_of_le hy with heq | hlt
      · have hyx : y = x := Fin.ext heq.symm
        subst hyx
        exact vecSetXmmLo_self v0 x (xmmLo s0 x)
      · have hne : y ≠ x := fun e => by rw [e, hx] at hlt; omega
        rw [vecSetXmmLo_ne v0 hne]
        exact hv y hlt
    · rintro s' ⟨g', vec', cf', zf', hr, hv', hk'⟩
      refine ⟨g', vec', cf', zf', hr, hv', fun r hr0 => ?_⟩
      rw [hk' r hr0]
      have hr1 : r ≠ rax := fun e => hr0 (by simp [e])
      have hr2 : r ≠ rsp := fun e => hr0 (by simp [e])
      rw [gprs_get_set_ne _ (Ne.symm hr1), gprs_get_set_ne _ (Ne.symm hr2)]

theorem lazy_reload {s0 : State} (hX : ActOk prof.feat X)
    (hR : X86SpanPerm prof.feat X.s0 ⟨ctx, 0x918⟩ .read)
    (hKeep : ∀ off n, off + n ≤ 0x918 → ∀ i, i < n → ¬ X.W (Addr.add (Addr.add ctx off) i))
    (C : LazyCodeP (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k0)
    {cu : BitVec 64} {ec : BitVec 32}
    (hcu : rd64 X.s0.proc.mm.mem (Addr.add ctx 0x58) = cu)
    (hec : rd32 X.s0.proc.mm.mem (Addr.add ctx 0x60) = ec)
    (h13 : g.get r13 = ctx)
    (h : Run X st ⟨Addr.add e (k0 + 365), g, mem, vec, cf, zf⟩ (q + 8)
      (savedXmms s0 16 (by decide) ++ vs)) :
    ExecReach prof st (fun s' => ∃ g' vec',
      Run X s' ⟨Addr.add e (k0 + 471), g', mem, vec', false, ec &&& ec == 0⟩ (q + 136) vs ∧
      (∀ y : Fin 16, (vec'.zmm (xmmOf y.val)).setWidth 64 = xmmLo s0 y) ∧
      g'.get r15 = cu ∧ g'.get r13 = ctx ∧ g'.get rbx = g.get rbx ∧ g'.get rbp = g.get rbp) := by
  have hstart : Run X st ⟨Addr.add e (k0 + 365 + 6 * (16 - 16)), g, mem, vec, cf, zf⟩
      (q + 136 - 8 * 16) (savedXmms s0 16 (by decide) ++ vs) := by
    simpa using h
  refine ExecReach.trans (lazy_restore_xmms hX C 16 (by decide) st g vec cf zf
    (fun y hy => absurd y.isLt (by omega)) hstart) ?_
  rintro s1 ⟨g1, vec1, cf1, zf1, h1, hv1, hk1⟩
  have h13' : g1.get r13 = ctx := (hk1 r13 (by decide)).trans h13
  have hbx' : g1.get rbx = g.get rbx := hk1 rbx (by decide)
  have hbp' : g1.get rbp = g.get rbp := hk1 rbp (by decide)
  have hsteps : ExecSteps prof 3 s1 (fun s' =>
      Run X s' ⟨Addr.add e (k0 + 471), (g1.set r15 cu).set rax (ec.setWidth 64),
        mem, vec1, false, ec &&& ec == 0⟩ (q + 136) vs) := by
    kstep (Run.load64 h1 r15 r13 0x58 (k0 + 465) ⟨ctx, 0x918⟩ 0x58 cu C.ldCu hR
      (show 0x58 + 8 ≤ 0x918 by decide) (ea_base h13' sext_i32_0x58)
      ((h1.kept64 (hKeep 0x58 8 (by decide))).trans hcu)) => s2 h2
    kstep (Run.load32 h2 rax r13 0x60 (k0 + 469) ⟨ctx, 0x918⟩ 0x60 ec C.ldExit hR
      (show 0x60 + 4 ≤ 0x918 by decide) (ea_base h13' sext_i32_0x60)
      ((h2.kept32 (hKeep 0x60 4 (by decide))).trans hec)) => s3 h3
    have t3 := K.test32rr h3.is rax rax (k0 + 471) (h3.code C.tstExit)
    refine (Run.reg h3 t3 rfl).mono ?_
    intro s4 h4
    kit_norm at h4
    simp only [zext_trunc32] at h4
    kit_norm_goal
    exact h4
  refine (ExecReach.of_steps hsteps).mono ?_
  intro s4 h4
  refine ⟨_, vec1, h4, hv1, ?_, ?_, ?_, ?_⟩
  · rw [gprs_get_set_ne _ (by decide), gprs_get_set_self]
  · rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide)]; exact h13'
  · rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide)]; exact hbx'
  · rw [gprs_get_set_ne _ (by decide), gprs_get_set_ne _ (by decide)]; exact hbp'

theorem lazy_fail_tail {s0 : State} (hX : ActOk prof.feat X)
    (C : LazyCodeP (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k0)
    (D : LExtCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k0)
    (hk : KeptRegs s0 g)
    (hin : q + 240 ≤ X.stack.len)
    (hretK : ∀ i, i < 8 → ¬ X.W (Addr.add (Addr.add X.stack.base (q + 232)) i))
    (hcan : Addr.canonical prof.feat.la57
      (rd64 X.s0.proc.mm.mem (Addr.add X.stack.base (q + 232))) = true)
    (h : Run X st ⟨Addr.add e (k0 + 517), g, mem, vec, cf, zf⟩ (q + 136) (savedRegs s0)) :
    ExecSteps prof 15 st (fun s' => ∃ cf' zf',
      Is X.s0.cpu.pkru X.s0.cpu.rflags.df s'
        ⟨rd64 X.s0.proc.mm.mem (Addr.add X.stack.base (q + 232)),
          (s0.cpu.gpr.set rax 0).set rsp (Addr.add X.stack.base (q + 240)),
          mem, vec, cf', zf'⟩ ∧
      MemFrame X.W X.s0.proc.mm.mem mem) := by
  obtain ⟨hbx, hbp, h15⟩ := hk
  unfold savedRegs at h
  kstep (Run.pop hX h r9 (k0 + 519) C.fpopR9) => s1 h1
  kstep (Run.pop hX h1 r8 (k0 + 521) C.fpopR8) => s2 h2
  kstep (Run.pop hX h2 rdi (k0 + 522) C.fpopRdi) => s3 h3
  kstep (Run.pop hX h3 rsi (k0 + 523) C.fpopRsi) => s4 h4
  kstep (Run.pop hX h4 rdx (k0 + 524) C.fpopRdx) => s5 h5
  kstep (Run.pop hX h5 rcx (k0 + 525) C.fpopRcx) => s6 h6
  kstep (Run.pop hX h6 rax (k0 + 526) C.fpopRax) => s7 h7
  kreg h7 (K.jmp32 h7.is (-353) (k0 + 531) (k0 + 178) (h7.code C.fjmp)
    (tgt_rel _ k0 531 178 _ (by decide +kernel)) (D.fpop14.canon (by decide +kernel)) (by omega)) => s8 h8
  kstep (Run.pop hX h8 r14 (k0 + 180) D.fpop14) => s9 h9
  kstep (Run.pop hX h9 r13 (k0 + 182) D.fpop13) => s10 h10
  kstep (Run.pop hX h10 r12 (k0 + 184) D.fpop12) => s11 h11
  kstep (Run.pop hX h11 r10 (k0 + 186) D.fpop10) => s12 h12
  kstep (Run.pop hX h12 r11 (k0 + 188) D.fpop11) => s13 h13
  kreg h13 (K.xor32rr h13.is rax rax (k0 + 190) (h13.code D.fxor)) => s14 h14
  rw [xor_self_zext] at h14
  refine (Run.ret hX h14 D.fret hin hretK hcan).mono ?_
  rintro s15 ⟨h15', hf⟩
  refine ⟨_, _, h15'.congr_g ?_, hf⟩
  apply gprs_ext
  intro r
  rcases r with ⟨r, hlt⟩
  match r, hlt with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
    first | rfl | exact hbx | exact hbp | exact h15
  | n + 16, hlt => omega

theorem lazy_retry_tail {s0 : State} {lower : Bool} (hX : ActOk prof.feat X)
    (C : LazyCodeP (fun k bs => CodeK prof.feat X (Addr.add e k) bs) (loadExtOff lower))
    (hk : KeptRegs s0 g)
    (htop : Addr.canonical prof.feat.la57 (Addr.add e 0) = true)
    (hsp : s0.cpu.gpr.get rsp = Addr.add X.stack.base (q + 232))
    (h : Run X st ⟨Addr.add e (loadExtOff lower + 493), g, mem, vec, cf, zf⟩ (q + 136)
      (savedRegs s0)) :
    ExecSteps prof 13 st (fun s' =>
      Run X s' ⟨Addr.add e 0, s0.cpu.gpr, mem, vec, cf, zf⟩ (q + 232) []) := by
  obtain ⟨hbx, hbp, h15⟩ := hk
  unfold savedRegs at h
  kstep (Run.pop hX h r9 (loadExtOff lower + 495) C.popR9) => s1 h1
  kstep (Run.pop hX h1 r8 (loadExtOff lower + 497) C.popR8) => s2 h2
  kstep (Run.pop hX h2 rdi (loadExtOff lower + 498) C.popRdi) => s3 h3
  kstep (Run.pop hX h3 rsi (loadExtOff lower + 499) C.popRsi) => s4 h4
  kstep (Run.pop hX h4 rdx (loadExtOff lower + 500) C.popRdx) => s5 h5
  kstep (Run.pop hX h5 rcx (loadExtOff lower + 501) C.popRcx) => s6 h6
  kstep (Run.pop hX h6 rax (loadExtOff lower + 502) C.popRax) => s7 h7
  kstep (Run.pop hX h7 r14 (loadExtOff lower + 504) C.popR14) => s8 h8
  kstep (Run.pop hX h8 r13 (loadExtOff lower + 506) C.popR13) => s9 h9
  kstep (Run.pop hX h9 r12 (loadExtOff lower + 508) C.popR12) => s10 h10
  kstep (Run.pop hX h10 r10 (loadExtOff lower + 510) C.popR10) => s11 h11
  kstep (Run.pop hX h11 r11 (loadExtOff lower + 512) C.popR11) => s12 h12
  have hjmp : Addr.add e (loadExtOff lower + 517) +
      (Int32.ofInt (-(Int.ofNat (loadExtOff lower + 517)))).toBitVec.signExtend 64 =
      Addr.add e 0 := by
    cases lower <;> exact tgt_abs _ _ 0 _ (by decide +kernel)
  have h13 := K.jmp32 h12.is (Int32.ofInt (-(Int.ofNat (loadExtOff lower + 517))))
    (loadExtOff lower + 517) 0 (h12.code C.jmpTop) hjmp htop (by omega)
  refine (Run.reg h12 h13 rfl).mono ?_
  intro s13 h13
  refine h13.congr_g ?_
  apply gprs_ext
  intro r
  rcases r with ⟨r, hlt⟩
  match r, hlt with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
    first | rfl | exact hbx | exact hbp | exact h15 | exact hsp.symm
  | n + 16, hlt => omega

end LazyBlock

#trjitt_verify_axioms lazy_saves
#trjitt_verify_axioms lazy_args
#trjitt_verify_axioms lazy_save_xmms
#trjitt_verify_axioms lazy_restore_xmms
#trjitt_verify_axioms lazy_reload
#trjitt_verify_axioms lazy_fail_tail
#trjitt_verify_axioms lazy_retry_tail

section LazyHost

variable {prof : Profile} {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {L : HostLayout}
  {m : GuestMem} {s s1 t : State} {off q width top refOff : Nat} {vaddr : UInt64}
  {buf : ByteArray} {disp : Int32} {bRef : Trjitt.Tactics.FrameSpec.CodeBuf}

/-- With a null trampoline a lazy-read miss returns `0` without calling the host. -/
theorem lazy_null {P : HostLayout → GuestMem → Prop} [X64HostOracle.ReadableTable P]
    (hE : Entry prof.feat env s (lo + 40) width)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = vaddr.toBitVec)
    (hC : LoadHelperCode (InsnAt prof.feat s env off) ver.lowerRodataVaddr)
    (hK : LazyCodeP (InsnAt prof.feat s env off) (loadExtOff ver.lowerRodataVaddr))
    (hm : GuestMapped ver prof.feat env L m s P)
    (hneed : LoadNeedsHost L m vaddr width)
    (htr : gated (s.cpu.gpr.get r15) (env.tramp s.proc.mm.mem) = 0) :
    ExecReach prof s (Exit env (lo + 40) s 0) := by
  have henv := hE.env
  have htop := hE.top
  have C := hC.imp (codeK_of_insnAt (hi := lo + 40) henv (by omega))
  have K' := hK.imp (codeK_of_insnAt (hi := lo + 40) henv (by omega))
  have F := extFrame_of_entry hE hm
  refine ExecReach.trans (load_to_lazy hE hrip hrax hC hK hm hneed) ?_
  rintro s1 ⟨_, _, _, _, _, m1, c1, z1, h1⟩
  refine ExecReach.trans (lazy_head F K' (tr := env.tramp s.proc.mm.mem) rfl h1) ?_
  intro s2 h2
  have he : gated (((s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 32))).set r11 env.ctx).get r15)
      (env.tramp s.proc.mm.mem) = 0 := htr
  have hj := K.jcc32_taken h2.is .e (-42)
    (loadExtOff ver.lowerRodataVaddr + 220) (loadExtOff ver.lowerRodataVaddr + 178)
    (h2.code K'.jeNull) rfl (cc_e_t (by rw [he]; decide))
    (tgt_rel _ (loadExtOff ver.lowerRodataVaddr) 220 178 _ (by decide +kernel))
    (C.ext.fpop14.canon (by decide +kernel)) (by omega)
  refine ExecReach.trans (ExecReach.of_steps (Run.reg h2 hj rfl)) ?_
  intro s3 h3
  exact (lext_fail F C.ext h3).mono fun s' hs => exit_of_extExit hs

theorem lazy_reach {P : HostLayout → GuestMem → Prop} [X64HostOracle.ReadableTable P] {lo hi : Nat} (hlo : hi = lo + 40)
    (hE : Entry prof.feat env s hi width)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = vaddr.toBitVec)
    (hC : LoadHelperCode (InsnAt prof.feat s env off) ver.lowerRodataVaddr)
    (hK : LazyCodeP (InsnAt prof.feat s env off) (loadExtOff ver.lowerRodataVaddr))
    (hm : GuestMapped ver prof.feat env L m s P)
    (hneed : LoadNeedsHost L m vaddr width)
    (hne : env.tramp s.proc.mm.mem ≠ 0)
    (hcu : ¬ (s.cpu.gpr.get r15).toInt < 0) :
    ExecReach prof s (fun s1 => ∃ g mem cf zf,
      Run ⟨s, StackBelow env hi, env.stack⟩ s1
        ⟨Addr.add (Addr.add env.code.base off) (loadExtOff ver.lowerRodataVaddr + 220),
          g, mem, s.cpu.vec, cf, zf⟩ lo
        [s.cpu.gpr.get r14, s.cpu.gpr.get r13, s.cpu.gpr.get r12, s.cpu.gpr.get r10,
          s.cpu.gpr.get r11] ∧
      g.get r13 = env.ctx ∧ g.get r14 = env.tramp s.proc.mm.mem ∧
      ∀ r, r ∉ [rsp, r10, r11, r12, r13, r14] → g.get r = s.cpu.gpr.get r) := by
  subst hlo
  have henv := hE.env
  have htop := hE.top
  have F0 := extFrame_of_entry hE hm
  have K0 := hK.imp (codeK_of_insnAt (hi := lo + 40) henv (by omega))
  refine ExecReach.trans (load_to_lazy hE hrip hrax hC hK hm hneed) ?_
  rintro s1 ⟨_, _, _, _, _, m1, c1, z1, h1⟩
  refine ExecReach.trans (lazy_head F0 K0 (tr := env.tramp s.proc.mm.mem)
    rfl h1) ?_
  intro s2 h2
  have hgate : gated (((s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 32))).set r11 env.ctx).get r15)
      (env.tramp s.proc.mm.mem) = env.tramp s.proc.mm.mem := ite_eq_right hcu
  rw [hgate] at h2
  refine (ExecReach.of_steps (Run.reg h2 (K.jcc32_fall h2.is .e (-42)
    (loadExtOff ver.lowerRodataVaddr + 220)
    (h2.code K0.jeNull) rfl (cc_e_f (and_self_ne hne)) (by omega)) rfl)).mono ?_
  intro s3 h3
  refine ⟨_, _, _, _, h3, rfl, rfl, ?_⟩
  dsimp only [searchRegs]
  kit_keep

theorem lazy_enter {P : HostLayout → GuestMem → Prop} [X64HostOracle.ReadableTable P]
    (hE : Entry prof.feat env s (q + 232) width)
    (hR : CallbackReady prof.feat env (q + 232) top s)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = vaddr.toBitVec)
    (hC : LoadHelperCode (InsnAt prof.feat s env off) ver.lowerRodataVaddr)
    (hK : LazyCodeP (InsnAt prof.feat s env off) (loadExtOff ver.lowerRodataVaddr))
    (hm : GuestMapped ver prof.feat env L m s P)
    (hneed : LoadNeedsHost L m vaddr width)
    (hcu : ¬ (s.cpu.gpr.get r15).toInt < 0) :
    ExecReach prof s (fun s1 => ∃ g mem cf zf,
      Run ⟨s, CallbackW env (q + 232), env.stack⟩ s1
        ⟨env.tramp s.proc.mm.mem, g, mem, s.cpu.vec, cf, zf⟩ q
        (lazyCalleeWords s (Addr.add (Addr.add env.code.base off)
          (loadExtOff ver.lowerRodataVaddr + 365))) ∧
      LoadCtxArgs env.ctx mem (s.cpu.gpr.get r15) (s.cpu.gpr.get rax)
        ((s.cpu.gpr.get rcx).setWidth 32) ∧
      g.get rdi = env.ctx ∧ g.get r13 = env.ctx ∧ g.get rbx = s.cpu.gpr.get rbx ∧
      g.get rbp = s.cpu.gpr.get rbp) := by
  have henv := hE.env
  have htop := hE.top
  have hX : ActOk prof.feat ⟨s, CallbackW env (q + 232), env.stack⟩ :=
    ⟨henv.stack_canon, henv.stack_read, henv.stack_write⟩
  have K1 : LazyCodeP (fun k bs => CodeK prof.feat ⟨s, CallbackW env (q + 232), env.stack⟩
      (Addr.add (Addr.add env.code.base off) k) bs) (loadExtOff ver.lowerRodataVaddr) :=
    hK.imp (fun k bs h => ⟨h.1, fun i hi => by
      rw [addr_add_add, addr_add_add]
      exact callbackW_code henv (by omega) (by have := h.2; omega)⟩)
  have hctxN : ∀ i, i ≤ 0x918 → (Addr.add env.ctx i).toNat = env.ctx.toNat + i := fun i hi =>
    span_add_toNat (sp := env.ctxSpan) henv.ctx_canon hi
  have F : CtxFrame prof.feat ⟨s, CallbackW env (q + 232), env.stack⟩ env.ctx :=
    { canon := henv.ctx_canon
      write := henv.ctx_write
      apart := henv.ctx_stack
      lowW := fun i h1 h2 => Or.inr (Or.inl (by rw [hctxN i (by omega)]; omega))
      highW := fun i h1 h2 => Or.inr (Or.inr (by rw [hctxN i (by omega)]; omega)) }
  have hW : ∀ o, q ≤ o → o + 8 ≤ q + 192 → ∀ i, i < 8 →
      CallbackW env (q + 232) (Addr.add (Addr.add env.stack.base o) i) := fun o _ h2 i hi =>
    Or.inl (stackBelow_push henv (hi := q + 232) (by omega) (by omega) i hi)
  refine ExecReach.trans (lazy_reach (lo := q + 192) (by omega) hE hrip hrax hC hK hm hneed
    hR.tramp.ne hcu) ?_
  rintro s3 ⟨g, m3, c3, z3, h3, g13, g14, gk⟩
  have h3 := h3.mono (X' := ⟨s, CallbackW env (q + 232), env.stack⟩) rfl rfl
    (fun a ha => Or.inl ha)
  refine (lazy_block (s0 := s) hX F K1 hW g13 (by rw [g14]; exact hR.tramp.canon) h3).mono ?_
  rintro s6 ⟨g6, m6, h6, a6, e1, e2, e3, e4⟩
  rw [g14, gk r9 (by decide), gk r8 (by decide), gk rdi (by decide), gk rsi (by decide),
    gk rdx (by decide), gk rcx (by decide), gk rax (by decide)] at h6
  rw [gk r15 (by decide), gk rax (by decide), gk rcx (by decide)] at a6
  exact ⟨g6, m6, _, _, h6, a6, e1, e2.trans g13, e3.trans (gk rbx (by decide)),
    e4.trans (gk rbp (by decide))⟩

/-- **The callback block up to the call.** A load that needs the host reaches the trampoline in
    a `LoadFaultEntry` state (`fault_kind = 1`) with all 16 `xmm` low qwords saved on the stack. -/
theorem lazy_to_callee {P : HostLayout → GuestMem → Prop} [X64HostOracle.ReadableTable P]
    (hE : Entry prof.feat env s (q + 232) width)
    (hR : CallbackReady prof.feat env (q + 232) top s)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = vaddr.toBitVec)
    (hC : LoadHelperCode (InsnAt prof.feat s env off) ver.lowerRodataVaddr)
    (hK : LazyCodeP (InsnAt prof.feat s env off) (loadExtOff ver.lowerRodataVaddr))
    (hm : GuestMapped ver prof.feat env L m s P)
    (hneed : LoadNeedsHost L m vaddr width)
    (hcu : ¬ (s.cpu.gpr.get r15).toInt < 0) :
    ExecReach prof s (fun s1 =>
      LoadFaultEntry ver prof.feat env L m vaddr width (s.cpu.gpr.get r15) s1 P ∧
      AtCallback env s1 ∧
      LazyAtCallee env q
        (Addr.add (Addr.add env.code.base off) (loadExtOff ver.lowerRodataVaddr + 365)) s s1) := by
  have henv := hE.env
  have htop := hE.top
  have hcs := henv.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  dsimp only at hcs
  refine (lazy_enter hE hR hrip hrax hC hK hm hneed hcu).mono ?_
  rintro s6 ⟨g6, m6, c6, z6, h6, a6, gdi, g13, gbx, gbp⟩
  have eg : s6.cpu.gpr = g6 := h6.is.gpr
  have em : s6.proc.mm.mem = m6 := h6.is.mem
  have er : s6.cpu.rip = env.tramp s.proc.mm.mem := h6.is.rip
  have hf : MemFrame (CallbackW env (q + 232)) s.proc.mm.mem s6.proc.mm.mem := by
    rw [em]; exact h6.frame
  have hpk6 : s6.cpu.pkru = s.cpu.pkru := h6.is.pkru
  have henv6 := MemFrame.envOk henv hf hpk6
  have hspN : (Addr.add env.stack.base q).toNat = env.stack.base.toNat + q :=
    span_add_toNat henv.stack_canon (by omega)
  have hrsp : s6.cpu.gpr.get rsp = Addr.add env.stack.base q := by rw [eg]; exact h6.sp
  have hrsp' : s6.cpu.gpr.rsp = Addr.add env.stack.base q := hrsp
  have hdi : s6.cpu.gpr.rdi = env.ctx := by rw [eg]; exact gdi
  have hmap : ∀ a, MappedBytes env L m a → ¬ CallbackW env (q + 232) a := by
    intro a ha hw
    obtain ⟨g1, g2, g3⟩ := mappedBytes_not_scratch hm henv ha
    unfold CallbackW StackBelow at hw
    omega
  have hm6 := hm.frame henv hpk6 hf.check (fun a ha => hf.read a (hmap a ha))
  have htr : env.tramp s6.proc.mm.mem = env.tramp s.proc.mm.mem :=
    field64_frame (L := L) (m := m) henv (fun a ha => hf.read a (hmap a ha)) 0xB0 (by decide)
  rw [← em] at a6
  have halign := hR.align
  have hwlt := hE.wlt
  have hfe : LoadFaultEntry ver prof.feat env L m vaddr width (s.cpu.gpr.get r15) s6 P :=
    { abi := ⟨hdi, by rw [hrsp', hspN]; omega, by rw [hrsp', hspN]; omega,
        h6.is.df.trans hE.df⟩
      env_ok := henv6
      kind := a6.kind
      fvaddr := a6.vaddr.trans hrax
      flen := by
        refine a6.len.trans ?_
        rw [hE.rcx]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      width_pos := hE.wpos
      width_lt := hwlt
      exit0 := a6.exit0
      cu := a6.cu
      mapped := hm6
      missed := fun h => not_loadNeedsHost_of_loadHit h hneed }
  refine ⟨hfe, ⟨hdi, er.trans htr.symm, by rw [er]; exact hR.tramp.out⟩, ?_⟩
  exact
    { pkru := hpk6
      shstk := h6.is.shstk
      rsp := hrsp
      r13 := by rw [eg]; exact g13
      rbx := by rw [eg]; exact gbx
      rbp := by rw [eg]; exact gbp
      words := by rw [em]; exact h6.words
      frame := hf
      tramp := htr }

theorem lazy_callee_back (hE : Entry prof.feat env s (q + 232) width) {ret : Addr}
    (hA : LazyAtCallee env q ret s s1) (hV : SysVReturn prof.feat env s1 t)
    (henv : EnvOk prof.feat env t) (W : Addr → Prop) :
    Run ⟨t, W, env.stack⟩ t
      ⟨ret, t.cpu.gpr, t.proc.mm.mem, t.cpu.vec, t.cpu.rflags.cf, t.cpu.rflags.zf⟩ (q + 8)
      (savedXmms s 16 (by decide) ++ savedRegs s) := by
  have htop := hE.top
  have hrsp : s1.cpu.gpr.rsp = Addr.add env.stack.base q := hA.rsp
  have hspN : (Addr.add env.stack.base q).toNat = env.stack.base.toNat + q :=
    span_add_toNat henv.stack_canon (by omega)
  have hlen : (savedXmms s 16 (by decide) ++ savedRegs s).length = 28 := by
    rw [List.length_append, savedXmms_length]; rfl
  have hclen := lazyCalleeWords_length s ret
  refine Run.resume hV.tf hV.ac (hV.shstk.trans hA.shstk) henv.noalias ?_ ?_
    (by rw [hlen]; omega) ?_
  · rw [hV.rip, hrsp]
    exact hA.words 0 (by rw [hclen]; decide)
  · show t.cpu.gpr.rsp = _
    rw [hV.rsp, hrsp]
    simp only [Addr.add, BitVec.add_assoc]
    congr 1
    exact (BitVec.ofNat_add q 8).symm
  · intro i hi
    rw [hlen] at hi
    refine Eq.trans ?_ (hA.words (i + 1) (by rw [hclen]; omega))
    rw [show q + 8 * (i + 1) = q + 8 + 8 * i by omega]
    refine rd64_congr fun j hj => ?_
    rw [addr_add_add]
    have hn := span_add_toNat henv.stack_canon (i := q + 8 + 8 * i + j) (by omega)
    exact hV.frames _ (by rw [hrsp, hspN, hn]; omega) (by rw [hn]; omega)

theorem lazy_callee_kept {ret : Addr} (hA : LazyAtCallee env q ret s s1)
    (hV : SysVReturn prof.feat env s1 t) :
    t.cpu.gpr.get r13 = env.ctx ∧ t.cpu.gpr.get rbx = s.cpu.gpr.get rbx ∧
      t.cpu.gpr.get rbp = s.cpu.gpr.get rbp :=
  ⟨hV.r13.trans hA.r13, hV.rbx.trans hA.rbx, hV.rbp.trans hA.rbp⟩

theorem lazy_callee_frames (hE : Entry prof.feat env s (q + 232) width) {ret : Addr}
    (hA : LazyAtCallee env q ret s s1) (hV : SysVReturn prof.feat env s1 t) :
    SpanKept env.code s.proc.mm.mem t.proc.mm.mem ∧
    ∀ a : Addr, env.stack.base.toNat + (q + 232) ≤ a.toNat →
      a.toNat < env.stack.base.toNat + env.stack.len →
      t.proc.mm.mem.readByte a = s.proc.mm.mem.readByte a := by
  have henv := hE.env
  have htop := hE.top
  have hrsp : s1.cpu.gpr.rsp = Addr.add env.stack.base q := hA.rsp
  have hspN : (Addr.add env.stack.base q).toNat = env.stack.base.toNat + q :=
    span_add_toNat henv.stack_canon (by omega)
  refine ⟨fun i hi => ?_, fun a h1 h2 => ?_⟩
  · obtain ⟨k1, k2⟩ := hV.code i hi
    exact ⟨k1.trans (hA.frame.read _ (callbackW_code henv (by omega) hi)),
      fun f p c => (k2 f p c).trans (hA.frame.check f p c _)⟩
  · refine (hV.frames a (by rw [hrsp, hspN]; omega) h2).trans (hA.frame.read a ?_)
    have hcs := henv.ctx_stack
    unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
    dsimp only at hcs
    unfold CallbackW StackBelow
    omega

theorem lazy_after_reload
    (hload : CodeBuf.LoadedX64 prof.feat s env.code.base buf)
    (hlen : buf.size ≤ env.code.len)
    (hat : LoadHelperAt ver.lowerRodataVaddr buf off disp)
    (hE : Entry prof.feat env s (q + 232) width)
    (hA : LazyAtCallee env q
      (Addr.add (Addr.add env.code.base off) (loadExtOff ver.lowerRodataVaddr + 365)) s s1)
    (hV : SysVReturn prof.feat env s1 t) (henv : EnvOk prof.feat env t)
    (hcu : env.cu t.proc.mm.mem = s.cpu.gpr.get r15) :
    ExecReach prof t (fun s' => ∃ g' vec',
      Run ⟨t, StackBelow env (q + 136), env.stack⟩ s'
        ⟨Addr.add (Addr.add env.code.base off) (loadExtOff ver.lowerRodataVaddr + 471),
          g', t.proc.mm.mem, vec', false,
          env.exitCode t.proc.mm.mem &&& env.exitCode t.proc.mm.mem == 0⟩ (q + 136)
        (savedRegs s) ∧
      (∀ y : Fin 16, (vec'.zmm (xmmOf y.val)).setWidth 64 = xmmLo s y) ∧
      KeptRegs s g' ∧ g'.get r13 = env.ctx) := by
  have htop := hE.top
  obtain ⟨h13, hbx, hbp⟩ := lazy_callee_kept hA hV
  have hpk : t.cpu.pkru = s.cpu.pkru := hV.pkru.trans hA.pkru
  have hloadt := loaded_kept hload hlen hpk (lazy_callee_frames hE hA hV).1
  have C := (lazyCode_of_at hloadt hlen hat).imp
    (codeK_of_insnAt (hi := q + 136) henv (by omega))
  have hX : ActOk prof.feat ⟨t, StackBelow env (q + 136), env.stack⟩ :=
    ⟨henv.stack_canon, henv.stack_read, henv.stack_write⟩
  refine (lazy_reload (s0 := s) (ctx := env.ctx) hX henv.ctx_read (fun o n hn =>
    stackBelow_other henv (sp := env.ctxSpan) henv.ctx_canon henv.ctx_stack (by omega) hn) C
    hcu rfl h13 (lazy_callee_back hE hA hV henv _)).mono ?_
  rintro s7 ⟨g7, vec7, h7, hv7, h15, h13', hbx', hbp'⟩
  exact ⟨g7, vec7, h7, hv7, ⟨hbx'.trans hbx, hbp'.trans hbp, h15⟩, h13'⟩

/-- **A refused load fault.** When the host reports a non-zero exit code, the load helper returns
    `0` with every general register (except `rax`, `rsp`) and ALL 16 `xmm` low qwords restored. -/
theorem lazy_failed
    (hload : CodeBuf.LoadedX64 prof.feat s env.code.base buf)
    (hlen : buf.size ≤ env.code.len)
    (hat : LoadHelperAt ver.lowerRodataVaddr buf off disp)
    (hE : Entry prof.feat env s (q + 232) width)
    (hA : LazyAtCallee env q
      (Addr.add (Addr.add env.code.base off) (loadExtOff ver.lowerRodataVaddr + 365)) s s1)
    (hV : SysVReturn prof.feat env s1 t) (henv : EnvOk prof.feat env t)
    (hcu : env.cu t.proc.mm.mem = s.cpu.gpr.get r15)
    (hregs : RegsKept env s.proc.mm.mem t.proc.mm.mem)
    (hec : env.exitCode t.proc.mm.mem ≠ 0) :
    ExecReach prof t (fun s' => Returned prof.feat env (q + 232) top s 0 s' ∧
      (∀ x : Fin 16, xmmLo s' x = xmmLo s x) ∧
      s'.cpu.pkru = t.cpu.pkru ∧
      MemFrame (StackBelow env (q + 136)) t.proc.mm.mem s'.proc.mm.mem) := by
  have htop := hE.top
  obtain ⟨hcode, hfr⟩ := lazy_callee_frames hE hA hV
  have hpk : t.cpu.pkru = s.cpu.pkru := hV.pkru.trans hA.pkru
  have hloadt := loaded_kept hload hlen hpk hcode
  have C := (lazyCode_of_at hloadt hlen hat).imp
    (codeK_of_insnAt (hi := q + 136) henv (by omega))
  have D := (loadHelperCode_of_at hloadt hlen hat).ext.imp
    (codeK_of_insnAt (hi := q + 136) henv (by omega))
  have hX : ActOk prof.feat ⟨t, StackBelow env (q + 136), env.stack⟩ :=
    ⟨henv.stack_canon, henv.stack_read, henv.stack_write⟩
  have hret : rd64 t.proc.mm.mem (Addr.add env.stack.base (q + 232)) =
      rd64 s.proc.mm.mem (Addr.add env.stack.base (q + 232)) := rd64_congr fun j hj => by
    rw [addr_add_add]
    have hn := span_add_toNat henv.stack_canon (i := q + 232 + j) (by omega)
    exact hfr _ (by rw [hn]; omega) (by rw [hn]; omega)
  refine ExecReach.trans (lazy_after_reload hload hlen hat hE hA hV henv hcu) ?_
  rintro s7 ⟨g7, vec7, h7, hv7, hk7, _⟩
  have hz : (env.exitCode t.proc.mm.mem &&& env.exitCode t.proc.mm.mem == 0) = false := by
    rw [BitVec.and_self]; exact beq_eq_false_iff_ne.mpr hec
  have hj := K.jcc32_taken h7.is .ne 40
    (loadExtOff ver.lowerRodataVaddr + 477) (loadExtOff ver.lowerRodataVaddr + 517)
    (h7.code C.jneFail) rfl (cc_ne_t hz)
    (tgt_fwd _ _ 40 _ (by decide +kernel)) (C.fpopR9.canon (by decide +kernel)) (by omega)
  refine ExecReach.trans (ExecReach.of_steps (Run.reg h7 hj rfl)) ?_
  intro s8 h8
  refine (ExecReach.of_steps (lazy_fail_tail hX C D hk7 (by show q + 240 ≤ env.stack.len; omega)
    (stackBelow_above henv (by omega) (by omega))
    (by show Addr.canonical _ (rd64 t.proc.mm.mem _) = true; rw [hret]; exact hE.ret) h8)).mono ?_
  rintro s9 ⟨_, _, h9, hf9⟩
  have hf : MemFrame (StackBelow env (q + 136)) t.proc.mm.mem s9.proc.mm.mem := by
    rw [h9.mem]; exact hf9
  have hxmms : ∀ x : Fin 16, xmmLo s9 x = xmmLo s x := fun x => by
    unfold xmmLo; rw [h9.vec]; exact hv7 x
  refine ⟨?_, hxmms, h9.pkru, hf⟩
  exact
    { rip := h9.rip.trans hret
      rax := by rw [h9.gpr]; rfl
      rsp := by rw [h9.gpr]; rfl
      keep := by rw [h9.gpr]; kit_keep
      xmm5 := hxmms 5
      xmm6 := hxmms 6
      tf := h9.tf
      ac := h9.ac
      df := h9.df.trans hV.df
      pkru := h9.pkru.trans hpk
      shstk := h9.shstk
      env_ok := MemFrame.envOk henv hf h9.pkru
      tramp := fun h => TrampOk.of_stackFrame henv
        (fun a ha => hf.read a (by unfold StackBelow; omega)) (hV.tramp (TrampOk.of_eq hA.tramp h))
      regs := hregs.trans (regsKept_of_stack henv fun a ha => hf.read a (by unfold StackBelow; omega))
      code := fun i hi => by
        have hn : ¬ StackBelow env (q + 136) (Addr.add env.code.base i) := fun h =>
          callbackW_code henv (hi := q + 136) (by omega) hi (Or.inl h)
        obtain ⟨k1, k2⟩ := hcode i hi
        exact ⟨(hf.read _ hn).trans k1, fun f p c => (hf.check f p c _).trans (k2 f p c)⟩
      frames := fun a h1 h2 _ => (hf.read a (by unfold StackBelow; omega)).trans (hfr a h1 h2) }

/-- **A served load fault.** When the host reports `exit_code = 0`, the helper refreshes the window
    tables and returns to byte `0` with every general register and ALL 16 `xmm` low qwords restored. -/
theorem lazy_served
    (hload : CodeBuf.LoadedX64 prof.feat s env.code.base buf)
    (hlen : buf.size ≤ env.code.len)
    (hat : LoadHelperAt ver.lowerRodataVaddr buf off disp)
    (hem : X64Proofs.EmittedAt bRef (X64CodeBuf.emitRet (X64EmitOps.emitX64InitRegionTables ver
      cfg bRef rdi X64EmitOps.frameOffRoWinTbl X64EmitOps.frameOffWrWinTbl rsi)) buf refOff)
    (hdisp : Addr.add env.code.base (off + (loadExtOff ver.lowerRodataVaddr + 493)) +
      disp.toBitVec.signExtend 64 = Addr.add env.code.base refOff)
    (hE : Entry prof.feat env s (q + 232) width)
    (hR : CallbackReady prof.feat env (q + 232) top s)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hA : LazyAtCallee env q
      (Addr.add (Addr.add env.code.base off) (loadExtOff ver.lowerRodataVaddr + 365)) s s1)
    (hV : SysVReturn prof.feat env s1 t) (henv : EnvOk prof.feat env t)
    (hcu : env.cu t.proc.mm.mem = s.cpu.gpr.get r15)
    (hec : env.exitCode t.proc.mm.mem = 0) :
    ExecReach prof t (fun s' => LazyResumed prof.feat env (q + 232) top s s' ∧
      s'.cpu.pkru = t.cpu.pkru ∧
      MemFrame (fun a => StackBelow env (q + 136) a ∨ TableBytes env top a)
        t.proc.mm.mem s'.proc.mm.mem ∧
      TablesHold ver cfg env top s'.proc.mm.mem) := by
  have htop := hE.top
  have hbelow := hR.below
  have hroom := hR.room
  obtain ⟨hcode, hfr⟩ := lazy_callee_frames hE hA hV
  have hpk : t.cpu.pkru = s.cpu.pkru := hV.pkru.trans hA.pkru
  have hloadt := loaded_kept hload hlen hpk hcode
  have hinsn := lazyCode_of_at hloadt hlen hat
  have C := hinsn.imp (codeK_of_insnAt (hi := q + 136) henv (by omega))
  have hX : ActOk prof.feat ⟨t, StackBelow env (q + 136), env.stack⟩ :=
    ⟨henv.stack_canon, henv.stack_read, henv.stack_write⟩
  have hsN : ∀ o, o ≤ env.stack.len →
      (Addr.add env.stack.base o).toNat = env.stack.base.toNat + o :=
    fun o ho => span_add_toNat henv.stack_canon ho
  have hslot : rd64 t.proc.mm.mem (Addr.add env.stack.base (q + 296)) =
      Addr.add env.stack.base top := by
    refine Eq.trans (rd64_congr fun j hj => ?_) hR.entryRsp
    rw [addr_add_add]
    have hn := hsN (q + 296 + j) (by omega)
    exact hfr _ (by rw [hn]; omega) (by rw [hn]; omega)
  have hrefL := refresh_lt hem
  let k0 := loadExtOff ver.lowerRodataVaddr
  refine ExecReach.trans (lazy_after_reload hload hlen hat hE hA hV henv hcu) ?_
  rintro s7 ⟨g7, vec7, h7, hv7, hk7, h13⟩
  have hz : (env.exitCode t.proc.mm.mem &&& env.exitCode t.proc.mm.mem == 0) = true := by
    rw [hec]; decide
  refine ExecReach.trans (ExecReach.of_steps (Run.reg h7 (K.jcc32_fall h7.is .ne 40 (k0 + 477)
    (h7.code C.jneFail) rfl (cc_ne_f hz) (by omega)) rfl)) ?_
  intro s8 h8
  refine ExecReach.trans (ExecReach.of_steps (Run.reg h8 (K.mov64rr h8.is rdi r13 (k0 + 480)
    (h8.code C.argRef) (by omega)) (by kit_rsp))) ?_
  intro s9 h9
  rw [h13] at h9
  refine ExecReach.trans (ExecReach.of_steps (Run.load64 h9 rsi rsp 160 (k0 + 488) env.stack
    (q + 296) (Addr.add env.stack.base top) C.entRsp hX.read (by omega)
    (ea_off (o := q + 136) (d := 160) h9.sp sext_i32_160)
    ((h9.kept64 (stackBelow_above henv (by omega) (by omega))).trans hslot)
    (by show (k0 + 480) + (mov64rm rsi rsp 160).length = k0 + 488; rw [show (mov64rm rsi rsp 160).length = 8 by decide]))) ?_
  intro s10 h10
  have hcallB : BytesAt prof.feat s10 (Addr.add env.code.base (off + (k0 + 488))) (callRel32 disp) := by
    have hb := hat.bound
    rw [loadHelperBytes_length] at hb
    refine h10.code ⟨by rw [← addr_add_add]; exact hat.bytesAt_call hloadt, fun i hi => ?_⟩
    have hi5 : i < 5 := hi
    rw [addr_add_add]
    exact fun h => callbackW_code henv (hi := q + 136) (by omega)
      (show off + (k0 + 488) + i < env.code.len by omega) (Or.inl h)
  have i10 := h10.is
  rw [addr_add_add] at i10
  have hcanR : Addr.canonical prof.feat.la57 (Addr.add env.code.base refOff) = true :=
    (hloadt refOff hrefL).1
  have tc := K.callRel32 i10 disp (off + (k0 + 493)) refOff env.stack (q + 128) hcallB
    (h10.perm hX.write) (by omega) h10.sp hdisp hcanR (by omega)
  refine ExecReach.trans (ExecReach.of_steps (Run.pushed hX h10 tc
    (stackBelow_push henv (by omega) (by omega)))) ?_
  intro s11 h11
  have hf11 : MemFrame (StackBelow env (q + 136)) t.proc.mm.mem s11.proc.mm.mem := by
    rw [h11.is.mem]; exact h11.frame
  have henv11 := MemFrame.envOk henv hf11 h11.is.pkru
  have hload11 := loaded_kept hloadt hlen h11.is.pkru (fun i hi =>
    ⟨hf11.read _ (fun h => callbackW_code henv (hi := q + 136) (by omega) hi (Or.inl h)),
      fun f p c => hf11.check f p c _⟩)
  have hsub : ∀ {acc : Access}, X86SpanPerm prof.feat s11 env.stack acc →
      X86SpanPerm prof.feat s11 (refreshAbi env top).stackSpan acc := fun h i hi =>
    h i (Nat.lt_of_lt_of_le hi (by show top + 264 + 8 ≤ env.stack.len; omega))
  have hAE : X64Adequacy.HostEnv prof (refreshAbi env top) buf s11 :=
    { imgFits := hlen
      loaded := hload11
      noAlias := henv11.noalias
      ctxR := henv11.ctx_read
      ctxW := henv11.ctx_write
      stackR := hsub henv11.stack_read
      stackW := hsub henv11.stack_write
      tf := h11.is.tf
      ac := h11.is.ac
      shstk := h11.is.shstk }
  have hwf := refreshAbi_wf henv (by omega) hroom
  have hdi : s11.cpu.gpr.get rdi = env.ctx := by rw [h11.is.gpr]; rfl
  have hsi : s11.cpu.gpr.get rsi = (refreshAbi env top).frameBase := by
    rw [h11.is.gpr, refreshAbi_frameBase]; rfl
  have hret11 : rd64 s11.proc.mm.mem (Addr.add env.stack.base (q + 128)) =
      Addr.add (Addr.add env.code.base off) (k0 + 493) := by
    rw [h11.is.mem, addr_add_add]
    exact h11.words 0 (by simp)
  have hcan485 : Addr.canonical prof.feat.la57
      (Addr.add (Addr.add env.code.base off) (k0 + 493)) = true := C.popR9.canon (by decide +kernel)
  refine ExecReach.trans (X64Adequacy.refreshHelper_words prof (refreshAbi env top) buf
    (fun k => rd64 s11.proc.mm.mem (Addr.add env.ctx (8 * k))) bRef ver cfg refOff (q + 128) hwf
    hem _ s11 h11.is.rip hAE (fun _ _ => rfl) hdi hsi
    (by show q + 128 + 8 ≤ top + 264 - 264 + 56; omega) (by rw [h11.is.gpr]; rfl) hret11
    hcan485) ?_
  rintro s12 ⟨g12, m12, c12, z12, t12, k12, hsp12, hT⟩
  have hf12 : MemFrame (TableBytes env top) s11.proc.mm.mem s12.proc.mm.mem := by
    rw [t12.is.mem]
    exact t12.frame.mono (fun a ha => (tblW_refreshAbi henv hroom a).mp ha)
  have hpk12 : s12.cpu.pkru = s11.cpu.pkru := t12.is.pkru
  have henv12 := MemFrame.envOk henv11 hf12 hpk12
  have hoffT : ∀ a : Addr, env.code.base.toNat ≤ a.toNat →
      a.toNat < env.code.base.toNat + env.code.len → ¬ TableBytes env top a := by
    intro a h1 h2 h3
    have hd := henv.stack_code
    unfold HostSpan.disjoint at hd
    unfold TableBytes at h3
    omega
  have hload12 := loaded_kept hload11 hlen hpk12 (fun i hi => by
    have hn := span_add_toNat henv.code_canon (Nat.le_of_lt hi)
    exact ⟨hf12.read _ (hoffT _ (by omega) (by omega)), fun f p c => hf12.check f p c _⟩)
  have C12 := (lazyCode_of_at hload12 hlen hat).imp (Q := fun k bs => CodeK prof.feat
    ⟨s12, fun _ => False, env.stack⟩ (Addr.add (Addr.add env.code.base off) k) bs)
    (fun k bs h => ⟨h.1, fun _ _ h => h⟩)
  have hX12 : ActOk prof.feat ⟨s12, fun _ => False, env.stack⟩ :=
    ⟨henv12.stack_canon, henv12.stack_read, henv12.stack_write⟩
  have h12 : Run ⟨s12, fun _ => False, env.stack⟩ s12
      ⟨Addr.add (Addr.add env.code.base off) (k0 + 493), s12.cpu.gpr, s12.proc.mm.mem, s12.cpu.vec,
        s12.cpu.rflags.cf, s12.cpu.rflags.zf⟩ (q + 136) (savedRegs s) := by
    refine Run.resume t12.is.tf t12.is.ac t12.is.shstk henv12.noalias t12.is.rip
      (by rw [t12.is.gpr]; exact hsp12) (by show q + 136 + 8 * 12 ≤ env.stack.len; omega) ?_
    intro i hi
    have hi' : i < 12 := hi
    have hw : rd64 s11.proc.mm.mem (Addr.add env.stack.base (q + 136 + 8 * i)) =
        (savedRegs s)[i] := by
      have h := h11.words (i + 1) (by show i + 1 < 13; omega)
      rw [List.getElem_cons_succ] at h
      rw [h11.is.mem, show q + 136 + 8 * i = q + 128 + 8 * (i + 1) by omega]
      exact h
    refine Eq.trans ?_ hw
    refine rd64_congr fun j hj => hf12.read _ ?_
    rw [addr_add_add]
    unfold TableBytes
    rw [hsN _ (by omega)]
    omega
  have hk12 : KeptRegs s s12.cpu.gpr := by
    have hb : ∀ r, r ∉ [rax, rcx, rdx, rsp] → s12.cpu.gpr.get r = s11.cpu.gpr.get r :=
      fun r hr => by rw [t12.is.gpr]; exact k12 r hr
    refine ⟨(hb rbx (by decide)).trans ?_, (hb rbp (by decide)).trans ?_,
      (hb r15 (by decide)).trans ?_⟩
    · rw [h11.is.gpr]; exact hk7.rbx
    · rw [h11.is.gpr]; exact hk7.rbp
    · rw [h11.is.gpr]; exact hk7.r15
  have hcan0 : Addr.canonical prof.feat.la57 (Addr.add (Addr.add env.code.base off) 0) = true := by
    have hb := hat.bound
    rw [loadHelperBytes_length] at hb
    rw [addr_add_zero]
    exact (hloadt off (by omega)).1
  refine (ExecReach.of_steps (lazy_retry_tail hX12 C12 hk12 hcan0 hE.rsp h12)).mono ?_
  intro s13 h13
  have em : s13.proc.mm.mem = s12.proc.mm.mem := h13.is.mem
  have hf : MemFrame (fun a => StackBelow env (q + 136) a ∨ TableBytes env top a)
      t.proc.mm.mem s13.proc.mm.mem := by
    rw [em]
    exact (hf11.mono fun a h => Or.inl h).trans (hf12.mono fun a h => Or.inr h)
  have hpk13 : s13.cpu.pkru = t.cpu.pkru := h13.is.pkru.trans (hpk12.trans h11.is.pkru)
  have hvec : s13.cpu.vec = vec7 := h13.is.vec.trans (t12.is.vec.trans h11.is.vec)
  refine ⟨?_, hpk13, hf, ?_⟩
  · exact
      { rip := by rw [h13.is.rip, addr_add_zero, hrip]
        gpr := h13.is.gpr
        xmms := fun x => by unfold xmmLo; rw [hvec]; exact hv7 x
        tf := h13.is.tf
        ac := h13.is.ac
        df := h13.is.df.trans (t12.is.df.trans (h11.is.df.trans hV.df))
        pkru := hpk13.trans hpk
        shstk := h13.is.shstk
        env_ok := MemFrame.envOk henv hf hpk13
        tramp := fun h => TrampOk.of_stackFrame henv
          (fun a ha => hf.read a (by unfold StackBelow TableBytes; omega))
          (hV.tramp (TrampOk.of_eq hA.tramp h))
        code := fun i hi => by
          have hn := span_add_toNat henv.code_canon (Nat.le_of_lt hi)
          obtain ⟨k1, k2⟩ := hcode i hi
          refine ⟨(hf.read _ ?_).trans k1, fun f p c => (hf.check f p c _).trans (k2 f p c)⟩
          rintro (h | h)
          · exact callbackW_code henv (hi := q + 136) (by omega) hi (Or.inl h)
          · exact hoffT _ (by omega) (by omega) h
        frames := fun a h1 h2 h3 => (hf.read a (fun h => h.elim
          (fun h => by unfold StackBelow at h; omega) h3)).trans (hfr a h1 h2) }
  · intro j hj
    have hj' := hT j hj
    rw [show m12 = s13.proc.mm.mem from (em.trans t12.is.mem).symm] at hj'
    unfold X64Adequacy.tblWord at hj'
    rw [show (refreshAbi env top).stackDepth - 264 = top from Nat.add_sub_cancel top 264] at hj'
    refine Eq.trans hj' (congrFun (tblWords_congr ver cfg ?_ ?_) j)
    all_goals
      have hfld : ∀ k, k < 35 → rd64 s11.proc.mm.mem (Addr.add env.ctx (8 * k)) =
          env.field64 s13.proc.mm.mem (8 * k) := by
        intro k hk
        rw [em]
        refine rd64_congr fun i hi => (hf12.read _ ?_).symm
        rw [addr_add_add]
        have hn := span_add_toNat (sp := env.ctxSpan) henv.ctx_canon (i := 8 * k + i)
          (by show 8 * k + i ≤ 0x918; omega)
        have hd := henv.ctx_stack
        unfold HostSpan.disjoint HostEnv.ctxSpan at hd
        dsimp only [HostEnv.ctxSpan] at hn hd
        unfold TableBytes
        omega
    · intro k hk
      exact hfld k (by omega)
    · intro _
      exact hfld 21 (by decide)

end LazyHost

#trjitt_verify_axioms lazy_to_callee
#trjitt_verify_axioms lazy_failed
#trjitt_verify_axioms lazy_served

/-- **The production load helper, for every load width `1 ≤ width < 2^32`.**
    When the candidate entry carries `TRJITT_EXT_REGION_LAZY_READ` (`0x8`) and is out of bounds, it
    calls the host once with `FAULT_LOAD_AV` (`1`), refreshes the window tables, preserves all 16
    `xmm` low qwords, retries once, and returns `LoadOut L' m addr width res`. -/
theorem load_helper_host {P : HostLayout → GuestMem → Prop} [X64HostOracle.ReadableTable P] (a : X64Arch) {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    (H : HostCallContract ver a.profile env sys P) (cfg : AgaveConfig) (L : HostLayout)
    (m : GuestMem) (s : State) (buf : ByteArray) (bRef : Trjitt.Tactics.FrameSpec.CodeBuf)
    (off refOff hi top width : Nat) (disp : Int32) (addr : UInt64)
    (hload : CodeBuf.LoadedX64 a.profile.feat s env.code.base buf)
    (hlen : buf.size ≤ env.code.len)
    (hat : LoadHelperAt ver.lowerRodataVaddr buf off disp)
    (hem : X64Proofs.EmittedAt bRef (X64CodeBuf.emitRet (X64EmitOps.emitX64InitRegionTables ver
      cfg bRef rdi X64EmitOps.frameOffRoWinTbl X64EmitOps.frameOffWrWinTbl rsi)) buf refOff)
    (hdisp : Addr.add env.code.base (off + (loadExtOff ver.lowerRodataVaddr + 493)) +
      disp.toBitVec.signExtend 64 = Addr.add env.code.base refOff)
    (hroom232 : 232 ≤ hi)
    (hE : Entry a.profile.feat env s hi width)
    (hR : CallbackReady a.profile.feat env hi top s)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = addr.toBitVec)
    (hm : GuestMapped ver a.profile.feat env L m s P)
    (hserv : L.Servable a.profile.feat env m s) :
    X64Arch.OReach a H s (fun s' => ∃ L' res,
      Returned a.profile.feat env hi top s res s' ∧
      (∀ x : Fin 16, xmmLo s' x = xmmLo s x) ∧
      L'.flatPtr = L.flatPtr ∧ L'.Servable a.profile.feat env m s' ∧
      GuestMapped ver a.profile.feat env L' m s' P ∧
      (TablesHold ver cfg env top s.proc.mm.mem → TablesHold ver cfg env top s'.proc.mm.mem) ∧
      ((LoadOut L' m addr width res ∧ (GuestLoadOk m addr width → ¬ LoadNeedsHost L' m addr width)) ∨ (res = 0 ∧ (s.cpu.gpr.get r15).toInt < 0))) := by
  have hbelow := hR.below
  have hroom := hR.room
  have henv := hE.env
  have lift : ∀ {s0 : State} {P : State → Prop}, ExecReach a.profile s0 P →
      X64Arch.OReach a H s0 P := fun h g pos => by
    obtain ⟨k, t, hs, hp⟩ := X64Adequacy.X64Arch.of_execReach a h pos
    exact ⟨k, (t, g), X64Arch.stepN_oracle_of_machine a H g hs, hp, rfl⟩
  by_cases hneed : LoadNeedsHost L m addr width
  · obtain ⟨q, rfl⟩ : ∃ q, hi = q + 232 := ⟨hi - 232, by omega⟩
    have htop := hE.top
    have hstkT : ∀ b, StackBelow env (q + 136) b ∨ TableBytes env top b →
        env.stack.base.toNat ≤ b.toNat ∧ b.toNat < env.stack.base.toNat + env.stack.len := by
      intro b hb
      unfold StackBelow TableBytes at hb
      omega
    by_cases hlow : (s.cpu.gpr.get r15).toInt < 0
    · refine X64Arch.OReach.mono (lift (lazy_null (lo := q + 192) hE hrip hrax
        (loadHelperCode_of_at hload hlen hat) (lazyCode_of_at hload hlen hat) hm hneed (ite_eq_left hlow))) ?_
      rintro s5 hx
      obtain ⟨hpk5, hchk5, _, hrd5⟩ := exit_frame hx
      have hm5 : GuestMapped ver a.profile.feat env L m s5 P :=
        mapped_of_stackFrame hm henv hpk5
          (by obtain ⟨_, _, _, _, his, _, _, _, hfr⟩ := hx; rw [his.mem]; exact hfr)
          (fun b hb => by unfold StackBelow at hb; omega)
      have hbytes : ∀ b, TableBytes env top b →
          s5.proc.mm.mem.readByte b = s.proc.mm.mem.readByte b := fun b hb =>
        hrd5 b (by unfold StackBelow; unfold TableBytes at hb; omega)
      have hvec5 : s5.cpu.vec = s.cpu.vec := by
        obtain ⟨_, _, _, _, his, _, _, _, _⟩ := hx
        exact his.vec
      exact ⟨L, 0, (Resumed.refl hE).returned hE hbelow hroom (fun _ _ => rfl) hx,
        fun x => by unfold xmmLo; rw [hvec5], rfl,
        hserv.frame hpk5 hchk5 (fun _ => rfl) rfl, hm5,
        fun hT => hT.of_bytes henv hroom hm hm5 rfl rfl hbytes, Or.inr ⟨rfl, hlow⟩⟩
    refine X64Arch.OReach.trans (lift (lazy_to_callee hE hR hrip hrax
      (loadHelperCode_of_at hload hlen hat) (lazyCode_of_at hload hlen hat) hm hneed hlow)) ?_
    rintro s1 ⟨hF, hAt, hA⟩
    have hserv1 : L.Servable a.profile.feat env m s1 :=
      hserv.frame hA.pkru hA.frame.check (fun _ => rfl) rfl
    refine X64Arch.OReach.trans (X64Arch.OReach.call (H := H)
      (P := fun t => SysVReturn a.profile.feat env s1 t ∧
        LoadFaultResult ver a.profile.feat env L m addr width (s.cpu.gpr.get r15) s1 t P ∧
        (GuestLoadOk m addr width → env.exitCode t.proc.mm.mem = 0))
      hAt (fun g => ?_)) ?_
    · obtain ⟨t, g', ht⟩ := H.returns (g := g) (Or.inl (Or.inr ⟨L, m, addr, width, _, hF⟩))
      obtain ⟨hr, hg⟩ := H.load_sound ht hF
      subst hg
      exact ⟨t, ht, H.sysv ht, hr, H.load_live ht hF⟩
    rintro t ⟨hV, hFR, live⟩
    have henvt := hV.env_ok hF.env_ok
    obtain ⟨hcu, hregs, L', hflat, hmt, hsv, hserved, hshut⟩ := hFR
    have hkeep : RegsKept env s.proc.mm.mem t.proc.mm.mem :=
      (regsKept_of_read henv fun a h1 h2 => hA.frame.read a fun hb => by
        have hd := henv.ctx_stack
        unfold HostSpan.disjoint HostEnv.ctxSpan at hd
        unfold CallbackW StackBelow at hb
        dsimp only at hd
        omega).trans hregs
    have hservt := hsv hserv1
    by_cases hec : env.exitCode t.proc.mm.mem = 0
    · have hquiet : ¬ LoadNeedsHost L' m addr width := not_loadNeedsHost_of_loadHit (hserved hec).1
      refine X64Arch.OReach.trans (lift (lazy_served (cfg := cfg) hload hlen hat hem hdisp hE hR
        hrip hA hV henvt hcu hec)) ?_
      rintro s4 ⟨hr, hpk4, hf4, hT4⟩
      have hm4 := mapped_of_stackFrame hmt henvt hpk4 hf4 hstkT
      have hE4 := hr.toResumed.entry hE hbelow hroom
      have hload4 := loaded_kept hload hlen hr.pkru hr.code
      refine X64Arch.OReach.mono (lift (load_helper_quiet a.profile ver env L' m s4 off (q + 232)
        width addr hE4 (hr.rip.trans hrip) (by rw [hr.gpr]; exact hrax)
        (loadHelperCode_of_at hload4 hlen hat) hm4 hquiet)) ?_
      rintro s5 ⟨res, hx, hout⟩
      obtain ⟨hpk5, hchk5, _, hrd5⟩ := exit_frame hx
      have hm5 : GuestMapped ver a.profile.feat env L' m s5 P :=
        mapped_of_stackFrame hm4 hE4.env hpk5
          (by obtain ⟨_, _, _, _, his, _, _, _, hfr⟩ := hx; rw [his.mem]; exact hfr)
          (fun b hb => by unfold StackBelow at hb; omega)
      have hT5 : TablesHold ver cfg env top s5.proc.mm.mem :=
        hT4.of_bytes hr.env_ok hroom hm4 hm5 rfl rfl fun b hb =>
          hrd5 b (by unfold StackBelow; unfold TableBytes at hb; omega)
      have hvec5 : s5.cpu.vec = s4.cpu.vec := by
        obtain ⟨_, _, _, _, his, _, _, _, _⟩ := hx
        exact his.vec
      exact ⟨L', res, hr.toResumed.returned hE hbelow hroom
          (hkeep.trans (regsKept_of_stack henvt fun a ha => hf4.read a fun hb => ha (hstkT a hb))) hx,
        fun x => (show xmmLo s5 x = xmmLo s4 x by unfold xmmLo; rw [hvec5]).trans (hr.xmms x),
        hflat, (hservt.frame hpk4 hf4.check (fun _ => rfl) rfl).frame hpk5 hchk5 (fun _ => rfl) rfl,
        hm5, fun _ => hT5, Or.inl ⟨hout, fun _ => hquiet⟩⟩
    · obtain ⟨hopen, hcnt, hext⟩ := hshut hec
      obtain ⟨_, hflat_miss, c, hc, hnotb, _⟩ := hneed
      refine X64Arch.OReach.mono (lift (lazy_failed (top := top) hload hlen hat hE hA hV henvt hcu
        hkeep hec)) ?_
      rintro s5 ⟨hret, hxmms, hpk5, hf5⟩
      have hm5 := mapped_of_stackFrame hmt henvt hpk5 hf5 (fun b hb => hstkT b (Or.inl hb))
      have hbytes : ∀ b, TableBytes env top b →
          s5.proc.mm.mem.readByte b = s.proc.mm.mem.readByte b := fun b hb => by
        have h2 := hstkT b (Or.inr hb)
        unfold TableBytes at hb
        exact (hf5.read b (by unfold StackBelow; omega)).trans
          ((lazy_callee_frames hE hA hV).2 b (by omega) h2.2)
      have hout : LoadOut L' m addr width 0 := by
        refine Or.inr (Or.inr ⟨rfl, hflat_miss, fun i hi => ?_⟩)
        have hiL : Candidate L addr i :=
          ⟨by rw [← hcnt]; exact hi.lt,
           by rw [← hext]; exact hi.le,
           fun j hj hjn => by rw [← hext]; exact hi.last j hj (by rw [hcnt]; exact hjn)⟩
        have hic := hiL.unique hc
        subst hic
        rw [hext]
        exact hnotb
      exact ⟨L', 0, hret, hxmms, hflat, hservt.frame hpk5 hf5.check (fun _ => rfl) rfl, hm5,
        fun hT => hT.of_bytes henv hroom hm hm5 hflat hopen hbytes, Or.inl ⟨hout, fun ok => (hec (live ok)).elim⟩⟩
  · refine X64Arch.OReach.mono (lift (load_helper_quiet a.profile ver env L m s off hi width addr
      hE hrip hrax (loadHelperCode_of_at hload hlen hat) hm hneed)) ?_
    rintro s5 ⟨res, hx, hout⟩
    obtain ⟨hpk5, hchk5, _, hrd5⟩ := exit_frame hx
    have hm5 : GuestMapped ver a.profile.feat env L m s5 P :=
      mapped_of_stackFrame hm henv hpk5
        (by obtain ⟨_, _, _, _, his, _, _, _, hfr⟩ := hx; rw [his.mem]; exact hfr)
        (fun b hb => by have := hE.top; unfold StackBelow at hb; omega)
    have hbytes : ∀ b, TableBytes env top b →
        s5.proc.mm.mem.readByte b = s.proc.mm.mem.readByte b := fun b hb =>
      hrd5 b (by unfold StackBelow; unfold TableBytes at hb; omega)
    have hvec5 : s5.cpu.vec = s.cpu.vec := by
      obtain ⟨_, _, _, _, his, _, _, _, _⟩ := hx
      exact his.vec
    exact ⟨L, res, (Resumed.refl hE).returned hE hbelow hroom (fun _ _ => rfl) hx,
      fun x => by unfold xmmLo; rw [hvec5], rfl,
      hserv.frame hpk5 hchk5 (fun _ => rfl) rfl, hm5,
      fun hT => hT.of_bytes henv hroom hm hm5 rfl rfl hbytes, Or.inl ⟨hout, fun _ => hneed⟩⟩

#trjitt_verify_axioms load_helper_host

/-! ## 7. The helper labels (`translateLoad` & `store_prefix`) -/

/-- **`translateLoad` on any quiet load (`¬ LoadNeedsHost`, including every `m.loadWithCfg = some v`).**
    Runs in pure ISA steps (`ExecReach`), keeping `L` and all vector registers unchanged (`120 ≤ hi`
    suffices). -/
theorem load_target_translate_quiet (prof : Profile) (ver : Version) (cfg : AgaveConfig)
    (env : HostEnv) (L : HostLayout) (m : GuestMem) (s : State) (buf : ByteArray)
    (off hi : Nat) (disp : Int32) (w : MemWidth) (addr : UInt64)
    (hcfg : cfg.enableStackFrameGaps = false)
    (hload : CodeBuf.LoadedX64 prof.feat s env.code.base buf) (hlen : buf.size ≤ env.code.len)
    (hat : LoadTargetAt ver.lowerRodataVaddr buf off disp)
    (hE : Entry prof.feat env s hi w.bytes.toNat)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = addr.toBitVec)
    (hm : GuestMapped ver prof.feat env L m s)
    (hquiet : ¬ LoadNeedsHost L m addr w.bytes.toNat) :
    ExecReach prof s (fun s' => ∃ res, (∀ top, Returned prof.feat env hi top s res s') ∧
      s'.cpu.vec = s.cpu.vec ∧
      (∀ (feat : Features) (pk : BitVec 32) (acc : Access) (a : Addr),
        s'.proc.mm.mem.check feat pk acc a = s.proc.mm.mem.check feat pk acc a) ∧
      LoadTranslated ver prof.feat cfg env L m w addr res s') := by
  have hhi : hi ≤ env.stack.len := by have := hE.top; omega
  have done : ∀ {s' : State} {res : BitVec 64}, FastExit env hi s res s' →
      LoadOut L m addr w.bytes.toNat res →
      ∃ res, (∀ top, Returned prof.feat env hi top s res s') ∧
        s'.cpu.vec = s.cpu.vec ∧
        (∀ (feat : Features) (pk : BitVec 32) (acc : Access) (a : Addr),
          s'.proc.mm.mem.check feat pk acc a = s.proc.mm.mem.check feat pk acc a) ∧
        LoadTranslated ver prof.feat cfg env L m w addr res s' := by
    intro s' res hx hout
    obtain ⟨hpk, hf⟩ := hx.frame
    exact ⟨res, hx.returned hE, hx.vec, hf.check,
      loadTranslated_of_out (mapped_of_frame hm hE.env hhi hpk hf) hcfg hout⟩
  refine ExecReach.trans (ext_fast_loaded prof ver env L m s buf off hi _ addr false hload hlen
    hat.1 hE.fast hrip hrax hm) ?_
  rintro s1 (⟨i, hi', hle, hb, _, hx⟩ | ⟨hfall, hE1, hm1⟩)
  · exact ExecReach.refl (done hx (Or.inr (Or.inl ⟨i, hi', hle, hb, rfl⟩)))
  · refine (load_helper_quiet prof ver env L m s1 _ hi _ addr hE1.entry hfall.rip
      (by rw [hfall.gpr]; exact hrax)
      (loadHelperCode_of_at (hfall.loaded hE.fast hlen hload) hlen hat.2) hm1 hquiet).mono ?_
    rintro s' ⟨res, hx, hout⟩
    exact done (hfall.exit hE.fast hx) hout

/-- **`translateLoad` on a load accepted by the guest (`m.loadWithCfg cfg w addr = some v`).** -/
theorem load_target_translate_hit (prof : Profile) (ver : Version) (cfg : AgaveConfig)
    (env : HostEnv) (L : HostLayout) (m : GuestMem) (s : State) (buf : ByteArray)
    (off hi : Nat) (disp : Int32) (w : MemWidth) (addr : UInt64) {v : UInt64}
    (hl : m.loadWithCfg cfg w addr = some v)
    (hcfg : cfg.enableStackFrameGaps = false)
    (hload : CodeBuf.LoadedX64 prof.feat s env.code.base buf) (hlen : buf.size ≤ env.code.len)
    (hat : LoadTargetAt ver.lowerRodataVaddr buf off disp)
    (hE : Entry prof.feat env s hi w.bytes.toNat)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = addr.toBitVec)
    (hm : GuestMapped ver prof.feat env L m s) :
    ExecReach prof s (fun s' => ∃ res, (∀ top, Returned prof.feat env hi top s res s') ∧
      s'.cpu.vec = s.cpu.vec ∧
      (∀ (feat : Features) (pk : BitVec 32) (acc : Access) (a : Addr),
        s'.proc.mm.mem.check feat pk acc a = s.proc.mm.mem.check feat pk acc a) ∧
      LoadTranslated ver prof.feat cfg env L m w addr res s') :=
  load_target_translate_quiet prof ver cfg env L m s buf off hi disp w addr hcfg hload hlen hat
    hE hrip hrax hm (not_loadNeedsHost_of_loadWithCfg hm hcfg hl)

/-- **The fast path in front of the load helper (`ext_fast_loaded false`)**, for any width
    `1 ≤ width < 2^32`. -/
theorem load_prefix {P : HostLayout → GuestMem → Prop} [X64HostOracle.ReadableTable P] (prof : Profile) (ver : Version)
    (env : HostEnv) (L : HostLayout) (m : GuestMem) (s : State) (buf : ByteArray)
    (off hi width : Nat) (addr : UInt64)
    (hload : CodeBuf.LoadedX64 prof.feat s env.code.base buf) (hlen : buf.size ≤ env.code.len)
    (hat : ExtFastAt false buf off)
    (hE : Entry prof.feat env s hi width)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = addr.toBitVec)
    (hm : GuestMapped ver prof.feat env L m s P) :
    ExecReach prof s (fun s' =>
      (∃ res, (∀ top, Returned prof.feat env hi top s res s') ∧ s'.cpu.vec = s.cpu.vec ∧
        (∀ (feat : Features) (pk : BitVec 32) (acc : Access) (a : Addr),
          s'.proc.mm.mem.check feat pk acc a = s.proc.mm.mem.check feat pk acc a) ∧
        GuestMapped ver prof.feat env L m s' P ∧
        (∃ i, i < L.count ∧ (L.ext i).vmAddr.toNat ≤ addr.toNat ∧
          addr.toNat - (L.ext i).vmAddr.toNat + width ≤ (L.ext i).len.toNat ∧
          res = (L.ext i).hostPtr + (addr.toBitVec - (L.ext i).vmAddr))) ∨
      (FastFall env hi (off + (extFastBytes false).length) s s' ∧
        Entry prof.feat env s' hi width ∧ GuestMapped ver prof.feat env L m s' P ∧
        CodeBuf.LoadedX64 prof.feat s' env.code.base buf ∧ s'.cpu.pkru = s.cpu.pkru ∧
        (∀ (feat : Features) (pk : BitVec 32) (acc : Access) (a : Addr),
          s'.proc.mm.mem.check feat pk acc a = s.proc.mm.mem.check feat pk acc a))) := by
  have hhi : hi ≤ env.stack.len := by have := hE.top; omega
  refine (ext_fast_loaded prof ver env L m s buf off hi width addr false hload hlen hat hE.fast
    hrip hrax hm).mono ?_
  rintro s' (⟨i, hi', hle, hb, _, hx⟩ | ⟨hfall, hE1, hm1⟩)
  · obtain ⟨hpk, hf⟩ := hx.frame
    exact Or.inl ⟨_, hx.returned hE, hx.vec, hf.check,
      mapped_of_frame hm hE.env hhi hpk hf, i, hi', hle, hb, rfl⟩
  · exact Or.inr ⟨hfall, hE1.entry, hm1, hfall.loaded hE.fast hlen hload, hfall.pkru,
      hfall.frame.check⟩

/-- **The fast path in front of the store helper.** It either returns the translation of the
    guest store, or reaches the store helper's first byte with the store helper's precondition;
    `FastFall.exit` and `FastExit.returned` then carry a return of the helper back to `s`. -/
theorem store_prefix (prof : Profile) (ver : Version) (cfg : AgaveConfig)
    (env : HostEnv) (L : HostLayout) (m : GuestMem) (s : State) (buf : ByteArray) (off hi : Nat)
    (w : MemWidth) (addr v : UInt64)
    (hcfg : cfg.enableStackFrameGaps = false)
    (hload : CodeBuf.LoadedX64 prof.feat s env.code.base buf) (hlen : buf.size ≤ env.code.len)
    (hat : ExtFastAt true buf off)
    (hE : Entry prof.feat env s hi w.bytes.toNat)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = addr.toBitVec)
    (hm : GuestMapped ver prof.feat env L m s) :
    ExecReach prof s (fun s' =>
      (∃ res, (∀ top, Returned prof.feat env hi top s res s') ∧ s'.cpu.vec = s.cpu.vec ∧
        StoreTranslated ver prof.feat cfg env L L m w addr v res s s') ∨
      (FastFall env hi (off + (extFastBytes true).length) s s' ∧
        Entry prof.feat env s' hi w.bytes.toNat ∧ GuestMapped ver prof.feat env L m s' ∧
        CodeBuf.LoadedX64 prof.feat s' env.code.base buf ∧ s'.cpu.pkru = s.cpu.pkru ∧
        (∀ (feat : Features) (pk : BitVec 32) (acc : Access) (a : Addr),
        s'.proc.mm.mem.check feat pk acc a = s.proc.mm.mem.check feat pk acc a))) := by
  have hhi : hi ≤ env.stack.len := by have := hE.top; omega
  refine (ext_fast_loaded prof ver env L m s buf off hi _ addr true hload hlen hat hE.fast hrip hrax
    hm).mono ?_
  rintro s' (⟨i, hi', hle, hb, hfl, hx⟩ | ⟨hfall, hE1, hm1⟩)
  · obtain ⟨hpk, hf⟩ := hx.frame
    have hm' := mapped_of_frame hm hE.env hhi hpk hf
    have henv' := envOk_of_frame hE.env hpk hf
    exact Or.inl ⟨_, hx.returned hE, hx.vec, rfl, fun h => h.frame hpk hf.check (fun _ => rfl) rfl,
      translated_entry hm hm' henv' hcfg hi' hle hb (hfl rfl)⟩
  · exact Or.inr ⟨hfall, hE1.entry, hm1, hfall.loaded hE.fast hlen hload, hfall.pkru, hfall.frame.check⟩

/-! ## 8. Opening an unopened `ro_len = 0` `TRJITT_EXT_REGION_LAZY_READ` account -/

/-- Clear `TRJITT_EXT_REGION_LAZY_READ` (`0x8`) while preserving `WRITABLE`/`COW` (`0x3`) and
    `GROWABLE` (`0x4`). -/
def openLazyFlags (f : BitVec 32) : BitVec 32 := f &&& ~~~8#32

theorem openLazyFlags_clears_lazy (f : BitVec 32) : openLazyFlags f &&& 8 = 0 := by
  unfold openLazyFlags
  rw [BitVec.and_assoc, show (~~~8#32 &&& (8 : BitVec 32)) = 0#32 by decide, BitVec.and_zero]
  rfl

theorem openLazyFlags_preserves_perm (f : BitVec 32) : openLazyFlags f &&& 3 = f &&& 3 := by
  unfold openLazyFlags
  rw [BitVec.and_assoc, show (~~~8#32 &&& (3 : BitVec 32)) = 3#32 by decide]
  rfl

theorem openLazyFlags_preserves_grow (f : BitVec 32) : openLazyFlags f &&& 4 = f &&& 4 := by
  unfold openLazyFlags
  rw [BitVec.and_assoc, show (~~~8#32 &&& (4 : BitVec 32)) = 4#32 by decide]
  rfl

/-- An unopened `ro_len = 0` account entry carrying `TRJITT_EXT_REGION_LAZY_READ` (`0x8`)
    triggers `LoadNeedsHost` on every positive-width load inside its guest region. -/
theorem unopened_lazy_account_needsHost {L : HostLayout} {m : GuestMem} {c : Nat}
    {addr : UInt64} {width : Nat}
    (hw : 1 ≤ width) (hnowrap : addr.toNat + (width - 1) < 2 ^ 64)
    (hflat : ∀ rid, ¬ X64StoreFaultGuest.Within (getRegion m rid) addr width)
    (hcand : Candidate L addr c)
    (hlen0 : (L.ext c).len = 0)
    (hlazy : (L.ext c).flags &&& 8 ≠ 0) :
    LoadNeedsHost L m addr width :=
  have h0 : (L.ext c).len.toNat = 0 := by rw [hlen0]; rfl
  ⟨hnowrap, hflat, c, hcand, by omega, hlazy⟩

/-- A guest-readable scalar load that misses all flat regions finds a shut row.
    The checked capacity forces a host request. The reader's length update suffices
    for the retry. Clearing bit 3 alone still misses, and clearing it after opening
    preserves the hit. -/
theorem openLazyEntry_loadHit {L : HostLayout} {m : GuestMem} {c : Nat} {C : Capacity}
    {v : UInt64} {width : Nat} (T : SkewTableOk C L m) (ok : GuestLoadOk m v width)
    (hnowrap : v.toNat + (width - 1) < 2 ^ 64)
    (flat : ∀ rid, ¬ X64StoreFaultGuest.Within (getRegion m rid) v width)
    (cand : Candidate L v c) (shut : (L.ext c).len = 0) :
    let L' := L.openRow C c
    let flags := openLazyFlags (L.ext c).flags
    LoadNeedsHost L m v width ∧ ¬ HostLayout.LoadHit L m v width ∧
      ¬ HostLayout.LoadHit (L.setRowFlags c flags) m v width ∧
      (L'.ext c).len = C (L.ext c).vmAddr ∧ SkewTableOk C L' m ∧
      HostLayout.LoadHit L' m v width ∧ HostLayout.LoadHit (L'.setRowFlags c flags) m v width ∧
      ((L'.setRowFlags c flags).ext c).flags &&& 8 = 0 := by
  obtain ⟨miss, bit, len, hit⟩ := T.open_shut ok flat cand shut
  refine ⟨unopened_lazy_account_needsHost ok.1 hnowrap flat cand shut bit, miss,
    (fun h => miss ((HostLayout.setRowFlags_hit _).mp h)), len, T.openRow c, hit,
    (HostLayout.setRowFlags_hit _).mpr hit, ?_⟩
  simp only [HostLayout.setRowFlags, ↓reduceIte, openLazyFlags_clears_lazy]

open Trjitt.Backend.X64HostOracle.LazyWitness in
/-- A checked single-row table goes from zero readable bytes to one. -/
theorem x64_open_one_byte :
    let L := byteLayout
    let L' := L.openRow (fun _ => 1) 0
    (L.ext 0).len = 0 ∧ (L'.ext 0).len = 1 ∧ LoadNeedsHost L byteMem 0x400001000 1 ∧
      ¬ HostLayout.LoadHit L byteMem 0x400001000 1 ∧
      ¬ HostLayout.LoadHit (L.setRowFlags 0 (openLazyFlags (L.ext 0).flags)) byteMem 0x400001000 1 ∧
      HostLayout.LoadHit L' byteMem 0x400001000 1 ∧ L' ≠ L := by
  obtain ⟨T, ok, cand, shut, flat⟩ := byte_ready
  obtain ⟨need, miss, flagOnly, len, _, hit, _⟩ :=
    openLazyEntry_loadHit T ok (by decide) flat cand shut
  exact ⟨shut, len, need, miss, flagOnly, hit, fun e => miss (e ▸ hit)⟩

#trjitt_verify_axioms x64_open_one_byte
#trjitt_verify_axioms load_target_translate_quiet
#trjitt_verify_axioms load_target_translate_hit
#trjitt_verify_axioms load_prefix
#trjitt_verify_axioms store_prefix
#trjitt_verify_axioms openLazyFlags_clears_lazy
#trjitt_verify_axioms openLazyFlags_preserves_perm
#trjitt_verify_axioms openLazyFlags_preserves_grow
#trjitt_verify_axioms unopened_lazy_account_needsHost
#trjitt_verify_axioms openLazyEntry_loadHit

end Trjitt.Backend.X64StoreFault

