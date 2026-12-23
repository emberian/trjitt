import Trjitt.Backend.X64LoadHelperCode
import Trjitt.Backend.X64TablePick
import Trjitt.Backend.X64LoadGuest

/-!
# The load translation helper

`emitX64TranslateHelper ver cfg false b none` translates a guest load address in `rax` (width in
`rcx`) to a host pointer, or returns `rax = 0`. It has the wrap guard of the store helper, tries
the stack, input and heap regions against their load views, then `rodata` (by region tag when the
version lowers `rodata` to address 0, by subtracting `ctx.rodata_vaddr` otherwise), then searches
the ext-region table without a permission test.

The bytes and their placement (`loadHelper_eq`, `LoadHelperAt`) are in `X64LoadHelperCode`, the
table lookup it shares with the window resolver in `X64TablePick`.

* Sections 2 to 4: the paths through one region attempt, the `rodata` block and the table.
* Section 5: `load_helper`, the helper on every load, by what the guest regions hold.
* Section 6: `load_target_translate`, the `translateLoad` label (fast path, then helper), and
  `store_prefix`, the fast path in front of the store helper.
-/

set_option linter.unusedSimpArgs false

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

/-- Lengths and displacement values of a `TailCode` at `a`, `u`, `v` whose pointer and length
    fields are at context offsets `dp` and `dl`. -/
structure TailParams (a u v : Nat) (ptrOff lenOff : Int32) (dp dl : Nat) : Prop where
  len_k   : a + 5 + (Trjitt.Emit.X64Encoder.mov64rm r11 r11 lenOff).length = u
  ptr_k   : u + 15 + (Trjitt.Emit.X64Encoder.mov64rm r11 r11 ptrOff).length = v
  len_val : lenOff.toBitVec.signExtend 64 = BitVec.ofNat 64 dl
  ptr_val : ptrOff.toBitVec.signExtend 64 = BitVec.ofNat 64 dp
  len_fit : dl + 8 ≤ 0x118
  ptr_fit : dp + 8 ≤ 0x118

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
    kstep (Run.load64 h1 r11 r11 lenOff u ⟨ctx, 0x118⟩ dl wl C.len F.ctxR P.len_fit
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
  kstep (Run.load64 h7 r11 r11 ptrOff v ⟨ctx, 0x118⟩ dp wp C.ptr F.ctxR P.ptr_fit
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
    kstep (Run.load64 h2 r11 r11 0xA8 (k0 + 13) ⟨ctx, 0x118⟩ 0xA8 rv C.base F.ctxR
      (show 0xA8 + 8 ≤ 0x118 by decide) (ea_base rfl sext_i32_0xA8)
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

/-! ## 3. The table -/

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

theorem LExtCode.pick {P : Nat → List Byte → Prop} {K : Nat} (C : LExtCode P K) :
    PickCode P (K + 13) (K + 160) (K + 178) where
  count := C.count
  test_cnt := C.test_cnt
  je_cnt := C.je_cnt
  ptr := C.ptr
  test_ptr := C.test_ptr
  je_ptr := C.je_ptr
  zero_lo := C.zero_lo
  loop := C.loop
  test_lo := C.test_lo
  je_lo := C.je_lo
  dec := C.dec
  shl_ix := C.shl_ix
  add_ix := C.add_ix
  mov_off := C.mov_off
  load_vm := C.load_vm
  sub_off := C.sub_off
  jb_low := C.jb_low
  load_ln := C.load_ln
  sub_ln := C.sub_ln
  jb_ln := C.jb_ln
  cmp_off := C.cmp_off
  ja_off := C.ja_off

theorem ExtFrame.pick (F : ExtFrame prof.feat X ctx lo n tab ext) :
    PickFrame prof.feat X ctx n tab ext :=
  ⟨F.ctxR, F.ctxK 0x110 8 (by decide), F.ctxK 0x108 8 (by decide), F.count, F.ptr, F.table, F.tab_ne⟩

/-- The table part of the load helper: the host address in the entry that holds the access, or
    `0` when no entry does. -/
theorem lext_run (F : ExtFrame prof.feat X ctx lo n tab ext)
    (C : LExtCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k0)
    (hmono : ∀ i j, i ≤ j → j < n → (ext i).vmAddr.toNat ≤ (ext j).vmAddr.toNat) {v11 : BitVec 64}
    (h : Run X s ⟨Addr.add e k0, g, mem, vec, cf, zf⟩ (lo + 32) [v11]) :
    ExecReach prof s (fun s' =>
      (∃ i, i < n ∧ InEntry g (ext i) ∧
        ExtExit X lo g vec v11 ((ext i).hostPtr + (g.get rax - (ext i).vmAddr)) s') ∨
      (NoEntry g n ext ∧ ExtExit X lo g vec v11 0 s')) := by
  have hX := F.act
  have hin := F.slotIn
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
  rintro s1 ⟨m1, h1⟩
  refine ExecReach.trans (pick_run F.pick C.pick (C.fpop14.canon (by decide +kernel)) hmono h1) ?_
  rintro s2 (⟨i, _, _, _, _, _, hi, hb, h2⟩ | ⟨hno, _, _, _, _, _, _, _, h2⟩)
  · exact (lext_hit F C hi h2).mono fun s' hs => Or.inl ⟨i, hi, hb, hs⟩
  · exact (lext_fail F C h2).mono fun s' hs => Or.inr ⟨hno, hs⟩

end Ext

#trjitt_verify_axioms lext_run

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
  (∃ i, i < m.extRegions.size ∧ (L.ext i).vmAddr.toNat ≤ addr.toNat ∧
    addr.toNat - (L.ext i).vmAddr.toNat + width ≤ (L.ext i).len.toNat ∧
    res = (L.ext i).hostPtr + (addr.toBitVec - (L.ext i).vmAddr)) ∨
  (res = 0 ∧ (∀ rid, ¬ Within (getRegion m rid) addr width) ∧
    ∀ i, i < m.extRegions.size → ¬ ((L.ext i).vmAddr.toNat ≤ addr.toNat ∧
      addr.toNat - (L.ext i).vmAddr.toNat + width ≤ (L.ext i).len.toNat))

section Guest

variable {ver : Version} {feat : Features} {cfg : AgaveConfig} {env : HostEnv} {L : HostLayout}
  {m : GuestMem} {s : State} {addr : UInt64} {width : Nat}

/-- The native test of a flat region with a tag, against its load view. -/
theorem flat_load_iff (hm : GuestMapped ver feat env L m s) {rid : MemRegionId}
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
theorem flat_load_res (hm : GuestMapped ver feat env L m s) {rid : MemRegionId}
    (hrid : rid ≠ .rodata) (hw1 : 1 ≤ width)
    (hin : X64StoreFaultGuest.Within (getRegion m rid) addr width) :
    (addr.toBitVec.setWidth 32).setWidth 64 + L.flatPtr rid =
      L.flatPtr rid + BitVec.ofNat 64 (addr.toNat - (getRegion m rid).vaddr.toNat) := by
  rw [X64StoreFaultGuest.flat_within_off hm hrid hw1 hin, low32_eq, BitVec.add_comm]
  rfl

theorem loadTranslated_flat (hm : GuestMapped ver feat env L m s)
    (hcfg : cfg.enableStackFrameGaps = false) {rid : MemRegionId} {w : MemWidth}
    (hin : X64StoreFaultGuest.Within (getRegion m rid) addr w.bytes.toNat) :
    LoadTranslated ver feat cfg env L m w addr
      (L.flatPtr rid + BitVec.ofNat 64 (addr.toNat - (getRegion m rid).vaddr.toNat)) s := by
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

/-- With no growable entry the guest region is as long as its host entry. -/
theorem fixed_len (hm : GuestMapped ver feat env L m s) (hfix : L.Fixed m) {i : Nat}
    (hi : i < m.extRegions.size) : (L.ext i).len.toNat = (m.extRegions[i]!).data.size :=
  (hm.ext_rel i hi).len_eq (hfix i hi)

theorem loadTranslated_ext (hm : GuestMapped ver feat env L m s)
    (hcfg : cfg.enableStackFrameGaps = false) {i : Nat}
    (hi : i < m.extRegions.size) {w : MemWidth} (hle : (L.ext i).vmAddr.toNat ≤ addr.toNat)
    (hb : addr.toNat - (L.ext i).vmAddr.toNat + w.bytes.toNat ≤ (L.ext i).len.toNat) :
    LoadTranslated ver feat cfg env L m w addr
      ((L.ext i).hostPtr + (addr.toBitVec - (L.ext i).vmAddr)) s := by
  have hvm := ext_vm hm hi
  have hlen := (hm.ext_rel i hi).len_le
  have hin : X64StoreFaultGuest.Within (m.extRegions[i]!) addr w.bytes.toNat :=
    ⟨by omega, by omega⟩
  have hg := X64StoreFaultGuest.load_ext hm hcfg hi hin
  have hpos := X64StoreFaultGuest.memWidth_bytes_pos w
  rw [toBitVec_sub_eq hle]
  refine ⟨hm, fun h => (by rw [hg] at h; cases h), fun v h => ?_, fun _ => .ext i hi hle hb (fun h => by cases h) rfl⟩
  rw [hg, ← hvm] at h
  obtain rfl := Option.some.inj h
  refine ⟨span_add_ne_zero (hm.owned_canon _ (.ext i hi))
      (hm.owned_nonnull _ (.ext i hi) (by show (L.ext i).len.toNat ≠ 0; omega))
      (by show _ ≤ (L.ext i).len.toNat; omega),
    subspan_perm (hm.owned_read _ (.ext i hi)) hb, ?_⟩
  refine zellicX86_ofBytesLE_eq_readRegionBytes _ w _ _ (by simp [readBytes, byteAddrs]) ?_
  intro k hk
  simp only [readBytes, byteAddrs, List.getElem_map, List.getElem_range]
  have := (hm.ext_rel i hi).synced (addr.toNat - (L.ext i).vmAddr.toNat + k) (by omega)
  rw [← addr_add_add] at this
  exact this

theorem loadTranslated_of_out (hm : GuestMapped ver feat env L m s) (hfix : L.Fixed m)
    (hcfg : cfg.enableStackFrameGaps = false) {w : MemWidth} {res : BitVec 64}
    (h : LoadOut L m addr w.bytes.toNat res) :
    LoadTranslated ver feat cfg env L m w addr res s := by
  rcases h with ⟨rid, hin, rfl⟩ | ⟨i, hi, hle, hb, rfl⟩ | ⟨rfl, hflat, hext⟩
  · exact loadTranslated_flat hm hcfg hin
  · exact loadTranslated_ext hm hcfg hi hle hb
  · have hg : m.loadWithCfg cfg w addr = none :=
      X64StoreFaultGuest.load_none hcfg hflat fun i hi hin => by
        refine hext i hi ⟨?_, ?_⟩
        · rw [ext_vm hm hi]; exact hin.1
        · rw [ext_vm hm hi, fixed_len hm hfix hi]; exact hin.2
    exact ⟨hm, fun _ => rfl, (fun v h => by rw [hg] at h; cases h), fun h => absurd rfl h⟩

end Guest

#trjitt_verify_axioms flat_load_iff
#trjitt_verify_axioms loadTranslated_of_out

/-! ## 5. The load helper -/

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

/-- The load helper, from its first byte, on every address and width: it returns, and its result
    is the host address of the access in the region or table entry that holds it, or `0`. -/
theorem load_helper (prof : Profile) (ver : Version) (env : HostEnv) (L : HostLayout)
    (m : GuestMem) (s : State) (off hi width : Nat) (addr : UInt64)
    (hE : Entry prof.feat env s hi width)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = addr.toBitVec)
    (hC : LoadHelperCode (InsnAt prof.feat s env off) ver.lowerRodataVaddr)
    (hm : GuestMapped ver prof.feat env L m s) :
    ExecReach prof s (fun s' => ∃ res, Exit env hi s res s' ∧ LoadOut L m addr width res) := by
  obtain ⟨lo, rfl⟩ : ∃ lo, hi = lo + 40 := ⟨hi - 40, by have := hE.room; omega⟩
  have henv := hE.env
  have htop := hE.top
  have hw1 := hE.wpos
  have hw2 := hE.wlt
  have hrcx : s.cpu.gpr.get rcx = BitVec.ofNat 64 width := hE.rcx
  have hvn : (s.cpu.gpr.get rax).toNat = addr.toNat := by rw [hrax]; rfl
  by_cases hwrap : 2 ^ 64 ≤ addr.toNat + (width - 1)
  · refine (ExecReach.of_steps (wrap_guard prof env s off _ width hE hrip hC.wrap
      (by rw [hvn]; exact hwrap))).mono fun s' hx => ⟨0, hx, Or.inr (Or.inr ⟨rfl, ?_, ?_⟩)⟩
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
    · rintro i hi ⟨h1, h2⟩
      have := (L.ext i).len.isLt
      have h3 := (hm.ext_rel i hi).len_le
      have h4 := hm.ext_nowrap i hi
      rw [ext_vm hm hi] at h1 h2
      omega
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
  -- a region by tag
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
      ∃ res, Exit env (lo + 40) s res s' ∧ LoadOut L m addr width res := by
    intro rid hr hin s' h
    exact ⟨_, fin (by rw [hrax]; exact flat_load_res hm hr hw1 hin) h, Or.inl ⟨rid, hin, rfl⟩⟩
  -- the table, once every flat region missed
  have table : ∀ (s1 : State) (m1 : ZellicX86.Memory) (c1 z1 : Bool),
      (∀ rid, ¬ X64StoreFaultGuest.Within (getRegion m rid) addr width) →
      Run ⟨s, StackBelow env (lo + 40), env.stack⟩ s1
        ⟨Addr.add (Addr.add env.code.base off) (loadExtOff ver.lowerRodataVaddr),
          (s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 32))).set r11 env.ctx,
          m1, s.cpu.vec, c1, z1⟩ (lo + 32) [s.cpu.gpr.get r11] →
      ExecReach prof s1 (fun s' =>
        ∃ res, Exit env (lo + 40) s res s' ∧ LoadOut L m addr width res) := by
    intro s1 m1 c1 z1 hflat h1
    have hG : ∀ i, InEntry ((s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 32))).set r11
        env.ctx) (L.ext i) ↔ ((L.ext i).vmAddr.toNat ≤ addr.toNat ∧
          addr.toNat - (L.ext i).vmAddr.toNat + width ≤ (L.ext i).len.toNat) := by
      intro i
      show ((L.ext i).vmAddr.toNat ≤ (s.cpu.gpr.get rax).toNat ∧
        (s.cpu.gpr.get rcx).toNat ≤ (L.ext i).len.toNat ∧
        (s.cpu.gpr.get rax - (L.ext i).vmAddr).toNat ≤
          ((L.ext i).len - s.cpu.gpr.get rcx).toNat) ↔ _
      rw [hvn, hrax, hrcx]
      exact and_congr_right fun hle => ext_inbounds_iff hw2 hle
    refine (lext_run (extFrame_of_entry hE hm) C.ext (ext_mono hm) h1).mono ?_
    rintro s' (⟨i, hi, hin, hx⟩ | ⟨hno, hx⟩)
    · obtain ⟨h2, h3⟩ := (hG i).mp hin
      refine ⟨_, exit_of_extExit hx, Or.inr (Or.inl ⟨i, hi, h2, h3, ?_⟩)⟩
      show (L.ext i).hostPtr + (s.cpu.gpr.get rax - (L.ext i).vmAddr) = _
      rw [hrax]
    · refine ⟨0, exit_of_extExit hx, Or.inr (Or.inr ⟨rfl, hflat, fun i hi hin => ?_⟩)⟩
      refine hno i hi (fun j hij hj => ?_) ((hG i).mpr hin)
      show (s.cpu.gpr.get rax).toNat < _
      rw [hvn]
      have hlen := (hm.ext_rel i hi).len_le
      have hvi := ext_vm hm hi
      have hvj := ext_vm hm hj
      have := hm.ext_sorted i j hij hj
      omega
  refine ExecReach.trans (ExecReach.of_steps (prologue (lo := lo + 24) hE hrip C.wrap
    (by rw [hvn]; omega))) ?_
  rintro s1 ⟨m1, c1, z1, h1⟩
  refine ExecReach.trans (lregion_run tailParams_stack F R C.stack rfl (hm.flat_len .stack)
    (hm.flat_ptr .stack) (C.input.push1.canon (by decide +kernel)) h1) ?_
  rintro s2 (⟨hb, hr⟩ | ⟨hb2, m2, c2, z2, h2⟩)
  · exact ExecReach.refl (hit .stack (by decide) ((tagged .stack (by decide)).mp hb) s2 hr)
  refine ExecReach.trans (lregion_run tailParams_input F R C.input rfl (hm.flat_len .input)
    (hm.flat_ptr .input) (C.heap.push1.canon (by decide +kernel)) h2) ?_
  rintro s3 (⟨hb, hr⟩ | ⟨hb3, m3, c3, z3, h3⟩)
  · exact ExecReach.refl (hit .input (by decide) ((tagged .input (by decide)).mp hb) s3 hr)
  have hro : Addr.canonical prof.feat.la57 (Addr.add (Addr.add env.code.base off) 218) = true := by
    cases hv : ver.lowerRodataVaddr with
    | true => exact (C.ro0 hv).push1.canon (by decide +kernel)
    | false => exact (C.roV hv).push.canon (by decide +kernel)
  refine ExecReach.trans (lregion_run tailParams_heap F R C.heap rfl (hm.flat_len .heap)
    (hm.flat_ptr .heap) hro h3) ?_
  rintro s4 (⟨hb, hr⟩ | ⟨hb4, m4, c4, z4, h4⟩)
  · exact ExecReach.refl (hit .heap (by decide) ((tagged .heap (by decide)).mp hb) s4 hr)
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
      refine ExecReach.refl ⟨_, fin ?_ hr, Or.inl ⟨.rodata, hin, rfl⟩⟩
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
      refine ExecReach.refl ⟨_, fin ?_ hr, Or.inl ⟨.rodata, hin, rfl⟩⟩
      show s.cpu.gpr.get rax - m.rodata.vaddr.toBitVec + _ = _ + BitVec.ofNat 64
        (addr.toNat - m.rodata.vaddr.toNat)
      rw [hrax, toBitVec_sub_eq (show m.rodata.vaddr.toBitVec.toNat ≤ addr.toNat from hin.1),
        BitVec.add_comm]
      rfl
    · exact table s5 m5 c5 z5 (hmiss fun hin => hb5 (hle_iff.mpr hin)) (by rw [hK]; exact h5)

#trjitt_verify_axioms load_helper

/-! ## 6. The helper labels -/

/-- **The `translateLoad` label.** Entered with the guest address in `rax` and the width in
    `rcx`, the fast path and the load helper return the translation of the guest load, write
    nothing at or above `rsp`, and keep the vector registers. -/
theorem load_target_translate (prof : Profile) (ver : Version) (cfg : AgaveConfig)
    (env : HostEnv) (L : HostLayout) (m : GuestMem) (s : State) (buf : ByteArray) (off hi : Nat)
    (w : MemWidth) (addr : UInt64)
    (hcfg : cfg.enableStackFrameGaps = false)
    (hload : CodeBuf.LoadedX64 prof.feat s env.code.base buf) (hlen : buf.size ≤ env.code.len)
    (hat : LoadTargetAt ver.lowerRodataVaddr buf off)
    (hE : Entry prof.feat env s hi w.bytes.toNat)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = addr.toBitVec)
    (hm : GuestMapped ver prof.feat env L m s) (hfix : L.Fixed m) :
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
      loadTranslated_of_out (mapped_of_frame hm hE.env hhi hpk hf) hfix hcfg hout⟩
  refine ExecReach.trans (ext_fast_loaded prof ver env L m s buf off hi _ addr false hload hlen
    hat.1 hE.fast hrip hrax hm) ?_
  rintro s1 (⟨i, hi', hle, hb, _, hx⟩ | ⟨hfall, hE1, hm1⟩)
  · exact ExecReach.refl (done hx (Or.inr (Or.inl ⟨i, hi', hle, hb, rfl⟩)))
  · refine (load_helper prof ver env L m s1 _ hi _ addr hE1.entry hfall.rip
      (by rw [hfall.gpr]; exact hrax)
      (loadHelperCode_of_at (hfall.loaded hE.fast hlen hload) hlen hat.2) hm1).mono ?_
    rintro s' ⟨res, hx, hout⟩
    exact done (hfall.exit hE.fast hx) hout

#trjitt_verify_axioms load_target_translate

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
    have hvm := ext_vm hm hi'
    have hlen' := (hm.ext_rel i hi').len_le
    have hpos := X64StoreFaultGuest.memWidth_bytes_pos w
    have hin : X64StoreFaultGuest.Within (m.extRegions[i]!) addr w.bytes.toNat :=
      ⟨by omega, by omega⟩
    have hguest : m.storeWithCfg cfg w addr v = some (writeExtRegionBytes m i
        (addr.toNat - (L.ext i).vmAddr.toNat) w v) := by
      rw [X64StoreFaultGuest.store_ext hm hcfg hi' v hin,
        ((hm.ext_rel i hi').writable_iff).mpr (Or.inl (hfl rfl)), hvm]
      rfl
    refine Or.inl ⟨_, hx.returned hE, hx.vec, rfl,
      fun h => h.frame hpk hf.check (fun _ => rfl) rfl, ?_⟩
    rw [toBitVec_sub_eq hle]
    refine ⟨henv', hm', fun h => ?_, fun m' h => ?_, fun _ => .ext i hi' hle hb hfl rfl⟩
    · rw [hguest] at h; cases h
    · rw [hguest] at h
      obtain rfl := Option.some.inj h
      refine ⟨span_add_ne_zero (hm.owned_canon _ (.ext i hi'))
          (hm.owned_nonnull _ (.ext i hi') (by show (L.ext i).len.toNat ≠ 0; omega))
          (by show _ ≤ (L.ext i).len.toNat; omega),
        subspan_perm ((hm'.ext_rel i hi').write (hfl rfl)) hb,
        ⟨_, _, .ext i hi', rfl, hb⟩, ?_⟩
      intro s'' hmem hpk'
      exact X64StoreFaultGuest.guestMapped_store_ext hm' henv' hi' v hb hmem hpk'
  · exact Or.inr ⟨hfall, hE1.entry, hm1, hfall.loaded hE.fast hlen hload, hfall.pkru, hfall.frame.check⟩

#trjitt_verify_axioms store_prefix

end Trjitt.Backend.X64StoreFault
