import Trjitt.Backend.X64TablePick

/-!
# The window resolver on x86-64

`emitX64ResolveWindowExtHelper` turns a guest address in `rax` and a span in `rcx` into a host
pointer when one ext region holds the whole window, writable and not copy-on-write for a store
window, and returns 0 otherwise. The fast path of the translation helpers stands in front of it.

`resolve_run` runs the helper, `win_resolver` the label the probes call: a nonzero result is the host
pointer of the window, and nothing but `rax`, the native stack below `rsp` and the remembered table
index changes. The instructions are placed in `X64WinResolverCode`.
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

/-- Offset of the hit return. -/
def resolveHit (w : Bool) : Nat := if w then 202 else 184

/-- Every instruction of the resolver, at its offset. The failure return is at `resolveHit w + 18`. -/
structure ResolveCode (P : Nat → List Byte → Prop) (w : Bool) : Prop where
  push10  : P 0 (Trjitt.Emit.X64Encoder.push64 r10)
  push11  : P 2 (Trjitt.Emit.X64Encoder.push64 r11)
  push12  : P 4 (Trjitt.Emit.X64Encoder.push64 r12)
  push13  : P 6 (Trjitt.Emit.X64Encoder.push64 r13)
  push14  : P 8 (Trjitt.Emit.X64Encoder.push64 r14)
  test_sp : P 10 (Trjitt.Emit.X64Encoder.test64rr rcx rcx)
  je_sp   : JccP P 13 .e 19 32
  lea_end : P 19 (lea64Disp r13 rcx (-1))
  add_end : P 23 (alu64rr .add r13 rax)
  jb_end  : JccP P 26 .b 32 (resolveHit w + 18)
  ctx     : P 32 (Trjitt.Emit.X64Encoder.mov64rm r11 rsp 72)
  pick    : PickCode P 37 184 (resolveHit w + 18)
  load_fl : w = true → P 184 (Trjitt.Emit.X64Encoder.mov32rm r13 r11 24)
  and3    : w = true → P 188 (alu32ri32 .and r13 3)
  cmp1    : w = true → P 192 (alu32ri32 .cmp r13 1)
  jne_fl  : w = true → JccP P 196 .ne 202 (resolveHit w + 18)
  load_hp : P (resolveHit w) (Trjitt.Emit.X64Encoder.mov64rm rax r11 16)
  add_hp  : P (resolveHit w + 4) (alu64rr .add rax r12)
  hpop14  : P (resolveHit w + 7) (Trjitt.Emit.X64Encoder.pop64 r14)
  hpop13  : P (resolveHit w + 9) (Trjitt.Emit.X64Encoder.pop64 r13)
  hpop12  : P (resolveHit w + 11) (Trjitt.Emit.X64Encoder.pop64 r12)
  hpop11  : P (resolveHit w + 13) (Trjitt.Emit.X64Encoder.pop64 r11)
  hpop10  : P (resolveHit w + 15) (Trjitt.Emit.X64Encoder.pop64 r10)
  hret    : P (resolveHit w + 17) Trjitt.Emit.X64Encoder.ret
  fpop14  : P (resolveHit w + 18) (Trjitt.Emit.X64Encoder.pop64 r14)
  fpop13  : P (resolveHit w + 20) (Trjitt.Emit.X64Encoder.pop64 r13)
  fpop12  : P (resolveHit w + 22) (Trjitt.Emit.X64Encoder.pop64 r12)
  fpop11  : P (resolveHit w + 24) (Trjitt.Emit.X64Encoder.pop64 r11)
  fpop10  : P (resolveHit w + 26) (Trjitt.Emit.X64Encoder.pop64 r10)
  fxor    : P (resolveHit w + 28) (alu32rr .xor rax rax)
  fret    : P (resolveHit w + 30) Trjitt.Emit.X64Encoder.ret

theorem ResolveCode.imp {P Q : Nat → List Byte → Prop} {w : Bool} (hi : ∀ k bs, P k bs → Q k bs)
    (c : ResolveCode P w) : ResolveCode Q w := by
  cases c
  constructor <;> first
    | (apply hi; assumption)
    | (apply JccP.imp hi; assumption)
    | (apply PickCode.imp hi; assumption)
    | (intro hw; apply hi; solve_by_elim)
    | (intro hw; apply JccP.imp hi; solve_by_elim)

/-- The resolver has returned `res`: every other register is as at entry but the popped `rsp`. -/
def ResolveRet (X : Act) (lo : Nat) (g : Gprs) (vec : VecRegs) (res : BitVec 64) (s' : State) : Prop :=
  ∃ mem' cf' zf',
    Is X.s0.cpu.pkru X.s0.cpu.rflags.df s'
      ⟨rd64 X.s0.proc.mm.mem (Addr.add X.stack.base (lo + 40)),
        (g.set rax res).set rsp (Addr.add X.stack.base (lo + 48)), mem', vec, cf', zf'⟩ ∧
    MemFrame X.W X.s0.proc.mm.mem mem'

section Resolve

variable {prof : Profile} {X : Act} {s : State} {e : Addr} {ctx : Addr} {lo n : Nat} {tab : Addr}
  {ext : Nat → ExtEntry} {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}
  {w : Bool}

theorem FastFrame.pick {q : Bool} (F : FastFrame prof.feat X ctx lo n tab ext q)
    (h : n ≠ 0 → tab ≠ 0) : PickFrame prof.feat X ctx n tab ext :=
  ⟨F.ctxR, F.ctxK 0x110 8 (by decide), F.ctxK 0x108 8 (by decide), F.count,
    F.ptr, F.table, h⟩

theorem resolve_fail (F : FastFrame prof.feat X ctx lo n tab ext true)
    (C : ResolveCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) w)
    {r10v r11v r12v r13v r14v : BitVec 64}
    (h : Run X s ⟨Addr.add e (resolveHit w + 18),
      searchRegs g (Addr.add X.stack.base lo) r10v r11v r12v r13v r14v, mem, vec, cf, zf⟩ lo
      [g.get r14, g.get r13, g.get r12, g.get r11, g.get r10]) :
    ExecReach prof s (ResolveRet X lo g vec 0) := by
  have hX := F.act
  have hin : lo + 72 + 8 ≤ X.stack.len := F.slotIn
  dsimp only [searchRegs] at h
  refine ExecReach.of_steps (n := 7) ?_
  kstep (Run.pop hX h r14 (resolveHit w + 20) C.fpop14) => s1 h1
  kstep (Run.pop hX h1 r13 (resolveHit w + 22) C.fpop13) => s2 h2
  kstep (Run.pop hX h2 r12 (resolveHit w + 24) C.fpop12) => s3 h3
  kstep (Run.pop hX h3 r11 (resolveHit w + 26) C.fpop11) => s4 h4
  kstep (Run.pop hX h4 r10 (resolveHit w + 28) C.fpop10) => s5 h5
  kreg h5 (K.xor32rr h5.is rax rax (resolveHit w + 30) (h5.code C.fxor)) => s6 h6
  rw [xor_self_zext] at h6
  refine (Run.ret hX h6 C.fret (by omega) F.retK F.retCanon).mono ?_
  rintro s7 ⟨h7, hf⟩
  kit_norm at h7
  exact ⟨_, _, _, by kit_norm_goal; exact h7, hf⟩

theorem resolve_ret (F : FastFrame prof.feat X ctx lo n tab ext true)
    (C : ResolveCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) w)
    {r10v r12v r13v r14v : BitVec 64} {i : Nat} (hi : i < n)
    (h : Run X s ⟨Addr.add e (resolveHit w),
      searchRegs g (Addr.add X.stack.base lo) r10v (Addr.add tab (32 * i)) r12v r13v r14v,
      mem, vec, cf, zf⟩ lo [g.get r14, g.get r13, g.get r12, g.get r11, g.get r10]) :
    ExecReach prof s (ResolveRet X lo g vec ((ext i).hostPtr + r12v)) := by
  have hX := F.act
  have hin : lo + 72 + 8 ≤ X.stack.len := F.slotIn
  dsimp only [searchRegs] at h
  refine ExecReach.of_steps (n := 8) ?_
  kstep (Run.load64 h rax r11 16 (resolveHit w + 4) ⟨tab, 32 * n⟩ (32 * i + 16) (ext i).hostPtr
    C.load_hp F.table.read (show 32 * i + 16 + 8 ≤ 32 * n by omega)
    (ea_off (sp := ⟨tab, 32 * n⟩) rfl sext_i32_16) (F.table.load_ptr h hi)) => s1 h1
  kreg h1 (K.add64rr h1.is rax r12 (resolveHit w + 7) (h1.code C.add_hp)) => s2 h2
  kstep (Run.pop hX h2 r14 (resolveHit w + 9) C.hpop14) => s3 h3
  kstep (Run.pop hX h3 r13 (resolveHit w + 11) C.hpop13) => s4 h4
  kstep (Run.pop hX h4 r12 (resolveHit w + 13) C.hpop12) => s5 h5
  kstep (Run.pop hX h5 r11 (resolveHit w + 15) C.hpop11) => s6 h6
  kstep (Run.pop hX h6 r10 (resolveHit w + 17) C.hpop10) => s7 h7
  refine (Run.ret hX h7 C.hret (by omega) F.retK F.retCanon).mono ?_
  rintro s8 ⟨h8, hf⟩
  kit_norm at h8
  exact ⟨_, _, _, by kit_norm_goal; exact h8, hf⟩

/-- **The resolver.** It returns the host address in the entry that holds the window, with the
    permission a store window needs, or 0. -/
theorem resolve_run (F : FastFrame prof.feat X ctx lo n tab ext true)
    (C : ResolveCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) w)
    (hne : n ≠ 0 → tab ≠ 0)
    (hmono : ∀ i j, i ≤ j → j < n → (ext i).vmAddr.toNat ≤ (ext j).vmAddr.toNat)
    (h : Run X s ⟨Addr.add e 0, g, mem, vec, cf, zf⟩ (lo + 40) []) :
    ExecReach prof s (fun s' =>
      (∃ i, i < n ∧ InEntry g (ext i) ∧ (w = true → (ext i).flags &&& 3 = 1) ∧
        ResolveRet X lo g vec ((ext i).hostPtr + (g.get rax - (ext i).vmAddr)) s') ∨
      ResolveRet X lo g vec 0 s') := by
  have hX := F.act
  have hin : lo + 72 + 8 ≤ X.stack.len := F.slotIn
  have hbad : Addr.canonical prof.feat.la57 (Addr.add e (resolveHit w + 18)) = true :=
    C.fpop14.canon (by decide +kernel)
  have hctx : Addr.canonical prof.feat.la57 (Addr.add e 32) = true := C.ctx.canon (by decide +kernel)
  have hpre : ExecSteps prof 6 s (fun s' => ∃ mem', Run X s' ⟨Addr.add e 13,
      searchRegs g (Addr.add X.stack.base lo) (g.get r10) (g.get r11) (g.get r12) (g.get r13)
        (g.get r14), mem', vec, false, g.get rcx &&& g.get rcx == 0⟩ lo
      [g.get r14, g.get r13, g.get r12, g.get r11, g.get r10]) := by
    kstep (Run.push hX h r10 2 C.push10 (F.pushW (lo + 32) (by omega) (by omega))) => s1 h1
    kstep (Run.push hX h1 r11 4 C.push11 (F.pushW (lo + 24) (by omega) (by omega))) => s2 h2
    kstep (Run.push hX h2 r12 6 C.push12 (F.pushW (lo + 16) (by omega) (by omega))) => s3 h3
    kstep (Run.push hX h3 r13 8 C.push13 (F.pushW (lo + 8) (by omega) (by omega))) => s4 h4
    kstep (Run.push hX h4 r14 10 C.push14 (F.pushW lo (by omega) (by omega))) => s5 h5
    refine (Run.reg h5 (K.test64rr h5.is rcx rcx 13 (h5.code C.test_sp)) rfl).mono ?_
    intro s6 h6
    kit_norm at h6
    exact ⟨_, by dsimp only [searchRegs]; kit_norm_goal; exact h6⟩
  refine ExecReach.trans (ExecReach.of_steps hpre) ?_
  rintro s6 ⟨m6, h6⟩
  -- the wrap test decides nothing the search does not decide again
  have wrap : ExecReach prof s6 (fun s' => (∃ r13v cf' zf', Run X s' ⟨Addr.add e 32,
        searchRegs g (Addr.add X.stack.base lo) (g.get r10) (g.get r11) (g.get r12) r13v (g.get r14),
        m6, vec, cf', zf'⟩ lo [g.get r14, g.get r13, g.get r12, g.get r11, g.get r10]) ∨
      ResolveRet X lo g vec 0 s') := by
    cases hz : (g.get rcx &&& g.get rcx == 0)
    · rw [hz] at h6
      have hpre2 : ExecSteps prof 3 s6 (fun s' => ∃ r13v cf' zf', Run X s' ⟨Addr.add e 26,
          searchRegs g (Addr.add X.stack.base lo) (g.get r10) (g.get r11) (g.get r12) r13v
            (g.get r14), m6, vec, cf', zf'⟩ lo
          [g.get r14, g.get r13, g.get r12, g.get r11, g.get r10]) := by
        dsimp only [searchRegs] at h6
        kstep (Run.jcc_fall h6 C.je_sp rfl (cc_e_f rfl)) => s7 h7
        kreg h7 (K.lea64 h7.is r13 rcx (-1) 23 (h7.code C.lea_end)) => s8 h8
        refine (Run.reg h8 (K.add64rr h8.is r13 rax 26 (h8.code C.add_end)) (by kit_rsp)).mono ?_
        intro s9 h9
        exact ⟨_, _, _, by dsimp only [searchRegs]; kit_norm_goal; exact h9⟩
      refine ExecReach.trans (ExecReach.of_steps hpre2) ?_
      rintro s9 ⟨r13v, cf9, zf9, h9⟩
      cases hc : cf9
      · subst hc
        exact (ExecReach.of_steps (Run.jcc_fall h9 C.jb_end rfl (cc_b_f rfl))).mono
          fun s' hs => Or.inl ⟨_, _, _, hs⟩
      · subst hc
        refine ExecReach.trans (ExecReach.of_steps
          (Run.jcc_taken h9 C.jb_end rfl (cc_b_t rfl) hbad)) fun s10 h10 => ?_
        exact (resolve_fail F C h10).mono fun s' hs => Or.inr hs
    · rw [hz] at h6
      exact (ExecReach.of_steps (Run.jcc_taken h6 C.je_sp rfl (cc_e_t rfl) hctx)).mono
        fun s' hs => Or.inl ⟨_, _, _, hs⟩
  refine ExecReach.trans wrap ?_
  rintro s7 (⟨r13v, cf7, zf7, h7⟩ | hr)
  rotate_left
  · exact ExecReach.refl (Or.inr hr)
  have hload : ExecSteps prof 1 s7 (fun s' => Run X s' ⟨Addr.add e 37,
      searchRegs g (Addr.add X.stack.base lo) (g.get r10) ctx (g.get r12) r13v (g.get r14),
      m6, vec, cf7, zf7⟩ lo [g.get r14, g.get r13, g.get r12, g.get r11, g.get r10]) := by
    dsimp only [searchRegs] at h7
    refine (Run.load64 h7 r11 rsp 72 37 X.stack (lo + 72) ctx C.ctx hX.read (by omega)
      (ea_ctx2 true rfl) ((h7.kept64 F.slotK).trans F.slot)).mono ?_
    intro s8 h8
    dsimp only [searchRegs]
    kit_norm_goal
    exact h8
  refine ExecReach.trans (ExecReach.of_steps hload) fun s8 h8 => ?_
  refine ExecReach.trans (pick_run (F.pick hne) C.pick hbad hmono h8) ?_
  rintro s9 (⟨i, r10v, r13v', r14v, cf9, zf9, hi, hb, h9⟩ | ⟨-, _, _, _, _, _, _, _, h9⟩)
  rotate_left
  · exact (resolve_fail F C h9).mono fun s' hs => Or.inr hs
  cases w with
  | false => exact (resolve_ret F C hi h9).mono fun s' hs => Or.inl ⟨i, hi, hb, (by intro h; cases h), hs⟩
  | true =>
    have hpre3 : ExecSteps prof 3 s9 (fun s' => ∃ r13v'' cf', Run X s' ⟨Addr.add e 196,
        searchRegs g (Addr.add X.stack.base lo) r10v (Addr.add tab (32 * i))
          (g.get rax - (ext i).vmAddr) r13v'' r14v, m6, vec, cf', (ext i).flags &&& 3 == 1⟩ lo
        [g.get r14, g.get r13, g.get r12, g.get r11, g.get r10]) := by
      dsimp only [searchRegs] at h9
      kstep (Run.load32 h9 r13 r11 24 188 ⟨tab, 32 * n⟩ (32 * i + 24) (ext i).flags (C.load_fl rfl)
        F.table.read (show 32 * i + 24 + 4 ≤ 32 * n by omega)
        (ea_off (sp := ⟨tab, 32 * n⟩) rfl sext_i32_24) (F.table.load_flags h9 hi)) => s1 h1
      kreg h1 (K.and32ri h1.is r13 3 192 (h1.code (C.and3 rfl))) => s2 h2
      simp only [zext_trunc32, i32_bv_3] at h2
      refine (Run.reg h2 (K.cmp32ri h2.is r13 1 196 (h2.code (C.cmp1 rfl))) rfl).mono ?_
      intro s3 h3
      kit_norm at h3
      simp only [zext_trunc32, i32_bv_1] at h3
      exact ⟨_, _, by dsimp only [searchRegs]; exact h3⟩
    refine ExecReach.trans (ExecReach.of_steps hpre3) ?_
    rintro s3 ⟨r13v'', cf3, h3⟩
    by_cases hf : (ext i).flags &&& 3 = 1
    · refine ExecReach.trans (ExecReach.of_steps
        (Run.jcc_fall h3 (C.jne_fl rfl) rfl (cc_ne_f (beq_iff_eq.mpr hf)))) fun s4 h4 => ?_
      exact (resolve_ret F C hi h4).mono fun s' hs => Or.inl ⟨i, hi, hb, fun _ => hf, hs⟩
    · refine ExecReach.trans (ExecReach.of_steps
        (Run.jcc_taken h3 (C.jne_fl rfl) rfl (cc_ne_t (beq_eq_false_iff_ne.mpr hf)) hbad))
        fun s4 h4 => ?_
      exact (resolve_fail F C h4).mono fun s' hs => Or.inr hs

end Resolve

#trjitt_verify_axioms resolve_run

end Trjitt.Backend.X64StoreFault
