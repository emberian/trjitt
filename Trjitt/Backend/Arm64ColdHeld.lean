import Trjitt.Backend.Arm64ColdAlu32
import Trjitt.Backend.Arm64LoadLazy

/-!
# What memory holds during an ARM64 cold run

Between two words the guest's registers are in the context, the guest's memory is mapped, the return address is in the pair the
stepper pushed, and the native stack above that is as at entry. `Held` says so, and each way the stepper writes memory keeps it:
a register stored back, a lookup helper, a guest store.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.ColdOp Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64Walk
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.X64ColdSim (upd)

set_option maxHeartbeats 400000
set_option autoImplicit false

/-- The frame a cold run stands on: `sp` is the stack pointer at entry, `fb` the prologue's frame. -/
structure Ground (env : HostEnv) (sp fb : BitVec 64) : Prop where
  wf    : EnvWf env
  align : Aligned sp 4
  lo    : env.stack.base.toNat + 176 ≤ sp.toNat
  le    : sp.toNat ≤ fb.toNat
  hi    : fb.toNat + 192 ≤ env.stack.base.toNat + env.stack.len

/-- The numbers behind a `Ground`. -/
structure Lines (env : HostEnv) (sp fb : BitVec 64) : Prop where
  ctx   : env.ctx.toNat + 0x918 ≤ 2 ^ 64
  stack : env.stack.base.toNat + env.stack.len ≤ 2 ^ 64
  apart : env.ctx.toNat + 0x918 ≤ env.stack.base.toNat ∨ env.stack.base.toNat + env.stack.len ≤ env.ctx.toNat
  sp16  : (sp - 16#64).toNat = sp.toNat - 16

variable {ver : Version} {env : HostEnv} {sp fb lr : BitVec 64} {HL : HostLayout} {m : GuestMem} {R : Nat → UInt64} {E : Memory} {s t : ArmState}

theorem Ground.lines (g : Ground env sp fb) : Lines env sp fb := by
  have h1 := g.wf.ctx_canon
  have h2 := g.wf.stack_canon
  have h3 := g.wf.ctx_stack
  unfold HostSpan.canonicalLa48 la48UserLimit HostEnv.ctxSpan at h1
  unfold HostSpan.canonicalLa48 la48UserLimit at h2
  unfold HostSpan.disjoint HostEnv.ctxSpan at h3
  dsimp only at h1 h3
  have := g.lo
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := sp.isLt; omega

/-- **What memory holds.** `E` is memory at entry, `lr` the return address. -/
structure Held (ver : Version) (env : HostEnv) (sp fb lr : BitVec 64) (HL : HostLayout) (m : GuestMem) (R : Nat → UInt64) (E : Memory) (t : ArmState)
    (policy : HostLayout → GuestMem → Prop := by table_policy) : Prop where
  link  : extractLsb' 0 64 (Memory.read_bytes 16 (sp - 16#64) t.mem) = lr
  regs  : RegsAt env.ctx R t.mem
  host  : HostMem ver env HL m fb.toNat t policy
  above : ∀ x : BitVec 64, sp.toNat ≤ x.toNat → x.toNat < env.stack.base.toNat + env.stack.len → (x.toNat < fb.toNat ∨ fb.toNat + 160 ≤ x.toNat) → t.mem x = E x

theorem Held.congr {policy : HostLayout → GuestMem → Prop} (h : Held ver env sp fb lr HL m R E s policy) (g : Ground env sp fb) (hm : t.mem = s.mem) : Held ver env sp fb lr HL m R E t policy :=
  ⟨by rw [hm]; exact h.link, by rw [hm]; exact h.regs, h.host.congr g.wf hm, fun x a b c => (congrFun hm x).trans (h.above x a b c)⟩

/-- The bytes a read covers. -/
theorem read_keep {n : Nat} {a : BitVec 64} {M M' : Memory} (hn : n < 2 ^ 64) (ha : a.toNat + n ≤ 2 ^ 64)
    (h : ∀ x : BitVec 64, a.toNat ≤ x.toNat → x.toNat < a.toNat + n → M' x = M x) : Memory.read_bytes n a M' = Memory.read_bytes n a M :=
  Arm64Call.readBytes_congr hn fun i hi => h _ (by rw [add_toNat (by omega)]; omega) (by rw [add_toNat (by omega)]; omega)

/-- **A register stored back.** -/
theorem Held.back (h : Held ver env sp fb lr HL m R E s) (g : Ground env sp fb) {d : Nat} (hd : d < 11) (v : UInt64)
    (hm : t.mem = Memory.write_bytes 8 (env.ctx + BitVec.ofNat 64 (8 * d)) v.toBitVec s.mem) : Held ver env sp fb lr HL m (upd R d v) E t := by
  have l := g.lines
  obtain ⟨l1, l2, l3, l4⟩ := l
  have g1 := g.lo
  have g2 := g.le
  have g3 := g.hi
  have ha : (env.ctx + BitVec.ofNat 64 (8 * d)).toNat = env.ctx.toNat + 8 * d := add_toNat (by omega)
  have out : ∀ x : BitVec 64, x.toNat < env.ctx.toNat ∨ env.ctx.toNat + 0x58 ≤ x.toNat → t.mem x = s.mem x := by
    intro x hx
    rw [hm]
    rcases hx with hx | hx
    · exact Memory.write_bytes_eq_of_le (by omega) (by omega)
    · exact Memory.write_bytes_eq_of_ge (by omega) (by omega)
  refine ⟨?_, fun i hi => ?_, ⟨?_, h.host.tables.congr (fun x a b => out x (by omega)), h.host.ready.congr g.wf (fun x hx => out x (by
      have := (g.wf.ready_apart hx).2; omega))⟩, fun x a b c => (out x (by omega)).trans (h.above x a b c)⟩
  · rw [read_keep (by decide) (by omega) (fun x a b => out x (by omega))]; exact h.link
  · rw [hm]
    unfold upd
    by_cases e : i = d
    · subst e; rw [ite_eq_left rfl]; exact read_same (by omega) (by decide)
    · rw [ite_eq_right e]
      have hb : (env.ctx + BitVec.ofNat 64 (8 * i)).toNat = env.ctx.toNat + 8 * i := add_toNat (by omega)
      rw [read_apart (by omega) (by omega) (by omega)]; exact h.regs i hi
  · refine h.host.mapped.frame (fun o ho a h1 h2 => out a ?_) (fun i hi => out _ ?_)
    · have hd' := (h.host.mapped.owned_sep o ho).1
      unfold HostSpan.disjoint HostEnv.ctxSpan at hd'
      dsimp only at hd'
      omega
    · rw [add_toNat (by omega)]; omega

/-- **The load helper** writes below the stack pointer and in the guess table. -/
theorem Held.quiet (h : Held ver env sp fb lr HL m R E s) (g : Ground env sp fb) (hq : Quieted env.ctx (sp - 16#64) s t) : Held ver env sp fb lr HL m R E t := by
  obtain ⟨l1, l2, l3, l4⟩ := g.lines
  have g1 := g.lo
  have g2 := g.le
  have g3 := g.hi
  have out : ∀ x : BitVec 64, (x.toNat < sp.toNat - 48 ∨ sp.toNat - 16 ≤ x.toNat) → (x.toNat < env.ctx.toNat + 0x118 ∨ env.ctx.toNat + 0x918 ≤ x.toNat) → t.mem x = s.mem x :=
    fun x a b => hq x (by unfold Below; rw [l4]; omega) (by unfold Hint; omega)
  refine ⟨?_, fun i hi => ?_, ⟨mapped_quieted h.host.mapped g.wf ⟨by rw [l4]; omega, by rw [l4]; omega⟩ hq, h.host.tables.congr (fun x a b => out x (by omega) (by omega)),
    h.host.ready.congr g.wf (fun x hx => out x (by have := (g.wf.ready_apart hx).1; omega) (by have := (g.wf.ready_apart hx).2; omega))⟩,
    fun x a b c => (out x (by omega) (by omega)).trans (h.above x a b c)⟩
  · rw [read_keep (by decide) (by omega) (fun x a b => out x (by omega) (by omega))]; exact h.link
  · have hb : (env.ctx + BitVec.ofNat 64 (8 * i)).toNat = env.ctx.toNat + 8 * i := add_toNat (by omega)
    rw [read_keep (by decide) (by omega) (fun x a b => out x (by omega) (by omega))]; exact h.regs i hi

/-- **The load helper**: a lazy-read callback may have opened or refreshed regions. -/
theorem Held.lazyLoaded {policy : HostLayout → GuestMem → Prop} {v : UInt64} {width : Nat} (h : Held ver env sp fb lr HL m R E s policy) (g : Ground env sp fb)
    (hx : r (.GPR xCtx) s = env.ctx) (hsp : r (.GPR 31#5) s = sp - 16#64)
    (o : LazyLoadOut ver env HL m fb.toNat v width s t policy) :
    ∃ HL', HL'.flatPtr = HL.flatPtr ∧ Held ver env sp fb lr HL' m R E t policy ∧ ArmLoadOut HL' m v width (r (.GPR xTmp1) t) := by
  obtain ⟨l1, l2, l3, l4⟩ := g.lines
  have g1 := g.lo
  have g2 := g.le
  have g3 := g.hi
  obtain ⟨ret, ready, _, _, HL', e, mp, tb, ans, _⟩ := o
  have up : ∀ x : BitVec 64, sp.toNat - 16 ≤ x.toNat → x.toNat < env.stack.base.toNat + env.stack.len → (x.toNat < fb.toNat ∨ fb.toNat + 160 ≤ x.toNat) → t.mem x = s.mem x :=
    fun x a b c => ret.above x (by rw [hsp, l4]; exact a) b c
  refine ⟨HL', e, ⟨?_, fun i hi => ?_, ⟨mp, tb, ready⟩, fun x a b c => (up x (by omega) b c).trans (h.above x a b c)⟩, ans⟩
  · rw [read_keep (by decide) (by omega) (fun x a b => up x (by omega) (by omega) (.inl (by omega)))]; exact h.link
  · have hb : (env.ctx + BitVec.ofNat 64 (8 * i)).toNat = env.ctx.toNat + 8 * i := add_toNat (by omega)
    rw [read_keep (by decide) (by omega) (fun x a b => ret.held hx x (by omega) (by omega))]; exact h.regs i hi

/-- **The store helper**: the regions may have moved. -/
theorem Held.stored {v : UInt64} {w : MemWidth} (h : Held ver env sp fb lr HL m R E s) (g : Ground env sp fb) (hx : r (.GPR xCtx) s = env.ctx) (hsp : r (.GPR 31#5) s = sp - 16#64)
    (o : StoreOut ver env HL m fb.toNat v w s t) : ∃ HL', HL'.flatPtr = HL.flatPtr ∧ Held ver env sp fb lr HL' m R E t ∧ StoreAnswer HL' m v w t := by
  obtain ⟨l1, l2, l3, l4⟩ := g.lines
  have g1 := g.lo
  have g2 := g.le
  have g3 := g.hi
  obtain ⟨ret, ready, HL', e, mp, tb, ans⟩ := o
  have up : ∀ x : BitVec 64, sp.toNat - 16 ≤ x.toNat → x.toNat < env.stack.base.toNat + env.stack.len → (x.toNat < fb.toNat ∨ fb.toNat + 160 ≤ x.toNat) → t.mem x = s.mem x :=
    fun x a b c => ret.above x (by rw [hsp, l4]; exact a) b c
  refine ⟨HL', e, ⟨?_, fun i hi => ?_, ⟨mp, tb, ready⟩, fun x a b c => (up x (by omega) b c).trans (h.above x a b c)⟩, ans⟩
  · rw [read_keep (by decide) (by omega) (fun x a b => up x (by omega) (by omega) (.inl (by omega)))]; exact h.link
  · have hb : (env.ctx + BitVec.ofNat 64 (8 * i)).toNat = env.ctx.toNat + 8 * i := add_toNat (by omega)
    rw [read_keep (by decide) (by omega) (fun x a b => ret.held hx x (by omega) (by omega))]; exact h.regs i hi

/-- **The guest's store.** -/
theorem Held.wrote {m' : GuestMem} (h : Held ver env sp fb lr HL m R E s) (g : Ground env sp fb) (S : Arm64SlowMem.Stored ver env HL m m' s t) : Held ver env sp fb lr HL m' R E t := by
  obtain ⟨l1, l2, l3, l4⟩ := g.lines
  have g1 := g.lo
  have g2 := g.le
  have g3 := g.hi
  have st : ∀ x : BitVec 64, env.stack.base.toNat ≤ x.toNat → x.toNat < env.stack.base.toNat + env.stack.len → t.mem x = s.mem x := fun x a b => S.mem x fun o ho => by
    have hd := (h.host.mapped.owned_sep o ho).2
    unfold HostSpan.disjoint at hd
    omega
  refine ⟨?_, fun i hi => ?_, h.host.stored g.wf (by omega) (by omega) S, fun x a b c => (st x (by omega) b).trans (h.above x a b c)⟩
  · rw [read_keep (by decide) (by omega) (fun x a b => st x (by omega) (by omega))]; exact h.link
  · have hb : (env.ctx + BitVec.ofNat 64 (8 * i)).toNat = env.ctx.toNat + 8 * i := add_toNat (by omega)
    rw [read_keep (by decide) (by omega) (fun x a b => S.mem x fun o ho => by
      have hd := (h.host.mapped.owned_sep o ho).1
      unfold HostSpan.disjoint HostEnv.ctxSpan at hd
      dsimp only at hd
      omega)]; exact h.regs i hi

theorem Held.image (h : Held ver env sp fb lr HL m R E t) : Arm64Call.ImageIn env t.mem := h.host.ready.image

#trjitt_verify_axioms Held.back
#trjitt_verify_axioms Held.quiet
#trjitt_verify_axioms Held.lazyLoaded
#trjitt_verify_axioms Held.stored
#trjitt_verify_axioms Held.wrote

end Trjitt.Backend.Arm64Cold
