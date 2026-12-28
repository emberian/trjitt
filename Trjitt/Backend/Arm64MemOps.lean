-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64MemFrame
import Trjitt.Backend.Arm64MemMove
import Trjitt.Backend.Arm64MemCmp

/-!
# The four calls

`copy_op`, `compare_op`, `fill_op`: from the first word of each call the routine either refuses or has done what the built-in handler
does (`Answered`), consulting the host via `lLoadSlow` when a read slice lands in an unopened `TRJITT_EXT_REGION_LAZY_READ` region.
-/

namespace Trjitt.Backend.Arm64MemRoutine
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64Cold Trjitt.Backend.BitVecBridges
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.IndexedWinGuard
open Trjitt.Backend.X64HostOracle (HostLayout HostSide span)
open Trjitt.Backend.X64OpSimMem (WinPtr)
open Trjitt.SvmSyscalls Trjitt.Backend.MemSyscalls

set_option autoImplicit false

variable {ver : Version} {env : HostEnv} {sys : SyscallHandler} {L : HostLayout} {F n : Nat} {base : Site} {z0 z : Sy}
  {t : ArmState} {c : SyscallCfg} {vm : VmState} {hash : UInt32}

/-- A call that passed the first checks. -/
structure Entry (ver : Version) (env : HostEnv) (L : HostLayout) (c : SyscallCfg) (vm : VmState) (F n : Nat) (z : Sy) (t : ArmState) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  ready : Ready ver env L vm.mem F z t
  mem   : t.mem = z.M
  room  : env.stack.base.toNat + 160 ≤ (z.G 31#5).toNat
  gaps  : c.vm.enableStackFrameGaps = false
  r1    : z.G 2#5 = (vm.getReg 1).toBitVec
  r2    : z.G 3#5 = (vm.getReg 2).toBitVec
  r3    : z.G 4#5 = (vm.getReg 3).toBitVec
  r4    : z.G 5#5 = (vm.getReg 4).toBitVec
  n3    : (vm.getReg 3).toNat = n
  pos   : 0 < n
  short : n < 2750
  cu0   : 0 ≤ vm.cu.toInt
  cu    : 10 ≤ vm.cu.toUInt64.toNat

/-- The routine did the handler's work. -/
def Answered (ver : Version) (env : HostEnv) (L : HostLayout) (c : SyscallCfg) (vm : VmState) (hash : UInt32) (F : Nat) (base : Site) (z0 : Sy) (u : ArmState)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  ∃ m', solanaBuiltinSyscallHandler c hash vm = .cont (answer vm m') ∧ Served ver env L vm.mem m' F base z0 u

abbrev Out (ver : Version) (env : HostEnv) (L : HostLayout) (c : SyscallCfg) (vm : VmState) (hash : UInt32) (F : Nat) (base : Site) (z0 : Sy) (u : ArmState)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  Refused ver env L vm.mem F base z0 u ∨ Answered ver env L c vm hash F base z0 u

/-- Two scratch registers in front do not matter. -/
theorem Out.back {u : ArmState} (h : Out ver env L c vm hash F base z u) (hs : Same [14#5, 15#5] z0.G z.G) (hM : z.M = z0.M) :
    Out ver env L c vm hash F base z0 u := by
  have g : ∀ rn, rn ∉ ([14#5, 15#5] : List (BitVec 5)) → z.G rn = z0.G rn := hs
  rcases h with ⟨⟨z', o, s⟩, hlay, hrd, hab⟩ | ⟨m', hh, S⟩
  · exact .inl ⟨⟨z', o, (hs.mono (by decide)).trans s⟩, hlay, hrd,
      fun a h1 h2 h3 => (hab a (by rw [g 31#5 (by decide)]; exact h1) h2 h3).trans (congrFun hM a)⟩
  · refine .inr ⟨m', hh, { S with
      pc := S.pc.trans (g _ (by decide))
      cu := by rw [S.cu, g _ (by decide)]
      top := by rw [S.top, g _ (by decide)]
      gpr := fun rn hn => (S.gpr rn hn).trans (g rn fun e => hn (by revert e; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h | h) <;> simp [h]))
      above := fun a h1 h2 h3 => (S.above a (by rw [g 31#5 (by decide)]; exact h1) h2 h3).trans (congrFun hM a) }⟩

theorem Entry.move {t' : ArmState} {z' : Sy} (E : Entry ver env L c vm F n z t) (hs : Same [14#5, 15#5] z.G z'.G) (hM : z'.M = z.M) (hm : t'.mem = z'.M) : Entry ver env L c vm F n z' t' :=
  { E with
    ready := E.ready.keep (hm.trans (hM.trans E.mem.symm)) (hs _ (by decide)) (hs _ (by decide)) (hs _ (by decide))
    mem := hm
    room := by rw [hs _ (by decide)]; exact E.room
    r1 := (hs _ (by decide)).trans E.r1
    r2 := (hs _ (by decide)).trans E.r2
    r3 := (hs _ (by decide)).trans E.r3
    r4 := (hs _ (by decide)).trans E.r4 }

/-- Nothing was touched yet: jump from `lOut` (`497`) over `lLoadSlow` to `memEnd ver`. -/
theorem refuse_now {m : GuestMem} (hver : base.ver = ver) (R : Ready ver env L m F z0 t) (ht : t.mem = z0.M)
    {z' : Sy} {u : ArmState} (o : At base 497 z' u) (hs : Same [14#5, 15#5, 16#5, 17#5, 18#5] z0.G z'.G) (hM : z'.M = z0.M) :
    Go u (Refused ver env L m F base z0) := by
  refine Go.mono (At.out o) fun w ow => ?_
  rw [hver] at ow
  have hMw : w.mem = t.mem := ow.mem.trans (hM.trans ht.symm)
  exact ⟨⟨z', ow, hs⟩,
    ⟨L, rfl, R.mapped.frame (fun _ _ _ _ _ => congrFun hMw _) (fun _ _ => congrFun hMw _),
      R.tables.congr (fun _ _ _ => congrFun hMw _)⟩,
    R.hostReady.congr R.wf (fun _ _ => congrFun hMw _),
    fun a _ _ _ => (congrFun ow.mem a).trans (congrFun hM a)⟩

/-- A slice that is found does not wrap. -/
theorem win_fits {m : GuestMem} {va : Nat} {wr : Bool} {p : BitVec 64} (w : WinPtr L m va n wr p) (hm : GuestMapped ver env L m t) : p.toNat + n ≤ 2 ^ 64 := by
  haveI := hm.policy_ok
  obtain ⟨o, hv, hne, lo, hi, -, he⟩ := w.region hm.ext_ok
  have h := hm.owned_canon _ (X64HostOracle.owns_of_valid hv)
  rw [X64HostOracle.span_of_ne hne] at h
  unfold HostSpan.canonicalLa48 la48UserLimit at h
  dsimp only at h
  rw [he, show ZellicX86.Addr.add (L.base o) (va - (X64HostOracle.regionOf m o).vaddr.toNat) = L.base o + BitVec.ofNat 64 (va - (X64HostOracle.regionOf m o).vaddr.toNat) from rfl, add_toNat (by omega)]
  omega

theorem Entry.n4 (E : Entry ver env L c vm F n z t) : (z.G 4#5).toNat = n := by rw [E.r3]; exact E.n3
theorem Entry.g4 (E : Entry ver env L c vm F n z t) : z.G 4#5 = BitVec.ofNat 64 n := by rw [← E.n4, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## The copies -/

/-- **`sol_memcpy_` and `sol_memmove_`** from the push on. -/
theorem copy_op (H : HostCallContract ver env sys) (g : HostSide) (hver : base.ver = ver)
    (hh : hash = SYS_SOL_MEMCPY ∨ hash = SYS_SOL_MEMMOVE)
    (hap : hash = SYS_SOL_MEMCPY → ¬ absDiffU64 (vm.getReg 1) (vm.getReg 2) < vm.getReg 3)
    (o : At base 30 z t) (E : Entry ver env L c vm F n z t) :
    OGo H g t (Out ver env L c vm hash F base z) := by
  have hlt : n < 4096 := by have := E.short; omega
  refine OGo.trans (push_run o (by decide +kernel) E.ready E.room).liftM fun t1 ⟨z1, o1, I1, _⟩ => ?_
  refine OGo.trans (find_run (k := 31) true o1 I1 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) E.r1 E.n4 E.pos hlt c.vm E.gaps).liftM fun t2 ⟨z2, I2, _, h2⟩ => ?_
  rcases h2 with o2 | ⟨o2, w1, -⟩
  · exact ((miss_run hver o2 I2).mono fun _ => .inl).liftM
  refine OGo.trans (o2.code [movR 16#5 13#5] (by decide +kernel) ⟨trivial, trivial⟩).liftM fun t3 o3 => ?_
  have I3 : In ver env L L vm.mem F z (exec [movR 16#5 13#5] z2) t3 :=
    I2.regs (o3.mem.trans o2.mem.symm) rfl ((Same.refl _ _).up (rd := 16#5) (by decide) _)
  refine OGo.trans (findTo_run (k := 35) (missLbl := 452) false o3 I3 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) E.r2 E.n4 E.pos hlt c.vm E.gaps).liftM fun t3' ⟨z3', I3', _, h3'⟩ => ?_
  -- Both fast hit (`38`) and cold lazy fallback (`452..465 -> 38`) establish `w1` in `x16` and `w2` in `x13` under some `L1`:
  have joined : OGo H g t3' (fun u => Refused ver env L vm.mem F base z u ∨
      ∃ L1 z4, In ver env L L1 vm.mem F z z4 u ∧ At base 38 z4 u ∧
        WinPtr L1 vm.mem (vm.getReg 1).toNat n true (z4.G 16#5) ∧
        WinPtr L1 vm.mem (vm.getReg 2).toNat n false (z4.G 13#5)) := by
    rcases h3' with oLazy | ⟨oHit, w2, h16⟩
    · refine OGo.trans (lazyCall_run H g hver (k := 452) oLazy I3' (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
        E.r2 E.g4 E.pos hlt) fun tl1 ⟨L1, zl1, Il1, hl1⟩ => ?_
      rcases hl1 with oMiss | ⟨ol1, w2'⟩
      · exact ((miss_run hver oMiss Il1).mono fun _ => .inl).liftM
      refine OGo.trans (ol1.code [movR 16#5 13#5] (by decide +kernel) ⟨trivial, trivial⟩).liftM fun tl2 ol2 => ?_
      have Il2 : In ver env L L1 vm.mem F z (exec [movR 16#5 13#5] zl1) tl2 :=
        Il1.regs (ol2.mem.trans ol1.mem.symm) rfl ((Same.refl _ _).up (rd := 16#5) (by decide) _)
      refine OGo.trans (find_run (k := 459) true ol2 Il2 (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) E.r1 E.n4 E.pos hlt c.vm E.gaps).liftM
        fun tl3 ⟨zl3, Il3, _, hl3⟩ => ?_
      rcases hl3 with oMiss | ⟨ol3, w1', h16'⟩
      · exact ((miss_run hver oMiss Il3).mono fun _ => .inl).liftM
      have h16' : zl3.G 16#5 = zl1.G 13#5 := h16'.trans (up_self zl1.G 16#5 (zl1.G 13#5))
      rw [← h16'] at w2'
      refine OGo.trans (swapWin_run (k := 462) ol3 Il3 (by decide +kernel)).liftM fun tl4 ⟨zl4, ol4, Il4, _, e16, e13⟩ => ?_
      refine ((At.b ol4 (j := 38) (by decide +kernel)).mono fun tl5 ol5 =>
        .inr ⟨L1, zl4, Il4.regs (ol5.mem.trans ol4.mem.symm) rfl (Same.refl _ _), ol5, ?_, ?_⟩).liftM
      · rw [e16]; exact w1'
      · rw [e13]; exact w2'
    · have h16 : z3'.G 16#5 = z2.G 13#5 := h16.trans (up_self z2.G 16#5 (z2.G 13#5))
      rw [← h16] at w1
      exact (Go.refl (.inr ⟨L, z3', I3', oHit, w1, w2⟩)).liftM
  refine OGo.trans joined fun t4 h4 => ?_
  rcases h4 with hRef | ⟨L1, z4, I4, o4, w1', w2'⟩
  · exact (Go.refl (.inl hRef)).liftM
  generalize hD : z4.G 16#5 = D at w1'
  generalize hS : z4.G 13#5 = S at w2'
  have hm4 := I4.ready.mapped
  have fD := win_fits w1' hm4
  have fS := win_fits w2' hm4
  obtain ⟨d, off, W, hwr, hoff, hv, hp, hfit⟩ := write_slice hm4 E.gaps w1' E.pos E.n3
  obtain ⟨buf, so, R, hso, hrd⟩ := read_slice hm4 E.gaps w2' E.pos E.n3
  -- which way (`38..41`: `mov x14, x4; sub x15, x16, x13; cmp x15, x14; b.cc 99`)
  refine (Go.trans (o4.code [movR 14#5 4#5, subR 15#5 16#5 13#5, cmpR 15#5 14#5] (by decide +kernel) ⟨trivial, trivial, trivial, trivial⟩) fun t5 o5 => ?_).liftM
  generalize hz5 : exec [movR 14#5 4#5, subR 15#5 16#5 13#5, cmpR 15#5 14#5] z4 = z5 at o5
  have s5 : Same [14#5, 15#5] z4.G z5.G := by rw [← hz5]; exact ((Same.refl _ _).up (rd := 14#5) (by decide) _).up (rd := 15#5) (by decide) _
  have M5 : z5.M = z4.M := by rw [← hz5]; rfl
  have g14 : z5.G 14#5 = BitVec.ofNat 64 n := by
    rw [← hz5]; show z4.G 4#5 = _; rw [I4.same _ (by decide)]; exact E.g4
  have g15 : z5.G 15#5 = D - S := by rw [← hz5, ← hD, ← hS]; rfl
  have f5 : z5.F Cond.cc = some (decide ((D - S).toNat < n)) := by
    have : z5.F Cond.cc = some (decide ((z5.G 15#5).toNat < (z5.G 14#5).toNat)) := by rw [← hz5]; exact cc_of _ _
    rw [this, g15, g14, nat64 hlt]
  have g13 : z5.G 13#5 = S := (s5 _ (by decide)).trans hS
  have g16 : z5.G 16#5 = D := (s5 _ (by decide)).trans hD
  have hsub : (D - S).toNat = (2 ^ 64 - S.toNat + D.toNat) % 2 ^ 64 := BitVec.toNat_sub _ _
  have dlt := D.isLt
  have slt := S.isLt
  have np := E.pos
  have fin : ∀ {z6 z7 : Sy} {t6 t7 : ArmState}, At base 228 z7 t7 → t6.mem = z6.M → z6.M = z4.M → Same [13#5, 14#5, 15#5, 16#5] z4.G z6.G → Done z6.M z7.M D (bytesAt z6.M S) 0 n → Same clob z6.G z7.G →
      Go t7 (Out ver env L c vm hash F base z) := by
    intro z6 z7 t6 t7 o7 hm6 M6 s6 hd s7
    have I6 : In ver env L L1 vm.mem F z z6 t6 := I4.regs (hm6.trans (M6.trans o4.mem.symm)) M6 (s6.mono (by decide))
    refine Go.mono (serve_run (data := blitBytesSlice (d.region vm.mem).data off buf so n) o7 I6 hm6 s7 hv hfit blit_size (fun i hi => ?_)
      (fun j hj ho => blit_out hso hoff (by rw [blit_size] at hj; exact hj) ho) (hp ▸ hd)) fun u S7 => .inr ⟨_, ?_, S7⟩
    · rw [blit_in hso hoff hi, ← hrd i hi, o4.mem, M6]
    · exact copy_answer hh E.cu0 E.cu E.n3 E.pos E.short hap R W hwr
  refine Go.trans (At.bc o5 (j := 99) (by decide +kernel) f5) fun t6 o6 => ?_
  by_cases hdir : (D - S).toNat < n
  · simp only [hdir, decide_true, ↓reduceIte] at o6
    refine Go.trans (o6.code [addR 13#5 13#5 14#5, addR 16#5 16#5 14#5] (by decide +kernel) ⟨trivial, trivial, trivial⟩) fun t7 o7 => ?_
    generalize hz7 : exec [addR 13#5 13#5 14#5, addR 16#5 16#5 14#5] z5 = z7 at o7
    have s7 : Same [13#5, 16#5] z5.G z7.G := by rw [← hz7]; exact ((Same.refl _ _).up (rd := 13#5) (by decide) _).up (rd := 16#5) (by decide) _
    have M7 : z7.M = z5.M := by rw [← hz7]; rfl
    refine Go.trans (down_run (S := S) (D := D) o7 (by rw [← hz7]; show z5.G 13#5 + z5.G 14#5 = _; rw [g13, g14]) (by rw [← hz7]; show z5.G 16#5 + z5.G 14#5 = _; rw [g16, g14])
      ((s7 _ (by decide)).trans g14) hlt fS fD (by omega)) fun t8 ⟨z8, o8, d8, s8⟩ => ?_
    exact Go.trans (At.b o8 (j := 228) (by decide +kernel)) fun t9 o9 => fin o9 o7.mem (M7.trans M5) ((s5.mono (by decide)).trans (s7.mono (by decide))) d8 s8
  · simp only [hdir, decide_false, Bool.false_eq_true, ↓reduceIte] at o6
    refine Go.trans (up_run (S := S) (D := D) o6 g13 g16 g14 hlt fS fD (by omega)) fun t8 ⟨z8, o8, d8, s8⟩ => ?_
    exact Go.trans (At.b o8 (j := 228) (by decide +kernel)) fun t9 o9 => fin o9 o6.mem M5 (s5.mono (by decide)) d8 s8

/-! ## The fill -/

theorem spread_byte (x : BitVec 64) {i : Nat} (hi : i < 8) :
    let a := BitVec.ofNat 64 (x.toNat % 2 ^ 8)
    let b := a + a <<< (8#6 : BitVec 6).toNat
    let d := b + b <<< (16#6 : BitVec 6).toNat
    (d + d <<< (32#6 : BitVec 6).toNat).extractLsByte i = x.setWidth 8 := by
  intro a b d
  have hv : x.toNat % 256 < 256 := Nat.mod_lt _ (by decide)
  generalize hq : x.toNat % 256 = q at hv
  have ea : a.toNat = q := by show (BitVec.ofNat 64 (x.toNat % 256)).toNat = q; rw [BitVec.toNat_ofNat, hq]; omega
  have eb : b.toNat = q * 0x101 := by
    show (a + a <<< 8).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ea]; omega
  have ed : d.toNat = q * 0x1010101 := by
    show (b + b <<< 16).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, eb]; omega
  have ee : (d + d <<< (32#6 : BitVec 6).toNat).toNat = q * 0x101010101010101 := by
    show (d + d <<< 32).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ed]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsByte, BitVec.extractLsb'_toNat, ee, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow, show x.toNat % 2 ^ 8 = q from hq]
  have key : ∀ (q : Fin 256) (i : Fin 8), q.val * 0x101010101010101 / 2 ^ (i.val * 8) % 2 ^ 8 = q.val := by decide +kernel
  exact key ⟨q, hv⟩ ⟨i, hi⟩

/-- **`sol_memset_`** from the push on. -/
theorem fill_op (hver : base.ver = ver) (o : At base 181 z t) (E : Entry ver env L c vm F n z t) :
    Go t (Out ver env L c vm SYS_SOL_MEMSET F base z) := by
  have hlt : n < 4096 := by have := E.short; omega
  refine Go.trans (push_run o (by decide +kernel) E.ready E.room) fun t1 ⟨z1, o1, I1, _⟩ => ?_
  refine Go.trans (find_run (k := 182) true o1 I1 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) E.r1 E.n4 E.pos hlt c.vm E.gaps) fun t2 ⟨z2, I2, _, h2⟩ => ?_
  rcases h2 with o2 | ⟨o2, w1, -⟩
  · exact (miss_run hver o2 I2).mono fun _ => .inl
  have hm := I2.ready.mapped
  obtain ⟨d, off, W, hwr, hoff, hv, hp, hfit⟩ := write_slice hm E.gaps w1 E.pos E.n3
  refine Go.trans (o2.code [ubfx 15#5 3#5 0 8, addLsl 15#5 15#5 15#5 8#6, addLsl 15#5 15#5 15#5 16#6, addLsl 15#5 15#5 15#5 32#6, movR 14#5 4#5] (by decide +kernel)
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩) fun t3 o3 => ?_
  generalize hz3 : exec [ubfx 15#5 3#5 0 8, addLsl 15#5 15#5 15#5 8#6, addLsl 15#5 15#5 15#5 16#6, addLsl 15#5 15#5 15#5 32#6, movR 14#5 4#5] z2 = z3 at o3
  have s3 : Same [14#5, 15#5] z2.G z3.G := by
    rw [← hz3]
    exact ((((Same.refl _ _).up (rd := 15#5) (by decide) _).up (rd := 15#5) (by decide) _).up (rd := 15#5) (by decide) _ |>.up (rd := 15#5) (by decide) _).up (rd := 14#5) (by decide) _
  have M3 : z3.M = z2.M := by rw [← hz3]; rfl
  have g3 : z2.G 3#5 = (vm.getReg 2).toBitVec := (I2.same _ (by decide)).trans E.r2
  have g15 : ∀ i, i < 8 → (z3.G 15#5).extractLsByte i = (vm.getReg 2).toBitVec.setWidth 8 := fun i hi => by
    rw [← spread_byte (vm.getReg 2).toBitVec hi, ← low8, ← g3, ← hz3]; rfl
  refine Go.trans (fill_run (D := z2.G 13#5) o3 (s3 _ (by decide)) g15 (by rw [← hz3]; show z2.G 4#5 = _; rw [I2.same _ (by decide)]; exact E.g4) hlt (win_fits w1 hm)) fun t4 ⟨z4, o4, d4, s4⟩ => ?_
  have I3 : In ver env L L vm.mem F z z3 t3 := I2.regs (o3.mem.trans (M3.trans o2.mem.symm)) M3 (s3.mono (by decide))
  refine Go.mono (serve_run (data := fillBytes (d.region vm.mem).data off n (vm.getReg 2).toUInt8) o4 I3 o3.mem s4 hv hfit (fillBytes_size _ off n _) (fun i hi => ?_)
    (fun j hj ho => ?_) (hp ▸ d4)) fun u S => .inr ⟨_, fill_answer E.cu0 E.cu E.n3 E.pos E.short W hwr, S⟩
  · rw [fill_get hoff, ite_eq_left (by omega)]; rfl
  · rw [fill_get hoff, ite_eq_right (by omega)]

#trjitt_verify_axioms copy_op
#trjitt_verify_axioms fill_op

end Trjitt.Backend.Arm64MemRoutine
