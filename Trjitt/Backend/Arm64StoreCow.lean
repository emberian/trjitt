import Trjitt.Backend.Arm64StoreRestore
import Trjitt.Backend.Arm64TableFill
import Trjitt.Backend.Arm64StoreGuest

/-!
# The copy-on-write block of the ARM64 store helper

`cowBlock` runs words 83 to the end of the store helper: the attempt limit, the trampoline check,
the save, the host call, the restore, the exit-code branch, the table rebuild and the jump back to
the lookup. It ends at the failure exit if the host refused, and otherwise back at the lookup with a
table entry that takes the store directly.
-/

namespace Trjitt.Backend.Arm64SlowMem
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.X64HostOracle (HostLayout HostSide GuestStoreOk)

/-- Words 83 to 86: at most two attempts, and only with a trampoline. -/
def cowHeadWords : List (BitVec 32) :=
  [Arm64Emit.encodeCmpImm64 21#5 2#12, encodeBcond Cond.cs (BitVec.ofInt 19 (-12)), encodeLdr64 xTmp2 xCtx 22#12,
   encodeCbz64 xTmp2 (BitVec.ofInt 19 (-14))]

/-- The words after the rebuild: the lookup's inputs again, and the jump back. -/
def cowTailWords (n : Nat) : List (BitVec 32) :=
  [encodeMovReg64 xWin0 xCallDepth, encodeMovReg64 xWin1 xFrameTop, encodeB (BitVec.ofInt 26 (-(108 + n : Nat)))]

/-- Words 83 to the end. -/
def cowWords (ver : Version) : List (BitVec 32) :=
  cowHeadWords ++ (saveWords ++ ([encodeBlr xTmp2] ++ (restoreWords ++
    ([encodeCbnz64 xTmp1 (BitVec.ofInt 19 (-42))] ++ (tableFillWords ver ++ cowTailWords (tableFillWords ver).length)))))

/-- A backward conditional branch. -/
theorem back19 (base : BitVec 64) (i d : Nat) (hi : d ≤ i) (hd : d ≤ 2 ^ 18) :
    wordAddr base i + BitVec.signExtend 64 (BitVec.ofInt 19 (-(d : Int)) ++ 0b00#2) = wordAddr base (i - d) := by
  have h := Arm64CoreSpecs.wordAddr_add_imm19 base i (i - d) (by omega) (by omega)
  rwa [show ((i - d : Nat) : Int) - (i : Int) = -(d : Int) by omega] at h

theorem back26 (base : BitVec 64) (i d : Nat) (hi : d ≤ i) (hd : d ≤ 2 ^ 25) :
    wordAddr base i + BitVec.signExtend 64 (BitVec.ofInt 26 (-(d : Int)) ++ 0b00#2) = wordAddr base (i - d) := by
  have h := Arm64CoreSpecs.wordAddr_add_imm26 base i (i - d) (by omega) (by omega)
  rwa [show ((i - d : Nat) : Int) - (i : Int) = -(d : Int) by omega] at h

/-- The limit and trampoline checks pass on a first attempt. -/
theorem cowHead {env : HostEnv} (base : BitVec 64) (i : Nat) (s : ArmState)
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None) (hw : HasWords base i s cowHeadWords)
    (hx : r (.GPR xCtx) s = env.ctx) (hk : (r (.GPR 21#5) s).toNat < 2) (htr : HostReady env s) :
    ∃ t, Cur base probeMask s (i + 4) t ∧ r (.GPR xTmp2) t = env.tramp s := by
  obtain ⟨s1, c1, g1, _, q1⟩ := (Cur.start hpc herr).step (j := i + 1)
    (stepSpec_cmpImm64 _ (wordAddr base i) 21#5 2#12)
    ⟨hpc, hw 0 (by decide)⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have z1 : ConditionHolds Cond.cs s1 = false := by
    refine (q1 .ge (by decide)).trans (decide_eq_false ?_)
    show ¬ (2 : Nat) ≤ (r (.GPR 21#5) s).toNat
    omega
  obtain ⟨s2, c2, g2, _⟩ := c1.step (j := i + 2) (stepSpec_bcond _ (wordAddr base (i + 1)) Cond.cs _)
    ⟨c1.pc, c1.fetch (hw 1 (by decide))⟩ (fun u hu => by
      rw [hu, z1, ite_eq_right (by decide)]; exact wordAddr_succ _ _)
  obtain ⟨s3, c3, g3, _, e3⟩ := c2.step (j := i + 3)
    (stepSpec_ldr64 _ (wordAddr base (i + 2)) xTmp2 xCtx 22#12 (by decide) (by decide))
    ⟨c2.pc, c2.fetch (hw 2 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [c2.frame.gpr xCtx (by decide), hx, show (BitVec.zeroExtend 64 22#12 <<< 3 : BitVec 64) = BitVec.ofNat 64 0xB0 by decide,
    read_congr (s := s) (by decide) (fun _ _ => congrFun c2.frame.mem_eq_of_pure _)] at e3
  have hn : r (.GPR xTmp2) s3 ≠ 0#64 := by rw [e3]; exact htr.nonnull
  obtain ⟨s4, c4, g4, _⟩ := c3.step (j := i + 4) (stepSpec_cbz64 _ (wordAddr base (i + 3)) xTmp2 _ (by decide))
    ⟨c3.pc, c3.fetch (hw 3 (by decide))⟩ (fun u hu => by
      rw [hu, ite_eq_right hn]; exact wordAddr_succ _ _)
  exact ⟨s4, c4.widen (by decide), (g4.gpr _ (by decide)).trans e3⟩

/-- What both ways out of the block keep, for a block entered at `s`. -/
structure CowKept (env : HostEnv) (s : ArmState) (S F : Nat) (v : UInt64) (t : ArmState) : Prop where
  err   : r .ERR t = .None
  prog  : t.program = s.program
  sp    : r (.GPR 31#5) t = r (.GPR 31#5) s
  regs  : ∀ k : Fin 11, r (.GPR (sbpfGpr k.val)) t = r (.GPR (sbpfGpr k.val)) s
  ctx   : r (.GPR xCtx) t = env.ctx
  link  : r (.GPR 30#5) t = r (.GPR 30#5) s
  cu    : r (.GPR xCu) t = r (.GPR xCu) s
  high  : ∀ rn : BitVec 5, 22 ≤ rn.toNat → rn.toNat ≤ 29 → r (.GPR rn) t = r (.GPR rn) s
  addr  : r (.GPR xWin0) t = v.toBitVec
  ready : HostReady env t
  /-- The native stack above the frame, except the region tables. -/
  above : ∀ x : BitVec 64, S ≤ x.toNat → x.toNat < env.stack.base.toNat + env.stack.len →
            (x.toNat < F ∨ F + 160 ≤ x.toNat) → t.mem x = s.mem x
  held  : RegsHeld env s t

/-- The block's two results. -/
inductive CowResult (ver : Version) (env : HostEnv) (L : HostLayout) (m : GuestMem) (base : BitVec 64) (i : Nat)
    (s : ArmState) (S F : Nat) (v : UInt64) (width : Nat) (t : ArmState) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop
  /-- The host refused: at the failure exit. -/
  | refused (kept : CowKept env s S F v t) (pc : r .PC t = wordAddr base (i - 11))
      (code : env.exitCode t ≠ 0)
      (mapped : ∃ L' : HostLayout, L'.flatPtr = L.flatPtr ∧ L'.opened = L.opened ∧ GuestMapped ver env L' m t)
      (tables : ∀ x : BitVec 64, F ≤ x.toNat → x.toNat < F + 160 → t.mem x = s.mem x)
  /-- The host served the store: back at the lookup, with a table entry that takes it. -/
  | served (kept : CowKept env s S F v t) (pc : r .PC t = wordAddr base (i - 74))
      (len : r (.GPR xWin1) t = BitVec.ofNat 64 width)
      (count : r (.GPR 21#5) t = r (.GPR 21#5) s + 1#64)
      (mapped : ∃ L' : HostLayout, L'.flatPtr = L.flatPtr ∧ GuestMapped ver env L' m t ∧
        L'.StoreHit v width)
      (tables : ∃ W : Nat → BitVec 64, (∀ o, o + 8 ≤ 0x118 → env.field64 t o = W o) ∧
        Cells t ((tableItems ver).map (Item.cell W F)).reverse)

theorem zext32_eq_zero {x : BitVec 32} : BitVec.setWidth 64 x = 0#64 ↔ x = 0 := by
  constructor
  · intro h
    have h := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
    have := x.isLt
    apply BitVec.eq_of_toNat_eq
    show x.toNat = 0
    omega
  · rintro rfl; rfl

/-- Registers the way back may write: those of the rebuild and `x17`. -/
def backMask : UInt32 := slotMask ||| regBit 17

theorem mask_mono {a b m : UInt32} (h : ((b &&& m) == 0) = true) (hab : a &&& b = a) : ((a &&& m) == 0) = true := by
  simp only [beq_iff_eq] at h ⊢
  rw [← hab, UInt32.and_assoc, h]
  apply UInt32.eq_of_toBitVec_eq
  simp

/-- The state back at the lookup, for a rebuild entered at `u`. -/
structure WentBack (ver : Version) (env : HostEnv) (F : Nat) (u t : ArmState) : Prop where
  err   : r .ERR t = .None
  prog  : t.program = u.program
  sp    : r (.GPR 31#5) t = r (.GPR 31#5) u
  gpr   : ∀ rn : BitVec 5, ((backMask &&& regBit rn.toNat) == 0) = true → r (.GPR rn) t = r (.GPR rn) u
  addr  : r (.GPR xWin0) t = r (.GPR xCallDepth) u
  len   : r (.GPR xWin1) t = r (.GPR xFrameTop) u
  mem   : ∀ a : BitVec 64, a.toNat < F ∨ F + 160 ≤ a.toNat → t.mem a = u.mem a
  cells : Cells t ((tableItems ver).map (Item.cell (fun o => env.field64 u o) F)).reverse

/-- **Rebuild and go back.** From the first word of the rebuild to the lookup. -/
theorem goBack (ver : Version) (env : HostEnv) (base : BitVec 64) (i : Nat) (hi : 106 ≤ i) (u : ArmState) (F : Nat)
    (hpc : r .PC u = wordAddr base i) (herr : r .ERR u = .None)
    (hw : HasWords base i u (tableFillWords ver ++ cowTailWords (tableFillWords ver).length))
    (hx : r (.GPR xCtx) u = env.ctx) (hF : (r (.GPR 29#5) u).toNat = F) (hFfit : F + 160 ≤ 2 ^ 64)
    (hC : env.ctx.toNat + 0x118 ≤ 2 ^ 64) (hsep : env.ctx.toNat + 0x118 ≤ F ∨ F + 160 ≤ env.ctx.toNat) :
    ∃ k t, StepN arm64HostMachine k u t ∧ r .PC t = wordAddr base (i - 106) ∧ WentBack ver env F u t := by
  obtain ⟨w5, w6⟩ := hw.append
  obtain ⟨t5, h5⟩ := rebuild ver base i u F env.ctx.toNat (fun o => env.field64 u o) hpc herr w5 hF (by rw [hx]) hFfit hC hsep
    (fun o _ => by rw [hx]; rfl)
  obtain ⟨t6, c6, g6, _, e6⟩ := (Cur.start h5.pc h5.err).step (j := i + (tableFillWords ver).length + 1)
    (stepSpec_movReg64 _ _ xWin0 xCallDepth (by decide) (by decide))
    ⟨h5.pc, fetch_prog h5.prog (w6 0 (by simp [cowTailWords]))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  obtain ⟨t7, c7, g7, _, e7⟩ := c6.step (j := i + (tableFillWords ver).length + 2)
    (stepSpec_movReg64 _ (wordAddr base (i + (tableFillWords ver).length + 1)) xWin1 xFrameTop (by decide) (by decide))
    ⟨c6.pc, c6.fetch (fetch_prog h5.prog (w6 1 (by simp [cowTailWords])))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have hT : (tableFillWords ver).length ≤ 100 := by cases ver <;> decide
  obtain ⟨t8, c8, g8, _⟩ := c7.step (j := i - 106)
    (stepSpec_b _ (wordAddr base (i + (tableFillWords ver).length + 2)) _)
    ⟨c7.pc, c7.fetch (fetch_prog h5.prog (w6 2 (by simp [cowTailWords])))⟩ (fun u hu => by
      rw [hu]
      have := back26 base (i + (tableFillWords ver).length + 2) (108 + (tableFillWords ver).length) (by omega) (by omega)
      rwa [show i + (tableFillWords ver).length + 2 - (108 + (tableFillWords ver).length) = i - 106 by omega] at this)
  have m8 : t8.mem = t5.mem := c8.frame.mem_eq_of_pure
  obtain ⟨n5, rr5⟩ := h5.run
  obtain ⟨n8, rr8⟩ := c8.run
  refine ⟨_, t8, rr5.trans rr8, c8.pc, c8.frame.err, c8.frame.prog.trans h5.prog, c8.frame.sp.trans h5.sp,
    fun rn h => (c8.frame.gpr rn (mask_mono h (by decide))).trans (h5.gpr rn (mask_mono h (by decide))), ?_, ?_,
    fun a ha => (congrFun m8 a).trans (h5.mem a ha), h5.cells.keep m8⟩
  · rw [g8.gpr _ (by decide), g7.gpr _ (by decide), e6]; exact h5.gpr _ (by decide)
  · rw [g8.gpr _ (by decide), e7, g6.gpr _ (by decide)]; exact h5.gpr _ (by decide)

/-- **The copy-on-write block.** -/
theorem cowBlock {ver : Version} {env : HostEnv} {sys : SyscallHandler} {L : HostLayout} {m : GuestMem}
    (H : HostCallContract ver env sys) (base : BitVec 64) (i : Nat) (hi : 74 ≤ i) (s : ArmState) (g : HostSide)
    (S F : Nat) (v : UInt64) (width : Nat)
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None) (hw : HasWords base i s (cowWords ver))
    (hsp : CheckSPAlignment s) (hx : r (.GPR xCtx) s = env.ctx) (hS : (r (.GPR 31#5) s).toNat = S)
    (hF : (r (.GPR 29#5) s).toNat = F) (hlo : env.stack.base.toNat + 112 ≤ S) (hSF : S ≤ F)
    (hhi : F + 160 ≤ env.stack.base.toNat + env.stack.len)
    (hwf : EnvWf env) (hm : GuestMapped ver env L m s) (htr : HostReady env s) (hk : (r (.GPR 21#5) s).toNat < 2)
    (hwd : 1 ≤ width ∧ width ≤ 8)
    (hv : r (.GPR xWin0) s = v.toBitVec) (hn : r (.GPR xWin1) s = BitVec.ofNat 64 width) :
    ∃ k t, StepN (oracleMachine H) k (s, g) (t, g) ∧ CowResult ver env L m base i s S F v width t ∧
      (GuestStoreOk m v width → (∀ cu u, FaultEntry ver env L m v width cu u → H.canServe u) →
        r .PC t = wordAddr base (i - 74)) := by
  obtain ⟨w0, hw⟩ := hw.append
  obtain ⟨w1, hw⟩ := hw.append
  obtain ⟨w2, hw⟩ := hw.append
  obtain ⟨w3, hw⟩ := hw.append
  obtain ⟨w4, hw⟩ := hw.append
  obtain ⟨s1, c1, t1⟩ := cowHead base i s hpc herr w0 hx hk htr
  have m1 : s1.mem = s.mem := c1.frame.mem_eq_of_pure
  have f1 : ∀ rn : BitVec 5, ((probeMask &&& regBit rn.toNat) == 0) = true → r (.GPR rn) s1 = r (.GPR rn) s :=
    fun rn h => c1.frame.gpr rn h
  have tr1 : env.tramp s1 = env.tramp s := read_congr (by decide) (fun _ _ => congrFun m1 _)
  have hm1 : GuestMapped ver env L m s1 := hm.frame (fun _ _ a _ _ => congrFun m1 a) (fun _ _ => congrFun m1 _)
  obtain ⟨k2, t2, r2, back, live⟩ := hostFault H base (i + 4) s1 g S v width c1.pc c1.frame.err (w1.keep c1)
    ((w2.keep c1) 0 (by decide)) (CheckSPAlignment_of_r_sp_eq c1.frame.sp hsp) ((f1 _ (by decide)).trans hx)
    (by rw [c1.frame.sp]; exact hS) hlo (by omega) hwf hm1 (htr.congr hwf (fun x _ => congrFun m1 x))
    (by rw [t1, tr1]) hwd ((f1 _ (by decide)).trans hv) ((f1 _ (by decide)).trans hn)
  have hSlt : S < 2 ^ 64 := by rw [← hS]; exact (r (.GPR 31#5) s).isLt
  obtain ⟨k3, u, r3, rs⟩ := restore back ((f1 _ (by decide)).trans hx) (by omega) hSlt (w3.keep c1)
  have pu : u.program = s.program := rs.prog.trans c1.frame.prog
  have xu : r (.GPR xCtx) u = env.ctx := rs.ctx.trans ((f1 _ (by decide)).trans hx)
  have codeEq : env.exitCode u = env.exitCode t2 := read_congr (by decide) (fun _ _ => congrFun rs.mem _)
  -- the branch on the exit code
  obtain ⟨u1, c4, g4, p4⟩ := (Cur.start rs.pc rs.err).step
    (j := if env.exitCode t2 = 0 then i + 4 + 27 + 1 else i - 11)
    (stepSpec_cbnz64 _ (wordAddr base (i + 4 + 27)) xTmp1 _ (by decide))
    ⟨rs.pc, fetch_prog pu (w4 0 (by decide))⟩ (fun x hx => by
      rw [hx, rs.code]
      by_cases h0 : env.exitCode t2 = 0
      · rw [ite_eq_left h0, ite_eq_right (fun h => h (zext32_eq_zero.mpr h0))]
        exact wordAddr_succ _ _
      · rw [ite_eq_right h0, ite_eq_left (fun h => h0 (zext32_eq_zero.mp h))]
        have := back19 base (i + 4 + 27) 42 (by omega) (by decide)
        rwa [show i + 4 + 27 - 42 = i - 11 by omega] at this)
  have mu1 : u1.mem = t2.mem := g4.mem_eq_of_pure.trans rs.mem
  have gu1 : ∀ rn, r (.GPR rn) u1 = r (.GPR rn) u := fun rn => g4.gpr rn (by simp)
  have hcs' := hwf.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs'
  dsimp only at hcs'
  have kept1 : ∀ {x : ArmState}, r .ERR x = .None → x.program = u1.program →
      (∀ rn : BitVec 5, ((backMask &&& regBit rn.toNat) == 0) = true → r (.GPR rn) x = r (.GPR rn) u1) →
      r (.GPR 31#5) x = r (.GPR 31#5) u1 → r (.GPR xWin0) x = v.toBitVec →
      (∀ a : BitVec 64, a.toNat < F ∨ F + 160 ≤ a.toNat → x.mem a = u1.mem a) → CowKept env s S F v x := by
    intro x hxe hxp hxg hxs hxw hxm
    have old : ∀ rn : BitVec 5, ((backMask &&& regBit rn.toNat) == 0) = true → r (.GPR rn) s1 = r (.GPR rn) s :=
      fun rn h => f1 rn (mask_mono h (by decide))
    have guestMask : ∀ k : Fin 11, ((backMask &&& regBit (sbpfGpr k.val).toNat) == 0) = true := by decide
    have highMask : ∀ y : Fin 32, 22 ≤ y.val → y.val ≤ 29 → ((backMask &&& regBit y.val) == 0) = true := by decide
    refine ⟨hxe, hxp.trans (g4.prog.trans pu), ?_, fun k => ?_, ?_, ?_, ?_, fun rn h1 h2 => ?_, hxw,
      back.ready.congr hwf (fun a ha => (hxm a (by have := hwf.ready_apart ha; omega)).trans (congrFun mu1 a)), fun a h1 h2 h3 => ?_,
      fun a h1 h2 => (hxm a (by have := hwf.ctx_stack; unfold HostSpan.disjoint HostEnv.ctxSpan at this; dsimp only at this; omega)).trans
        ((congrFun mu1 a).trans ((back.held a h1 h2).trans (congrFun m1 a)))⟩
    · rw [hxs, g4.sp, rs.sp, ← hS, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · exact (hxg _ (guestMask k)).trans ((gu1 _).trans ((rs.regs k).trans (old _ (guestMask k))))
    · exact (hxg _ (by decide)).trans ((gu1 _).trans xu)
    · exact (hxg _ (by decide)).trans ((gu1 _).trans (rs.link.trans (old _ (by decide))))
    · exact (hxg _ (by decide)).trans ((gu1 _).trans (rs.cu.trans (old _ (by decide))))
    · have hmk := highMask rn.toFin h1 h2
      exact (hxg rn hmk).trans ((gu1 rn).trans ((rs.high rn (by omega) h2).trans ((back.saved rn h1 h2).trans (old rn hmk))))
    · exact (hxm a h3).trans ((congrFun mu1 a).trans ((back.above a h1 h2).trans (congrFun m1 a)))
  obtain ⟨_, hres⟩ := back.result
  obtain ⟨L', hfp, hmap, hser, hshut⟩ := hres.remap
  have hmu1 : GuestMapped ver env L' m u1 := hmap.frame (fun _ _ a _ _ => congrFun mu1 a) (fun _ _ => congrFun mu1 _)
  have w0u : r (.GPR xWin0) u1 = v.toBitVec := (gu1 _).trans rs.addr
  obtain ⟨n1, rr1⟩ := c1.run
  obtain ⟨n4, rr4⟩ := c4.run
  have runU := (((stepN_oracle H g rr1).trans r2).trans (stepN_oracle H g r3)).trans (stepN_oracle H g rr4)
  by_cases h0 : env.exitCode t2 = 0
  · -- served: rebuild the tables and go back
    have pc1 : r .PC u1 = wordAddr base (i + 4 + 27 + 1) := by rw [c4.pc, ite_eq_left h0]
    obtain ⟨hit, _⟩ := hser h0
    have hcc := hwf.ctx_canon
    have hsc := hwf.stack_canon
    have hcs := hwf.ctx_stack
    unfold HostSpan.canonicalLa48 la48UserLimit HostEnv.ctxSpan at hcc
    unfold HostSpan.canonicalLa48 la48UserLimit at hsc
    unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
    dsimp only at hcc hcs
    have xu1 : r (.GPR xCtx) u1 = env.ctx := (gu1 _).trans xu
    have fu1 : (r (.GPR 29#5) u1).toNat = F := by
      rw [gu1, rs.high _ (by decide) (by decide), back.saved _ (by decide) (by decide), f1 _ (by decide)]; exact hF
    obtain ⟨n8, t8, rr8, pc8, wb⟩ := goBack ver env base (i + 4 + 27 + 1) (by omega) u1 F pc1 g4.err
      (fun k hk => fetch_prog (g4.prog.trans pu) (hw k hk)) xu1 fu1 (by omega) (by omega) (by omega)
    have pc8 : r .PC t8 = wordAddr base (i - 74) := by rw [pc8, show i + 4 + 27 + 1 - 106 = i - 74 by omega]
    have hd : ∀ rn : BitVec 5, 19 ≤ rn.toNat → rn.toNat ≤ 29 → r (.GPR rn) u1 = r (.GPR rn) t2 :=
      fun rn h1 h2 => (gu1 rn).trans (rs.high rn h1 h2)
    have v8 : r (.GPR xWin0) t8 = v.toBitVec := by rw [wb.addr, hd _ (by decide) (by decide)]; exact back.addr
    have n8' : r (.GPR xWin1) t8 = BitVec.ofNat 64 width := by rw [wb.len, hd _ (by decide) (by decide)]; exact back.len
    have hm8 : GuestMapped ver env L' m t8 := by
      refine hmu1.frame (fun sp hsp' a h1 h2 => wb.mem a ?_) (fun j hj => wb.mem _ ?_)
      · have hdj := (hmu1.owned_sep sp hsp').2
        unfold HostSpan.disjoint at hdj
        omega
      · rw [hwf.ctx_add (by omega)]; omega
    refine ⟨_, t8, runU.trans (stepN_oracle H g rr8),
      .served (kept1 wb.err wb.prog wb.gpr wb.sp v8 wb.mem) pc8 n8' ?_ ⟨L', hfp, hm8, hit⟩
        ⟨fun o => env.field64 u1 o, fun o ho => ?_, wb.cells⟩, fun _ _ => pc8⟩
    · rw [wb.gpr _ (by decide), hd _ (by decide) (by decide), back.count, f1 _ (by decide)]
    · refine read_congr (by decide) (fun k hk => wb.mem _ ?_)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, hwf.ctx_add (by omega)]
      omega
  · -- refused
    have pc1 : r .PC u1 = wordAddr base (i - 11) := by rw [c4.pc, ite_eq_right h0]
    refine ⟨_, u1, runU, .refused (kept1 g4.err rfl (fun _ _ => rfl) rfl w0u (fun _ _ => rfl)) pc1 ?_
      ⟨L', hfp, hshut h0, hmu1⟩ (fun x h1 h2 => ?_), fun hok hs => absurd (live hok (fun u hu => hs _ u hu)) h0⟩
    · have : env.exitCode u1 = env.exitCode t2 := read_congr (by decide) (fun _ _ => congrFun mu1 _)
      rw [this]; exact h0
    · exact (congrFun mu1 x).trans ((back.above x (by omega) (by omega)).trans (congrFun m1 x))

#trjitt_verify_axioms goBack
#trjitt_verify_axioms cowBlock
#trjitt_verify_axioms cowHead

end Trjitt.Backend.Arm64SlowMem
