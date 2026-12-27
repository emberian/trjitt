-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.SkewReadNative
import Trjitt.Backend.Arm64LoadLazy

/-! The successful first-read path of the ARM64 helper. The saved call
frame, branch to the host, exact table update and pure retry are kept
together. The generic helper permits other host implementations and hides
which layout was returned. Here the host is the combined reader. -/
namespace Trjitt.Backend.Arm64SlowMem.LazyReader
open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64CoreSpecs
open Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.GuestStore
open Trjitt.Backend.X64HostOracle (HostLayout HostSide Candidate ExtEntry Owner Apart span TableOk GuestLoadOk ReadableTable
  flatPtrOff flatLenOff)
open Trjitt.Backend.X64StoreFaultGuest (Within)
open Trjitt.Backend.X64OpSimMem (WinPtr)

open Trjitt.Ir
open X64HostOracle (Capacity SkewTableOk Opens)
open SkewReadTrace (Access)

/-- ISA prefix, BLR, one host call, and ISA suffix. -/
def Once {C : Capacity} {m : GuestMem} (R : SkewReadTrace.Reader HostedState C m)
    (L : HostLayout) (x : Access) (row : Nat) (g : HostSide) (s t : ArmState) : Prop :=
  ∃ n u q b k, StepN arm64HostMachine n s u ∧ RegBranch u q ∧
    R.callback L x row (q,g) (b,g) ∧ StepN arm64HostMachine k b t

section
variable {C : Capacity} {m : GuestMem} {R : SkewReadTrace.Reader HostedState C m}
  {L : HostLayout} {x : Access} {row : Nat} {g : HostSide} {s t z : ArmState} {n : Nat}

theorem Once.before (h : Once R L x row g s t) (p : StepN arm64HostMachine n z s) :
    Once R L x row g z t := by
  obtain ⟨i,u,q,b,k,front,branch,call,back⟩ := h
  exact ⟨n+i,u,q,b,k,p.trans front,branch,call,back⟩

theorem Once.after (h : Once R L x row g s t) (p : StepN arm64HostMachine n t z) :
    Once R L x row g s z := by
  obtain ⟨i,u,q,b,k,front,branch,call,back⟩ := h
  exact ⟨i,u,q,b,k+n,front,branch,call,back.trans p⟩

theorem Once.steps {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    {hwf : EnvWf env} {hsys : MemorySyscalls sys} {hmem : env.answers = true → MemSyscalls.BuiltinMem sys}
    (h : Once (probes C m ver env hwf hsys hmem) L x row g s t) (valid : x.Valid m) :
    (∃ k, 0 < k ∧ StepN (oracleMachine (full C ver env hwf hsys hmem)) k (s,g) (t,g)) ∧
    SkewReadTrace.Run C m L [x] (L.openRow C row) [row] := by
  obtain ⟨i,u,q,b,k,front,branch,call,back⟩ := h
  obtain ⟨step,miss,req,_⟩ := (probes C m ver env hwf hsys hmem).sound call valid
  let H := full C ver env hwf hsys hmem
  have reach : StepN (oracleMachine H) (k+1+1) (u,g) (t,g) :=
    .succ (ms₁ := (q,g)) (.inl ⟨.inr branch,rfl⟩)
      (.succ (ms₁ := (b,g)) step (stepN_oracle H g back))
  exact ⟨⟨i+(k+1+1), by omega, (stepN_oracle H g front).trans reach⟩,
    .openOne miss req (req.hit m) (.done _)⟩
end

/-- The stack cells and fault words determine the invocation. Retain its
actual reply before restoring the spilled register file. -/
private theorem saved_call
    {ver : Version} {env : HostEnv} {sys : SyscallHandler} {L : HostLayout} {m : GuestMem}
    {C : Capacity} {acct row : Nat}
    (hsys : MemorySyscalls sys) (hmem : env.answers = true → MemSyscalls.BuiltinMem sys)
    (base : BitVec 64) (i : Nat) (s : ArmState) (g : HostSide)
    (S : Nat) (v : UInt64) (width : Nat)
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None)
    (hw : HasWords base i s loadSaveWords)
    (hblr : fetch_inst (wordAddr base (i + 16)) s = some (encodeBlr xTmp2))
    (hsp : CheckSPAlignment s) (hx : r (.GPR xCtx) s = env.ctx) (hS : (r (.GPR 31#5) s).toNat = S)
    (hlo : env.stack.base.toNat + 112 ≤ S) (hhi : S ≤ env.stack.base.toNat + env.stack.len)
    (hwf : EnvWf env) (hm : GuestMapped ver env L m s (SkewTableOk C)) (htr : HostReady env s)
    (ht2 : r (.GPR xTmp2) s = env.tramp s) (miss : ¬ L.LoadHit m v width) (hwd : 1 ≤ width ∧ width < 2 ^ 32)
    (hv : r (.GPR xWin0) s = v.toBitVec) (hn : r (.GPR xWin1) s = BitVec.ofNat 64 width)
    (valid : SkewReadTrace.Access.Valid ⟨acct, v, width⟩ m) (req : Opens C L v width row) :
    ∃ t, Once (probes C m ver env hwf hsys hmem) L ⟨acct,v,width⟩ row g s t ∧
      GuestMapped ver env (L.openRow C row) m t (SkewTableOk C) ∧
      LoadBack ver env L m base i s v width S t (SkewTableOk C) := by
  let H := full C ver env hwf hsys hmem
  let R := probes C m ver env hwf hsys hmem
  have hcs := hwf.ctx_stack
  have hcc := hwf.ctx_canon
  have hsc := hwf.stack_canon
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  unfold HostSpan.canonicalLa48 la48UserLimit HostEnv.ctxSpan at hcc
  unfold HostSpan.canonicalLa48 la48UserLimit at hsc
  dsimp only at hcs hcc
  obtain ⟨k1, u, r1, h1⟩ := loadSave base i s env.ctx.toNat S hpc herr hw hsp (by rw [hx]) hS (by omega) (by omega) (by omega)
  have x1 : r (.GPR xCtx) u = env.ctx := (h1.gpr _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx
  have ctxAt : ∀ d, d ≤ 0x118 → env.ctx + BitVec.ofNat 64 d = BitVec.ofNat 64 (env.ctx.toNat + d) := by
    intro d hd
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have tr1 : env.tramp u = env.tramp s := by
    unfold HostEnv.tramp HostEnv.field64
    refine read_congr (by decide) (fun k hk => h1.mem _ ?_)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hwf.ctx_add (by omega)]
    unfold SaveArea
    omega
  have t2u : r (.GPR xTmp2) u = env.tramp u :=
    (h1.gpr _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ht2.trans tr1.symm)
  generalize hq : w .PC (r (.GPR xTmp2) u) (w (.GPR 30#5) (r .PC u + 4#64) u) = q
  have qm : q.mem = u.mem := by rw [← hq]; simp only [ArmState.mem_w_eq_mem]
  have qr : ∀ rn : BitVec 5, rn ≠ 30#5 → r (.GPR rn) q = r (.GPR rn) u := by
    intro rn h; rw [← hq, r_of_w_different (by simp), r_of_w_different (by simp [h])]
  have qerr : r .ERR q = .None := by
    rw [← hq, r_of_w_different (by decide), r_of_w_different (by decide)]; exact h1.err
  have qprog : q.program = u.program := by rw [← hq]; simp only [w_program]
  have rdq : ∀ (n : Nat) (a : BitVec 64), n < 2 ^ 64 → read_mem_bytes n a q = read_mem_bytes n a u :=
    fun n a hn => read_congr hn (fun _ _ => congrFun qm _)
  have trq : HostReady env q := htr.congr hwf (fun x hx => (congrFun qm x).trans (h1.mem x (by
    have := hwf.ready_apart hx
    unfold SaveArea; omega)))
  have cell : ∀ (d n : Nat) (val : BitVec (n * 8)), d ≤ 0x118 → n < 2 ^ 64 →
      (⟨BitVec.ofNat 64 (env.ctx.toNat + d), env.ctx.toNat + d, n, val⟩ : Cell) ∈ savedLoadCells s env.ctx.toNat S →
      read_mem_bytes n (env.ctx + BitVec.ofNat 64 d) q = val := by
    intro d n val hd hn hc
    rw [rdq n _ hn, ctxAt d hd]
    exact h1.cells.get hc
  have spq : r (.GPR 31#5) q = BitVec.ofNat 64 (S - 112) := (qr _ (by decide)).trans h1.sp
  have spn : (BitVec.ofNat 64 (S - 112)).toNat = S - 112 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have entry : LoadFaultEntry ver env L m v width (r (.GPR xCu) s) q (SkewTableOk C) := by
    refine ⟨⟨(qr _ (by decide)).trans x1, ?_, by rw [spq, spn]; omega, qerr⟩, ?_, ?_, ?_, hwd.1, hwd.2, ?_, ?_, ?_, miss⟩
    · have ha : Aligned (r (.GPR 31#5) u) 4 := by
        simpa only [CheckSPAlignment, read_gpr, BitVec.setWidth_eq] using h1.align
      rw [spq, ← h1.sp]
      exact aligned4_mod ha
    · exact cell 0x104 4 1#32 (by omega) (by decide) (by simp [savedLoadCells])
    · exact (cell 0xF8 8 (r (.GPR xWin0) s) (by omega) (by decide) (by simp [savedLoadCells])).trans hv
    · refine (cell 0x100 4 (BitVec.setWidth 32 (r (.GPR xWin1) s)) (by omega) (by decide) (by simp [savedLoadCells])).trans ?_
      rw [hn]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    · exact cell 0x60 4 0#32 (by omega) (by decide) (by simp [savedLoadCells])
    · exact cell 0x58 8 (r (.GPR xCu) s) (by omega) (by decide) (by simp [savedLoadCells])
    · exact mapped_saveArea hm hwf hlo hhi (fun x hx => (congrFun qm x).trans (h1.mem x hx))
  obtain ⟨t, g', hc⟩ := H.returns (g := g) (.inl (.inr ⟨L, m, v, width, _, entry⟩))
  obtain ⟨hres, hg⟩ := H.load_sound hc entry
  subst g'
  have ab := H.aapcs hc
  have hf16 : fetch_inst (r .PC u) u = some (encodeBlr xTmp2) := by
    rw [h1.pc]; exact fetch_prog h1.prog hblr
  have branch : RegBranch u q := by
    refine ⟨h1.err, xTmp2, .inl ⟨hf16, ?_⟩⟩
    rw [← hq]
    simp [read_gpr_zr, read_gpr, xTmp2]
  have atQ : AtCallback env q := by
    have jump : r .PC q = env.tramp u := by rw [← hq, r_of_w_same, t2u]
    exact ⟨(qr _ (by decide)).trans x1, jump.trans (rdq 8 _ (by decide)).symm,
      by rw [jump, tr1]; exact htr.outside⟩
  have request : R.callback L ⟨acct,v,width⟩ row (q,g) (t,g) :=
    ⟨req.cand, ⟨_, entry⟩, atQ, hc⟩
  have pc : r .PC t = r .PC u + 4#64 := by
    rw [ab.pc, ← hq, r_of_w_different (by decide), r_of_w_same]
  have high : ∀ x : BitVec 64, S - 112 ≤ x.toNat → x.toNat < env.stack.base.toNat + env.stack.len → t.mem x = u.mem x :=
    fun x h1' h2' => (ab.frames x (by rw [spq, spn]; exact h1') h2').trans (congrFun qm x)
  have keep : ∀ rn : BitVec 5, 19 ≤ rn.toNat → rn.toNat ≤ 29 → r (.GPR rn) t = r (.GPR rn) u := by
    intro rn h1' h2'
    exact (ab.saved rn h1' h2').trans (qr rn (by rintro rfl; revert h2'; decide))
  have takeEq : (savedLoadCells s env.ctx.toNat S).take 7 = (savedCells s env.ctx.toNat S).take 7 := rfl
  refine ⟨t, ⟨k1,u,q,t,0,r1,branch,request,.zero _⟩, (R.sound request valid).2.2.2,
    ?_, ab.err, ab.program.trans (qprog.trans h1.prog),
    ab.sp.trans spq, CheckSPAlignment_of_r_sp_eq (ab.sp.trans (qr _ (by decide))) h1.align,
    (keep _ (by decide) (by decide)).trans (h1.addr.trans hv), (keep _ (by decide) (by decide)).trans (h1.width.trans hn),
    (keep _ (by decide) (by decide)).trans h1.count, fun rn h2 h3 => (keep rn (by omega) h3).trans (h1.gpr rn ?_ ?_ ?_ ?_ ?_),
    ?_, fun x h2 h3 => (high x (by omega) h3).trans (h1.mem x ?_),
    fun x h2 h3 => (hres.regs x h2 h3).trans ((congrFun qm x).trans (h1.mem x ?_)), ⟨_, hres⟩, H.load_live hc entry,
    ab.ready trq⟩
  · rw [pc, h1.pc, wordAddr_succ]
  all_goals first
    | (rintro rfl; revert h2 h3; decide)
    | skip
  · rw [← takeEq]
    intro c hc'
    have hin := h1.cells c (List.mem_of_mem_take hc')
    refine ⟨hin.1, hin.2.1, (read_congr (by have := hin.2.1.2; omega) (fun k hk => high _ ?_ ?_)).trans hin.2.2⟩ <;>
      rw [add_toNat (by have := hin.2.1.1; omega), hin.1] <;>
      simp only [savedLoadCells, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hc' <;>
      rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hk ⊢ <;> omega
  all_goals (unfold SaveArea; omega)


/-- Back at the lookup branch with the selected row open, all other
rows unchanged and both region tables refreshed. -/
private theorem refresh
    {ver : Version} {env : HostEnv} {sys : SyscallHandler} {L : HostLayout} {m : GuestMem}
    {C : Capacity} {acct row : Nat}
    (hsys : MemorySyscalls sys) (hmem : env.answers = true → MemSyscalls.BuiltinMem sys)
    (base : BitVec 64) (i : Nat) (hi : 77 ≤ i) (s : ArmState) (g : HostSide)
    (S F : Nat) (v : UInt64) (width : Nat)
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None) (hw : HasWords base i s (lazyWords ver))
    (hsp : CheckSPAlignment s) (hx : r (.GPR xCtx) s = env.ctx) (hS : (r (.GPR 31#5) s).toNat = S)
    (hF : (r (.GPR 29#5) s).toNat = F) (hlo : env.stack.base.toNat + 112 ≤ S) (hSF : S ≤ F)
    (hhi : F + 160 ≤ env.stack.base.toNat + env.stack.len)
    (hwf : EnvWf env) (hm : GuestMapped ver env L m s (SkewTableOk C)) (htr : HostReady env s) (hk : (r (.GPR 21#5) s).toNat < 2)
    (miss : ¬ L.LoadHit m v width) (hwd : 1 ≤ width ∧ width < 2 ^ 32)
    (hv : r (.GPR xWin0) s = v.toBitVec) (hn : r (.GPR xWin1) s = BitVec.ofNat 64 width)
    (valid : SkewReadTrace.Access.Valid ⟨acct, v, width⟩ m) (req : Opens C L v width row) :
    ∃ t, Once (probes C m ver env hwf hsys hmem) L ⟨acct,v,width⟩ row g s t ∧
      CowKept env s S F v t ∧ r .PC t = wordAddr base (i - 77) ∧
      r (.GPR xWin1) t = BitVec.ofNat 64 width ∧
      HostMem ver env (L.openRow C row) m F t (SkewTableOk C) := by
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
  have hm1 : GuestMapped ver env L m s1 (SkewTableOk C) := hm.frame (fun _ _ a _ _ => congrFun m1 a) (fun _ _ => congrFun m1 _)
  obtain ⟨t2, r2, hmap, back⟩ := saved_call hsys hmem base (i + 4) s1 g S v width c1.pc c1.frame.err (w1.keep c1)
    ((w2.keep c1) 0 (by decide)) (CheckSPAlignment_of_r_sp_eq c1.frame.sp hsp) ((f1 _ (by decide)).trans hx)
    (by rw [c1.frame.sp]; exact hS) hlo (by omega) hwf hm1 (htr.congr hwf (fun x _ => congrFun m1 x))
    (by rw [t1, tr1]) miss hwd ((f1 _ (by decide)).trans hv) ((f1 _ (by decide)).trans hn) valid req
  have hSlt : S < 2 ^ 64 := by rw [← hS]; exact (r (.GPR 31#5) s).isLt
  obtain ⟨k3, u, r3, rs⟩ := restoreLoad back ((f1 _ (by decide)).trans hx) (by omega) hSlt (w3.keep c1)
  have pu : u.program = s.program := rs.prog.trans c1.frame.prog
  have xu : r (.GPR xCtx) u = env.ctx := rs.ctx.trans ((f1 _ (by decide)).trans hx)
  have h0 := back.live valid.ok
  obtain ⟨u1, c4, g4, _⟩ := (Cur.start rs.pc rs.err).step (j := i + 4 + 27 + 1)
    (stepSpec_cbnz64 _ (wordAddr base (i + 4 + 27)) xTmp1 _ (by decide))
    ⟨rs.pc, fetch_prog pu (w4 0 (by decide))⟩ (fun x hx => by
      rw [hx, rs.code, ite_eq_right (fun h => h (zext32_eq_zero.mpr h0))]
      exact wordAddr_succ _ _)
  have mu1 : u1.mem = t2.mem := g4.mem_eq_of_pure.trans rs.mem
  have gu1 : ∀ rn, r (.GPR rn) u1 = r (.GPR rn) u := fun rn => g4.gpr rn (by simp)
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
      back.ready.congr hwf (fun a ha => (hxm a (by have := hwf.ready_apart ha; omega)).trans (congrFun mu1 a)),
      fun a h1 h2 h3 => ?_,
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
  let L' := L.openRow C row
  have hmu1 : GuestMapped ver env L' m u1 (SkewTableOk C) := hmap.frame (fun _ _ a _ _ => congrFun mu1 a) (fun _ _ => congrFun mu1 _)
  obtain ⟨n1, rr1⟩ := c1.run
  obtain ⟨n4, rr4⟩ := c4.run
  have pc1 := c4.pc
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
  obtain ⟨n8, t8, rr8, pc8, wb⟩ := goBackLoad ver env base (i + 4 + 27 + 1) (by omega) u1 F pc1 g4.err
    (fun k hk => fetch_prog (g4.prog.trans pu) (hw k hk)) xu1 fu1 (by omega) (by omega) (by omega)
  have pc8 : r .PC t8 = wordAddr base (i - 77) := by rw [pc8, show i + 4 + 27 + 1 - 109 = i - 77 by omega]
  have hd : ∀ rn : BitVec 5, 19 ≤ rn.toNat → rn.toNat ≤ 29 → r (.GPR rn) u1 = r (.GPR rn) t2 :=
    fun rn h1 h2 => (gu1 rn).trans (rs.high rn h1 h2)
  have v8 : r (.GPR xWin0) t8 = v.toBitVec := by rw [wb.addr, hd _ (by decide) (by decide)]; exact back.addr
  have n8' : r (.GPR xWin1) t8 = BitVec.ofNat 64 width := by rw [wb.len, hd _ (by decide) (by decide)]; exact back.len
  have hm8 : GuestMapped ver env L' m t8 (SkewTableOk C) := by
    refine hmu1.frame (fun sp hsp' a h1 h2 => wb.mem a ?_) (fun j hj => wb.mem _ ?_)
    · have hdj := (hmu1.owned_sep sp hsp').2
      unfold HostSpan.disjoint at hdj
      omega
    · rw [hwf.ctx_add (by omega)]; omega
  have kept := kept1 wb.err wb.prog wb.gpr wb.sp v8 wb.mem
  refine ⟨t8, (r2.before rr1).after ((r3.trans rr4).trans rr8), kept, pc8, n8', hm8,
    regionTables_of_fields hm8 (W := env.field64 u1) ?_ wb.cells, kept.ready⟩
  intro o ho
  refine read_congr (by decide) (fun k hk => wb.mem _ ?_)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hwf.ctx_add (by omega)]
  omega

#trjitt_verify_axioms Once.steps
#trjitt_verify_axioms saved_call
#trjitt_verify_axioms refresh

/-- A fast hit may use an overlapping row. For a miss on the last
candidate, exclude such an earlier hit to record that candidate exactly. -/
def NoBypass (L : HostLayout) (m : GuestMem) (v : UInt64) (width : Nat) : Prop :=
  ¬ L.LoadHit m v width → ∀ i, i < L.count → (L.ext i).vmAddr.toNat ≤ v.toNat →
    (L.ext i).len.toNat < v.toNat - (L.ext i).vmAddr.toNat + width

/-- An execution of one mapped load, including its physical effect. -/
inductive Visit {C : Capacity} {m : GuestMem} (R : SkewReadTrace.Reader HostedState C m)
    (L : HostLayout) (x : Access) (g : HostSide) (s t : ArmState) : HostLayout → List Nat → Prop
  | hit {k} (fit : L.LoadHit m x.addr x.width) (steps : StepN arm64HostMachine k s t) :
      Visit R L x g s t L []
  | ask {row} (steps : Once R L x row g s t) : Visit R L x g s t (L.openRow C row) [row]

section
variable {C : Capacity} {m : GuestMem} {R : SkewReadTrace.Reader HostedState C m}
  {L K : HostLayout} {x : Access} {log : List Nat} {g : HostSide} {s t z : ArmState} {n : Nat}

theorem Visit.before (h : Visit R L x g s t K log) (p : StepN arm64HostMachine n z s) :
    Visit R L x g z t K log := by
  cases h with
  | hit fit run => exact .hit fit (p.trans run)
  | ask run => exact .ask (run.before p)

theorem Visit.after (h : Visit R L x g s t K log) (p : StepN arm64HostMachine n t z) :
    Visit R L x g s z K log := by
  cases h with
  | hit fit run => exact .hit fit (run.trans p)
  | ask run => exact .ask (run.after p)

theorem Visit.steps {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    {hwf : EnvWf env} {hsys : MemorySyscalls sys} {hmem : env.answers = true → MemSyscalls.BuiltinMem sys}
    (h : Visit (probes C m ver env hwf hsys hmem) L x g s t K log) (valid : x.Valid m) :
    (∃ k, StepN (oracleMachine (full C ver env hwf hsys hmem)) k (s,g) (t,g)) ∧
    SkewReadTrace.Run C m L [x] K log := by
  cases h with
  | hit fit run => exact ⟨⟨_, stepN_oracle _ g run⟩, .hit fit (.done _)⟩
  | ask run =>
    obtain ⟨⟨k, _, steps⟩, one⟩ := run.steps valid
    exact ⟨⟨k,steps⟩,one⟩
end

structure Translated (ver : Version) (env : HostEnv) (C : Capacity)
    (K : HostLayout) (m : GuestMem) (F : Nat) (v : UInt64) (width : Nat) (s t : ArmState) : Prop where
  ret : StoreReturned env F s t
  host : HostMem ver env K m F t (SkewTableOk C)
  nonzero : r (.GPR xTmp1) t ≠ 0#64
  answer : ArmLoadOut K m v width (r (.GPR xTmp1) t)

/-- A successful lookup cannot take the zero exit. -/
private theorem nonempty {L : HostLayout} {m : GuestMem} {v : UInt64} {n : Nat}
    (fit : L.LoadHit m v n) (out : ArmLoadOut L m v n 0#64)
    {ver : Version} {env : HostEnv} {s : ArmState} {C : Capacity}
    (hm : GuestMapped ver env L m s (SkewTableOk C)) (pos : 1 ≤ n) : False := by
  rcases out with a | a | ⟨_,flat,ext⟩
  · exact armLoadOut_ne_zero hm pos (.inl a) rfl
  · exact armLoadOut_ne_zero hm pos (.inr a) rfl
  · rcases fit with ⟨r,lo,hi⟩ | ⟨i,c,bd⟩
    · exact flat r ⟨lo,hi⟩
    · exact ext i c bd

private theorem lookup
    {ver : Version} {env : HostEnv} {sys : SyscallHandler} {L : HostLayout} {m : GuestMem}
    {C : Capacity} {acct row : Nat}
    (hsys : MemorySyscalls sys) (hmem : env.answers = true → MemSyscalls.BuiltinMem sys)
    (base : BitVec 64) (j F : Nat)
    (s : ArmState) (g : HostSide) (hpc : r .PC s = wordAddr base j) (herr : r .ERR s = .None)
    (hsp : CheckSPAlignment s) (hw : HasWords base j s (lazyLoadHelperWords ver))
    (hwf : EnvWf env) (hm : GuestMapped ver env L m s (SkewTableOk C)) (htr : HostReady env s)
    (htab : RegionTables ver L m F s) (hx : r (.GPR xCtx) s = env.ctx) (hF : (r (.GPR 29#5) s).toNat = F)
    (hlo : env.stack.base.toNat + 160 ≤ (r (.GPR 31#5) s).toNat) (hSF : (r (.GPR 31#5) s).toNat ≤ F)
    (hhi : F + 160 ≤ env.stack.base.toNat + env.stack.len)
    (v : UInt64) {width : Nat} (hw1 : 1 ≤ width) (hw2 : width < 2 ^ 32)
    (hv : r (.GPR xTmp1) s = v.toBitVec) (hn : r (.GPR xTmp2) s = BitVec.ofNat 64 width)
    (valid : SkewReadTrace.Access.Valid ⟨acct, v, width⟩ m) (req : Opens C L v width row) :
    ∃ t K log, Visit (probes C m ver env hwf hsys hmem) L ⟨acct,v,width⟩ g s t K log ∧
      Translated ver env C K m F v width s t := by
  have hit : ¬ ArmLoadNeedsHost L m v width → L.LoadHit m v width := by
    intro quiet
    by_cases fit : L.LoadHit m v width
    · exact fit
    · exact (quiet (hm.ext_ok.lazy_miss (GuestMapped.regions hm) valid.ok fit)).elim
  have hw' : HasWords base j s (storeEnterWords ++ (guardWords 67 ++ (loadLookupWords ver ++
      ((missWords ++ storeLeaveWords) ++ (storeLeaveWords ++ lazyWords ver))))) := by
    simpa only [lazyLoadHelperWords, List.append_assoc] using hw
  obtain ⟨we, hw'⟩ := hw'.append
  obtain ⟨wg, hw'⟩ := hw'.append
  obtain ⟨wl, hw'⟩ := hw'.append
  obtain ⟨_, hw'⟩ := hw'.append
  obtain ⟨whit, wlazy⟩ := hw'.append
  have wl : HasWords base (j + 9) s (loadLookupWords ver) := wl
  have whit : HasWords base (j + 82) s storeLeaveWords := whit
  have wlazy : HasWords base (j + 86) s (lazyWords ver) := wlazy
  have hlt := (r (.GPR 31#5) s).isLt
  have hcs := hwf.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  dsimp only at hcs
  have exitLoadHit : ∀ {L' : HostLayout} {u : ArmState}, Live ver env L L' m F v s u (SkewTableOk C) →
      r .PC u = wordAddr base (j + 82) → ArmLoadOut L' m v width (r (.GPR xTmp1) u) →
      r (.GPR xTmp1) u ≠ 0#64 →
      ∃ k t, StepN arm64HostMachine k u t ∧ Translated ver env C L' m F v width s t := by
    intro L' u h hpcu hout hne
    obtain ⟨k,t,steps,ret,mem,a1,_⟩ := storeLeave base (j + 82) F h.inside hpcu hsp whit
    have host : HostMem ver env L' m F u (SkewTableOk C) := ⟨h.mapped,h.tables,h.ready⟩
    exact ⟨k,t,steps,ret,host.congr hwf mem,fun eq => hne (a1.symm.trans eq),by rw [a1]; exact hout⟩
  obtain ⟨k0, t0, r0, p0, in0, z0, a0, b0, mem0⟩ := storeEnter (env := env) base j F s hpc herr hsp we (by omega)
    (fun x h1 h2 => by
      have := hwf.ctx_stack; unfold HostSpan.disjoint HostEnv.ctxSpan at this; dsimp only at this
      unfold Below48; omega)
  have hm0 : GuestMapped ver env L m t0 (SkewTableOk C) := mapped_below48 hm hwf ⟨by omega, by omega⟩ (fun a h _ => mem0 a h)
  have off0 : ∀ x : BitVec 64, x.toNat < env.stack.base.toNat ∨ (r (.GPR 31#5) s).toNat ≤ x.toNat →
      t0.mem x = s.mem x := fun x hx => mem0 x (by unfold Below48; omega)
  obtain ⟨t1, c1, v1, n1⟩ := guard base (j + 4) 67 (by decide) t0 p0 in0.err
    (fun k hk => fetch_prog in0.program (wg k hk))
  rw [a0, hv] at v1
  rw [b0, hn] at n1
  have hwSub : (BitVec.ofNat 64 width - 1#64).toNat = width - 1 := by
    have hmod : (BitVec.ofNat 64 width).toNat = width := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_sub_of_le (by show (1#64).toNat ≤ _; rw [hmod]; exact hw1), hmod]
    rfl
  rw [a0, b0, hv, hn, hwSub] at c1
  have m1 : t1.mem = t0.mem := c1.frame.mem_eq_of_pure
  have live1 : Live ver env L L m F v s t1 (SkewTableOk C) :=
    ⟨in0.run c1 (by decide), rfl, hm0.frame (fun _ _ a _ _ => congrFun m1 a) (fun _ _ => congrFun m1 _),
      (htab.congr (fun x h1 _ => off0 x (.inr (by omega)))).congr (fun x _ _ => congrFun m1 x),
      htr.congr hwf (fun x hx => (congrFun m1 x).trans (mem0 x (by have := hwf.ready_apart hx; unfold Below48; omega))), v1⟩
  obtain ⟨kg, rg⟩ := c1.run
  have e2 : v.toBitVec.toNat = v.toNat := rfl
  have hov : ¬ 2 ^ 64 ≤ v.toBitVec.toNat + (width - 1) := by
    have bound := hm.ext_nowrap acct valid.2.2.1
    have high := valid.2.2.2.2
    change v.toNat + width ≤ (m.extRegions[acct]!).vaddr.toNat + (m.extRegions[acct]!).data.size at high
    omega
  have p1 : r .PC t1 = wordAddr base (j + 9) := c1.pc.trans (by rw [ite_eq_right hov])
  have hnow : v.toNat + (width - 1) < 2 ^ 64 := by rw [← e2]; omega
  have search : ∀ {L' : HostLayout} {u : ArmState}, Live ver env L L' m F v s u (SkewTableOk C) → r .PC u = wordAddr base (j + 9) →
      r (.GPR xWin1) u = BitVec.ofNat 64 width →
      LoadEnded base (j + 9) u (loadAll [loadViewOf L' m .stack, loadViewOf L' m .input,
        loadViewOf L' m .heap, loadViewOf L' m .rodata] (rawTable L' L'.count) v.toBitVec (BitVec.ofNat 64 width)) := by
    intro L' u h hp hnu
    have h1 := loadLookup ver base (j + 9) u hp h.inside.err (fun k hk => fetch_prog h.inside.program (wl k hk))
      (loadTables_of_mapped h.mapped (h.inside.ctx.trans hx))
    rwa [h.addr, hnu] at h1
  have found1 := loadAll_found live1.mapped v hw1 hw2 hnow
  have h1 := search live1 p1 n1
  have run1 := r0.trans rg
  revert h1 found1
  cases loadAll [loadViewOf L m .stack, loadViewOf L m .input, loadViewOf L m .heap, loadViewOf L m .rodata]
      (rawTable L L.count) v.toBitVec (BitVec.ofNat 64 width) with
  | hit h0 =>
    rintro ⟨hout, hne, quiet⟩ ⟨u, cu, hu⟩
    obtain ⟨kl, rl⟩ := cu.run
    obtain ⟨k, t, hk, out⟩ := exitLoadHit (live1.run hwf cu (by decide)) cu.pc (by rw [hu]; exact hout)
      (by rw [hu]; exact hne)
    exact ⟨t,L,[],.hit (hit quiet) ((run1.trans rl).trans hk),out⟩
  | refuse =>
    rintro ⟨hout,quiet⟩ _
    exact (nonempty (hit quiet) hout hm hw1).elim
  | cow =>
    rintro hneed ⟨u, cu⟩
    have lu := live1.run hwf cu (by decide)
    have spu : (r (.GPR 31#5) u).toNat = (r (.GPR 31#5) s).toNat - 48 := by
      rw [lu.inside.sp]; exact sp_sub 48 (by omega)
    have cnt : r (.GPR 21#5) u = 0#64 :=
      (cu.frame.gpr _ (by decide)).trans ((c1.frame.gpr _ (by decide)).trans z0)
    obtain ⟨kl, rl⟩ := cu.run
    obtain ⟨t,rc,kept,pc,len,host⟩ := refresh hsys hmem base (j + 86) (by omega) u g ((r (.GPR 31#5) s).toNat - 48) F v width
      cu.pc lu.inside.err (fun k hk => fetch_prog lu.inside.program (wlazy k hk))
      (aligned_sub s hsp u (-3) (lu.inside.sp.trans (sub_ofInt 3 (by decide)))) (lu.inside.ctx.trans hx) spu
      ((congrArg BitVec.toNat (lu.inside.high _ (by decide) (by decide))).trans hF) (by omega) (by omega) hhi hwf
      lu.mapped lu.ready (by rw [cnt]; decide) (fun h => not_armLoadNeedsHost_of_loadHit h hneed) ⟨hw1, hw2⟩ lu.addr ((cu.frame.gpr _ (by decide)).trans n1) valid req
    have run2 := rc.before (run1.trans rl)
    let L2 := L.openRow C row
    rw [show j + 86 - 77 = j + 9 by omega] at pc
    have l2 : Live ver env L L2 m F v s t (SkewTableOk C) :=
      ⟨lu.inside.cow rfl (by omega) hSF hhi hx kept, rfl, host.mapped, host.tables, kept.ready, kept.addr⟩
    have hquiet2 : ¬ ArmLoadNeedsHost L2 m v width := not_armLoadNeedsHost_of_loadHit (req.hit m)
    have found2 := loadAll_found l2.mapped v hw1 hw2 hnow
    have h2 := search l2 pc len
    revert h2 found2
    cases loadAll [loadViewOf L2 m .stack, loadViewOf L2 m .input, loadViewOf L2 m .heap, loadViewOf L2 m .rodata]
        (rawTable L2 L2.count) v.toBitVec (BitVec.ofNat 64 width) with
    | hit h0 =>
      rintro ⟨hout, hne, _⟩ ⟨u3, c3, hu3⟩
      obtain ⟨kl3, rl3⟩ := c3.run
      obtain ⟨k, t', hk, out⟩ := exitLoadHit (l2.run hwf c3 (by decide)) c3.pc (by rw [hu3]; exact hout)
        (by rw [hu3]; exact hne)
      exact ⟨t',L2,[row],.ask (run2.after (rl3.trans hk)),out⟩
    | refuse =>
      rintro ⟨hout,_⟩ _
      exact (nonempty (req.hit m) hout l2.mapped hw1).elim
    | cow =>
      intro need _
      exact absurd need hquiet2

/-- Either the loaded fast prefix answers directly or the production
lookup runs. The latter may open just the physical last candidate. -/
theorem translate
    {ver : Version} {env : HostEnv} {sys : SyscallHandler} {L : HostLayout} {m : GuestMem}
    {C : Capacity} {acct : Nat}
    (hsys : MemorySyscalls sys) (hmem : env.answers = true → MemSyscalls.BuiltinMem sys)
    (base : BitVec 64) (j F : Nat)
    (s : ArmState) (g : HostSide) (hpc : r .PC s = wordAddr base j) (herr : r .ERR s = .None)
    (hsp : CheckSPAlignment s) (hw : HelperAt false base j s (lazyLoadHelperWords ver))
    (hwf : EnvWf env) (hm : GuestMapped ver env L m s (SkewTableOk C)) (htr : HostReady env s)
    (htab : RegionTables ver L m F s) (hx : r (.GPR xCtx) s = env.ctx) (hF : (r (.GPR 29#5) s).toNat = F)
    (hlo : env.stack.base.toNat + 160 ≤ (r (.GPR 31#5) s).toNat) (hSF : (r (.GPR 31#5) s).toNat ≤ F)
    (hhi : F + 160 ≤ env.stack.base.toNat + env.stack.len)
    (v : UInt64) {width : Nat} (hw1 : 1 ≤ width) (hw2 : width < 2 ^ 32)
    (hv : r (.GPR xTmp1) s = v.toBitVec) (hn : r (.GPR xTmp2) s = BitVec.ofNat 64 width)
    (valid : SkewReadTrace.Access.Valid ⟨acct, v, width⟩ m)
    (safe : NoBypass L m v width) :
    ∃ t K log, Visit (probes C m ver env hwf hsys hmem) L ⟨acct,v,width⟩ g s t K log ∧
      Translated ver env C K m F v width s t := by
  obtain ⟨row, req, _⟩ := valid.row hm.ext_ok
  have hlt := (r (.GPR 31#5) s).isLt
  have hcc := hwf.ctx_canon
  have hsc := hwf.stack_canon
  have hcs := hwf.ctx_stack
  unfold HostSpan.canonicalLa48 la48UserLimit HostEnv.ctxSpan at hcc
  unfold HostSpan.canonicalLa48 la48UserLimit at hsc
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  dsimp only at hcc hsc hcs
  have room : env.stack.base.toNat + 32 ≤ (r (.GPR 31#5) s).toNat ∧
      (r (.GPR 31#5) s).toNat ≤ env.stack.base.toNat + env.stack.len := ⟨by omega, by omega⟩
  have ready' : ∀ {t : ArmState}, Quieted (r (.GPR xCtx) s) (r (.GPR 31#5) s) s t → HostReady env t := fun h =>
    htr.congr hwf (fun x hb => by
      have := hwf.ready_apart hb
      exact h x (by unfold Below; omega) (by unfold Hint; rw [hx]; omega))
  have tables' : ∀ {t : ArmState}, Quieted (r (.GPR xCtx) s) (r (.GPR 31#5) s) s t → RegionTables ver L m F t := fun h =>
    htab.congr (fun x h1 h2 => h x (by unfold Below; omega) (by unfold Hint; rw [hx]; omega))
  have above' : ∀ {t : ArmState}, Quieted (r (.GPR xCtx) s) (r (.GPR 31#5) s) s t → ∀ x : BitVec 64,
      (r (.GPR 31#5) s).toNat ≤ x.toNat → x.toNat < env.stack.base.toNat + env.stack.len → t.mem x = s.mem x :=
    fun h x h1 h2 => h x (by unfold Below; omega) (by unfold Hint; rw [hx]; omega)
  have held' : ∀ {t : ArmState}, Quieted (r (.GPR xCtx) s) (r (.GPR 31#5) s) s t → RegsHeld env s t :=
    fun h x h1 h2 => h x (by unfold Below; omega) (by unfold Hint; rw [hx]; omega)
  rcases hw.enter hpc herr hsp hm hwf hx room with ⟨k0, u, J, r0, p, wu, h⟩ | ⟨k, t, i, hk, p, hi, hin, _, h⟩
  · have sp : r (.GPR 31#5) u = r (.GPR 31#5) s := h.gpr _ (by decide) (by decide)
    obtain ⟨t,K,log,hk,out⟩ := lookup hsys hmem base J F u g p h.err (CheckSPAlignment_of_r_sp_eq sp hsp) wu hwf
      (mapped_quieted hm hwf room (hx ▸ h.mem)) (ready' h.mem) (tables' h.mem)
      ((h.gpr _ (by decide) (by decide)).trans hx) ((congrArg BitVec.toNat (h.gpr 29#5 (by decide) (by decide))).trans hF)
      (by rw [sp]; exact hlo) (by rw [sp]; exact hSF) hhi v hw1 hw2 (h.addr.trans hv)
      ((h.gpr _ (by decide) (by decide)).trans hn) valid req
    exact ⟨t,K,log,hk.before r0,⟨⟨out.ret.pc.trans (h.gpr _ (by decide) (by decide)), out.ret.err,
      out.ret.program.trans h.program, fun rn h1 h2 h3 h4 => (out.ret.gpr rn h1 h2 h3 h4).trans (h.gpr rn h1 h3),
      fun x h1 h2 h3 => (out.ret.above x (by rw [sp]; exact h1) h2 h3).trans (above' h.mem x h1 h2),
      fun _ x h1 h2 => (out.ret.held ((h.gpr _ (by decide) (by decide)).trans hx) x h1 h2).trans (held' h.mem x h1 h2)⟩,
      out.host, out.nonzero, out.answer⟩⟩
  · rw [hv, hn] at hin
    rw [hv] at h
    have hm' := mapped_quieted hm hwf room (hx ▸ h.mem)
    obtain ⟨hle, hb⟩ := inRegion_nat.mp hin
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hb
    have hout : ArmLoadOut L m v width ((L.ext i).hostPtr + (v.toBitVec - (L.ext i).vmAddr)) :=
      .inr (.inl ⟨i, hi, hle, hb, rfl⟩)
    have hne : (L.ext i).hostPtr + (v.toBitVec - (L.ext i).vmAddr) ≠ 0#64 :=
      armLoadOut_ne_zero hm hw1 (.inr ⟨i, hi, hle, hb, rfl⟩)
    have fit : L.LoadHit m v width := by
      by_cases yes : L.LoadHit m v width
      · exact yes
      · exact absurd hb (Nat.not_le_of_lt (safe yes i hi hle))
    exact ⟨t,L,[],.hit fit hk,
      ⟨p, h.err, h.program, fun rn h1 _ h3 _ => h.gpr rn h1 h3,
        fun x h1 h2 _ => above' h.mem x h1 h2, fun _ x h1 h2 => held' h.mem x h1 h2⟩,
      ⟨hm',tables' h.mem,ready' h.mem⟩, fun hz => hne (h.addr.symm.trans hz), by rw [h.addr]; exact hout⟩

#trjitt_verify_axioms Visit.steps
#trjitt_verify_axioms translate

end Trjitt.Backend.Arm64SlowMem.LazyReader
