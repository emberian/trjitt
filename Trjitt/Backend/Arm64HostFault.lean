import Trjitt.Backend.Arm64StoreSave
import Trjitt.Backend.Arm64GuestTables

/-!
# The store callback through the host contract

`hostFault` runs the save sequence, the `BLR` to `ctx.syscall_trampoline` and the callee's return.
The state at the callee's first instruction is a `FaultEntry`, so `HostCallContract` says what comes
back: a `FaultResult`, with the spilled registers still on the stack.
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

variable {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem} {sys : SyscallHandler}

theorem aligned4_mod {x : BitVec 64} (h : Aligned x 4) : x.toNat % 16 = 0 := by
  unfold Aligned at h
  have h := congrArg BitVec.toNat h
  simpa [BitVec.extractLsb, BitVec.extractLsb'_toNat] using h

/-- `SaveArea` avoids everything `GuestMapped` reads. -/
theorem mapped_saveArea {P : HostLayout → GuestMem → Prop} {s t : ArmState} (hm : GuestMapped ver env L m s P) (hw : EnvWf env) {S : Nat}
    (hlo : env.stack.base.toNat + 112 ≤ S) (hhi : S ≤ env.stack.base.toNat + env.stack.len)
    (hmem : ∀ x : BitVec 64, ¬ SaveArea env.ctx.toNat S x.toNat → t.mem x = s.mem x) :
    GuestMapped ver env L m t P := by
  have hcs := hw.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  dsimp only at hcs
  refine hm.frame (fun sp hsp a h1 h2 => hmem a ?_) (fun j hj => hmem _ ?_)
  · obtain ⟨hc, hst⟩ := hm.owned_sep sp hsp
    unfold HostSpan.disjoint HostEnv.ctxSpan at hc
    unfold HostSpan.disjoint at hst
    dsimp only at hc
    unfold SaveArea
    omega
  · unfold SaveArea
    rw [hw.ctx_add (by omega)]
    omega

theorem Cells.get {s : ArmState} {l : List Cell} (h : Cells s l) {a : BitVec 64} {lo n : Nat}
    {v : BitVec (n * 8)} (hc : (⟨a, lo, n, v⟩ : Cell) ∈ l) : read_mem_bytes n a s = v := (h _ hc).2.2

/-- What the helper has after the callee returned. -/
structure Back (ver : Version) (env : HostEnv) (L : HostLayout) (m : GuestMem) (base : BitVec 64) (i : Nat)
    (s : ArmState) (v : UInt64) (width : Nat) (S : Nat) (t : ArmState) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  pc      : r .PC t = wordAddr base (i + 17)
  err     : r .ERR t = .None
  prog    : t.program = s.program
  sp      : r (.GPR 31#5) t = BitVec.ofNat 64 (S - 112)
  align   : CheckSPAlignment t
  addr    : r (.GPR xCallDepth) t = v.toBitVec
  len     : r (.GPR xFrameTop) t = BitVec.ofNat 64 width
  count   : r (.GPR 21#5) t = r (.GPR 21#5) s + 1#64
  saved   : ∀ rn : BitVec 5, 22 ≤ rn.toNat → rn.toNat ≤ 29 → r (.GPR rn) t = r (.GPR rn) s
  spilled : Cells t ((savedCells s env.ctx.toNat S).take 7)
  above   : ∀ x : BitVec 64, S ≤ x.toNat → x.toNat < env.stack.base.toNat + env.stack.len → t.mem x = s.mem x
  held    : RegsHeld env s t
  result  : ∃ q, FaultResult ver env L m v width (r (.GPR xCu) s) q t
  ready   : HostReady env t

/-- **The store callback.** -/
theorem hostFault (H : HostCallContract ver env sys) (base : BitVec 64) (i : Nat) (s : ArmState) (g : HostSide)
    (S : Nat) (v : UInt64) (width : Nat)
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None)
    (hw : HasWords base i s saveWords)
    (hblr : fetch_inst (wordAddr base (i + 16)) s = some (encodeBlr xTmp2))
    (hsp : CheckSPAlignment s) (hx : r (.GPR xCtx) s = env.ctx) (hS : (r (.GPR 31#5) s).toNat = S)
    (hlo : env.stack.base.toNat + 112 ≤ S) (hhi : S ≤ env.stack.base.toNat + env.stack.len)
    (hwf : EnvWf env) (hm : GuestMapped ver env L m s) (htr : HostReady env s)
    (ht2 : r (.GPR xTmp2) s = env.tramp s) (hwd : 1 ≤ width ∧ width ≤ 8)
    (hv : r (.GPR xWin0) s = v.toBitVec) (hn : r (.GPR xWin1) s = BitVec.ofNat 64 width) :
    ∃ k t, StepN (oracleMachine H) k (s, g) (t, g) ∧ Back ver env L m base i s v width S t ∧
      (GuestStoreOk m v width → (∀ u, FaultEntry ver env L m v width (r (.GPR xCu) s) u → H.canServe u) →
        env.exitCode t = 0) := by
  have hcs := hwf.ctx_stack
  have hcc := hwf.ctx_canon
  have hsc := hwf.stack_canon
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  unfold HostSpan.canonicalLa48 la48UserLimit HostEnv.ctxSpan at hcc
  unfold HostSpan.canonicalLa48 la48UserLimit at hsc
  dsimp only at hcs hcc
  obtain ⟨k1, u, r1, h1⟩ := save base i s env.ctx.toNat S hpc herr hw hsp (by rw [hx]) hS (by omega) (by omega) (by omega)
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
  -- the callee's first instruction
  generalize hq : w .PC (r (.GPR xTmp2) u) (w (.GPR 30#5) (r .PC u + 4#64) u) = q
  have qm : q.mem = u.mem := by rw [← hq]; simp only [ArmState.mem_w_eq_mem]
  have qr : ∀ rn : BitVec 5, rn ≠ 30#5 → r (.GPR rn) q = r (.GPR rn) u := by
    intro rn h; rw [← hq, r_of_w_different (by simp), r_of_w_different (by simp [h])]
  have qerr : r .ERR q = .None := by
    rw [← hq, r_of_w_different (by decide), r_of_w_different (by decide)]; exact h1.err
  have q30 : r (.GPR 30#5) q = r .PC u + 4#64 := by
    rw [← hq, r_of_w_different (by decide), r_of_w_same]
  have qprog : q.program = u.program := by rw [← hq]; simp only [w_program]
  have rdq : ∀ (n : Nat) (a : BitVec 64), n < 2 ^ 64 → read_mem_bytes n a q = read_mem_bytes n a u :=
    fun n a hn => read_congr hn (fun _ _ => congrFun qm _)
  have trq : HostReady env q := htr.congr hwf (fun x hx => (congrFun qm x).trans (h1.mem x (by
    have := hwf.ready_apart hx
    unfold SaveArea; omega)))
  have cell : ∀ (d n : Nat) (val : BitVec (n * 8)), d ≤ 0x118 → n < 2 ^ 64 →
      (⟨BitVec.ofNat 64 (env.ctx.toNat + d), env.ctx.toNat + d, n, val⟩ : Cell) ∈ savedCells s env.ctx.toNat S →
      read_mem_bytes n (env.ctx + BitVec.ofNat 64 d) q = val := by
    intro d n val hd hn hc
    rw [rdq n _ hn, ctxAt d hd]
    exact h1.cells.get hc
  have spq : r (.GPR 31#5) q = BitVec.ofNat 64 (S - 112) := (qr _ (by decide)).trans h1.sp
  have spn : (BitVec.ofNat 64 (S - 112)).toNat = S - 112 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have entry : FaultEntry ver env L m v width (r (.GPR xCu) s) q := by
    refine ⟨⟨(qr _ (by decide)).trans x1, ?_, by rw [spq, spn]; omega, qerr⟩, ?_, ?_, ?_, hwd.1, hwd.2, ?_, ?_, ?_⟩
    · have ha : Aligned (r (.GPR 31#5) u) 4 := by
        simpa only [CheckSPAlignment, read_gpr, BitVec.setWidth_eq] using h1.align
      rw [spq, ← h1.sp]
      exact aligned4_mod ha
    · exact cell 0x104 4 2#32 (by omega) (by decide) (by simp [savedCells])
    · exact (cell 0xF8 8 (r (.GPR xWin0) s) (by omega) (by decide) (by simp [savedCells])).trans hv
    · refine (cell 0x100 4 (BitVec.setWidth 32 (r (.GPR xWin1) s)) (by omega) (by decide) (by simp [savedCells])).trans ?_
      rw [hn]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    · exact cell 0x60 4 0#32 (by omega) (by decide) (by simp [savedCells])
    · exact cell 0x58 8 (r (.GPR xCu) s) (by omega) (by decide) (by simp [savedCells])
    · exact mapped_saveArea hm hwf hlo hhi (fun x hx => (congrFun qm x).trans (h1.mem x hx))
  obtain ⟨t, g', hc⟩ := H.returns (g := g) (.inl (.inl ⟨L, m, v, width, _, entry⟩))
  obtain ⟨hres, hg⟩ := H.fault_sound hc entry
  subst hg
  have ab := H.aapcs hc
  have hf16 : fetch_inst (r .PC u) u = some (encodeBlr xTmp2) := by
    rw [h1.pc]; exact fetch_prog h1.prog hblr
  obtain ⟨st, pc⟩ := blr_call H h1.err (by decide) hf16 x1 t2u (by rw [tr1]; exact htr.outside) (t := t) (g' := g')
    (by rw [hq]; exact hc)
  have high : ∀ x : BitVec 64, S - 112 ≤ x.toNat → x.toNat < env.stack.base.toNat + env.stack.len → t.mem x = u.mem x :=
    fun x h1' h2' => (ab.frames x (by rw [spq, spn]; exact h1') h2').trans (congrFun qm x)
  have keep : ∀ rn : BitVec 5, 19 ≤ rn.toNat → rn.toNat ≤ 29 → r (.GPR rn) t = r (.GPR rn) u := by
    intro rn h1' h2'
    exact (ab.saved rn h1' h2').trans (qr rn (by rintro rfl; revert h2'; decide))
  refine ⟨_, t, (stepN_oracle H g' r1).trans st, ⟨?_, ab.err, ab.program.trans (qprog.trans h1.prog),
    ab.sp.trans spq, CheckSPAlignment_of_r_sp_eq (ab.sp.trans (qr _ (by decide))) h1.align,
    (keep _ (by decide) (by decide)).trans (h1.addr.trans hv), (keep _ (by decide) (by decide)).trans (h1.width.trans hn),
    (keep _ (by decide) (by decide)).trans h1.count, fun rn h2 h3 => (keep rn (by omega) h3).trans (h1.gpr rn ?_ ?_ ?_ ?_ ?_),
    ?_, fun x h2 h3 => (high x (by omega) h3).trans (h1.mem x ?_),
    fun x h2 h3 => (hres.regs x h2 h3).trans ((congrFun qm x).trans (h1.mem x ?_)), ⟨_, hres⟩,
    ab.ready trq⟩, fun hok hs => H.fault_live hc entry hok (hs q entry)⟩
  · rw [pc, h1.pc, wordAddr_succ]
  all_goals first
    | (rintro rfl; revert h2 h3; decide)
    | skip
  · intro c hc'
    have hin := h1.cells c (List.mem_of_mem_take hc')
    refine ⟨hin.1, hin.2.1, (read_congr (by have := hin.2.1.2; omega) (fun k hk => high _ ?_ ?_)).trans hin.2.2⟩ <;>
      rw [add_toNat (by have := hin.2.1.1; omega), hin.1] <;>
      simp only [savedCells, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hc' <;>
      rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hk ⊢ <;> omega
  all_goals (unfold SaveArea; omega)

#trjitt_verify_axioms mapped_saveArea
#trjitt_verify_axioms hostFault

end Trjitt.Backend.Arm64SlowMem
