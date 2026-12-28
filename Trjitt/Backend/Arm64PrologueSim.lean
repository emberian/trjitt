import Trjitt.Backend.Arm64SyscallSim

/-!
# From the C caller to the first block, on ARM64

`AbiCall` is what a C caller owes a compiled program: the AAPCS64 entry state on the guest state in its
context, the guest memory laid out as the context says, room on the native stack, and a callable
trampoline and the image in place. From there `prologue_entry` runs the prologue to the entry block, where `MemInv` holds: the
state every slot, call and syscall starts from. It also gives `Caller`, the saved return address, from
which every halt reaches the C caller again.

The emitted prologue refuses nothing. That the guest stack covers the program's frames is checked by the
library's exec entry points before they call the image.
-/

namespace Trjitt.Backend.Arm64Call
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64OpSimAlu
open Trjitt.Backend.Arm64BranchHost Trjitt.Backend.Arm64ExtStepper Trjitt.Backend.Arm64OpSim
open Trjitt.Backend.Arm64Walk Trjitt.Backend.Arm64Rel Trjitt.Backend.Arm64SlowMem
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64OpSimDiv
open Trjitt.Backend.X64HostOracle (HostLayout flatPtrOff flatLenOff)
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xCallDepth xFrameTop sbpfGpr)

/-! ## Emitted lists -/

theorem emitWords_ext (b : CodeBuf) (ws : List (BitVec 32)) : CodeBufExtends b (b.emitArm64Words ws) := by
  induction ws generalizing b with
  | nil => exact .refl _
  | cons x ws ih => exact (CodeBufExtends.emitArm64Word b x).trans (ih _)

theorem emitWords_wf {b : CodeBuf} (h : CodeBufFixupsWf b) (ws : List (BitVec 32)) : CodeBufFixupsWf (b.emitArm64Words ws) := by
  induction ws generalizing b with
  | nil => exact h
  | cons x ws ih => exact ih (h.emitArm64Word x)

/-- A list of words emitted into the final buffer is in the loaded image. -/
theorem hasWords_emitted {base : BitVec 64} {cb : CodeBuf} {offs : Array UInt32} {s : ArmState}
    (hl : CodeBuf.LoadedArm64 s base (applyArm64Fixups cb offs)) :
    ∀ (ws : List (BitVec 32)) {b : CodeBuf} {i : Nat}, CodeBufFixupsWf b → b.bytes.size = 4 * i →
      CodeBufExtends (b.emitArm64Words ws) cb → HasWords base i s ws := by
  intro ws
  induction ws with
  | nil => intro b i _ _ _ k hk; exact absurd hk (Nat.not_lt_zero k)
  | cons x ws ih =>
    intro b i hw hs ext k hk
    have h0 := (emitWords_ext (b.emitArm64Word x) ws).trans ext
    cases k with
    | zero => exact fetch_emitted_word hw hs h0 hl
    | succ k =>
      have h := ih (hw.emitArm64Word x) (i := i + 1) (by rw [emitArm64Word_size, hs]; omega) ext k (by simpa using hk)
      rwa [show i + 1 + k = i + (k + 1) by omega] at h

/-! ## The words -/

/-- Save `x29`, `x30`, `x19` and `x20`; reserve the region tables and point `x29` at them. -/
def frameOpenWords : List (BitVec 32) :=
  [encodeStp64Pre 29#5 30#5 31#5 (BitVec.ofInt 7 (-2)), encodeStp64Pre xCallDepth xFrameTop 31#5 (BitVec.ofInt 7 (-2)),
   encodeSubImm64 31#5 31#5 160#12, encodeMovFromSp 29#5]

def depthZeroWords (calls : Bool) : List (BitVec 32) := if calls then [encodeMovz64 xCallDepth 0#16 0#2] else []

def prologueWords (ver : Version) (fixed calls : Bool) : List (BitVec 32) :=
  frameOpenWords ++ (tableFillWords ver ++ (depthZeroWords calls ++ (loadGuestWords ++ loadTopWords fixed)))

/-- They are the words the emitter writes, before the branch to the entry block. -/
theorem prologueWords_emitted (b : CodeBuf) (ver : Version) (cfg : AgaveConfig) (calls : Bool) (entry : UInt32)
    (hg : cfg.enableStackFrameGaps = false) :
    emitPrologueToBuf b ver cfg calls entry =
      emitBToTarget (b.emitArm64Words (prologueWords ver (fixedFrame4K ver cfg) calls)) entry := by
  unfold emitPrologueToBuf prologueWords
  simp only [tableFill_emitted _ ver cfg hg, emitWords_append]
  cases fixedFrame4K ver cfg <;> cases calls <;> rfl

/-! ## What the caller owes -/

/-- **The C call of an image on guest state `vm`.** `fb` is where the prologue puts its frame. -/
structure AbiCall (ver : Version) (env : HostEnv) (fb ra : BitVec 64) (vm : VmState) (s : ArmState) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  err    : r .ERR s = .None
  ctx    : r (.GPR xCtx) s = env.ctx
  link   : r (.GPR 30#5) s = ra
  sp     : r (.GPR 31#5) s = fb + 192#64
  align  : Aligned fb 4
  wf     : EnvWf env
  /-- The frame, one slot's scratch space and one host call fit on the native stack. -/
  room   : env.stack.base.toNat + 192 ≤ fb.toNat ∧ fb.toNat + 192 ≤ env.stack.base.toNat + env.stack.len
  regs   : contextRegs env.ctx s vm
  memory : ∃ L : HostLayout, GuestMapped ver env L vm.mem s
  ready  : HostReady env s

/-- `SUB SP, SP, #imm`. -/
theorem subsp {base : BitVec 64} {i : Nat} {s : ArmState} (imm : BitVec 12) (hpc : r .PC s = wordAddr base i)
    (herr : r .ERR s = .None) (hf : fetch_inst (wordAddr base i) s = some (encodeSubImm64 31#5 31#5 imm)) :
    ∃ t, arm64HostMachine.step s t ∧ r .PC t = wordAddr base (i + 1) ∧ r .ERR t = .None ∧ t.program = s.program ∧
      t.mem = s.mem ∧ r (.GPR 31#5) t = r (.GPR 31#5) s - BitVec.zeroExtend 64 imm ∧
      ∀ rn, rn ≠ 31#5 → r (.GPR rn) t = r (.GPR rn) s := by
  have h : stepi_arm64_ext s = w (.GPR 31#5) (r (.GPR 31#5) s - BitVec.zeroExtend 64 imm) (w .PC (wordAddr base i + 4#64) s) := by
    rw [stepi_arm64_ext_eq_of_fetch_decode s _ _ _ herr hpc hf (decode_encodeSubImm64 31#5 31#5 imm 0#1)]
    simp [exec_inst_arm64_ext, exec_inst_arm64_full, exec_inst_arm64, exec_inst, DPI.exec_add_sub_imm,
      read_gpr, write_gpr, read_pc, hpc, write_pc]
    rw [show (0#52 ++ imm : BitVec 64) = setWidth 64 imm by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_append, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]; omega,
      fst_AddWithCarry_eq_sub_neg, BitVec.not_not]
  refine ⟨_, h.symm, ?_, ?_, ?_, ?_, r_of_w_same, fun rn hn => ?_⟩
  · rw [r_of_w_different (by decide), r_of_w_same]; exact wordAddr_succ _ _
  · simp [r_of_w_different, herr]
  · simp only [w_program]
  · simp only [ArmState.mem_w_eq_mem]
  · rw [r_of_w_different (by simp [hn]), r_of_w_different (by simp)]

/-- The placement of a fresh activation, before its regions are known. -/
def bareArena (env : HostEnv) : NativeArena := { (default : NativeArena) with ctxBase := env.ctx }

section
variable {base : BitVec 64} {b cb : CodeBuf} {offs : Array UInt32} {i : Nat} {s : ArmState}

local notation "img" => applyArm64Fixups cb offs

/-- **From the C caller to the entry block.** -/
theorem prologue_entry {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {fb ra : BitVec 64} {vm : VmState} {entry : UInt32}
    {je : Nat} (ret : Stk) (calls : Bool) (hg : cfg.enableStackFrameGaps = false) (A : AbiCall ver env fb ra vm s)
    (hframes : vm.frames = #[]) (hw : CodeBufFixupsWf b) (hsz : b.bytes.size = 4 * i)
    (ext : CodeBufExtends (emitPrologueToBuf b ver cfg calls entry) cb) (hat : AtWord base img i s)
    (Le : Link cb offs entry (i + (prologueWords ver (fixedFrame4K ver cfg) calls).length) 1 je 25) :
    ∃ k t L, StepN arm64HostMachine k s t ∧ Boundary t { vm := vm } 0 ∧ AtWord base img je t ∧
      MemInv ver (arenaOf (bareArena env) L vm.mem) env (fixedFrame4K ver cfg) calls fb ret { vm := vm } t ∧
      Arm64FaultPath.Caller env.ctx (r (.GPR 31#5) s) ra fb t.mem := by
  rw [prologueWords_emitted b ver cfg calls entry hg] at ext
  generalize hfix : fixedFrame4K ver cfg = fixed at *
  obtain ⟨L, hm⟩ := A.memory
  have hcc := A.wf.ctx_canon
  have hsc := A.wf.stack_canon
  have hcs := A.wf.ctx_stack
  unfold HostSpan.canonicalLa48 la48UserLimit HostEnv.ctxSpan at hcc
  unfold HostSpan.canonicalLa48 la48UserLimit at hsc
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  dsimp only at hcc hcs
  obtain ⟨hlo, hhi⟩ := A.room
  have hle := ext.bytesPrefix.1
  rw [emitBToTarget_size] at hle
  have extW : CodeBufExtends (b.emitArm64Words (prologueWords ver fixed calls)) cb :=
    (CodeBufExtends.emitFixupWord _ (encodeB 0#26) entry fixupB26 (Nat.lt_of_le_of_lt (by omega) Le.small)).trans ext
  have words := hasWords_emitted hat.1 _ hw hsz extW
  obtain ⟨w0, hw'⟩ := words.append
  obtain ⟨w1, hw'⟩ := hw'.append
  obtain ⟨w2, hw'⟩ := hw'.append
  obtain ⟨w3, w4⟩ := hw'.append
  -- the saved registers and the frame
  have nsp : (r (.GPR 31#5) s).toNat = fb.toNat + 192 := by rw [A.sp]; exact add_nat (i := 192) (by omega)
  have al : CheckSPAlignment s := CheckSPAlignment_of_r_sp_aligned (by rw [A.sp, show (192#64 : BitVec 64) = BitVec.ofInt 64 (16 * 12) by decide]) (aligned4_add_mul16 fb 12 A.align)
  obtain ⟨t1, r1, p1, e1, g1, sp1, o1, m1⟩ := push base i 29#5 30#5 (by decide) (by decide) s hat.2 A.err al (w0 0 (by decide))
  obtain ⟨t2, r2, p2, e2, g2, sp2, o2, m2⟩ := push base (i + 1) xCallDepth xFrameTop (by decide) (by decide) t1 p1 e1
    (aligned_sub s al t1 (-1) (sp1.trans (sub_ofInt 1 (by decide)))) (fetch_prog g1 (w0 1 (by decide)))
  obtain ⟨t3, r3, p3, e3, g3, m3, sp3, o3⟩ := subsp 160#12 p2 e2 (fetch_prog (g2.trans g1) (w0 2 (by decide)))
  have o3' : ∀ rn, rn ≠ 31#5 → r (.GPR rn) t3 = r (.GPR rn) s := fun rn h => (o3 rn h).trans ((o2 rn h).trans (o1 rn h))
  have pr3 : t3.program = s.program := g3.trans (g2.trans g1)
  have fbs : r (.GPR 31#5) t3 = fb := by
    rw [sp3, sp2, sp1, A.sp]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
    omega
  obtain ⟨t4, c4, q4, _, v4⟩ := (Cur.start p3 e3).step (j := i + 4)
    (stepSpec_addImm64 _ (wordAddr base (i + 3)) 29#5 31#5 0#12 (by decide))
    ⟨p3, fetch_prog pr3 (w0 3 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have v4 : r (.GPR 29#5) t4 = fb := by
    rw [v4, fbs, show (BitVec.zeroExtend 64 0#12 : BitVec 64) = 0#64 by decide, BitVec.add_zero]
  have n16 : (r (.GPR 31#5) s - 16#64).toNat = fb.toNat + 176 := by
    rw [BitVec.toNat_sub, nsp]; simp only [BitVec.toNat_ofNat]; omega
  have n32 : (r (.GPR 31#5) t1 - 16#64).toNat = fb.toNat + 160 := by
    rw [sp1, BitVec.toNat_sub, n16]; simp only [BitVec.toNat_ofNat]; omega
  have m4 : t4.mem = t2.mem := q4.mem_eq_of_pure.trans m3
  -- only the 32 bytes above the tables have changed
  have mem4 : ∀ x : BitVec 64, x.toNat < fb.toNat + 160 ∨ fb.toNat + 192 ≤ x.toNat → t4.mem x = s.mem x := fun x hx =>
    (congrFun m4 x).trans ((congrFun m2 x).trans ((mem_write16_other _ _ _ _ (by omega) (by omega)).trans
      ((congrFun m1 x).trans (mem_write16_other _ _ _ _ (by omega) (by omega)))))
  have pr4 : t4.program = s.program := q4.prog.trans pr3
  have x4 : r (.GPR xCtx) t4 = env.ctx := (q4.gpr _ (by decide)).trans ((o3' _ (by decide)).trans A.ctx)
  have ctx4 : ∀ o, o + 8 ≤ 0x118 → env.field64 t4 o = env.field64 s o := fun o ho =>
    read_congr (by decide) (fun k hk => mem4 _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add, A.wf.ctx_add (by omega)]; omega))
  -- the region tables
  obtain ⟨t5, h5⟩ := rebuild ver base (i + 4) t4 fb.toNat env.ctx.toNat (fun o => env.field64 t4 o) c4.pc c4.frame.err
    (fun k hk => fetch_prog pr4 (w1 k hk)) (by rw [v4]) (by rw [x4]) (by omega) (by omega) (by omega) (fun o _ => by rw [x4]; rfl)
  have pr5 : t5.program = s.program := h5.prog.trans pr4
  have mem5 : ∀ x : BitVec 64, x.toNat < fb.toNat ∨ fb.toNat + 192 ≤ x.toNat → t5.mem x = s.mem x := fun x hx =>
    (h5.mem x (by omega)).trans (mem4 x (by omega))
  have ctx5 : ∀ o, o + 8 ≤ 0x118 → env.field64 t5 o = env.field64 s o := fun o ho =>
    read_congr (by decide) (fun k hk => mem5 _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add, A.wf.ctx_add (by omega)]; omega))
  -- the call depth
  have depth : ∃ t, Cur base (Trjitt.Tactics.FrameSpec.regBit 19) t5 (i + 4 + (tableFillWords ver).length + (depthZeroWords calls).length) t ∧
      (calls = true → r (.GPR xCallDepth) t = 0#64) := by
    cases calls
    · exact ⟨t5, (Cur.start h5.pc h5.err).widen (by decide), fun h => absurd h (by decide)⟩
    · obtain ⟨t, c, _, _, v⟩ := (Cur.start h5.pc h5.err).step (j := i + 4 + (tableFillWords ver).length + 1)
        (stepSpec_movz64 _ _ xCallDepth 0#16 0#2 (by decide))
        ⟨h5.pc, fetch_prog pr5 (w2 0 (by simp [depthZeroWords]))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
      exact ⟨t, c.widen (by decide), fun _ => v.trans (by decide)⟩
  obtain ⟨t6, c6, d6⟩ := depth
  have pr6 : t6.program = s.program := c6.frame.prog.trans pr5
  have m6 : t6.mem = t5.mem := c6.frame.mem_eq_of_pure
  have x6 : r (.GPR xCtx) t6 = env.ctx := (c6.frame.gpr _ (by decide)).trans ((h5.gpr _ (by decide)).trans x4)
  have ctx6 : ∀ o, o + 8 ≤ 0x118 → env.field64 t6 o = env.field64 s o := fun o ho =>
    (read_mem_bytes_of_mem_eq m6 _ _).trans (ctx5 o ho)
  -- the guest
  obtain ⟨t7, c7, regs7, cu7⟩ := loadGuest base _ t6 c6.pc c6.frame.err (fun k hk => fetch_prog pr6 (w3 k hk))
    (fun k => env.field64 s (8 * k)) (fun k hk => by rw [x6]; exact ctx6 _ (by omega))
  have m7 : t7.mem = t5.mem := c7.frame.mem_eq_of_pure.trans m6
  obtain ⟨t8, c8, top8⟩ := loadTop base _ fixed t7 c7.pc c7.frame.err (fun k hk => fetch_prog (c7.frame.prog.trans pr6) (w4 k hk))
    (p := L.flatPtr .stack) (by
      rw [c7.frame.gpr _ (by decide), x6]
      exact (read_mem_bytes_of_mem_eq m7 _ _).trans ((ctx5 0x78 (by decide)).trans (hm.flat_ptr .stack)))
  have m8 : t8.mem = t5.mem := c8.frame.mem_eq_of_pure.trans m7
  have pr8 : t8.program = s.program := c8.frame.prog.trans (c7.frame.prog.trans pr6)
  -- the branch to the entry block
  have len : i + 4 + (tableFillWords ver).length + (depthZeroWords calls).length + 6 + (loadTopWords fixed).length =
      i + (prologueWords ver fixed calls).length := by
    simp only [prologueWords, List.length_append]
    have a1 : frameOpenWords.length = 4 := rfl
    have a2 : loadGuestWords.length = 6 := rfl
    omega
  have h8 : Here base img (b.emitArm64Words (prologueWords ver fixed calls)) (i + (prologueWords ver fixed calls).length) t8 :=
    ⟨c8.frame.err, emitWords_wf hw _, by rw [emitArm64Words_size, hsz]; omega, loadedArm64_of_program_eq hat.1 pr8, by rw [c8.pc, len]⟩
  obtain ⟨k9, t9, r9, f9, a9⟩ := run_b h8 ext Le
  have m9 : t9.mem = t5.mem := f9.mem_eq_of_pure.trans m8
  have all9 : ∀ rn, r (.GPR rn) t9 = r (.GPR rn) t8 := fun rn => f9.gpr rn (by simp)
  have keep9 : ∀ rn ∈ ([xCtx, 29#5] : List (BitVec 5)), r (.GPR rn) t9 = r (.GPR rn) t4 := by
    intro rn hrn
    have key : ∀ rn ∈ ([xCtx, 29#5] : List (BitVec 5)), (((Trjitt.Tactics.FrameSpec.regBit 13 ||| Trjitt.Tactics.FrameSpec.regBit 14 ||| Trjitt.Tactics.FrameSpec.regBit 20) &&& Trjitt.Tactics.FrameSpec.regBit rn.toNat) == 0) = true ∧
        ((guestMask &&& Trjitt.Tactics.FrameSpec.regBit rn.toNat) == 0) = true ∧ ((Trjitt.Tactics.FrameSpec.regBit 19 &&& Trjitt.Tactics.FrameSpec.regBit rn.toNat) == 0) = true ∧
        ((slotMask &&& Trjitt.Tactics.FrameSpec.regBit rn.toNat) == 0) = true := by decide
    obtain ⟨a1, a2, a3, a4⟩ := key rn hrn
    exact (all9 rn).trans ((c8.frame.gpr rn a1).trans ((c7.frame.gpr rn a2).trans ((c6.frame.gpr rn a3).trans (h5.gpr rn a4))))
  have mem9 : ∀ x : BitVec 64, x.toNat < fb.toNat ∨ fb.toNat + 192 ≤ x.toNat → t9.mem x = s.mem x := fun x hx =>
    (congrFun m9 x).trans (mem5 x hx)
  have hm9 : GuestMapped ver env L vm.mem t9 := by
    refine hm.frame (fun sp hsp a h1 h2 => mem9 a ?_) (fun j hj => mem9 _ ?_)
    · have hd := (hm.owned_sep sp hsp).2
      unfold HostSpan.disjoint at hd
      omega
    · rw [A.wf.ctx_add (by omega)]; omega
  have guest9 : ∀ k : Fin 11, r (.GPR (sbpfGpr k.val)) t9 = (vm.getReg k.val.toUInt8).toBitVec := by
    intro k
    have key : ∀ k : Fin 11, (((Trjitt.Tactics.FrameSpec.regBit 13 ||| Trjitt.Tactics.FrameSpec.regBit 14 ||| Trjitt.Tactics.FrameSpec.regBit 20) &&& Trjitt.Tactics.FrameSpec.regBit (sbpfGpr k.val).toNat) == 0) = true := by decide
    exact (all9 _).trans ((c8.frame.gpr _ (key k)).trans ((regs7 k).trans (A.regs.1 k)))
  obtain ⟨k4, rr4⟩ := c4.run
  obtain ⟨k5, rr5⟩ := h5.run
  obtain ⟨k6, rr6⟩ := c6.run
  obtain ⟨k7, rr7⟩ := c7.run
  obtain ⟨k8, rr8⟩ := c8.run
  have run := (((((StepN.succ r1 (.succ r2 (.succ r3 (.zero _)))).trans rr4).trans rr5).trans rr6).trans rr7).trans (rr8.trans r9)
  have hsize : vm.frames.size = 0 := by rw [hframes]; rfl
  have ptr : ∀ rid, read_mem_bytes 8 (env.ctx + BitVec.ofNat 64 (flatPtrOff rid)) t9 = L.flatPtr rid := hm9.flat_ptr
  have len9 : ∀ rid, read_mem_bytes 8 (env.ctx + BitVec.ofNat 64 (flatLenOff rid)) t9 =
      BitVec.ofNat 64 (getRegion vm.mem rid).data.size := hm9.flat_len
  refine ⟨_, t9, L, run, ⟨f9.err, ?_, guest9⟩, a9, ⟨?_, ⟨rfl, A.wf, A.align, by omega⟩, ?_, L,
    fun rid => (arenaOf_ptr _ L _ rid).symm, hm9, ?_, A.ready.congr A.wf (fun x hx => mem9 x (by have := A.wf.ready_apart hx; omega))⟩, ?_⟩
  · refine (all9 _).trans ((c8.frame.gpr _ (by decide)).trans (cu7.trans ?_))
    exact A.regs.2.trans (BitVec.sub_zero _).symm
  · unfold Arm64Rel.Inv
    refine ⟨⟨(keep9 _ (by simp)).trans x4, ptr .rodata, len9 .rodata, ptr .stack, len9 .stack, ptr .heap, len9 .heap, ptr .input, len9 .input⟩,
      ⟨rfl, hm9.rodata_ro, hm9.flat_sync .rodata, rfl, rfl, hm9.flat_sync .stack, rfl, rfl, hm9.flat_sync .heap, rfl, rfl, hm9.flat_sync .input⟩,
      fun hc => ?_, ?_, (keep9 _ (by simp)).trans v4, ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · show r (.GPR xCallDepth) t9 = BitVec.ofNat 64 vm.frames.size
      rw [hsize, all9, c8.frame.gpr _ (by decide), c7.frame.gpr _ (by decide)]
      exact d6 hc
    · rw [all9, top8, show r (.GPR (sbpfGpr 10)) t7 = (vm.getReg 10).toBitVec from (regs7 10).trans (A.regs.1 10)]
      rfl
    · show r (.GPR 31#5) t9 = fb - BitVec.ofNat 64 (ret.off vm.frames.size)
      rw [hsize, all9, c8.frame.sp, c7.frame.sp, c6.frame.sp, h5.sp, q4.sp, fbs]
      exact (BitVec.sub_zero _).symm
    · exact absurd (show j < vm.frames.size from hj) (by omega)
    · exact absurd (show j < vm.frames.size from hj) (by omega)
    · exact absurd (show j < vm.frames.size from hj) (by omega)
  · show env.stack.base.toNat + 192 + ret.off vm.frames.size ≤ fb.toNat
    rw [hsize]; show _ + 0 ≤ _; omega
  · refine regionTables_of_fields hm9 (W := fun o => env.field64 t4 o) (fun o ho => ?_) (h5.cells.keep m9)
    exact (read_mem_bytes_of_mem_eq m9 _ _).trans ((ctx5 o ho).trans (ctx4 o ho).symm)
  · refine ⟨A.sp.symm, A.align, by omega, by omega, by omega, ?_⟩
    have a176 : (fb + 176#64).toNat = fb.toNat + 176 := add_nat (i := 176) (by omega)
    have e176 : fb + 176#64 = r (.GPR 31#5) s - 16#64 := BitVec.eq_of_toNat_eq (by rw [a176, n16])
    rw [← read_state, read_congr (s := t1) (by decide) (fun k hk => ?_), e176, read_congr (by decide) (fun k _ => congrFun m1 _),
      read16_write16_same _ _ _ (by omega), pair_hi, A.link]
    refine (congrFun m9 _).trans ((h5.mem _ ?_).trans ((congrFun m4 _).trans ((congrFun m2 _).trans (mem_write16_other _ _ _ _ (by omega) ?_))))
    · rw [add_nat (by omega)]; omega
    · rw [add_nat (by omega)]; omega

end

#trjitt_verify_axioms hasWords_emitted
#trjitt_verify_axioms prologueWords_emitted
#trjitt_verify_axioms subsp
#trjitt_verify_axioms prologue_entry

end Trjitt.Backend.Arm64Call
