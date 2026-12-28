import Trjitt.Backend.Arm64ProgramSlots
import Trjitt.Backend.Arm64SpillKit

/-!
# The state in front of a slot, and two accesses in one word

`Front`: the host in front of a slot of slice `si`, with the windows of the slice held. `Front.at` is the slot that has words of its own. Two adjacent 64-bit loads or
stores off one register share an `ldp` or `stp`; `Front.pair` matches that word with the guest's two steps.
-/

namespace Trjitt.Backend.Arm64ProgramSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.Arm64ExtStepper Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64MemCallProofs
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64SliceSim Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64Rel Trjitt.Backend.Arm64Relocation Trjitt.Backend.Arm64Walk
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.X64OpSimMem (FramePos win_offset)
open Trjitt.Backend.Arm64OpSimFrame (frameSlot)
open Trjitt.Backend.Arm64IsaLemmas (sbpfGpr_ne_31 sbpfGpr_inj xFrameTop)
open Trjitt.Backend.GuestStore Trjitt.Backend.PlanFlow
open Trjitt.Backend.Reach (Strides)
open Trjitt.Backend.FrameGuest (frameFits store_stack)

set_option autoImplicit false

/-! ## The words -/

section Host
variable {base : BitVec 64} {cb : CodeBuf} {offs : Array UInt32} {b : CodeBuf} {i : Nat} {s : ArmState}

local notation "img" => applyArm64Fixups cb offs

/-- A pair's displacement is what its field encodes. -/
theorem pair_imm {d : Nat} (h : d ≤ 504) (h8 : d % 8 = 0) : (signExtend 64 (BitVec.ofInt 7 (Int.ofNat (d / 8))) <<< 3 : BitVec 64) = BitVec.ofNat 64 d := by
  have key : ∀ k : Fin 64, (signExtend 64 (BitVec.ofInt 7 (Int.ofNat k.val)) <<< 3 : BitVec 64) = BitVec.ofNat 64 (8 * k.val) := by decide
  have := key ⟨d / 8, by omega⟩
  rw [this]; congr 1; show 8 * (d / 8) = d; omega

/-- What a pair's word leaves alone. -/
structure Landing2 (base : BitVec 64) (im : ByteArray) (j : Nat) (s t : ArmState) : Prop where
  run  : StepN arm64HostMachine 1 s t
  err  : r .ERR t = .None
  prog : t.program = s.program
  at'  : AtWord base im j t

/-- **`ldp`** reads two registers. -/
theorem ldp_host {lo hi rn : BitVec 5} {d : Nat} (hd : d ≤ 504) (h8 : d % 8 = 0) (hne : lo ≠ hi) (h1 : lo ≠ 31#5) (h2 : hi ≠ 31#5) (h3 : rn ≠ 31#5) (h : Arm64OpSimAlu.Here base img b i s)
    (ext : CodeBufExtends (b.emitArm64Word (encodeLdp64Signed lo hi rn (BitVec.ofInt 7 (Int.ofNat (d / 8))))) cb) :
    ∃ t, Landing2 base img (i + 1) s t ∧ r (.GPR lo) t = read_mem_bytes 8 (r (.GPR rn) s + BitVec.ofNat 64 d) s ∧ r (.GPR hi) t = read_mem_bytes 8 (r (.GPR rn) s + BitVec.ofNat 64 (d + 8)) s ∧
      (∀ x, x ≠ lo → x ≠ hi → r (.GPR x) t = r (.GPR x) s) ∧ t.mem = s.mem := by
  have hf := Trjitt.Backend.Arm64OpSim.fetch_emitted_word h.wf h.pos ext h.at'.1
  have e := Trjitt.Emit.Arm64Encoder.stepi_encodeLdp64Signed s (wordAddr base i) lo hi rn _ hne h1 h2 h3 h.err h.at'.2 hf
  rw [← stepi_ext_eq_stepi_of_decode h.err h.at'.2 hf (decode_encodeLdp64Signed _ _ _ _) ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)] at e
  dsimp only at e
  rw [pair_imm hd h8] at e
  have hrun := stepN_arm64HostMachine_of_runSteps 1 s
  change StepN arm64HostMachine 1 s (stepi_arm64_ext s) at hrun
  rw [e] at hrun
  refine ⟨_, ⟨hrun, ?_, ?_, ⟨?_, ?_⟩⟩, ?_, ?_, fun x a c => ?_, ?_⟩
  · rw [r_of_w_different (by simp), r_of_w_different (by simp), r_of_w_different (by simp)]; exact h.err
  · simp only [w_program]
  · exact loadedArm64_of_program_eq h.at'.1 (by simp only [w_program])
  · rw [r_of_w_same, wordAddr_succ]
  · rw [r_of_w_different (by simp), r_of_w_different (by simpa using hne), r_of_w_same]; exact (Memory.State.read_mem_bytes_eq_mem_read_bytes _).symm
  · rw [r_of_w_different (by simp), r_of_w_same, BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    exact (Memory.State.read_mem_bytes_eq_mem_read_bytes _).symm
  · rw [r_of_w_different (by simp), r_of_w_different (by simpa using c), r_of_w_different (by simpa using a)]
  · simp only [ArmState.mem_w_eq_mem]

/-- **`stp`** writes two registers. -/
theorem stp_host {lo hi rn : BitVec 5} {d : Nat} (hd : d ≤ 504) (h8 : d % 8 = 0) (h1 : lo ≠ 31#5) (h2 : hi ≠ 31#5) (h3 : rn ≠ 31#5) (h : Arm64OpSimAlu.Here base img b i s)
    (ext : CodeBufExtends (b.emitArm64Word (encodeStp64Signed lo hi rn (BitVec.ofInt 7 (Int.ofNat (d / 8))))) cb) :
    ∃ t, Landing2 base img (i + 1) s t ∧ (∀ x, r (.GPR x) t = r (.GPR x) s) ∧
      t.mem = Memory.write_bytes 8 (r (.GPR rn) s + BitVec.ofNat 64 (d + 8)) (r (.GPR hi) s) (Memory.write_bytes 8 (r (.GPR rn) s + BitVec.ofNat 64 d) (r (.GPR lo) s) s.mem) := by
  have hf := Trjitt.Backend.Arm64OpSim.fetch_emitted_word h.wf h.pos ext h.at'.1
  have e := Trjitt.Emit.Arm64Encoder.stepi_encodeStp64Signed s (wordAddr base i) lo hi rn _ h1 h2 h3 h.err h.at'.2 hf
  rw [← stepi_ext_eq_stepi_of_decode h.err h.at'.2 hf (decode_encodeStp64Signed _ _ _ _) ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)] at e
  dsimp only at e
  rw [pair_imm hd h8] at e
  rw [show ({ s with mem := Memory.write_bytes 8 (r (.GPR rn) s + BitVec.ofNat 64 d + 8#64) (r (.GPR hi) s) (Memory.write_bytes 8 (r (.GPR rn) s + BitVec.ofNat 64 d) (r (.GPR lo) s) s.mem) } : ArmState) =
    write_mem_bytes 8 (r (.GPR rn) s + BitVec.ofNat 64 d + 8#64) (r (.GPR hi) s) (write_mem_bytes 8 (r (.GPR rn) s + BitVec.ofNat 64 d) (r (.GPR lo) s) s) by
      rw [Memory.write_mem_bytes_eq_mem_write_bytes, Memory.write_mem_bytes_eq_mem_write_bytes]] at e
  have hrun := stepN_arm64HostMachine_of_runSteps 1 s
  change StepN arm64HostMachine 1 s (stepi_arm64_ext s) at hrun
  rw [e] at hrun
  refine ⟨_, ⟨hrun, ?_, ?_, ⟨?_, ?_⟩⟩, fun x => ?_, ?_⟩
  · rw [r_of_w_different (by simp), r_of_write_mem_bytes, r_of_write_mem_bytes]; exact h.err
  · simp only [w_program, write_mem_bytes_program]
  · exact loadedArm64_of_program_eq h.at'.1 (by simp only [w_program, write_mem_bytes_program])
  · rw [r_of_w_same, wordAddr_succ]
  · rw [r_of_w_different (by simp), r_of_write_mem_bytes, r_of_write_mem_bytes]
  · rw [ArmState.mem_w_eq_mem, Memory.write_mem_bytes_eq_mem_write_bytes, Memory.write_mem_bytes_eq_mem_write_bytes, BitVec.ofNat_add, ← BitVec.add_assoc]

/-- Writes to two places apart may be swapped. -/
theorem write_swap {p q : BitVec 64} {x y : BitVec (8 * 8)} (M : Memory) (hp : p.toNat + 8 ≤ 2 ^ 64) (hq : q.toNat + 8 ≤ 2 ^ 64) (h : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) :
    Memory.write_bytes 8 p x (Memory.write_bytes 8 q y M) = Memory.write_bytes 8 q y (Memory.write_bytes 8 p x M) := by
  have out : ∀ {p z : BitVec 64} {x : BitVec (8 * 8)} {M : Memory}, p.toNat + 8 ≤ 2 ^ 64 → (z.toNat < p.toNat ∨ p.toNat + 8 ≤ z.toNat) → Memory.write_bytes 8 p x M z = M z := fun hp hz => by
    rcases hz with hz | hz
    · exact Memory.write_bytes_eq_of_le (by omega) (by omega)
    · exact Memory.write_bytes_eq_of_ge (by omega) (by omega)
  have cong : ∀ {p z : BitVec 64} {x : BitVec (8 * 8)} {M M' : Memory}, p.toNat + 8 ≤ 2 ^ 64 → ¬ (z.toNat < p.toNat ∨ p.toNat + 8 ≤ z.toNat) →
      Memory.write_bytes 8 p x M z = Memory.write_bytes 8 p x M' z := fun {p z x M M'} hp hz => by
    have r1 : Memory.read_bytes 8 p (Memory.write_bytes 8 p x M) = x := read_same (by omega) (by decide)
    have r2 : Memory.read_bytes 8 p (Memory.write_bytes 8 p x M') = x := read_same (by omega) (by decide)
    have hk : z.toNat - p.toNat < 8 := by omega
    have ez : z = p + BitVec.ofNat 64 (z.toNat - p.toNat) := by
      apply BitVec.eq_of_toNat_eq; rw [add_toNat (by omega)]; omega
    have byte : ∀ N : Memory, N z = extractLsb' (8 * (z.toNat - p.toNat)) 8 (Memory.read_bytes 8 p N) := fun N => by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rw [BitVec.getLsbD_extractLsb', Memory.getLsbD_read_bytes (by decide)]
      have e1 : (8 * (z.toNat - p.toNat) + j) / 8 = z.toNat - p.toNat := by omega
      have e2 : (8 * (z.toNat - p.toNat) + j) % 8 = j := by omega
      rw [e1, e2, ← ez]
      simp [hj, show 8 * (z.toNat - p.toNat) + j < 8 * 8 by omega]
    rw [byte (Memory.write_bytes 8 p x M), byte (Memory.write_bytes 8 p x M'), r1, r2]
  funext z
  by_cases a : z.toNat < p.toNat ∨ p.toNat + 8 ≤ z.toNat
  · rw [out hp a]
    by_cases c : z.toNat < q.toNat ∨ q.toNat + 8 ≤ z.toNat
    · rw [out hq c, out hq c, out hp a]
    · exact cong hq c
  · have c : z.toNat < q.toNat ∨ q.toNat + 8 ≤ z.toNat := by omega
    rw [out hq c]
    exact cong hp a

end Host

/-! ## In front of a slot -/

section
variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {base sp ra fb : BitVec 64} {H : HostCallContract ir.version env sys}
  {isl : Arm64Island} {i si n : Nat} {t : HotSt} {u : SlotSt} {st : PackedIrState} {s : ArmState}

/-- What the slots from `pc` to the end of block `i` cost. -/
abbrev left (ir : PackedIrProg) (plan : MachPlan) (i pc : Nat) : Nat := blockCuSum ir pc plan.blocks[i]!.endPc.toNat

/-- **In front of a slot** of slice `si`, with the windows of the slice held. -/
structure Front (ir : PackedIrProg) (plan : MachPlan) (env : HostEnv) (base sp ra fb : BitVec 64) (isl : Arm64Island) (i : Nat) (t : HotSt) (si : Nat) (u : SlotSt)
    (st : PackedIrState) (s : ArmState)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  blk  : InBlock ir plan isl i t si u
  inS  : u.pc < stopAt ir plan i si
  live : Live ir plan env base sp ra fb st (left ir plan i u.pc) (word u) s
  pc   : st.vm.pc = u.pc
  fund : (left ir plan i u.pc : Int) ≤ st.vm.cu.toInt
  held : Held ir.version env (checks ir plan i si) st s

/-- A slot with words of its own. -/
theorem Front.at (F : Front ir plan env base sp ra fb isl i t si u st s) (one : pairAt ir plan i si u = none) :
    At ir plan env base sp ra fb isl i t si u st s (left ir plan i (u.pc + (ir.getSlot u.pc).slotStride)) := by
  have e := blockCuSum_of_lt ir (F.blk.inside F.inS)
  have e' : left ir plan i (u.pc + (ir.getSlot u.pc).slotStride) + (ir.getSlot u.pc).maxCu = left ir plan i u.pc := by unfold left; omega
  have hc := F.blk.cost
  exact ⟨F.blk, F.inS, one, by rw [e']; exact F.live, F.pc, by rw [e']; exact F.fund, by unfold left at e' ⊢; omega⟩

/-- A slot that wrote register `d`, as the host shows it. -/
theorem Live.wrote {m j k next : Nat} {t' : ArmState} {d : Reg} {v : UInt64} (L : Live ir plan env base sp ra fb st (m + 1) j s) (hd : d.toNat < 10) (he : r .ERR t' = .None)
    (hv : r (.GPR (gprOf d)) t' = v.toBitVec) (ho : ∀ x, x ≠ gprOf d → r (.GPR x) t' = r (.GPR x) s) (hm : t'.mem = s.mem) (hp : t'.program = s.program)
    (ha : AtWord base (image ir plan) k t') : Quiet st s (wrote st d v next) t' ∧ Live ir plan env base sp ra fb (wrote st d v next) m k t' := by
  have h31 : gprOf d ≠ 31#5 := sbpfGpr_ne_31 (by omega)
  have hk : Keeps (regBit (gprOf d).toNat ||| flagsBit) (· ≠ d.toNat) := (keeps_dst (dst := d) (by omega) (by omega)).or (keeps_flags _)
  have key1 : ∀ f : Fin 32, ((regBit f.val ||| flagsBit) &&& regBit f.val == 0) = false := by decide
  have key2 : ∀ f : Fin 32, ((regBit f.val ||| flagsBit) &&& flagsBit == 0) = false := by decide
  have hf : Arm64Frame defaultZoneMap (regBit (gprOf d).toNat ||| flagsBit) 0 s t' := by
    refine ⟨he, hp, ho _ (Ne.symm h31), fun x hx => ho x ?_, fun h => ?_, fun a _ => congrFun hm a⟩
    · rintro rfl
      exact absurd (hx.symm.trans (key1 (gprOf d).toFin)) (by decide)
    · exact absurd (h.symm.trans (key2 (gprOf d).toFin)) (by decide)
  have q : Quiet st s (Arm64SliceSim.wrote st d v next) t' :=
    ⟨quietFrame hf hk.2.2 rfl, rfl, rfl, vmState_getReg_setReg_ne _ d 10 v (fun h => by rw [← h] at hd; exact absurd hd (by decide))⟩
  exact ⟨q, L.quiet q (boundary_wrote (by omega) L.size L.rel hf hk hv) ha (by simp [Arm64SliceSim.wrote, PackedIrState.setReg, VmState.setReg]) rfl⟩

/-- **Two slots behind one word**: where the guest is after each, and the host behind both. -/
structure PairRes (ir : PackedIrProg) (plan : MachPlan) (env : HostEnv) (sys : SyscallHandler) (base sp ra fb : BitVec 64) (gs : List WindowGuardPlan) (K : Prop) (pc n j : Nat) (st : PackedIrState) (s : ArmState)
    (st1 st2 : PackedIrState) (t : ArmState)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  took1 : stepPackedIr ir sys st = .cont st1
  took2 : stepPackedIr ir sys st1 = .cont st2
  run   : StepN arm64HostMachine 1 s t
  lay1  : ExtMemLayoutEq st.vm.mem st1.vm.mem
  lay2  : ExtMemLayoutEq st1.vm.mem st2.vm.mem
  cold1 : st1.coldMidBlock = false
  pc1   : st1.vm.pc = pc + 1
  pc2   : st2.vm.pc = pc + 2
  cu1   : st1.vm.cu = st.vm.cu - 1
  cu2   : st2.vm.cu = st1.vm.cu - 1
  live  : Live ir plan env base sp ra fb st2 n j t
  /-- The windows stay held if they are still used. -/
  held  : K → Held ir.version env gs st2 t

/-- What two adjacent accesses at displacements `a` and `b` select. -/
theorem adjacent64_some {load : Bool} {rn : BitVec 5} {x y : Reg} {a b : Int} {p : Pair64} (h : adjacent64 load rn x y a b = some p) :
    p.load = load ∧ p.rn = rn ∧ (load = true → x ≠ y) ∧ p.d ≤ 504 ∧ p.d % 8 = 0 ∧
      ((a = p.d ∧ b = p.d + 8 ∧ p.lo = x ∧ p.hi = y) ∨ (b = p.d ∧ a = p.d + 8 ∧ p.lo = y ∧ p.hi = x)) := by
  unfold adjacent64 at h
  dsimp only at h
  split at h
  · cases h
  rename_i h0
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq, _root_.not_or, _root_.not_and, Classical.not_not, Int.not_lt] at h0
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h0
  split at h
  · rename_i e
    have e := beq_iff_eq.mp e
    cases h
    exact ⟨rfl, rfl, h1, by dsimp only; omega, by dsimp only; omega, .inl ⟨by dsimp only; omega, by dsimp only; omega, rfl, rfl⟩⟩
  split at h
  · rename_i e
    have e := beq_iff_eq.mp e
    cases h
    exact ⟨rfl, rfl, h1, by dsimp only; omega, by dsimp only; omega, .inr ⟨by dsimp only; omega, by dsimp only; omega, rfl, rfl⟩⟩
  · cases h

/-- The host behind the first of two loads: the word has run, the guest has taken one step, and the second register still holds its old value. -/
theorem pair_loads {K : Prop} (F : Front ir plan env base sp ra fb isl i t si u st s) {gs : List WindowGuardPlan} (hwf : EnvWf env) (W : Held ir.version env gs st s) {x y : Reg} {A B : BitVec 64} {t' : ArmState} {m j : Nat}
    (hx : x.toNat < 10) (hy : y.toNat < 10) (hm : left ir plan i u.pc = m + 1 + 1)
    (run : Landing2 base (image ir plan) j s t') (hne : x ≠ y) (vx : r (.GPR (gprOf x)) t' = read_mem_bytes 8 A s) (vy : r (.GPR (gprOf y)) t' = read_mem_bytes 8 B s)
    (vo : ∀ z, z ≠ gprOf x → z ≠ gprOf y → r (.GPR z) t' = r (.GPR z) s) (vm : t'.mem = s.mem)
    (h1 : ∃ v : UInt64, read_mem_bytes 8 A s = v.toBitVec ∧ stepPackedIr ir sys st = .cont (wrote st x v (st.vm.pc + 1)))
    (h2 : ∀ (v : UInt64) (s1 : ArmState), stepPackedIr ir sys st = .cont (wrote st x v (st.vm.pc + 1)) → s1.mem = s.mem → r (.GPR xFrameTop) s1 = r (.GPR xFrameTop) s → Live ir plan env base sp ra fb (wrote st x v (st.vm.pc + 1)) (m + 1) (word u) s1 →
      Held ir.version env gs (wrote st x v (st.vm.pc + 1)) s1 → (∀ ws : UInt8, r (.GPR (winRegOf ws)) s1 = r (.GPR (winRegOf ws)) s) →
      ∃ w : UInt64, read_mem_bytes 8 B s1 = w.toBitVec ∧ stepPackedIr ir sys (wrote st x v (st.vm.pc + 1)) = .cont (wrote (wrote st x v (st.vm.pc + 1)) y w (st.vm.pc + 1 + 1)))
    (hb1 : ∀ g ∈ gs, IrOpView.regBit x &&& IrOpView.regBit g.baseReg = 0) (hb2 : K → ∀ g ∈ gs, IrOpView.regBit y &&& IrOpView.regBit g.baseReg = 0) :
    ∃ st1 st2, PairRes ir plan env sys base sp ra fb gs K u.pc m j st s st1 st2 t' := by
  obtain ⟨v, e1, g1⟩ := h1
  have L := F.live
  rw [hm] at L
  have h31 : gprOf x ≠ 31#5 := sbpfGpr_ne_31 (by omega)
  have hxy : gprOf y ≠ gprOf x := fun e => hne (UInt8.toNat_inj.mp (sbpfGpr_inj (by omega) (by omega) e)).symm
  -- a host that has read the first register only
  have es : ∀ z, z ≠ gprOf x → r (.GPR z) (w (.GPR (gprOf x)) v.toBitVec s) = r (.GPR z) s := fun z hz => r_of_w_different (by simpa using hz)
  have ep : (w (.GPR (gprOf x)) v.toBitVec s).program = s.program := w_program ..
  have em : (w (.GPR (gprOf x)) v.toBitVec s).mem = s.mem := ArmState.mem_w_eq_mem _ _ _
  obtain ⟨q1, L1⟩ := L.wrote (next := st.vm.pc + 1) hx (t' := w (.GPR (gprOf x)) v.toBitVec s) (k := word u) (v := v) ((r_of_w_different (by simp)).trans L.rel.1) r_of_w_same es em ep
    ⟨loadedArm64_of_program_eq L.at'.1 ep, (r_of_w_different (by simp)).trans L.at'.2⟩
  have wr : ∀ ws : UInt8, r (.GPR (winRegOf ws)) (w (.GPR (gprOf x)) v.toBitVec s) = r (.GPR (winRegOf ws)) s := fun ws =>
    es _ (Ne.symm ((winRegOf_facts ws).2.2.2 ⟨x.toNat, by omega⟩))
  have ft : xFrameTop ≠ gprOf x := by
    have key : ∀ k : Fin 11, xFrameTop ≠ Arm64IsaLemmas.sbpfGpr k.val := by decide
    exact key ⟨x.toNat, by omega⟩
  have key : ∀ {vm : VmState} {d : Reg} {v : UInt64} {r : Reg}, d.toNat < 10 → IrOpView.regBit d &&& IrOpView.regBit r = 0 → (vm.setReg d v).getReg r = vm.getReg r := fun hd h =>
    vmState_getReg_setReg_ne _ _ _ _ (Ne.symm (X64BlockRun.regBit_ne (by omega) h))
  have W1 := W.quiet hwf q1 fun g hg => key hx (hb1 g hg)
  obtain ⟨z, e2, g2⟩ := h2 v _ g1 em (es _ ft) L1 W1 wr
  have rd : read_mem_bytes 8 B (w (.GPR (gprOf x)) v.toBitVec s) = read_mem_bytes 8 B s := read_mem_bytes_of_mem_eq em 8 B
  obtain ⟨q2, L2⟩ := L1.wrote (next := st.vm.pc + 1 + 1) hy (t' := t') (k := j) (v := z) run.err (by rw [vy, ← rd]; exact e2)
    (fun c hc => by
      by_cases hcx : c = gprOf x
      · subst hcx; rw [vx, e1, r_of_w_same]
      · rw [vo c hcx hc]; exact (es c hcx).symm) (vm.trans em.symm) (run.prog.trans ep.symm) run.at'
  refine ⟨_, _, g1, g2, run.run, extMemLayoutEq_refl _, extMemLayoutEq_refl _, rfl, by show st.vm.pc + 1 = _; rw [F.pc], by show st.vm.pc + 1 + 1 = _; rw [F.pc], rfl, rfl, L2, fun hs => ?_⟩
  exact W1.quiet hwf q2 fun g hg => key hy (hb2 hs g hg)

/-! ### Stores -/

/-- A store's host address does not wrap. -/
theorem _root_.Trjitt.Backend.Arm64SlowMem.WritesTo.nowrap {ver : Version} {L : HostLayout} {m : GuestMem} {v : UInt64} {mw : MemWidth} {A : BitVec 64} (h : WritesTo L m v mw A) (hm : GuestMapped ver env L m s) :
    A.toNat + mw.bytes.toNat < 2 ^ 64 := by
  cases h with
  | flat rid hr hw hin hh hs =>
    have hc := hm.owned_canon _ (.flat rid)
    unfold HostSpan.canonicalLa48 la48UserLimit at hc
    dsimp only at hc
    obtain ⟨h1, h2⟩ := hin
    rw [hh, add_toNat (by omega)]; omega
  | ext k hk hw hin hh hs =>
    have hc := hm.owned_canon _ (.ext k hk)
    unfold HostSpan.canonicalLa48 la48UserLimit at hc
    dsimp only at hc
    obtain ⟨h1, h2⟩ := hin
    rw [hh, add_toNat (by omega)]; omega

/-- The guest's slot stores `x`, and the host has a place `A` for it. -/
def Stores (ir : PackedIrProg) (plan : MachPlan) (env : HostEnv) (sys : SyscallHandler) (base fb : BitVec 64) (A : BitVec 64) (x : UInt64) (st : PackedIrState) (s : ArmState) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  ∃ arena o, MemInv ir.version arena env (fixedFrame4K plan.version plan.cfg) plan.hasInternalCalls fb (stk ir plan base o) st s ∧ FramesOk ir plan o st.vm.frames ∧
    ∃ HL : HostLayout, (∀ rid, HL.flatPtr rid = arena.regionPtr rid) ∧ HostMem ir.version env HL st.vm.mem fb.toNat s ∧
      ∃ addr m', WritesTo HL st.vm.mem addr .b8 A ∧ st.vm.mem.storeWithCfg ir.cfg .b8 addr x = some m' ∧ stepPackedIr ir sys st = .cont (X64OpSimMem.storedTo st m')

theorem Stores.nowrap {A : BitVec 64} {x : UInt64} (h : Stores ir plan env sys base fb A x st s) : A.toNat + 8 < 2 ^ 64 := by
  obtain ⟨_, _, -, -, _, -, hM, _, _, to, -⟩ := h
  exact to.nowrap hM.mapped

/-- The host behind such a store. -/
theorem Live.put (X : Setting ir plan H base fb) {m j k : Nat} {t' : ArmState} {A : BitVec 64} {x : UInt64} (L : Live ir plan env base sp ra fb st (m + 1) j s) (h : Stores ir plan env sys base fb A x st s)
    (he : r .ERR t' = .None) (hr : ∀ z, r (.GPR z) t' = r (.GPR z) s) (hm : t'.mem = Memory.write_bytes 8 A x.toBitVec s.mem) (hp : t'.program = s.program) (ha : AtWord base (image ir plan) k t') :
    ∃ m', stepPackedIr ir sys st = .cont (X64OpSimMem.storedTo st m') ∧ ExtMemLayoutEq st.vm.mem m' ∧ Live ir plan env base sp ra fb (X64OpSimMem.storedTo st m') m k t' ∧
      ∀ gs, Held ir.version env gs st s → Held ir.version env gs (X64OpSimMem.storedTo st m') t' := by
  obtain ⟨arena, o, I, F, HL, hL, hM, addr, m', to, hst, hg⟩ := h
  have hsr := I.stackRoom
  obtain ⟨hb, E⟩ := direct_lands (u := t') (by omega) X.cov.wf.noGaps L.rel I hM to hst (.refl _ s L.rel.1) (keeps_zero _) (he.trans L.rel.1.symm) hp hr (by
    rw [Memory.write_mem_bytes_eq_mem_write_bytes, hm]
    congr 1)
  exact ⟨m', hg, E.layout, L.stored I F X.room hL E.toStoreEff hb ha rfl rfl, fun gs W => W.direct hM E fun g hg => rfl⟩

/-- **Two stores behind one word**, in the order the guest makes them. -/
theorem pair_stores {K : Prop} (X : Setting ir plan H base fb) (F : Front ir plan env base sp ra fb isl i t si u st s) {gs : List WindowGuardPlan} (W : Held ir.version env gs st s) {x y : UInt64} {A B : BitVec 64} {t' : ArmState} {m j : Nat}
    (hm : left ir plan i u.pc = m + 1 + 1) (run : Landing2 base (image ir plan) j s t') (vr : ∀ z, r (.GPR z) t' = r (.GPR z) s) (apart : B = A + 8#64 ∨ A = B + 8#64)
    (vm : t'.mem = Memory.write_bytes 8 B y.toBitVec (Memory.write_bytes 8 A x.toBitVec s.mem) ∨ t'.mem = Memory.write_bytes 8 A x.toBitVec (Memory.write_bytes 8 B y.toBitVec s.mem))
    (h1 : Stores ir plan env sys base fb A x st s)
    (h2 : ∀ (m' : GuestMem) (s1 : ArmState), stepPackedIr ir sys st = .cont (X64OpSimMem.storedTo st m') → ExtMemLayoutEq st.vm.mem m' → (∀ z, r (.GPR z) s1 = r (.GPR z) s) →
      Live ir plan env base sp ra fb (X64OpSimMem.storedTo st m') (m + 1) (word u) s1 → Held ir.version env gs (X64OpSimMem.storedTo st m') s1 → Stores ir plan env sys base fb B y (X64OpSimMem.storedTo st m') s1) :
    ∃ st1 st2, PairRes ir plan env sys base sp ra fb gs K u.pc m j st s st1 st2 t' := by
  have L := F.live
  rw [hm] at L
  -- a host that has made the first store only
  let s1 : ArmState := write_mem_bytes 8 A x.toBitVec s
  have rr : ∀ f : StateField, r f s1 = r f s := fun f => r_of_write_mem_bytes
  have e1 : s1.mem = Memory.write_bytes 8 A x.toBitVec s.mem := by show (write_mem_bytes 8 A x.toBitVec s).mem = _; rw [Memory.write_mem_bytes_eq_mem_write_bytes]
  have ep : s1.program = s.program := write_mem_bytes_program ..
  obtain ⟨m1, g1, l1, L1, W1⟩ := L.put X (t' := s1) (k := word u) h1 ((rr _).trans L.rel.1) (fun z => rr _) e1 ep ⟨loadedArm64_of_program_eq L.at'.1 ep, (rr _).trans L.at'.2⟩
  have S2 := h2 m1 s1 g1 l1 (fun z => rr _) L1 (W1 gs W)
  have n1 := h1.nowrap
  have n2 := S2.nowrap
  have hmem : t'.mem = Memory.write_bytes 8 B y.toBitVec s1.mem := by
    rw [e1]
    rcases vm with e | e
    · exact e
    · rw [e]
      have e8 : ∀ {p : BitVec 64}, p.toNat + 8 < 2 ^ 64 → (p + 8#64).toNat = p.toNat + 8 := fun h => add_toNat (i := 8) (by omega)
      refine write_swap _ (by omega) (by omega) ?_
      rcases apart with h | h
      · exact .inl (by rw [h, e8 n1]; exact Nat.le_refl _)
      · exact .inr (by rw [h, e8 n2]; exact Nat.le_refl _)
  obtain ⟨m2, g2, l2, L2, W2⟩ := L1.put X (t' := t') (k := j) S2 run.err (fun z => (vr z).trans (rr _).symm) hmem (run.prog.trans ep.symm) run.at'
  exact ⟨_, _, g1, g2, run.run, l1, l2, rfl, by show st.vm.pc + 1 = _; rw [F.pc], by show st.vm.pc + 1 + 1 = _; rw [F.pc], rfl, rfl, L2, fun _ => W2 gs (W1 gs W)⟩

/-! ### One access of 8 bytes -/

/-- The slot reaches guest memory without a lookup: off the frame, or through a window of `gs`. -/
def Direct (F : Nat) (gs : List WindowGuardPlan) (op : IrOpView) : Prop := frameSlot F op = true ∨ ∃ g ∈ gs, winB g op = true

section One
variable {gs : List WindowGuardPlan} {j m : Nat}

theorem win_load8 (hg : ir.cfg.enableStackFrameGaps = false) (V : PackedIrStateValid st) (W : Held ir.version env gs st s) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots) (hcold : st.coldMidBlock = false)
    {ws : UInt8} {d b : Reg} {off : Int16} {a : UInt16} (hop : ir.getSlot st.vm.pc = .fastWinLoad ws .b8 d b off a) (hD : Direct ir.cfg.stackFrameSize gs (ir.getSlot st.vm.pc)) :
    ∃ v : UInt64, read_mem_bytes 8 (r (.GPR (winRegOf ws)) s + BitVec.ofNat 64 a.toNat) s = v.toBitVec ∧ stepPackedIr ir sys st = .cont (wrote st d v (st.vm.pc + 1)) := by
  rw [hop] at hD
  obtain hD | ⟨g, hgs, hw⟩ := hD
  · exact absurd hD (by simp [frameSlot])
  simp only [winB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨rfl, rfl⟩, h3⟩, h4⟩ := hw
  obtain ⟨L, hm, hW⟩ := W g hgs
  have h8 : MemWidth.b8.bytes.toNat = 8 := rfl
  obtain ⟨v, hl, hval⟩ := winPtr_load (cfg := ir.cfg) (w := .b8) hW.2 hm hg h4 (win_offset hW.1 (by omega) h3)
  exact ⟨v, (BitVec.setWidth_eq _).symm.trans hval, X64OpSimMem.guest_fastWinLoad hcu hpc hcold hop hg V hl⟩

theorem frame_load8 (hg : ir.cfg.enableStackFrameGaps = false) (L : Live ir plan env base sp ra fb st m j s) (P : FramePos ir.cfg.stackFrameSize st) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots)
    (hfix : fixedFrame4K plan.version plan.cfg = true) {d : Reg} {off : Int16} (hop : ir.getSlot st.vm.pc = .fastFrameLoad .b8 d off) (hD : Direct ir.cfg.stackFrameSize gs (ir.getSlot st.vm.pc)) :
    ∃ v : UInt64, read_mem_bytes 8 (r (.GPR xFrameTop) s + BitVec.ofInt 64 (off.toInt + 4096)) s = v.toBitVec ∧ stepPackedIr ir sys st = .cont (wrote st d v (st.vm.pc + 1)) := by
  rw [hop] at hD
  obtain hD | ⟨g, -, hw⟩ := hD
  rotate_left
  · exact absurd hw (by simp [winB])
  obtain ⟨arena, o, I, F⟩ := L.inv
  obtain ⟨q, ho, hb, ha, L', hp, hM⟩ := I.frameAt P (show frameFits ir.cfg.stackFrameSize .b8 off = true from hD)
  rw [hfix, ite_eq_left rfl] at ha
  refine ⟨readRegionBytes st.vm.mem.stack .b8 q, ?_, FrameGuest.guest_frameLoad hcu hpc L.cold hop hg ho⟩
  rw [ha]
  refine (BitVec.setWidth_eq _).symm.trans (lnsym_read_mem_bytes_eq_readRegionBytes s arena.stackPtr st.vm.mem.stack .b8 q fun k hk => ?_)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h := I.inv.gmem.region_synced .stack
  exact h.2 (q + k) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk q) hb)

theorem win_store8 (hg : ir.cfg.enableStackFrameGaps = false) (L : Live ir plan env base sp ra fb st m j s) (V : PackedIrStateValid st) (W : Held ir.version env gs st s) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots)
    {ws : UInt8} {x b : Reg} {off : Int16} {a : UInt16} (hop : ir.getSlot st.vm.pc = .fastWinStoreReg ws .b8 b x off a) (hD : Direct ir.cfg.stackFrameSize gs (ir.getSlot st.vm.pc)) :
    Stores ir plan env sys base fb (r (.GPR (winRegOf ws)) s + BitVec.ofNat 64 a.toNat) (st.vm.getReg x) st s := by
  rw [hop] at hD
  obtain hD | ⟨g, hgs, hw⟩ := hD
  · exact absurd hD (by simp [frameSlot])
  simp only [winB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨rfl, rfl⟩, h3⟩, h4⟩, h5⟩ := hw
  obtain ⟨arena, o, I, F⟩ := L.inv
  obtain ⟨HL, hL, hM⟩ := I.mapped
  have hW := W.at hgs hM.mapped
  have h2 := hW.2
  rw [h5] at h2
  have h8 : MemWidth.b8.bytes.toNat = 8 := rfl
  have to := winPtr_store (w := .b8) h2 hM.mapped h4 (win_offset hW.1 (by omega) h3)
  obtain ⟨m', hst⟩ : ∃ m', st.vm.mem.storeWithCfg ir.cfg .b8 (st.vm.getReg g.baseReg + sextInt64 off.toInt) (st.vm.getReg x) = some m' := by
    cases to with
    | flat _ _ _ _ _ hs => exact ⟨_, hs _ _ hg⟩
    | ext _ _ _ _ _ hs => exact ⟨_, hs _ _ hg⟩
  exact ⟨arena, o, I, F, HL, hL, hM, _, m', to, hst, X64OpSimMem.guest_fastWinStoreReg hcu hpc L.cold hop hg V hst⟩

theorem frame_store8 (hg : ir.cfg.enableStackFrameGaps = false) (L : Live ir plan env base sp ra fb st m j s) (P : FramePos ir.cfg.stackFrameSize st) (hcu : ¬ st.vm.cu ≤ 0) (hpc : st.vm.pc < ir.numSlots)
    (hfix : fixedFrame4K plan.version plan.cfg = true) {x : Reg} {off : Int16} (hop : ir.getSlot st.vm.pc = .fastFrameStoreReg .b8 x off) (hD : Direct ir.cfg.stackFrameSize gs (ir.getSlot st.vm.pc)) :
    Stores ir plan env sys base fb (r (.GPR xFrameTop) s + BitVec.ofInt 64 (off.toInt + 4096)) (st.vm.getReg x) st s := by
  rw [hop] at hD
  obtain hD | ⟨g, -, hw⟩ := hD
  rotate_left
  · exact absurd hw (by simp [winB])
  obtain ⟨arena, o, I, F⟩ := L.inv
  obtain ⟨q, ho, hb, ha, L', hp, hM⟩ := I.frameAt P (show frameFits ir.cfg.stackFrameSize .b8 off = true from hD)
  rw [hfix, ite_eq_left rfl] at ha
  have hin := X64StoreFaultGuest.offsetOf_eq_some_iff.mp ho
  refine ⟨arena, o, I, F, L', hp, hM, st.vm.getReg 10 + sextInt64 off.toInt, _, .flat .stack (by decide) P.writable hin.1 ?_ (fun cfg y hc => ?_), store_stack hg P.writable ho, FrameGuest.guest_frameStoreReg hcu hpc L.cold hop hg P.writable ho⟩
  · rw [ha, hp .stack, hin.2]; rfl
  · rw [store_stack hc P.writable ho, hin.2]; rfl

end One

/-! ### The pair -/

theorem framePos_wrote {F next : Nat} {d : Reg} {v : UInt64} (P : FramePos F st) (hd : d.toNat < 10) : FramePos F (wrote st d v next) := by
  have e : (Arm64SliceSim.wrote st d v next).vm.getReg 10 = st.vm.getReg 10 := vmState_getReg_setReg_ne _ d 10 v (fun h => by rw [← h] at hd; exact absurd hd (by decide))
  exact ⟨P.writable, by rw [e]; exact P.lo, by rw [e]; exact P.hi⟩

theorem framePos_stored {F : Nat} {m' : GuestMem} (P : FramePos F st) (h : ExtMemLayoutEq st.vm.mem m') : FramePos F (X64OpSimMem.storedTo st m') := by
  have hl := layout_flat h .stack
  exact ⟨hl.2.2.trans P.writable, P.lo, by show _ ≤ _ + m'.stack.data.size; rw [show m'.stack.data.size = _ from hl.2.1]; exact P.hi⟩

/-- **Two accesses in one word.** -/
theorem Front.pair {K : Prop} (X : Setting ir plan H base fb) (F : Front ir plan env base sp ra fb isl i t si u st s) {p : Pair64} (two : pairAt ir plan i si u = some p) (V : PackedIrStateValid st)
    (P : HasFrames ir → FramePos ir.cfg.stackFrameSize st) (D1 : Direct ir.cfg.stackFrameSize (checks ir plan i si) (ir.getSlot u.pc)) (D2 : Direct ir.cfg.stackFrameSize (checks ir plan i si) (ir.getSlot (u.pc + 1)))
    (S1 : ∀ g ∈ checks ir plan i si, (ir.getSlot u.pc).defRegMask &&& IrOpView.regBit g.baseReg = 0)
    (S2 : K → ∀ g ∈ checks ir plan i si, (ir.getSlot (u.pc + 1)).defRegMask &&& IrOpView.regBit g.baseReg = 0) :
    left ir plan i u.pc = left ir plan i (u.pc + 2) + 1 + 1 ∧ (after ir plan isl i si u).cu = u.cu + 2 ∧ Strides ir u.pc (u.pc + 2) ∧ u.pc + 2 ≤ stopAt ir plan i si ∧
      ∃ st1 st2 t', PairRes ir plan env sys base sp ra fb (checks ir plan i si) K u.pc (left ir plan i (u.pc + 2)) (word (after ir plan isl i si u)) st s st1 st2 t' := by
  obtain ⟨e1, e2, e3⟩ := after_pair (isl := isl) F.inS two
  have hg := X.cov.wf.noGaps
  have hin := F.blk.inside F.inS
  have hbd := X.cov.bounds F.blk.lt
  have hle := F.blk.shape.le
  have hz : u.buf.bytes.size = 4 * word u := by have := F.blk.al; unfold word; omega
  have hj : word (after ir plan isl i si u) = word u + 1 := by unfold word; rw [e1, emitArm64Word_size, hz]; unfold word; omega
  have ext := F.blk.afterExt X.cov.fits F.inS
  rw [e1] at ext
  have here : Arm64OpSimAlu.Here base (image ir plan) u.buf (word u) s := ⟨F.live.rel.1, F.blk.wf, hz, F.live.at'⟩
  have hs1 : u.pc + 1 < stopAt ir plan i si := by
    have h := two
    unfold pairAt selectPair64 at h
    split at h
    · cases h
    · omega
  -- what both slots cost, once each is known to be a plain access
  have meta2 : (ir.getSlot u.pc).maxCu = 1 → (ir.getSlot u.pc).slotStride = 1 → machOpMaxCu (ir.getSlot u.pc) = 1 → (ir.getSlot (u.pc + 1)).maxCu = 1 → (ir.getSlot (u.pc + 1)).slotStride = 1 →
      left ir plan i u.pc = left ir plan i (u.pc + 2) + 1 + 1 ∧ (after ir plan isl i si u).cu = u.cu + 2 ∧ Strides ir u.pc (u.pc + 2) := fun a1 a2 a3 b1 b2 => by
    have c1 := blockCuSum_of_lt ir hin
    have c2 := blockCuSum_of_lt ir (cur := u.pc + 1) (endPc := plan.blocks[i]!.endPc.toNat) (by omega)
    rw [a1, a2] at c1
    rw [b1, b2] at c2
    rw [show u.pc + 1 + 1 = u.pc + 2 from rfl] at c2
    refine ⟨by unfold left; omega, by rw [e3, a3], ?_⟩
    have r2 : Strides ir (u.pc + 1) (u.pc + 2) := by have := Strides.step (ir := ir) (a := u.pc + 1) (.refl _); rwa [b2] at this
    have r1 : Strides ir u.pc (u.pc + 1) := by have := Strides.step (ir := ir) (a := u.pc) (.refl _); rwa [a2] at this
    exact r1.trans r2
  have hpc : st.vm.pc < ir.numSlots := by rw [F.pc]; omega
  have ok1 := X.cov.wf.operands u.pc (by omega)
  have ok2 := X.cov.wf.operands (u.pc + 1) (by omega)
  have fund := F.fund
  have val := fun (t' : PackedIrState) => (stepPackedIr_preserves_valid ir sys (st' := t') V).1
  have HF1 : frameSlot ir.cfg.stackFrameSize (ir.getSlot u.pc) = true → FramePos ir.cfg.stackFrameSize st := fun h => P ⟨u.pc, by omega, h⟩
  have cu0 : left ir plan i u.pc = left ir plan i (u.pc + 2) + 1 + 1 → ¬ st.vm.cu ≤ 0 ∧ ¬ st.vm.cu - 1 ≤ 0 := fun h => by
    have h1 : ¬ st.vm.cu ≤ 0 := by rw [Int64.le_iff_toInt_le, Int64.toInt_zero]; omega
    refine ⟨h1, ?_⟩
    rw [Int64.le_iff_toInt_le, Int64.toInt_zero, cu_pred_toInt (by omega)]; omega
  have ofI : ∀ {z : Int16} {d : Nat}, z.toInt + 4096 = (d : Int) → BitVec.ofInt 64 (z.toInt + 4096) = BitVec.ofNat 64 d := fun h => by rw [h]; simp
  have e8 : ∀ (q : BitVec 64) (d : Nat), q + BitVec.ofNat 64 (d + 8) = q + BitVec.ofNat 64 d + 8#64 := fun q d => by rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  have h31 : ∀ {x : Reg}, x.toNat < 11 → gprOf x ≠ 31#5 := fun h => sbpfGpr_ne_31 h
  have gne : ∀ {x y : Reg}, x.toNat < 11 → y.toNat < 11 → x ≠ y → gprOf x ≠ gprOf y := fun hx hy h e => h (UInt8.toNat_inj.mp (sbpfGpr_inj hx hy e))
  rw [hj]
  have sel := two
  unfold pairAt selectPair64 at sel
  rw [ite_eq_right (by omega)] at sel
  cases ho : ir.getSlot u.pc <;> rw [ho] at sel <;> (try dsimp only at sel) <;> try (cases sel; done)
  case fastFrameLoad mw x a =>
    cases mw <;> (try dsimp only at sel) <;> try (cases sel; done)
    by_cases hfix : fixedFrame4K plan.version plan.cfg = true
    rotate_left
    · rw [ite_eq_left (by simpa using hfix)] at sel; cases sel
    rw [ite_eq_right (by simp [hfix])] at sel
    cases ho2 : ir.getSlot (u.pc + 1) <;> rw [ho2] at sel <;> (try dsimp only at sel) <;> try (cases sel; done)
    rename_i mw y b
    cases mw <;> (try dsimp only at sel) <;> try (cases sel; done)
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := adjacent64_some sel
    rw [ho] at ok1 D1 S1 meta2
    rw [ho2] at ok2 D2 S2 meta2
    simp only [IrOpView.operandOk, wregOk, decide_eq_true_eq] at ok1 ok2
    obtain ⟨M1, M2, M3⟩ := meta2 rfl rfl rfl rfl rfl
    refine ⟨M1, M2, M3, by omega, ?_⟩
    obtain ⟨cu1, cu2⟩ := cu0 M1
    unfold Pair64.word at ext
    rw [p1, ite_eq_left rfl, p2] at ext
    have hop1 : ir.getSlot st.vm.pc = .fastFrameLoad .b8 x a := by rw [F.pc]; exact ho
    have hop2 : ∀ v, ir.getSlot (wrote st x v (st.vm.pc + 1)).vm.pc = .fastFrameLoad .b8 y b := fun v => by show ir.getSlot (st.vm.pc + 1) = _; rw [F.pc]; exact ho2
    have FP := HF1 (by rw [ho]; rcases D1 with h | ⟨g, -, h⟩; exact h; exact absurd h (by simp [winB]))
    have ft : xFrameTop ≠ 31#5 := by decide
    have go : ∀ {A B : BitVec 64} {t' : ArmState}, A = r (.GPR xFrameTop) s + BitVec.ofInt 64 (a.toInt + 4096) → B = r (.GPR xFrameTop) s + BitVec.ofInt 64 (b.toInt + 4096) →
        Landing2 base (image ir plan) (word u + 1) s t' → r (.GPR (gprOf x)) t' = read_mem_bytes 8 A s → r (.GPR (gprOf y)) t' = read_mem_bytes 8 B s →
        (∀ z, z ≠ gprOf x → z ≠ gprOf y → r (.GPR z) t' = r (.GPR z) s) → t'.mem = s.mem → _ := fun hA hB run vx vy vo vm =>
      pair_loads (sys := sys) F X.wf F.held ok1 ok2 M1 run (p3 rfl) vx vy vo vm (by rw [hA]; exact frame_load8 hg F.live FP cu1 hpc hfix hop1 (by rw [hop1]; exact D1))
        (fun v s1 _ _ eft L1 _ _ => by
          rw [hB, ← eft]
          exact frame_load8 (gs := checks ir plan i si) hg L1 (framePos_wrote FP ok1) cu2 (by show st.vm.pc + 1 < _; rw [F.pc]; omega) hfix (hop2 v) (by rw [hop2 v]; exact D2)) S1 S2
    rcases p6 with ⟨q1, q2, q3, q4⟩ | ⟨q1, q2, q3, q4⟩ <;> rw [q3, q4] at ext
    · obtain ⟨t', run, r1, r2, r3, r4⟩ := ldp_host p4 p5 (gne (by omega) (by omega) (p3 rfl)) (h31 (by omega)) (h31 (by omega)) ft here ext
      obtain ⟨a1, a2, h⟩ := go (by rw [ofI q1]) (by rw [ofI (d := p.d + 8) (by omega)]) run r1 r2 r3 r4
      exact ⟨a1, a2, t', h⟩
    · obtain ⟨t', run, r1, r2, r3, r4⟩ := ldp_host p4 p5 (gne (by omega) (by omega) (p3 rfl).symm) (h31 (by omega)) (h31 (by omega)) ft here ext
      obtain ⟨a1, a2, h⟩ := go (by rw [ofI (d := p.d + 8) (by omega)]) (by rw [ofI q1]) run r2 r1 (fun z c d => r3 z d c) r4
      exact ⟨a1, a2, t', h⟩
  case fastFrameStoreReg mw x a =>
    cases mw <;> (try dsimp only at sel) <;> try (cases sel; done)
    by_cases hfix : fixedFrame4K plan.version plan.cfg = true
    rotate_left
    · rw [ite_eq_left (by simpa using hfix)] at sel; cases sel
    rw [ite_eq_right (by simp [hfix])] at sel
    cases ho2 : ir.getSlot (u.pc + 1) <;> rw [ho2] at sel <;> (try dsimp only at sel) <;> try (cases sel; done)
    rename_i mw y b
    cases mw <;> (try dsimp only at sel) <;> try (cases sel; done)
    obtain ⟨p1, p2, -, p4, p5, p6⟩ := adjacent64_some sel
    rw [ho] at ok1 D1 meta2
    rw [ho2] at ok2 D2 meta2
    simp only [IrOpView.operandOk, rregOk, decide_eq_true_eq] at ok1 ok2
    obtain ⟨M1, M2, M3⟩ := meta2 rfl rfl rfl rfl rfl
    refine ⟨M1, M2, M3, by omega, ?_⟩
    obtain ⟨cu1, cu2⟩ := cu0 M1
    unfold Pair64.word at ext
    rw [p1, ite_eq_right (by decide), p2] at ext
    have hop1 : ir.getSlot st.vm.pc = .fastFrameStoreReg .b8 x a := by rw [F.pc]; exact ho
    have hop2 : ∀ m', ir.getSlot (X64OpSimMem.storedTo st m').vm.pc = .fastFrameStoreReg .b8 y b := fun m' => by show ir.getSlot (st.vm.pc + 1) = _; rw [F.pc]; exact ho2
    have FP := HF1 (by rw [ho]; rcases D1 with h | ⟨g, -, h⟩; exact h; exact absurd h (by simp [winB]))
    have ft : xFrameTop ≠ 31#5 := by decide
    have vx := boundaryReg F.live.rel ok1
    have vy := boundaryReg F.live.rel ok2
    have h1 := frame_store8 (sys := sys) hg F.live FP cu1 hpc hfix hop1 (by rw [hop1]; exact D1)
    have h2 : ∀ (m' : GuestMem) (s1 : ArmState), stepPackedIr ir sys st = .cont (X64OpSimMem.storedTo st m') → ExtMemLayoutEq st.vm.mem m' → (∀ z, r (.GPR z) s1 = r (.GPR z) s) →
        Live ir plan env base sp ra fb (X64OpSimMem.storedTo st m') (left ir plan i (u.pc + 2) + 1) (word u) s1 → Held ir.version env (checks ir plan i si) (X64OpSimMem.storedTo st m') s1 →
        Stores ir plan env sys base fb (r (.GPR xFrameTop) s + BitVec.ofInt 64 (b.toInt + 4096)) (st.vm.getReg y) (X64OpSimMem.storedTo st m') s1 := fun m' s1 _ hl hr L1 _ => by
      rw [← hr xFrameTop]
      exact frame_store8 (gs := checks ir plan i si) hg L1 (framePos_stored FP hl) cu2 (by show st.vm.pc + 1 < _; rw [F.pc]; omega) hfix (hop2 m') (by rw [hop2 m']; exact D2)
    rcases p6 with ⟨q1, q2, q3, q4⟩ | ⟨q1, q2, q3, q4⟩ <;> rw [q3, q4] at ext
    · obtain ⟨t', run, r1, r2⟩ := stp_host p4 p5 (h31 (by omega)) (h31 (by omega)) ft here ext
      rw [ofI q1] at h1
      rw [ofI (d := p.d + 8) (by omega)] at h2
      rw [vx, vy] at r2
      obtain ⟨a1, a2, h⟩ := pair_stores X F F.held M1 run r1 (.inl (e8 _ _)) (.inl r2) h1 h2
      exact ⟨a1, a2, t', h⟩
    · obtain ⟨t', run, r1, r2⟩ := stp_host p4 p5 (h31 (by omega)) (h31 (by omega)) ft here ext
      rw [ofI (d := p.d + 8) (by omega)] at h1
      rw [ofI q1] at h2
      rw [vx, vy] at r2
      obtain ⟨a1, a2, h⟩ := pair_stores X F F.held M1 run r1 (.inr (e8 _ _)) (.inr r2) h1 h2
      exact ⟨a1, a2, t', h⟩
  case fastWinLoad ws mw x bs off a =>
    cases mw <;> (try dsimp only at sel) <;> try (cases sel; done)
    cases ho2 : ir.getSlot (u.pc + 1) <;> rw [ho2] at sel <;> (try dsimp only at sel) <;> try (cases sel; done)
    rename_i wt mw y bs' off' b
    cases mw <;> (try dsimp only at sel) <;> try (cases sel; done)
    split at sel
    rotate_left
    · cases sel
    rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
    obtain ⟨⟨rfl, rfl⟩, -⟩ := hc
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := adjacent64_some sel
    rw [ho] at ok1 D1 S1 meta2
    rw [ho2] at ok2 D2 S2 meta2
    simp only [IrOpView.operandOk, wregOk, Bool.and_eq_true, decide_eq_true_eq] at ok1 ok2
    have x10 : x.toNat < 10 := by omega
    have y10 : y.toNat < 10 := by omega
    obtain ⟨M1, M2, M3⟩ := meta2 rfl rfl rfl rfl rfl
    refine ⟨M1, M2, M3, by omega, ?_⟩
    obtain ⟨cu1, cu2⟩ := cu0 M1
    unfold Pair64.word at ext
    rw [p1, ite_eq_left rfl, p2] at ext
    have hop1 : ir.getSlot st.vm.pc = .fastWinLoad ws .b8 x bs off a := by rw [F.pc]; exact ho
    have hop2 : ∀ v, ir.getSlot (wrote st x v (st.vm.pc + 1)).vm.pc = .fastWinLoad ws .b8 y bs off' b := fun v => by show ir.getSlot (st.vm.pc + 1) = _; rw [F.pc]; exact ho2
    have ft : winRegOf ws ≠ 31#5 := (winRegOf_facts ws).1
    have go : ∀ {t' : ArmState}, Landing2 base (image ir plan) (word u + 1) s t' → r (.GPR (gprOf x)) t' = read_mem_bytes 8 (r (.GPR (winRegOf ws)) s + BitVec.ofNat 64 a.toNat) s →
        r (.GPR (gprOf y)) t' = read_mem_bytes 8 (r (.GPR (winRegOf ws)) s + BitVec.ofNat 64 b.toNat) s →
        (∀ z, z ≠ gprOf x → z ≠ gprOf y → r (.GPR z) t' = r (.GPR z) s) → t'.mem = s.mem → _ := fun run vx vy vo vm =>
      pair_loads (sys := sys) F X.wf F.held x10 y10 M1 run (p3 rfl) vx vy vo vm (win_load8 hg V F.held cu1 hpc F.live.cold hop1 (by rw [hop1]; exact D1))
        (fun v s1 hs _ _ L1 W1 wr => by
          rw [← wr ws]
          exact win_load8 hg (val _ hs) W1 cu2 (by show st.vm.pc + 1 < _; rw [F.pc]; omega) rfl (hop2 v) (by rw [hop2 v]; exact D2)) S1 S2
    rcases p6 with ⟨q1, q2, q3, q4⟩ | ⟨q1, q2, q3, q4⟩ <;> rw [q3, q4] at ext
    · obtain ⟨t', run, r1, r2, r3, r4⟩ := ldp_host p4 p5 (gne (by omega) (by omega) (p3 rfl)) (h31 (by omega)) (h31 (by omega)) ft here ext
      obtain ⟨a1, a2, h⟩ := go run (by rw [show a.toNat = p.d by omega]; exact r1) (by rw [show b.toNat = p.d + 8 by omega]; exact r2) r3 r4
      exact ⟨a1, a2, t', h⟩
    · obtain ⟨t', run, r1, r2, r3, r4⟩ := ldp_host p4 p5 (gne (by omega) (by omega) (p3 rfl).symm) (h31 (by omega)) (h31 (by omega)) ft here ext
      obtain ⟨a1, a2, h⟩ := go run (by rw [show a.toNat = p.d + 8 by omega]; exact r2) (by rw [show b.toNat = p.d by omega]; exact r1) (fun z c d => r3 z d c) r4
      exact ⟨a1, a2, t', h⟩
  case fastWinStoreReg ws mw bs x off a =>
    cases mw <;> (try dsimp only at sel) <;> try (cases sel; done)
    cases ho2 : ir.getSlot (u.pc + 1) <;> rw [ho2] at sel <;> (try dsimp only at sel) <;> try (cases sel; done)
    rename_i wt mw bs' y off' b
    cases mw <;> (try dsimp only at sel) <;> try (cases sel; done)
    split at sel
    rotate_left
    · cases sel
    rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨p1, p2, -, p4, p5, p6⟩ := adjacent64_some sel
    rw [ho] at ok1 D1 meta2
    rw [ho2] at ok2 D2 meta2
    simp only [IrOpView.operandOk, rregOk, Bool.and_eq_true, decide_eq_true_eq] at ok1 ok2
    have x11 : x.toNat < 11 := by omega
    have y11 : y.toNat < 11 := by omega
    obtain ⟨M1, M2, M3⟩ := meta2 rfl rfl rfl rfl rfl
    refine ⟨M1, M2, M3, by omega, ?_⟩
    obtain ⟨cu1, cu2⟩ := cu0 M1
    unfold Pair64.word at ext
    rw [p1, ite_eq_right (by decide), p2] at ext
    have hop1 : ir.getSlot st.vm.pc = .fastWinStoreReg ws .b8 bs x off a := by rw [F.pc]; exact ho
    have hop2 : ∀ m', ir.getSlot (X64OpSimMem.storedTo st m').vm.pc = .fastWinStoreReg ws .b8 bs y off' b := fun m' => by show ir.getSlot (st.vm.pc + 1) = _; rw [F.pc]; exact ho2
    have ft : winRegOf ws ≠ 31#5 := (winRegOf_facts ws).1
    have vx := boundaryReg F.live.rel x11
    have vy := boundaryReg F.live.rel y11
    have h1 := win_store8 (sys := sys) hg F.live V F.held cu1 hpc hop1 (by rw [hop1]; exact D1)
    have h2 : ∀ (m' : GuestMem) (s1 : ArmState), stepPackedIr ir sys st = .cont (X64OpSimMem.storedTo st m') → ExtMemLayoutEq st.vm.mem m' → (∀ z, r (.GPR z) s1 = r (.GPR z) s) →
        Live ir plan env base sp ra fb (X64OpSimMem.storedTo st m') (left ir plan i (u.pc + 2) + 1) (word u) s1 → Held ir.version env (checks ir plan i si) (X64OpSimMem.storedTo st m') s1 →
        Stores ir plan env sys base fb (r (.GPR (winRegOf ws)) s + BitVec.ofNat 64 b.toNat) (st.vm.getReg y) (X64OpSimMem.storedTo st m') s1 := fun m' s1 hs _ hr L1 W1 => by
      rw [← hr (winRegOf ws)]
      exact win_store8 hg L1 (val _ hs) W1 cu2 (by show st.vm.pc + 1 < _; rw [F.pc]; omega) (hop2 m') (by rw [hop2 m']; exact D2)
    rcases p6 with ⟨q1, q2, q3, q4⟩ | ⟨q1, q2, q3, q4⟩ <;> rw [q3, q4] at ext
    · obtain ⟨t', run, r1, r2⟩ := stp_host p4 p5 (h31 (by omega)) (h31 (by omega)) ft here ext
      rw [show a.toNat = p.d by omega] at h1
      rw [show b.toNat = p.d + 8 by omega] at h2
      rw [vx, vy] at r2
      obtain ⟨a1, a2, h⟩ := pair_stores X F F.held M1 run r1 (.inl (e8 _ _)) (.inl r2) h1 h2
      exact ⟨a1, a2, t', h⟩
    · obtain ⟨t', run, r1, r2⟩ := stp_host p4 p5 (h31 (by omega)) (h31 (by omega)) ft here ext
      rw [show a.toNat = p.d + 8 by omega] at h1
      rw [show b.toNat = p.d by omega] at h2
      rw [vx, vy] at r2
      obtain ⟨a1, a2, h⟩ := pair_stores X F F.held M1 run r1 (.inr (e8 _ _)) (.inr r2) h1 h2
      exact ⟨a1, a2, t', h⟩

end

#trjitt_verify_axioms Front.pair
#trjitt_verify_axioms pair_stores
#trjitt_verify_axioms ldp_host
#trjitt_verify_axioms stp_host
#trjitt_verify_axioms pair_loads

end Trjitt.Backend.Arm64ProgramSim
