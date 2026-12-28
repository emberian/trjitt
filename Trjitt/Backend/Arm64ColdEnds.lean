import Trjitt.Backend.Arm64ColdHop
import Trjitt.Backend.X64CallRegSim

/-!
# The words that end a block, in the ARM64 cold stepper

From the decoded word: `jcc_word` to the jump, `callImm_word` and `callReg_word` to the shared call sequence with the guest in its registers or
to a trap label, `exit_word` to the return helper, `sys_word` to the syscall helper. `midhalt_run` takes a trap label to its epilogue entry.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.ColdOp Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64FrameHost Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64Call (PcEntry ImageIn maxDepth maxDepth_le)
open Trjitt.Backend.Arm64Driver (ImageAt)
open Trjitt.Backend.Arm64MemCallProofs (AtWord)
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.X64ColdSim (regOf TokAt WordAt RefAt JccWord evalJcc rhsOf)
open Trjitt.Backend.BitVecBridges

set_option maxHeartbeats 400000
set_option maxRecDepth 16384
set_option autoImplicit false

section
variable {ver : Version} {env : HostEnv} {sys : SyscallHandler} {H : HostCallContract ver env sys} {g : HostSide} {sp fb lr dep : BitVec 64} {HL : HostLayout} {m : GuestMem}
  {R : Nat → UInt64} {E : Memory} {s t : ArmState}
  {base : BitVec 64} {img : ByteArray} {T : UInt32 → Nat} {n : Nat} {P : Par} {G G' : Regs} {pc : Nat} {md rf cu rd : BitVec 64} {k : Nat} {mc : Arm64ColdMidConfig} {q : Nat} {f : Fields}

/-! ## The mid-block cases as cases -/

/-- A conditional branch without its last jump. -/
def jccX (w32 : Bool) (n : Nat) (taken past : UInt32) (c : Nat) : List L :=
  ws jccHead ++ ([.al, .w (cmpI 13#5 3#12).op, bc Cond.ne (lid n c), .w (if w32 then encodeTstReg32 10#5 11#5 else encodeTstReg64 10#5 11#5),
    bc Cond.ne taken, bTo past, .lab c] ++ jccArms w32 n taken past (c + 1) jccConds)

theorem jccX_eq (w32 : Bool) (n : Nat) (taken past : UInt32) (c : Nat) : jccL w32 n taken past c = jccX w32 n taken past c ++ [bTo past] := by
  unfold jccL jccX; simp only [List.append_assoc]

theorem jccCase_case (n c : Nat) (tag : UInt8) (w32 : Bool) (taken past : UInt32) : jccCaseL n c tag w32 taken past = casesL n c [⟨tag, jccX w32 n taken past (c + 1), past⟩] := by
  unfold jccCaseL
  rw [jccX_eq]
  simp only [casesL, caseL, List.append_assoc, List.append_nil, List.cons_append, List.nil_append]

/-- `exit` as a case. -/
def exitX (top : UInt32) : List L := [cz 19#5 top] ++ ws (popZ 30#5 :: reload)

theorem exit_case (n c : Nat) (top ret : UInt32) : exitL n c top ret = casesL n c [⟨coldOpcExit, exitX top, ret⟩] := by
  unfold exitL exitX
  simp only [casesL, caseL, List.append_assoc, List.append_nil, List.cons_append, List.nil_append]

/-- The mid-block cases in order. -/
def midCases (n : Nat) (mc : Arm64ColdMidConfig) : List Case :=
  midA (lid n 22) (lid n 16) ++ ([(⟨coldOpcJcc64, jccX false n (lid n 16) (lid n 17) 84, lid n 17⟩ : Case)] ++ ([(⟨coldOpcJcc32, jccX true n (lid n 16) (lid n 17) 96, lid n 17⟩ : Case)] ++
    (midB mc (lid n) ++ [(⟨coldOpcExit, exitX (lid n 20), mc.helperCalleeRet⟩ : Case)])))

/-- **To the body of a mid-block case.** The groups in front lack the tag. -/
theorem mid_case (C : CoreAt base img T n P) (M : MidAt base img T n P mc) (A : AtOp ver env sp fb lr dep E base img HL m R pc md rf cu rd q f (T (lid n 5) + 1) G t)
    {tag : UInt8} (ht : f.opc &&& coldOpcMask = tag)
    (h1 : (alu64 (lid n 7) (lid n 11) (lid n 12)).find? (fun x => x.tag == tag) = none) (h2 : (alu32 (lid n 6) (lid n 11) (lid n 12)).find? (fun x => x.tag == tag) = none)
    (h3 : (memL (lid n 27) (lid n 7) (lid n 8) (lid n 14) P.tl P.ts).find? (fun x => x.tag == tag) = none) {x : Case}
    (hx : (midCases n mc).find? (fun x => x.tag == tag) = some x) :
    Go t (fun u => ∃ kb, On base img kb ⟨G, noF, t.mem⟩ u ∧ LAt base img T n kb (x.body ++ [bTo x.done])) := by
  obtain ⟨h14, go⟩ := to_midcase C M A ht (fun _ => trivial) h1 h2 h3
  refine Go.trans go fun u hu => ?_
  have c := M.cases
  unfold midL at c
  rw [jccCase_case, jccCase_case, exit_case] at c
  obtain ⟨c1, c⟩ := lat_append.mp c
  obtain ⟨c2, c⟩ := lat_append.mp c
  obtain ⟨c3, c⟩ := lat_append.mp c
  obtain ⟨c4, c5⟩ := lat_append.mp c
  have grp : ∀ {l : List Case} {e k : Nat} {v : ArmState} {Q : ArmState → Prop}, LAt base img T n k (casesL n e l) → On base img k ⟨G, noF, t.mem⟩ v →
      (∀ y, l.find? (fun x => x.tag == tag) = some y → ∀ w, (∃ kb, On base img kb ⟨G, noF, t.mem⟩ w ∧ LAt base img T n kb (y.body ++ [bTo y.done])) → Go w Q) →
      (l.find? (fun x => x.tag == tag) = none → ∀ w, On base img (k + len (casesL n e l)) ⟨G, noF, t.mem⟩ w → Go w Q) → Go v Q := by
    intro l e k v Q hc hv yes no
    refine Go.trans (cases_run tag l hc hv h14) fun w hw => ?_
    cases hl : l.find? (fun x => x.tag == tag) with
    | some y => rw [hl] at hw; exact yes y hl w hw
    | none => rw [hl] at hw; exact no hl w hw
  have hit : ∀ {y : Case} {w : ArmState}, y = x → (∃ kb, On base img kb ⟨G, noF, t.mem⟩ w ∧ LAt base img T n kb (y.body ++ [bTo y.done])) →
      Go w (fun u => ∃ kb, On base img kb ⟨G, noF, t.mem⟩ u ∧ LAt base img T n kb (x.body ++ [bTo x.done])) := by rintro y w rfl h; exact .refl h
  unfold midCases at hx
  rw [List.find?_append] at hx
  refine grp c1 hu (fun y hy w hw => hit (by rw [hy] at hx; exact Option.some.inj hx) hw) fun e1 w hw => ?_
  rw [e1, Option.none_or, List.find?_append] at hx
  refine grp c2 hw (fun y hy w hw => hit (by rw [hy] at hx; exact Option.some.inj hx) hw) fun e2 w hw => ?_
  rw [e2, Option.none_or, List.find?_append] at hx
  refine grp c3 hw (fun y hy w hw => hit (by rw [hy] at hx; exact Option.some.inj hx) hw) fun e3 w hw => ?_
  rw [e3, Option.none_or, List.find?_append] at hx
  refine grp c4 hw (fun y hy w hw => hit (by rw [hy] at hx; exact Option.some.inj hx) hw) fun e4 w hw => ?_
  rw [e4, Option.none_or] at hx
  exact grp c5 hw (fun y hy w hw => hit (by rw [hy] at hx; exact Option.some.inj hx) hw) fun e5 w hw => by rw [e5] at hx; cases hx

/-! ## Conditional branches -/

/-- **A conditional branch.** -/
theorem jcc_word (C : CoreAt base img T n P) (M : MidAt base img T n P mc) (g0 : Ground env sp fb) {w32 : Bool} {c : JmpCond} {d : Int16} {x y : UInt64} (W : JccWord w32 c d x y R f)
    (h0 : evalJcc w32 c x y = true → 0 ≤ (pc : Int) + 1 + d.toInt) (hpc : pc < 2 ^ 62)
    (A : AtOp ver env sp fb lr dep E base img HL m R pc md rf cu rd q f (T (lid n 5) + 1) G t) :
    Go t (Cold ver env sp fb lr dep E base img HL m R (if evalJcc w32 c x y then jumpTargetPc pc d else pc + 1) md rf cu rd (T (lid n 15))) := by
  obtain ⟨G0, D⟩ := A.dec
  have body : Go t (fun u => ∃ kb e, On base img kb ⟨G, noF, t.mem⟩ u ∧ LAt base img T n kb (jccL w32 n (lid n 16) (lid n 17) e)) := by
    have ho := W.opc
    cases w32 with
    | false =>
      refine (mid_case C M A (tag := coldOpcJcc64) ho rfl rfl rfl (x := ⟨coldOpcJcc64, jccX false n (lid n 16) (lid n 17) 84, lid n 17⟩) rfl).mono fun u ⟨kb, h, c⟩ => ⟨kb, 84, h, ?_⟩
      rw [jccX_eq]; exact c
    | true =>
      refine (mid_case C M A (tag := coldOpcJcc32) ho rfl rfl rfl (x := ⟨coldOpcJcc32, jccX true n (lid n 16) (lid n 17) 96, lid n 17⟩) rfl).mono fun u ⟨kb, h, c⟩ => ⟨kb, 96, h, ?_⟩
      rw [jccX_eq]; exact c
  refine Go.trans body fun u ⟨kb, e, hu, cb⟩ => ?_
  have hcode : (if (f.opc &&& coldFlagReg) == 0 then G 7#5 else G 9#5) = byteR (coldJmpCondCode c) := by
    rw [D.src, D.imm, W.code]; cases c <;> rfl
  refine Go.trans (jccL_run w32 c A.opc (x := x) (y := y) (by rw [D.x, W.lhs]) (by rw [D.y, W.rhs]) hcode cb hu) fun u2 ⟨G2, h2, s2⟩ => ?_
  have L2 := A.loop.same s2 (by decide)
  have H2 := A.held.congr g0 (t := u2) h2.mem
  have h2 : On base img (T (if evalJcc w32 c x y then lid n 16 else lid n 17)) ⟨G2, noF, u2.mem⟩ u2 := h2.weak (fun _ => rfl) h2.mem.symm (fun _ _ h => h)
  have r2 := (s2 1#5 (by decide)).trans A.rd
  revert h0 h2
  cases evalJcc w32 c x y with
  | true =>
    intro h0 h2
    refine goto_run M g0 true L2 r2 H2 ?_ h2
    rw [ite_eq_left rfl, s2 _ (by decide), D.off, W.off]; exact target_eq (h0 rfl) hpc
  | false =>
    intro _ h2
    refine goto_run M g0 false L2 r2 H2 ?_ h2
    show BitVec.ofNat 64 (pc + 1) = _ + 0#64
    rw [BitVec.add_zero, BitVec.ofNat_add]

/-! ## Traps -/

/-- The halt pc, the reload and the way out; nothing else is written. -/
theorem ok_ends (g0 : Ground env sp fb) {vm : VmState} {ep : UInt32} (Hd : Held ver env sp fb lr HL m (regOf vm) E t) (L : Loop env sp fb dep vm.pc md rf vm.cu.toBitVec G)
    (c1 : LAt base img T n k (ws [popZ 30#5, str64I 2#5 0#5 24#12])) (c2 : LAt base img T n (k + 2) (ws reload ++ [bTo ep])) (h : On base img k ⟨G, noF, t.mem⟩ t) :
    Go t (fun u => Leaving env sp fb lr dep base img vm E (T ep) u ∧ u.mem = Memory.write_bytes 8 (env.ctx + BitVec.ofNat 64 192) (BitVec.ofNat 64 vm.pc) t.mem) := by
  refine Go.trans (h.run _ c1 ⟨by show Aligned (G 31#5) 4; rw [L.sp]; exact g0.align16, trivial, trivial⟩) fun u hu => ?_
  have hm : hu.sy.M = Memory.write_bytes 8 (env.ctx + BitVec.ofNat 64 192) (BitVec.ofNat 64 vm.pc) t.mem := by
    show Memory.write_bytes 8 (G 0#5 + zeroExtend 64 24#12 <<< 3) (G 2#5) t.mem = _
    rw [L.ctx, L.pc]; rfl
  exact (halt_tail_mem g0 (M := hu.sy.M) Hd (by rw [hm]; exact Side.first g0.lines.ctx) c2 hu L.ctx L.cu L.fb (by show G 31#5 + 16#64 = _; rw [L.sp, BitVec.sub_add_cancel])).mono
    fun _ h => ⟨h.1, h.2.trans hm⟩

/-- The same with a fault kind of zero. -/
theorem trap_tail (g0 : Ground env sp fb) {vm : VmState} {ep : UInt32} (Hd : Held ver env sp fb lr HL m (regOf vm) E t) (L : Loop env sp fb dep vm.pc md rf vm.cu.toBitVec G)
    (c1 : LAt base img T n k (ws [popZ 30#5, str64I 2#5 0#5 24#12, strZ 0#5 65#12])) (c2 : LAt base img T n (k + 3) (ws reload ++ [bTo ep])) (h : On base img k ⟨G, noF, t.mem⟩ t) :
    Go t (Leaving env sp fb lr dep base img vm E (T ep)) := by
  refine Go.trans (h.run _ c1 ⟨by show Aligned (G 31#5) 4; rw [L.sp]; exact g0.align16, trivial, trivial, trivial⟩) fun u hu => ?_
  refine halt_tail g0 (M := hu.sy.M) Hd ?_ c2 hu L.ctx L.cu L.fb (by show G 31#5 + 16#64 = _; rw [L.sp, BitVec.sub_add_cancel])
  show Side env.ctx vm.pc t.mem (Memory.write_bytes 4 (G 0#5 + zeroExtend 64 65#12 <<< 2) 0#32 (Memory.write_bytes 8 (G 0#5 + zeroExtend 64 24#12 <<< 3) (G 2#5) t.mem))
  rw [L.ctx, L.pc]
  exact (Side.first g0.lines.ctx).more (j := 4) (d := 260) g0.lines.ctx (by decide) (by decide) _

/-- The same with a fault kind. -/
theorem kind_tail (g0 : Ground env sp fb) {vm : VmState} {ep : UInt32} {fk : BitVec 16} (Hd : Held ver env sp fb lr HL m (regOf vm) E t) (L : Loop env sp fb dep vm.pc md rf vm.cu.toBitVec G)
    (c1 : LAt base img T n k (ws [popZ 30#5, str64I 2#5 0#5 24#12, movz 14#5 fk 0#2, str32I 14#5 0#5 65#12])) (c2 : LAt base img T n (k + 4) (ws reload ++ [bTo ep]))
    (h : On base img k ⟨G, noF, t.mem⟩ t) : Go t (Leaving env sp fb lr dep base img vm E (T ep)) := by
  refine Go.trans (h.run _ c1 ⟨by show Aligned (G 31#5) 4; rw [L.sp]; exact g0.align16, trivial, trivial, trivial, trivial⟩) fun u hu => ?_
  refine halt_tail g0 (M := hu.sy.M) Hd ?_ c2 hu L.ctx L.cu L.fb (by show G 31#5 + 16#64 = _; rw [L.sp, BitVec.sub_add_cancel])
  show Side env.ctx vm.pc t.mem (Memory.write_bytes 4 (G 0#5 + zeroExtend 64 65#12 <<< 2) (setWidth 32 (hu.sy.G 14#5)) (Memory.write_bytes 8 (G 0#5 + zeroExtend 64 24#12 <<< 3) (G 2#5) t.mem))
  rw [L.ctx, L.pc]
  exact (Side.first g0.lines.ctx).more (j := 4) (d := 260) g0.lines.ctx (by decide) (by decide) _

/-- The halts, one by one. -/
theorem halts_at (C : LAt base img T n k (haltsL mc)) :
    (∃ k, T (lid n 20) = k ∧ LAt base img T n k (ws [popZ 30#5, str64I 2#5 0#5 24#12]) ∧ LAt base img T n (k + 2) (ws reload ++ [bTo mc.epOk])) ∧
    (∃ k, T (lid n 21) = k ∧ LAt base img T n k (ws [str64I 14#5 0#5 24#12] ++ [bTo mc.epSyscallAbort])) ∧
    (∃ k, T (lid n 22) = k ∧ LAt base img T n k (ws [popZ 30#5, str64I 2#5 0#5 24#12, movz 14#5 (BitVec.ofNat 16 faultKindUnsupported.toNat) 0#2, str32I 14#5 0#5 65#12]) ∧
      LAt base img T n (k + 4) (ws reload ++ [bTo mc.epInvalidCall])) ∧
    (∃ k, T (lid n 23) = k ∧ LAt base img T n k (ws [popZ 30#5, str64I 2#5 0#5 24#12, strZ 0#5 65#12]) ∧ LAt base img T n (k + 3) (ws reload ++ [bTo mc.epCallDepth])) ∧
    (∃ k, T (lid n 24) = k ∧ LAt base img T n k (ws [popZ 30#5, str64I 2#5 0#5 24#12, strZ 0#5 65#12]) ∧ LAt base img T n (k + 3) (ws reload ++ [bTo mc.epInvalidCall])) := by
  rw [show haltsL mc = [.lab 20] ++ (ws [popZ 30#5, str64I 2#5 0#5 24#12] ++ ((ws reload ++ [bTo mc.epOk]) ++ ([.lab 21] ++ ((ws [str64I 14#5 0#5 24#12] ++ [bTo mc.epSyscallAbort]) ++ ([.lab 22] ++
    (ws [popZ 30#5, str64I 2#5 0#5 24#12, movz 14#5 (BitVec.ofNat 16 faultKindUnsupported.toNat) 0#2, str32I 14#5 0#5 65#12] ++ ((ws reload ++ [bTo mc.epInvalidCall]) ++ ([.lab 23] ++
    (ws [popZ 30#5, str64I 2#5 0#5 24#12, strZ 0#5 65#12] ++ ((ws reload ++ [bTo mc.epCallDepth]) ++ ([.lab 24] ++ (ws [popZ 30#5, str64I 2#5 0#5 24#12, strZ 0#5 65#12] ++
    (ws reload ++ [bTo mc.epInvalidCall]))))))))))))) from by kernel_rfl] at C
  have hr : reload.length = 6 := rfl
  have h1 : ∀ x : UInt32, len [bTo x] = 1 := fun _ => rfl
  have h0 : ∀ x : Nat, len [L.lab x] = 0 := fun _ => rfl
  have a1 : ([popZ 30#5, str64I 2#5 0#5 24#12] : List I).length = 2 := rfl
  have a2 : ([str64I 14#5 0#5 24#12] : List I).length = 1 := rfl
  have a3 : ([popZ 30#5, str64I 2#5 0#5 24#12, movz 14#5 (BitVec.ofNat 16 faultKindUnsupported.toNat) 0#2, str32I 14#5 0#5 65#12] : List I).length = 4 := rfl
  have a4 : ([popZ 30#5, str64I 2#5 0#5 24#12, strZ 0#5 65#12] : List I).length = 3 := rfl
  have join : ∀ {i : Nat} {xs ys : List L}, LAt base img T n i xs → LAt base img T n (i + len xs) ys → LAt base img T n i (xs ++ ys) := fun a b => lat_append.mpr ⟨a, b⟩
  simp only [lat_append (xs := [L.lab _]), lat_append (xs := ws _), lat_append (xs := ws _ ++ _), len_append, ws_len, hr, h0, h1, a1, a2, a3, a4, Nat.add_zero, Nat.zero_add, Nat.reduceAdd, Nat.add_assoc,
    _root_.and_assoc] at C
  obtain ⟨p0, p1, p2, p3, s0, s1, s2, b0, b1, b2, b3, d0, d1, d2, d3, e0, e1, e2, e3⟩ := C
  refine ⟨⟨_, p0.1, p1, join p2 (by rw [ws_len, hr]; exact p3)⟩, ⟨_, s0.1, join s1 (by rw [ws_len, a2]; exact s2)⟩, ⟨_, b0.1, b1, join b2 (by rw [ws_len, hr]; exact b3)⟩,
    ⟨_, d0.1, d1, join d2 (by rw [ws_len, hr]; exact d3)⟩, ⟨_, e0.1, e1, join e2 (by rw [ws_len, hr]; exact e3)⟩⟩

/-- **From a trap label of the mid-block cases to its epilogue entry.** -/
theorem midhalt_run (M : MidAt base img T n P mc) (g0 : Ground env sp fb) {vm : VmState} {j : Nat} {ep : UInt32}
    (hj : (j = 20 ∧ ep = mc.epOk) ∨ ((j = 22 ∨ j = 24) ∧ ep = mc.epInvalidCall) ∨ (j = 23 ∧ ep = mc.epCallDepth))
    (h : Cold ver env sp fb lr dep E base img HL m (regOf vm) vm.pc md rf vm.cu.toBitVec rd (T (lid n j)) t) : Go t (Leaving env sp fb lr dep base img vm E (T ep)) := by
  obtain ⟨G, h, L, -, Hd⟩ := h
  obtain ⟨k, C⟩ := M.halts
  obtain ⟨⟨ka, a0, a1, a2⟩, -, ⟨kb, b0, b1, b2⟩, ⟨kd, d0, d1, d2⟩, ⟨ke, e0, e1, e2⟩⟩ := halts_at C
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [a0] at h; exact (ok_ends g0 Hd L a1 a2 h).mono fun _ h => h.1
  · rw [b0] at h; exact kind_tail g0 Hd L b1 b2 h
  · rw [e0] at h; exact trap_tail g0 Hd L e1 e2 h
  · rw [d0] at h; exact trap_tail g0 Hd L d1 d2 h

/-- **An `exit` in the outermost activation**, from its label to the epilogue entry: only the halt pc is written. -/
theorem midhalt_ok (M : MidAt base img T n P mc) (g0 : Ground env sp fb) {vm : VmState}
    (h : Cold ver env sp fb lr dep E base img HL m (regOf vm) vm.pc md rf vm.cu.toBitVec rd (T (lid n 20)) t) :
    Go t (fun u => Leaving env sp fb lr dep base img vm E (T mc.epOk) u ∧ u.mem = Memory.write_bytes 8 (env.ctx + BitVec.ofNat 64 192) (BitVec.ofNat 64 vm.pc) t.mem) := by
  obtain ⟨G, h, L, -, Hd⟩ := h
  obtain ⟨k, C⟩ := M.halts
  obtain ⟨⟨ka, a0, a1, a2⟩, -⟩ := halts_at C
  rw [a0] at h; exact ok_ends g0 Hd L a1 a2 h

/-- **A word without an instruction** goes to its trap. -/
theorem empty_word (C : CoreAt base img T n P) (M : MidAt base img T n P mc) (g0 : Ground env sp fb) (hf : f.opc = coldOpcEmpty)
    (A : AtOp ver env sp fb lr dep E base img HL m R pc md rf cu rd q f (T (lid n 5) + 1) G t) : Go t (Cold ver env sp fb lr dep E base img HL m R pc md rf cu rd (T (lid n 22))) := by
  refine Go.trans (mid_case C M A (tag := coldOpcEmpty) (by rw [hf]; decide) rfl rfl rfl (x := ⟨coldOpcEmpty, [], lid n 22⟩) rfl) fun u ⟨kb, hu, cb⟩ => ?_
  exact (hu.b cb.1).mono fun u2 h2 => Cold.of_on g0 (h2.weak (z' := ⟨G, noF, u2.mem⟩) (fun _ => rfl) h2.mem.symm (fun _ _ h => h)) A.loop A.rd (A.held.congr g0 h2.mem)

end

#trjitt_verify_axioms mid_case
#trjitt_verify_axioms jcc_word
#trjitt_verify_axioms midhalt_run
#trjitt_verify_axioms midhalt_ok
#trjitt_verify_axioms empty_word

end Trjitt.Backend.Arm64Cold
