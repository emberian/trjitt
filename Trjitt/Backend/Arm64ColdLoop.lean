import Trjitt.Backend.Arm64ColdHeld

/-!
# The loop invariant of the ARM64 cold stepper

`Cold` is the host at a label of the stepper between two pieces of an iteration: its own registers name the slot, the mode, the
refund, the meter and the stream, and memory is as `Held` says. `begin_run` takes a loop head to the decoded word, `store_end`
and `next_end` are the shared ends of an iteration, `again_run` goes back to the loop head.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.ColdOp Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem
open Trjitt.Backend.Arm64Driver (ImageAt)
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.X64ColdSim (upd RefAt WordAt TokAt rhsOf)
open Trjitt.Backend.BitVecBridges

set_option maxHeartbeats 400000
set_option autoImplicit false

/-- The registers that name where the run is. -/
structure Loop (env : HostEnv) (sp fb dep : BitVec 64) (pc : Nat) (md rf cu : BitVec 64) (G : Regs) : Prop where
  ctx : G 0#5 = env.ctx
  pc  : G 2#5 = BitVec.ofNat 64 pc
  md  : G 3#5 = md
  rf  : G 4#5 = rf
  cu  : G 12#5 = cu
  dep : G 19#5 = dep
  fb  : G 29#5 = fb
  sp  : G 31#5 = sp - 16#64

abbrev loopRegs : List (BitVec 5) := [0#5, 2#5, 3#5, 4#5, 12#5, 19#5, 29#5, 31#5]

section
variable {ver : Version} {env : HostEnv} {sp fb lr dep : BitVec 64} {HL : HostLayout} {m : GuestMem} {R : Nat → UInt64} {E : Memory} {s t : ArmState}
  {base : BitVec 64} {img : ByteArray} {T : UInt32 → Nat} {n : Nat} {P : Par} {G G' : Regs} {pc : Nat} {md rf cu rd : BitVec 64} {k : Nat}

theorem Loop.same (h : Loop env sp fb dep pc md rf cu G) {S : List (BitVec 5)} (hs : Same S G G') (hS : (loopRegs.all fun x => !S.contains x) = true) :
    Loop env sp fb dep pc md rf cu G' := by
  have key : ∀ x ∈ loopRegs, G' x = G x := fun x hx => hs x (by simpa using List.all_eq_true.mp hS x hx)
  exact ⟨(key _ (by decide)).trans h.ctx, (key _ (by decide)).trans h.pc, (key _ (by decide)).trans h.md, (key _ (by decide)).trans h.rf,
    (key _ (by decide)).trans h.cu, (key _ (by decide)).trans h.dep, (key _ (by decide)).trans h.fb, (key _ (by decide)).trans h.sp⟩

/-- **The host inside a cold run**, at word `k`. -/
def Cold (ver : Version) (env : HostEnv) (sp fb lr dep : BitVec 64) (E : Memory) (base : BitVec 64) (img : ByteArray) (HL : HostLayout) (m : GuestMem) (R : Nat → UInt64)
    (pc : Nat) (md rf cu rd : BitVec 64) (k : Nat) (t : ArmState)
    (policy : HostLayout → GuestMem → Prop := by table_policy) : Prop :=
  ∃ G, On base img k ⟨G, noF, t.mem⟩ t ∧ Loop env sp fb dep pc md rf cu G ∧ G 1#5 = rd ∧ Held ver env sp fb lr HL m R E t policy

/-- The pieces of the shared ends. -/
structure NextAt (base : BitVec 64) (img : ByteArray) (T : UInt32 → Nat) (n : Nat) (P : Par) : Prop where
  at' : ∃ k, LAt base img T n k (nextL (lid n) P)

/-- Out of the 32-bit cases. -/
theorem sext_end (N : NextAt base img T n P) {F : BitVec 4 → Option Bool} {M : Memory} (h : On base img (T (lid n 6)) ⟨G, F, M⟩ t) {op : UInt8} (h5 : G 5#5 = byteR op) :
    Go t (fun t' => ∃ G', On base img (T (lid n 7)) ⟨G', noF, M⟩ t' ∧ G' 10#5 = fin32 (!((op &&& coldFlagSext) == 0)) (G 10#5) ∧ Same [10#5, 13#5] G G') := by
  obtain ⟨k, C⟩ := N.at'
  pieces [nextL] at C
  obtain ⟨⟨-, c0, -⟩, c1, c2, c3, c4, -⟩ := C
  rw [c0] at h
  refine Go.trans (h.run _ c1 ⟨trivial, trivial⟩) fun u hu => ?_
  have e13 : hu.sy.G 13#5 = if (op &&& coldFlagSext) == 0 then 0#64 else 1#64 := by
    show (evalUbfx64 (.ofBitVec (G 5#5)) 6 1).toBitVec = _
    rw [h5]; exact bit6 _
  have hj := hu.skipz (d := 13#5) (by decide) (n := 2) (by decide) c2.1
  refine Go.trans hj fun u2 hu2 => ?_
  rw [c4.1]
  cases hf : (op &&& coldFlagSext) == 0 with
  | true =>
    rw [hf] at e13
    rw [ite_eq_left (show Sy.G _ 13#5 = 0#64 from e13)] at hu2
    exact .refl ⟨_, hu2.forget, rfl, by same⟩
  | false =>
    rw [hf] at e13
    rw [ite_eq_right (by rw [show Sy.G _ 13#5 = _ from e13]; decide)] at hu2
    exact (hu2.run _ c3 ⟨trivial, trivial⟩).mono fun u3 hu3 => ⟨_, hu3.forget, rfl, by same⟩

/-- **The store-back**: the guest's register, then the next slot. -/
theorem store_end (N : NextAt base img T n P) (g : Ground env sp fb) {F : BitVec 4 → Option Bool} (h : On base img (T (lid n 7)) ⟨G, F, s.mem⟩ t) (L : Loop env sp fb dep pc md rf cu G)
    (H : Held ver env sp fb lr HL m R E s) {d : Nat} (hd : d < 11) (h6 : G 6#5 = BitVec.ofNat 64 d) {v : UInt64} (h10 : G 10#5 = v.toBitVec) (h1 : G 1#5 = rd) :
    Go t (Cold ver env sp fb lr dep E base img HL m (upd R d v) (pc + 1) md rf cu rd (T (lid n 27))) := by
  obtain ⟨k, C⟩ := N.at'
  pieces [nextL] at C
  obtain ⟨-, -, -, -, c4, c5, c6, c7, c8, -⟩ := C
  rw [c4.1] at h
  refine Go.trans (h.run _ c5 ⟨trivial, trivial, trivial⟩) fun u hu => ?_
  have hm : u.mem = Memory.write_bytes 8 (env.ctx + BitVec.ofNat 64 (8 * d)) v.toBitVec s.mem := by
    refine hu.mem.trans ?_
    show Memory.write_bytes 8 (G 0#5 + (G 6#5 <<< (3#6 : BitVec 6).toNat) + zeroExtend 64 0#12 <<< 3) (G 10#5) s.mem = _
    rw [add0, L.ctx, h6, reg_addr, h10]
  refine (hu.run _ c7 ⟨trivial, trivial⟩).mono fun u2 hu2 => ⟨hu2.sy.G, ?_, ?_, h1, (H.back g hd v hm).congr g (hu2.mem.trans hu.mem.symm)⟩
  · rw [c8.1]; exact ⟨hu2.err, hu2.at', hu2.gpr, fun _ _ h => (by cases h), rfl⟩
  · refine ⟨L.ctx, ?_, L.md, L.rf, L.cu, L.dep, L.fb, L.sp⟩
    show G 2#5 + zeroExtend 64 1#12 = _
    rw [L.pc, BitVec.ofNat_add]; rfl

/-- **A word that writes no register.** -/
theorem next_end (N : NextAt base img T n P) (g : Ground env sp fb) {F : BitVec 4 → Option Bool} (h : On base img (T (lid n 8)) ⟨G, F, t.mem⟩ t) (L : Loop env sp fb dep pc md rf cu G)
    (H : Held ver env sp fb lr HL m R E t) (h1 : G 1#5 = rd) : Go t (Cold ver env sp fb lr dep E base img HL m R (pc + 1) md rf cu rd (T (lid n 27))) := by
  obtain ⟨k, C⟩ := N.at'
  pieces [nextL] at C
  obtain ⟨-, -, -, -, -, -, c6, c7, c8, -⟩ := C
  rw [c6.1] at h
  refine (h.run _ c7 ⟨trivial, trivial⟩).mono fun u2 hu2 => ⟨hu2.sy.G, ?_, ?_, h1, H.congr g hu2.mem⟩
  · rw [c8.1]; exact ⟨hu2.err, hu2.at', hu2.gpr, fun _ _ h => (by cases h), rfl⟩
  · refine ⟨L.ctx, ?_, L.md, L.rf, L.cu, L.dep, L.fb, L.sp⟩
    show G 2#5 + zeroExtend 64 1#12 = _
    rw [L.pc, BitVec.ofNat_add]; rfl

/-- **On to the next word**, or, in the mode that runs from slot to slot, to the jump. -/
theorem again_run (N : NextAt base img T n P) (g : Ground env sp fb) (h : Cold ver env sp fb lr dep E base img HL m R pc md rf cu rd (T (lid n 27)) t) :
    Go t (Cold ver env sp fb lr dep E base img HL m R pc md rf cu rd (if P.mid.isSome ∧ md = 2#64 then T (lid n 15) else T (lid n 0))) := by
  obtain ⟨k, C⟩ := N.at'
  pieces [nextL] at C
  obtain ⟨-, -, -, -, -, -, -, -, c8, c9, c10⟩ := C
  obtain ⟨G, h, L, h1, H⟩ := h
  rw [c8.1] at h
  have fin : ∀ {j : Nat} {F : BitVec 4 → Option Bool} {u : ArmState}, On base img j ⟨G, F, t.mem⟩ u → Cold ver env sp fb lr dep E base img HL m R pc md rf cu rd j u := fun hu =>
    ⟨G, ⟨hu.err, hu.at', hu.gpr, fun _ _ h => (by cases h), rfl⟩, L, h1, H.congr g hu.mem⟩
  cases hm : P.mid.isSome with
  | false =>
    rw [hm] at c10
    rw [ite_eq_right (fun h => by cases h.1)]
    exact (h.b c10.1).mono fun u hu => fin hu
  | true =>
    rw [hm] at c9 c10
    obtain ⟨c9, c9'⟩ := lat_append.mp c9
    have b : evalJcc64 .eq (.ofBitVec (G 3#5)) (.ofBitVec (zeroExtend 64 2#12)) = decide (md = 2#64) := by rw [jcc_eq', L.md]; rfl
    refine Go.trans (h.run _ c9 ⟨trivial, trivial⟩) fun u hu => ?_
    by_cases h2 : md = 2#64
    · rw [ite_eq_left ⟨rfl, h2⟩]
      exact (hu.yes c9'.1 (congrArg some (b.trans (decide_eq_true h2)))).mono fun u2 hu2 => fin hu2
    · rw [ite_eq_right (fun h => h2 h.2)]
      refine Go.trans (hu.no c9'.1 (congrArg some (b.trans (decide_eq_false h2)))) fun u2 hu2 => ?_
      exact (hu2.b c10.1).mono fun u3 hu3 => fin hu3

end

#trjitt_verify_axioms sext_end
#trjitt_verify_axioms store_end
#trjitt_verify_axioms next_end
#trjitt_verify_axioms again_run

end Trjitt.Backend.Arm64Cold
