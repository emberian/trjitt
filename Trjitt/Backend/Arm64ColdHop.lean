import Trjitt.Backend.Arm64ColdBranch
import Trjitt.Backend.Arm64Reload

/-!
# The jump to a slot in the ARM64 cold stepper

`jump_run`: from the jump label, with a slot in `x2`, the host goes to the slot's word in the pool, to compiled code with the guest back in its
registers, to the overrun entry, or to the out-of-compute label.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.ColdOp Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64FrameHost Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64Call (PcEntry ImageIn)
open Trjitt.Backend.Arm64Driver (ImageAt)
open Trjitt.Backend.Arm64MemCallProofs (AtWord)
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.X64ColdSim (TokAt WordAt RefAt)
open Trjitt.Backend.BitVecBridges

set_option maxHeartbeats 400000
set_option maxRecDepth 16384
set_option autoImplicit false

section
variable {ver : Version} {env : HostEnv} {sys : SyscallHandler} {H : HostCallContract ver env sys} {g : HostSide} {sp fb lr dep : BitVec 64} {HL : HostLayout} {m : GuestMem}
  {R : Nat → UInt64} {E : Memory} {s t : ArmState}
  {base : BitVec 64} {img : ByteArray} {T : UInt32 → Nat} {n : Nat} {P : Par} {G G' : Regs} {pc : Nat} {md rf cu rd : BitVec 64} {k : Nat} {mc : Arm64ColdMidConfig}

/-! ## The pinned frame pointer -/

/-- `SUB Xd, Xd, #imm, LSL #12`. -/
def subSh (d : BitVec 5) (imm : BitVec 12) (h : d ≠ 31#5 := by decide) : I :=
  .reg (encodeSubImm64 d d imm 1#1) d (fun G => G d - (BitVec.zeroExtend 64 imm <<< 12)) h (word_subShift h imm)

/-- What the pinned frame register holds for guest `r10`. -/
def topOf (HL : HostLayout) (fixed : Bool) (r10 : UInt64) : BitVec 64 :=
  HL.flatPtr .stack + (r10.toBitVec - 0x200000000#64) - (if fixed then 4096#64 else 0#64)

theorem refresh_len (f : Bool) : len (refresh f) = if f then 5 else 4 := by cases f <;> rfl

/-- **The frame pointer from `r10`.** -/
theorem refresh_run (g0 : Ground env sp fb) {f : Bool} {F : BitVec 4 → Option Bool} (C : LAt base img T n k (refresh f)) (h : On base img k ⟨G, F, t.mem⟩ t)
    (o : Outside ver env sp fb lr dep E HL m R cu G t) :
    Go t (fun u => ∃ G', On base img (k + len (refresh f)) ⟨G', noF, u.mem⟩ u ∧ Outside ver env sp fb lr dep E HL m R cu G' u ∧ Same [14#5, 15#5, 20#5] G G' ∧
      G' 20#5 = topOf HL f (R 10)) := by
  have e14 : setWidth 64 (Memory.read_bytes 8 (G 0#5 + zeroExtend 64 15#12 <<< 3) t.mem) = HL.flatPtr .stack := by
    rw [o.ctx, show (zeroExtend 64 15#12 <<< 3 : BitVec 64) = BitVec.ofNat 64 0x78 by decide, BitVec.setWidth_eq]
    exact o.held.host.mapped.flat_ptr .stack
  have e11 : G 11#5 = (R 10).toBitVec := o.regs 10 (by decide)
  have e15 : BitVec.partInstall ((2#2 ++ 0b0000#4 : BitVec 6).toNat) 16 2#16 0#64 = 0x200000000#64 := by decide
  cases f with
  | false =>
    have C' : LAt base img T n k (ws topI) := (lat_append.mp C).1
    refine (h.run _ C' ⟨trivial, trivial, trivial, trivial, trivial⟩).mono fun u hu => ⟨hu.sy.G, ?_, o.congr g0 (by same) hu.mem, by same, ?_⟩
    · exact hu.weak (z' := ⟨hu.sy.G, noF, u.mem⟩) (fun _ => rfl) hu.mem.symm (fun _ _ h => (by cases h))
    · show setWidth 64 (Memory.read_bytes 8 (G 0#5 + zeroExtend 64 15#12 <<< 3) t.mem) + (G 11#5 - BitVec.partInstall ((2#2 ++ 0b0000#4 : BitVec 6).toNat) 16 2#16 0#64) = _
      rw [e14, e11, e15]; exact (BitVec.sub_zero _).symm
  | true =>
    have C' : LAt base img T n k (ws (topI ++ [subSh 20#5 1#12])) := C
    refine (h.run _ C' ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩).mono fun u hu => ⟨hu.sy.G, ?_, o.congr g0 (by same) hu.mem, by same, ?_⟩
    · exact hu.weak (z' := ⟨hu.sy.G, noF, u.mem⟩) (fun _ => rfl) hu.mem.symm (fun _ _ h => (by cases h))
    · show setWidth 64 (Memory.read_bytes 8 (G 0#5 + zeroExtend 64 15#12 <<< 3) t.mem) + (G 11#5 - BitVec.partInstall ((2#2 ++ 0b0000#4 : BitVec 6).toNat) 16 2#16 0#64) - (BitVec.zeroExtend 64 1#12 <<< 12) = _
      rw [e14, e11, e15]; rfl

/-! ## The lookup in an image -/

/-- **The lookup helper of an image, with its table.** `ent` is the table, `jc` the cold entry. -/
structure Look (env : HostEnv) (base : BitVec 64) (img : ByteArray) (T : UInt32 → Nat) (h : UInt32) (N : Nat) (ent : Nat → BitVec 32) (jc : Nat) : Prop where
  code : ∃ (table cold : UInt32) (off : UInt64) (n' : Nat), off.toNat = 4 * T table ∧ T cold = jc ∧ LAt base img T n' (T h) (resolveL table cold off) ∧
    ∀ M : Memory, ImageIn env M → ∀ pc, pc < N → PcEntry M base (T table) pc (ent pc)

theorem look_run {h : UInt32} {N jc : Nat} {ent : Nat → BitVec 32} (K : Look env base img T h N ent jc) {F : BitVec 4 → Option Bool} {M : Memory} (hM : ImageIn env M)
    (c : FixIs base img k (encodeBl 0#26) fixupBl26 (T h)) (o : On base img k ⟨G, F, M⟩ t) (h13 : G 13#5 = BitVec.ofNat 64 pc) (hpc : pc < N) :
    Go t (fun u => ∃ G', On base img (k + 1) ⟨G', noF, M⟩ u ∧ Same [13#5, 14#5, 15#5, 16#5, 17#5, 30#5] G G' ∧ Looked base jc pc (ent pc) G') := by
  obtain ⟨table, cold, off, n', hoff, rfl, C, tab⟩ := K.code
  refine Go.trans (o.bl c) fun u hu => ?_
  refine (resolve_run C hoff hu (show up G _ _ 13#5 = _ from h13) (show up G _ _ 30#5 = _ from rfl) (tab M hM pc hpc)).mono fun u2 ⟨G2, hu2, hs, l⟩ => ⟨G2, hu2, ?_, l⟩
  exact (show Same [13#5, 14#5, 15#5, 16#5, 17#5, 30#5] G _ by same).trans (hs.mono (by decide))

/-- Unsigned order as the flags show it. -/
theorem jcc_lt (a b : BitVec 64) : evalJcc64 .lt (.ofBitVec a) (.ofBitVec b) = decide (a.toNat < b.toNat) := by
  show decide (UInt64.ofBitVec a < UInt64.ofBitVec b) = _
  rfl

theorem jcc_ge (a b : BitVec 64) : evalJcc64 .ge (.ofBitVec a) (.ofBitVec b) = decide (b.toNat ≤ a.toNat) := by
  show decide (UInt64.ofBitVec b ≤ UInt64.ofBitVec a) = _
  rfl

/-! ## The jump -/

/-- Where the jump to slot `pc` ends. -/
inductive Jumped (ver : Version) (env : HostEnv) (sp fb lr dep : BitVec 64) (E : Memory) (base : BitVec 64) (img : ByteArray) (T : UInt32 → Nat) (n : Nat) (P : Par) (mc : Arm64ColdMidConfig)
    (ent : Nat → BitVec 32) (HL : HostLayout) (m : GuestMem) (R : Nat → UInt64) (pc : Nat) (rf : BitVec 64) (v : Int64) (rd : BitVec 64) (u : ArmState)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop
  /-- At the slot's word. -/
  | word (hlt : pc < mc.numSlots) (he : (ent pc).msb = true)
      (h : AtWordLabel ver env sp fb lr dep E base img HL m R pc 2#64 rf v.toBitVec rd (4 * T P.pool + 8 * (ent pc &&& 0x7FFFFFFF#32).toNat) (T (lid n 25)) u)
  /-- At compiled code. -/
  | hot (G : Regs) (j : Nat) (hlt : pc < mc.numSlots) (hm : (ent pc).msb = false) (he : (ent pc).toNat = 4 * j) (h : On base img j ⟨G, noF, u.mem⟩ u) (o : Outside ver env sp fb lr dep E HL m R v.toBitVec G u)
      (top : G 20#5 = topOf HL P.fixed (R 10))
  | past (G : Regs) (hge : mc.numSlots ≤ pc) (hv : ¬ v ≤ 0) (h : On base img (T mc.epOverrun) ⟨G, noF, u.mem⟩ u) (o : Outside ver env sp fb lr dep E HL m R v.toBitVec G u)
  | ooc (hge : mc.numSlots ≤ pc) (hv : v ≤ 0) (h : Cold ver env sp fb lr dep E base img HL m R pc 2#64 rf v.toBitVec rd (T (lid n 10)) u)

/-- **The jump to a slot.** -/
theorem jump_run (M : MidAt base img T n P mc) (g0 : Ground env sp fb) {jc : Nat} {ent : Nat → BitVec 32} (K : Look env base img T mc.helperResolvePc mc.numSlots ent jc)
    (hN : mc.numSlots < 2 ^ 62) (hpc : pc < 2 ^ 63) (hent : ∀ q, q < mc.numSlots → (ent q).msb = false → ∃ j, (ent q).toNat = 4 * j) {v : Int64}
    (h : Cold ver env sp fb lr dep E base img HL m R pc 2#64 rf v.toBitVec rd (T (lid n 15)) t) :
    OGo H g t (fun u => Jumped ver env sp fb lr dep E base img T n P mc ent HL m R pc rf v rd u) := by
  have C := M.jump
  unfold jumpL at C
  simp only [lat_append, len_append, ws_len, len, L.len, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero, Nat.reduceAdd, Nat.add_assoc, _root_.and_assoc] at C
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := C
  obtain ⟨G, h, L, h1, Hd⟩ := h
  refine OGo.trans (h.mov (by decide) c1.1).lift fun u hu => ?_
  refine OGo.trans (hu.run _ c2 ⟨trivial, trivial⟩).lift fun u1 hu1 => ?_
  have en : (UInt64.ofNat mc.numSlots).toBitVec.toNat = mc.numSlots := by
    show mc.numSlots % 2 ^ 64 = _; omega
  have e2 : (G 2#5).toNat = pc := by rw [L.pc, BitVec.toNat_ofNat]; omega
  have b : evalJcc64 .lt (.ofBitVec (up G 13#5 (UInt64.ofNat mc.numSlots).toBitVec 2#5)) (.ofBitVec (up G 13#5 (UInt64.ofNat mc.numSlots).toBitVec 13#5)) = decide (pc < mc.numSlots) := by
    rw [jcc_lt, show up G 13#5 (UInt64.ofNat mc.numSlots).toBitVec 2#5 = G 2#5 from rfl, show up G 13#5 (UInt64.ofNat mc.numSlots).toBitVec 13#5 = (UInt64.ofNat mc.numSlots).toBitVec from rfl, e2, en]
  have L1 : Loop env sp fb dep pc 2#64 rf v.toBitVec (up G 13#5 (UInt64.ofNat mc.numSlots).toBitVec) := L.same (by same : Same [13#5] _ _) (by decide)
  by_cases hlt : pc < mc.numSlots
  · refine OGo.trans (hu1.yes c3.1 (congrArg some (b.trans (decide_eq_true hlt)))).lift fun u2 hu2 => ?_
    rw [c7.2.1] at hu2
    refine OGo.trans (hu2.run _ c8 ⟨trivial, trivial⟩).lift fun u3 hu3 => ?_
    refine OGo.trans (look_run K Hd.image c9.1 hu3 (show G 2#5 = _ from L.pc) hlt).lift fun u4 ⟨G4, hu4, s4, l⟩ => ?_
    have s4 : Same [13#5, 14#5, 15#5, 16#5, 17#5, 30#5] G G4 := (show Same [13#5, 14#5, 15#5, 16#5, 17#5, 30#5] G _ by same).trans s4
    have L4 := L.same s4 (by decide)
    have H4 : Held ver env sp fb lr HL m R E u4 := Hd.congr g0 hu4.mem
    rcases l with ⟨em, z14, e13⟩ | ⟨em, z14, -, -, e16⟩
    · obtain ⟨j, ej⟩ := hent pc hlt em
      refine OGo.trans (hu4.zero c9.2.1 z14).lift fun u5 hu5 => ?_
      rw [c11.2.1] at hu5
      refine OGo.trans (back_run g0 c12 (hu5.weak (z' := ⟨G4, noF, u5.mem⟩) (fun _ => rfl) hu5.mem.symm (fun _ _ h => h)) L4 (Hd.congr g0 hu5.mem)).lift fun u6 ⟨G6, hu6, o6, s6, m6⟩ => ?_
      refine OGo.trans (refresh_run g0 c13 hu6 o6).lift fun u7 ⟨G7, hu7, o7, s7, top⟩ => ?_
      refine (On.br (hu7.cast (by omega)) (d := 13#5) (by decide) c14.1 (j := j) ?_).mono fun u8 hu8 => ?_
      · show G7 13#5 = _
        rw [s7 _ (by decide), s6 _ (by decide), e13]
        unfold wordAddr
        congr 1
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, ej]
      · have hm : u8.mem = u7.mem := hu8.mem
        exact .hot G7 j hlt em ej (hu8.weak (z' := ⟨G7, noF, u8.mem⟩) (fun _ => rfl) hm.symm (fun _ _ h => h)) (o7.congr g0 (Same.refl _ _) hm) top
    · refine OGo.trans (hu4.nonzero c9.2.1 (by show G4 14#5 ≠ _; rw [z14]; decide)).lift fun u5 hu5 => ?_
      refine OGo.trans (hu5.adr (by decide) c9.2.2.1).lift fun u6 hu6 => ?_
      refine OGo.trans (hu6.run _ c10 ⟨trivial, trivial⟩).lift fun u7 hu7 => ?_
      refine (hu7.b c11.1).lift.mono fun u8 hu8 => .word hlt em ⟨hu7.sy.G, hu8.weak (z' := ⟨hu7.sy.G, noF, u8.mem⟩) (fun _ => rfl) hu8.mem.symm (fun _ _ h => (by cases h)), ?_, ?_, ?_, Hd.congr g0 hu8.mem⟩
      · exact L4.same (by same : Same [15#5] _ _) (by decide)
      · exact (s4 _ (by decide)).trans h1
      · show wordAddr base (T P.pool) + G4 16#5 = _
        rw [e16]
        unfold wordAddr
        rw [BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        have := (ent pc &&& 0x7FFFFFFF#32).isLt
        simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        omega
  · refine OGo.trans (hu1.no c3.1 (congrArg some (b.trans (decide_eq_false hlt)))).lift fun u2 hu2 => ?_
    refine OGo.trans (hu2.run _ c4 ⟨trivial, trivial⟩).lift fun u3 hu3 => ?_
    have b2 : evalJcc64 .sle (.ofBitVec (up G 13#5 (UInt64.ofNat mc.numSlots).toBitVec 12#5)) (.ofBitVec (zeroExtend 64 0#12)) = decide (v ≤ 0) := by
      rw [show up G 13#5 (UInt64.ofNat mc.numSlots).toBitVec 12#5 = v.toBitVec from L.cu]; exact jcc_sle v
    by_cases hv : v ≤ 0
    · refine (hu3.yes c5.1 (congrArg some (b2.trans (decide_eq_true hv)))).lift.mono fun u4 hu4 => .ooc (Nat.le_of_not_lt hlt) hv ?_
      exact Cold.of_on g0 (hu4.weak (z' := ⟨_, noF, u4.mem⟩) (fun _ => rfl) hu4.mem.symm (fun _ _ h => (by cases h))) L1 h1 (Hd.congr g0 hu4.mem)
    · refine OGo.trans (hu3.no c5.1 (congrArg some (b2.trans (decide_eq_false hv)))).lift fun u4 hu4 => ?_
      refine OGo.trans (back_run g0 c6 (hu4.weak (z' := ⟨_, noF, u4.mem⟩) (fun _ => rfl) hu4.mem.symm (fun _ _ h => (by cases h))) L1 (Hd.congr g0 hu4.mem)).lift fun u5 ⟨G5, hu5, o5, s5, m5⟩ => ?_
      refine (hu5.b c7.1).lift.mono fun u6 hu6 => .past G5 (Nat.le_of_not_lt hlt) hv (hu6.weak (z' := ⟨G5, noF, u6.mem⟩) (fun _ => rfl) hu6.mem.symm (fun _ _ h => h)) (o5.congr g0 (Same.refl _ _) hu6.mem)

end

#trjitt_verify_axioms refresh_run
#trjitt_verify_axioms jump_run

end Trjitt.Backend.Arm64Cold
