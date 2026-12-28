import Trjitt.Backend.Arm64ColdCycle
import Trjitt.Backend.Arm64ColdLeave
import Trjitt.Backend.Arm64CallxHost

/-!
# From slot to slot in the ARM64 cold stepper

`resolve_run` runs the lookup of a slot in the pc table. `jump_run` goes on at slot `x2`: to the slot's word in the pool, to compiled code
with the guest back in its registers, to the overrun entry, or out of compute.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.ColdOp Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64FrameHost Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64Call (PcEntry)
open Trjitt.Backend.Arm64Driver (ImageAt)
open Trjitt.Backend.Arm64MemCallProofs (AtWord)
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.BitVecBridges

set_option maxHeartbeats 400000
set_option maxRecDepth 16384
set_option autoImplicit false

section
variable {ver : Version} {env : HostEnv} {sys : SyscallHandler} {H : HostCallContract ver env sys} {g : HostSide} {sp fb lr dep : BitVec 64} {HL : HostLayout} {m : GuestMem}
  {R : Nat → UInt64} {E : Memory} {s t : ArmState}
  {base : BitVec 64} {img : ByteArray} {T : UInt32 → Nat} {n : Nat} {P : Par} {G G' : Regs} {pc : Nat} {md rf cu rd : BitVec 64} {k : Nat}

/-! ## Two more instructions -/

/-- `MOVK`. -/
def movk (d : BitVec 5) (imm : BitVec 16) (hw : BitVec 2) (h : d ≠ 31#5 := by decide) : I :=
  .reg (encodeMovk64 d imm hw) d (fun G => BitVec.partInstall ((hw ++ 0b0000#4 : BitVec 6).toNat) 16 imm (G d)) h (.of_step fun a => stepSpec_movk64 _ a d imm hw h)

/-- `CBNZ` over the next `j - 1` words. -/
theorem On.skipn {i : Nat} {z : Sy} (o : On base img i z t) {d : BitVec 5} (hd : d ≠ 31#5) {j : Nat} (hj : j < 2 ^ 18) (h : WordIs base img i (encodeCbnz64 d (BitVec.ofNat 19 j))) :
    Go t (On base img (if z.G d ≠ 0#64 then i + j else i + 1) z) :=
  o.jump (f := fun s => if r (.GPR d) s ≠ 0#64 then i + j else i + 1) (stepSpec_cbnz64 defaultZoneMap (wordAddr base i) d (BitVec.ofNat 19 j) hd |>.conseq (fun _ h => h)
    (fun s t _ _ _ h => by rw [h]; split <;> first | exact branch19 base i j hj | exact wordAddr_succ _ _)) rfl ⟨o.at'.2, h t o.at'.1⟩ (by rw [o.gpr])

/-- `BR`: LNSym has no transition for it, the oracle machine does. -/
theorem On.br {i : Nat} {z : Sy} (o : On base img i z t) {d : BitVec 5} (hd : d ≠ 31#5) (h : WordIs base img i (encodeBr d)) {j : Nat} (hj : z.G d = wordAddr base j) :
    OGo H g t (On base img j ⟨z.G, noF, z.M⟩) := by
  have hf := h t o.at'.1
  have step : (oracleMachine H).step (t, g) (w .PC (r (.GPR d) t) t, g) := .inl ⟨.inr ⟨o.err, d, .inr ⟨by rw [o.at'.2]; exact hf, by simp [read_gpr_zr, read_gpr, hd]⟩⟩, rfl⟩
  refine ⟨1, w .PC (r (.GPR d) t) t, .succ step (.zero _), ?_⟩
  refine ⟨by rw [r_of_w_different (by decide)]; exact o.err, atWord_next o.at' (by simp only [w_program]) (r_of_w_same.trans ((o.gpr _).trans hj)), fun rn => by
    rw [r_of_w_different (by simp)]; exact o.gpr rn, fun _ _ h => (by cases h), by rw [ArmState.mem_w_eq_mem]; exact o.mem⟩

theorem On.cast {i j : Nat} {z : Sy} (o : On base img i z t) (e : i = j) : On base img j z t := e ▸ o

/-! ## The lookup -/

/-- A leader's address, from its offset in the image, loaded in four pieces. -/
def hotI (a b c d : BitVec 16) : List I :=
  [movz 16#5 a 0#2, movk 16#5 b 1#2, movk 16#5 c 2#2, movk 16#5 d 3#2, subR 14#5 14#5 16#5, addR 13#5 14#5 15#5, movz 14#5 0#16 0#2]

theorem hot_run {i : Nat} {F : BitVec 4 → Option Bool} {M : Memory} (a b c d : BitVec 16) (h : On base img i ⟨G, F, M⟩ t) (C : LAt base img T n i (ws (hotI a b c d))) :
    Go t (fun u => ∃ G', On base img (i + 7) ⟨G', noF, M⟩ u ∧ Same [13#5, 14#5, 16#5] G G' ∧ G' 14#5 = 0#64 ∧
      G' 13#5 = G 14#5 - BitVec.partInstall 48 16 d (BitVec.partInstall 32 16 c (BitVec.partInstall 16 16 b (BitVec.partInstall 0 16 a 0#64))) + G 15#5) := by
  refine (h.run _ C ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩).mono fun u hu => ⟨hu.sy.G, hu.forget, by same, ?_, rfl⟩
  show BitVec.partInstall _ _ _ _ = _; decide

/-- The helper that looks slot `x13` up. -/
def resolveL (table cold : UInt32) (off : UInt64) : List L :=
  [adrTo 14#5 table] ++ (ws [addLsl 15#5 14#5 13#5 2#6, ldr 15#5 15#5 .b4 0#12, ubfx 16#5 15#5 31 1] ++ ([.w (encodeCbnz64 16#5 (BitVec.ofNat 19 9))] ++
    (ws (hotI (BitVec.ofNat 16 (off.toNat % 65536)) (BitVec.ofNat 16 ((off.toNat / 65536) % 65536)) (BitVec.ofNat 16 ((off.toNat / 4294967296) % 65536))
      (BitVec.ofNat 16 ((off.toNat / 281474976710656) % 65536))) ++ ([.w (encodeRet 30#5)] ++ (ws [ubfx 16#5 15#5 0 31, lslI 16#5 16#5 3, movR 17#5 13#5] ++ ([adrTo 13#5 cold] ++ (ws [movz 14#5 1#16 0#2] ++ [.w (encodeRet 30#5)])))))))

theorem resolve_code (b : CodeBuf) (table cold : UInt32) (off : UInt64) : emitResolvePcHelperToBuf b table cold off = codeOf (resolveL table cold off) b := rfl

/-- What the lookup leaves: a block's address, or the cold entry with the slot and the offset of its word in the pool. -/
def Looked (base : BitVec 64) (jc tgt : Nat) (e : BitVec 32) (G : Regs) : Prop :=
  (e.msb = false ∧ G 14#5 = 0#64 ∧ G 13#5 = base + e.setWidth 64) ∨
  (e.msb = true ∧ G 14#5 = 1#64 ∧ G 13#5 = wordAddr base jc ∧ G 17#5 = BitVec.ofNat 64 tgt ∧ G 16#5 = ((e &&& 0x7FFFFFFF#32).setWidth 64) <<< 3)

abbrev lookRegs : List (BitVec 5) := [13#5, 14#5, 15#5, 16#5, 17#5]

/-- **The lookup of a slot.** -/
theorem resolve_run {k0 tgt j : Nat} {table cold : UInt32} {off : UInt64} {F : BitVec 4 → Option Bool} {M : Memory} (C : LAt base img T n k0 (resolveL table cold off))
    (hoff : off.toNat = 4 * T table) (h : On base img k0 ⟨G, F, M⟩ s) (h13 : G 13#5 = BitVec.ofNat 64 tgt) (h30 : G 30#5 = wordAddr base j) {e : BitVec 32}
    (he : PcEntry M base (T table) tgt e) :
    Go s (fun t => ∃ G', On base img j ⟨G', noF, M⟩ t ∧ Same lookRegs G G' ∧ Looked base (T cold) tgt e G') := by
  have mp := Arm64Call.movPieces off
  unfold resolveL at C
  generalize BitVec.ofNat 16 (off.toNat % 65536) = i0, BitVec.ofNat 16 ((off.toNat / 65536) % 65536) = i1, BitVec.ofNat 16 ((off.toNat / 4294967296) % 65536) = i2,
    BitVec.ofNat 16 ((off.toNat / 281474976710656) % 65536) = i3 at C mp
  simp only [lat_append, ws_len, len, L.len, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero, Nat.reduceAdd, Nat.add_assoc, show ∀ a b c d, (hotI a b c d).length = 7 from fun _ _ _ _ => rfl] at C
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := C
  refine Go.trans (h.adr (by decide) c1.1) fun u hu => ?_
  refine Go.trans (hu.run _ c2 ⟨trivial, trivial, trivial, trivial⟩) fun u1 hu1 => ?_
  have e15 : hu1.sy.G 15#5 = e.setWidth 64 := by
    show setWidth 64 (Memory.read_bytes 4 (wordAddr base (T table) + (G 13#5 <<< (2#6 : BitVec 6).toNat) + zeroExtend 64 0#12 <<< 2) M) = _
    rw [add0, h13, show (BitVec.ofNat 64 tgt <<< (2#6 : BitVec 6).toNat) = BitVec.ofNat 64 (4 * tgt) from by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMod]; omega]
    exact congrArg (setWidth 64) he
  have e16 : hu1.sy.G 16#5 = if e.msb then 1#64 else 0#64 := by
    show (evalUbfx64 (.ofBitVec (hu1.sy.G 15#5)) 31 1).toBitVec = _
    rw [e15]; exact Arm64Call.ubfx_tag e
  have e14 : hu1.sy.G 14#5 = wordAddr base (T table) := rfl
  have e13 : hu1.sy.G 13#5 = BitVec.ofNat 64 tgt := h13
  have s1 : Same lookRegs G hu1.sy.G := by same
  have hu1 : On base img (k0 + 4) ⟨hu1.sy.G, noF, M⟩ u1 := hu1.forget
  revert hu1
  generalize hu1.sy.G = G1 at e13 e14 e15 e16 s1
  intro hu1
  refine Go.trans (hu1.skipn (by decide) (by decide) c3.1) fun u2 hu2 => ?_
  cases hb : e.msb with
  | false =>
    rw [hb] at e16
    rw [ite_eq_right (by rw [show Sy.G _ 16#5 = _ from e16]; decide)] at hu2
    refine Go.trans (hot_run i0 i1 i2 i3 hu2 c4) fun u3 ⟨G3, hu3, s2, e14', x⟩ => ?_
    have s3 : Same lookRegs G G3 := s1.trans (s2.mono (by decide))
    refine (hu3.ret c5.1 (j := j) ((s3 _ (by decide)).trans h30)).mono fun u4 hu4 => ⟨G3, hu4.forget, s3, .inl ⟨hb, e14', ?_⟩⟩
    rw [x, mp, e14, e15]
    unfold wordAddr
    rw [show off.toBitVec = BitVec.ofNat 64 (4 * T table) from by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, ← hoff]; exact (Nat.mod_eq_of_lt off.toBitVec.isLt).symm, BitVec.add_sub_cancel]
  | true =>
    rw [hb] at e16
    rw [ite_eq_left (by rw [show Sy.G _ 16#5 = _ from e16]; decide)] at hu2
    refine Go.trans (hu2.run _ c6 ⟨trivial, trivial, trivial, trivial⟩) fun u3 hu3 => ?_
    refine Go.trans (hu3.adr (by decide) c7.1) fun u4 hu4 => ?_
    refine Go.trans (hu4.run _ c8 ⟨trivial, trivial⟩) fun u5 hu5 => ?_
    have s3 : Same lookRegs G hu5.sy.G := s1.trans (by same)
    refine (hu5.ret c9.1 (j := j) ((s3 _ (by decide)).trans h30)).mono fun u6 hu6 => ⟨hu5.sy.G, hu6.forget, s3, .inr ⟨hb, ?_, rfl, e13, ?_⟩⟩
    · show BitVec.partInstall _ _ _ _ = _; decide
    · show (evalUbfx64 (.ofBitVec (G1 15#5)) 0 31).toBitVec <<< 3 = _
      rw [e15, Arm64Call.ubfx_low31]

/-! ## Out of the stepper, with the guest in its registers -/

/-- The host at word `k` with the guest back in its registers and nothing of the stepper left on the stack. -/
structure Outside (ver : Version) (env : HostEnv) (sp fb lr dep : BitVec 64) (E : Memory) (HL : HostLayout) (m : GuestMem) (R : Nat → UInt64) (cu : BitVec 64) (G : Regs) (t : ArmState) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  held : Held ver env sp fb lr HL m R E t
  ctx  : G 0#5 = env.ctx
  regs : RegsG R G
  cu   : G 12#5 = cu
  dep  : G 19#5 = dep
  fb   : G 29#5 = fb
  lr   : G 30#5 = lr
  sp   : G 31#5 = sp

abbrev backRegs : List (BitVec 5) := [1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 30#5, 31#5]

theorem Outside.congr {G1 : Regs} (o : Outside ver env sp fb lr dep E HL m R cu G t) (g : Ground env sp fb) (hs : Same [13#5, 14#5, 15#5, 16#5, 17#5, 20#5] G G1) {u : ArmState} (hm : u.mem = t.mem) :
    Outside ver env sp fb lr dep E HL m R cu G1 u := by
  refine ⟨o.held.congr g hm, (hs _ (by decide)).trans o.ctx, fun i hi => ?_, (hs _ (by decide)).trans o.cu, (hs _ (by decide)).trans o.dep, (hs _ (by decide)).trans o.fb,
    (hs _ (by decide)).trans o.lr, (hs _ (by decide)).trans o.sp⟩
  have key : ∀ i : Fin 11, sbpfGpr i.val ∉ ([13#5, 14#5, 15#5, 16#5, 17#5, 20#5] : List (BitVec 5)) := by decide
  exact (hs _ (key ⟨i, hi⟩)).trans (o.regs i hi)

/-- **Pop the link, load the guest.** -/
theorem back_run (g0 : Ground env sp fb) {F : BitVec 4 → Option Bool} (C : LAt base img T n k (ws (popZ 30#5 :: reload))) (h : On base img k ⟨G, F, t.mem⟩ t)
    (L : Loop env sp fb dep pc md rf cu G) (Hd : Held ver env sp fb lr HL m R E t) :
    Go t (fun u => ∃ G', On base img (k + 7) ⟨G', noF, u.mem⟩ u ∧ Outside ver env sp fb lr dep E HL m R cu G' u ∧ Same backRegs G G' ∧ u.mem = t.mem) := by
  refine (h.run _ C ⟨by show Aligned (G 31#5) 4; rw [L.sp]; exact g0.align16, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩).mono fun u hu => ?_
  let G0 := up (up G 30#5 (extractLsb' 0 64 (Memory.read_bytes 16 (G 31#5) t.mem))) 31#5 (G 31#5 + 16#64)
  obtain ⟨r1, r2, r3⟩ := reload_val (G := G0) (F := noF) (M := t.mem) (ctx := env.ctx) (show G 0#5 = _ from L.ctx) Hd.regs
  have hz : hu.sy = exec reload ⟨G0, noF, t.mem⟩ := rfl
  have hm : u.mem = t.mem := hu.mem.trans ((congrArg Sy.M hz).trans r3)
  have old : ∀ rn, rn ∉ guestRegs → hu.sy.G rn = G0 rn := fun rn h => (congrFun (congrArg Sy.G hz) rn).trans (r2 rn h)
  refine ⟨hu.sy.G, ⟨hu.err, hu.at', hu.gpr, fun _ _ h => (by cases h), rfl⟩, ⟨Hd.congr g0 hm, (old _ (by decide)).trans L.ctx, fun i hi => (congrFun (congrArg Sy.G hz) _).trans (r1 i hi),
    (old _ (by decide)).trans L.cu, (old _ (by decide)).trans L.dep, (old _ (by decide)).trans L.fb, (old _ (by decide)).trans ?_, (old _ (by decide)).trans ?_⟩, fun rn h => ?_, hm⟩
  · show extractLsb' 0 64 (Memory.read_bytes 16 (G 31#5) t.mem) = _
    rw [L.sp]; exact Hd.link
  · show G 31#5 + 16#64 = _
    rw [L.sp, BitVec.sub_add_cancel]
  · have h1 : rn ∉ guestRegs := fun hx => h ((show ∀ x ∈ guestRegs, x ∈ backRegs by decide) rn hx)
    rw [old rn h1]
    show up (up G _ _) _ _ rn = _
    rw [up_ne _ _ (fun e => h (by rw [e]; decide)), up_ne _ _ (fun e => h (by rw [e]; decide))]

end

#trjitt_verify_axioms resolve_run
#trjitt_verify_axioms back_run

end Trjitt.Backend.Arm64Cold
