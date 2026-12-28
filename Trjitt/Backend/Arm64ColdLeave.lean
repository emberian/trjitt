import Trjitt.Backend.Arm64ColdEnter

/-!
# The entry and the halts of the ARM64 cold stepper

`start_run` runs the stepper's first segment into the loop invariant. `halt_run`: from the label of a halt the host reaches the
epilogue entry of its exit code, with the guest's registers and meter in place and the halt pc in the context.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.ColdOp Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64Walk Trjitt.Backend.Arm64FrameHost Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64Driver (ImageAt)
open Trjitt.Backend.Arm64MemCallProofs (AtWord Boundary)
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.X64ColdSim (ColdTok nopTok nop_view StreamAt regOf_num runToks Straightened upd RefAt WordAt TokAt rhsOf regOf regOf_upd RegsIn aluEval AluFields tag64 tag32 endTag ldxTag stTag zero16 fields_alu64Imm fields_alu64Reg fields_alu32Imm
  fields_alu32Reg fields_lddw fields_endian fields_ldx fields_stx fields_stImm coldAddr)
open Trjitt.Backend.Arm64OpSimAlu (zext32_sext)
open Trjitt.Backend.Arm64FaultPath (Caller)
open Trjitt.Backend.Arm64ByteOrder (rev16_low rev32_eq rev64_eq)
open Trjitt.Backend.BitVecBridges

set_option maxHeartbeats 200000
set_option autoImplicit false

section
variable {ver : Version} {env : HostEnv} {sys : SyscallHandler} {H : HostCallContract ver env sys} {g : HostSide} {sp fb lr dep : BitVec 64} {HL : HostLayout} {m : GuestMem}
  {R : Nat → UInt64} {E : Memory} {s t : ArmState}
  {base : BitVec 64} {img : ByteArray} {T : UInt32 → Nat} {n : Nat} {P : Par} {G G' : Regs} {pc : Nat} {md rf cu rd : BitVec 64} {k : Nat}

/-- **Into the stepper.** `x13` is the offset in the pool, `x14` the slot, `x15` the mode, `x17` the refund. -/
theorem start_run {k0 off : Nat} (C : LAt base img T n k0 (startL (lid n) P)) (hk : T (lid n 0) = k0 + len (startL (lid n) P)) (g0 : Ground env sp fb)
    (h : On base img k0 ⟨G, noF, s.mem⟩ s) (hx : G 0#5 = env.ctx) (hs : G 31#5 = sp) (hl : G 30#5 = lr) (hR : RegsG R G) (hm : HostMem ver env HL m fb.toNat s)
    (h13 : G 13#5 = BitVec.ofNat 64 off) (h14 : G 14#5 = BitVec.ofNat 64 pc) (h15 : G 15#5 = md) (h17 : G 17#5 = rf) (h12 : G 12#5 = cu) (h29 : G 29#5 = fb) (h19 : G 19#5 = dep) :
    Go s (fun t => if md = 2#64 then ∃ rd, AtWordLabel ver env sp fb lr dep s.mem base img HL m R pc md rf cu rd (4 * T P.pool + off) (T (lid n 25)) t
      else Cold ver env sp fb lr dep s.mem base img HL m R pc md rf cu (base + BitVec.ofNat 64 (4 * T P.pool + (P.dict + off))) (T (lid n 0)) t) := by
  have hlen : len (startL (lid n) P) = 7 + (1 + (6 + (1 + (measureMovImm64Words P.dict.toUInt64 + 1)))) := by
    simp only [startL, len_append, ws_len, len, L.len, spill, List.length_cons, List.length_nil]; omega
  pieces [startL] at C
  obtain ⟨c1, c2, c3, c4, c5⟩ := C
  refine Go.trans (h.run _ c1 ⟨trivial, trivial, trivial, trivial, trivial, trivial, by show Aligned (G 31#5) 4; rw [hs]; exact g0.align, trivial⟩) fun u hu => ?_
  have Hd : Held ver env sp fb lr HL m R s.mem u := spill_held g0 hx hs hl hR hm hu.mem
  have key : hu.sy.G = up G 31#5 (G 31#5 - 16#64) := rfl
  have hu : On base img (k0 + 7) ⟨up G 31#5 (G 31#5 - 16#64), noF, u.mem⟩ u := hu.weak (fun rn => congrFun key rn) hu.mem.symm (fun _ _ h => (by cases h))
  refine Go.trans (hu.adr (by decide) c2.1) fun u1 hu1 => ?_
  refine Go.trans (hu1.run _ c3 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩) fun u2 hu2 => ?_
  have e1 : hu2.sy.G 1#5 = base + BitVec.ofNat 64 (4 * T P.pool + off) := by
    show wordAddr base (T P.pool) + G 13#5 = _
    unfold wordAddr; rw [h13, BitVec.add_assoc, ← BitVec.ofNat_add]
  have L : Loop env sp fb dep pc md rf cu hu2.sy.G := ⟨hx, h14, h15, h17, h12, h19, h29, by show G 31#5 - 16#64 = _; rw [hs]⟩
  have b : evalJcc64 .eq (.ofBitVec (G 15#5)) (.ofBitVec (zeroExtend 64 2#12)) = decide (md = 2#64) := by rw [jcc_eq', h15]; rfl
  by_cases h2 : md = 2#64
  · refine Go.mono ?_ (fun t h => by rw [ite_eq_left h2]; exact h)
    exact (hu2.yes c4.1 (congrArg some (b.trans (decide_eq_true h2)))).mono fun u3 hu3 =>
      ⟨_, hu2.sy.G, hu3.weak (fun _ => rfl) hu3.mem.symm (fun _ _ h => (by cases h)), L, rfl, e1, Hd.congr g0 hu3.mem⟩
  · refine Go.mono ?_ (fun t h => by rw [ite_eq_right h2]; exact h)
    refine Go.trans (hu2.no c4.1 (congrArg some (b.trans (decide_eq_false h2)))) fun u3 hu3 => ?_
    refine Go.trans (hu3.mov (by decide) c4.2.1) fun u4 hu4 => ?_
    have c5 : LAt base img T n (k0 + 7 + 1 + 6 + 1 + measureMovImm64Words P.dict.toUInt64) (ws [addR 1#5 1#5 13#5]) := by
      rwa [show k0 + (spill.length + (7 + (1 + measureMovImm64Words P.dict.toUInt64))) = k0 + 7 + 1 + 6 + 1 + measureMovImm64Words P.dict.toUInt64 by
        show k0 + (7 + (7 + (1 + _))) = _; omega] at c5
    refine (hu4.run _ c5 ⟨trivial, trivial⟩).mono fun u5 hu5 => ⟨hu5.sy.G, ?_, L.same (by same : Same [1#5, 13#5] _ _) (by decide), ?_, Hd.congr g0 hu5.mem⟩
    · rw [hk, hlen, show k0 + (7 + (1 + (6 + (1 + (measureMovImm64Words P.dict.toUInt64 + 1))))) = k0 + 7 + 1 + 6 + 1 + measureMovImm64Words P.dict.toUInt64 + 1 by omega]
      exact hu5.weak (fun _ => rfl) hu5.mem.symm (fun _ _ h => (by cases h))
    · show hu2.sy.G 1#5 + P.dict.toUInt64.toBitVec = _
      rw [e1, show P.dict.toUInt64.toBitVec = BitVec.ofNat 64 P.dict from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2; omega

/-! ## Halts -/

/-- `M'` is `M` with the halt pc and the fault fields of the context written. -/
structure Side (ctx : BitVec 64) (pc : Nat) (M M' : Memory) : Prop where
  out  : ∀ x : BitVec 64, (x.toNat < ctx.toNat + 192 ∨ ctx.toNat + 0x118 ≤ x.toNat) → M' x = M x
  halt : Memory.read_bytes 8 (ctx + BitVec.ofNat 64 192) M' = BitVec.ofNat 64 pc

theorem Side.first {ctx : BitVec 64} {M : Memory} (hc : ctx.toNat + 0x918 ≤ 2 ^ 64) : Side ctx pc M (Memory.write_bytes 8 (ctx + BitVec.ofNat 64 192) (BitVec.ofNat 64 pc) M) := by
  have ha : (ctx + BitVec.ofNat 64 192).toNat = ctx.toNat + 192 := add_toNat (by omega)
  refine ⟨fun x hx => ?_, read_same (by omega) (by decide)⟩
  rcases hx with h | h
  · exact Memory.write_bytes_eq_of_le (by omega) (by omega)
  · exact Memory.write_bytes_eq_of_ge (by omega) (by omega)

theorem Side.more {ctx : BitVec 64} {M M' : Memory} (h : Side ctx pc M M') (hc : ctx.toNat + 0x918 ≤ 2 ^ 64) {d j : Nat} (hd : 200 ≤ d) (hj : 1 ≤ j ∧ d + j ≤ 0x118) (v : BitVec (j * 8)) :
    Side ctx pc M (Memory.write_bytes j (ctx + BitVec.ofNat 64 d) v M') := by
  have ha : (ctx + BitVec.ofNat 64 192).toNat = ctx.toNat + 192 := add_toNat (by omega)
  have hb : (ctx + BitVec.ofNat 64 d).toNat = ctx.toNat + d := add_toNat (by omega)
  refine ⟨fun x hx => Eq.trans ?_ (h.out x hx), by rw [read_apart (by omega) (by omega) (by omega)]; exact h.halt⟩
  rcases hx with h | h
  · exact Memory.write_bytes_eq_of_le (by omega) (by omega)
  · exact Memory.write_bytes_eq_of_ge (by omega) (by omega)

/-- **The host at an epilogue entry**, for a guest that halted in `vm`. -/
structure Leaving (env : HostEnv) (sp fb lr dep : BitVec 64) (org : BitVec 64) (img : ByteArray) (vm : VmState) (E : Memory) (j : Nat) (t : ArmState) : Prop where
  at'   : AtWord org img j t
  rel   : Boundary t { vm := vm } 0
  ctx   : r (.GPR xCtx) t = env.ctx
  base  : r (.GPR 29#5) t = fb
  top   : r (.GPR 31#5) t = sp
  halt  : Memory.read_bytes 8 (env.ctx + 192#64) t.mem = BitVec.ofNat 64 vm.pc
  above : ∀ x : BitVec 64, sp.toNat ≤ x.toNat → x.toNat < env.stack.base.toNat + env.stack.len → (x.toNat < fb.toNat ∨ fb.toNat + 160 ≤ x.toNat) → t.mem x = E x

/-- The common end: reload and go. -/
theorem halt_tail_mem (g0 : Ground env sp fb) {vm : VmState} {M : Memory} {F : BitVec 4 → Option Bool} {tgt : UInt32} (Hd : Held ver env sp fb lr HL m (regOf vm) E s) (S : Side env.ctx vm.pc s.mem M)
    (C : LAt base img T n k (ws reload ++ [bTo tgt])) (h : On base img k ⟨G, F, M⟩ t) (h0 : G 0#5 = env.ctx) (h12 : G 12#5 = vm.cu.toBitVec) (h29 : G 29#5 = fb) (h31 : G 31#5 = sp) :
    Go t (fun u => Leaving env sp fb lr dep base img vm E (T tgt) u ∧ u.mem = M) := by
  obtain ⟨c1, c2⟩ := lat_append.mp C
  rw [ws_len] at c2
  obtain ⟨l1, l2, l3, l4⟩ := g0.lines
  have g1 := g0.lo
  have g3 := g0.hi
  have hR : RegsAt env.ctx (regOf vm) M := fun i hi => by
    have hb : (env.ctx + BitVec.ofNat 64 (8 * i)).toNat = env.ctx.toNat + 8 * i := add_toNat (by omega)
    rw [read_keep (by decide) (by omega) (fun x a b => S.out x (.inl (by omega)))]; exact Hd.regs i hi
  obtain ⟨r1, r2, r3⟩ := reload_val (F := F) h0 hR
  refine Go.trans (h.run _ c1 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩) fun u hu => (hu.b c2.1).mono fun u2 hu2 => ?_
  have hm : u2.mem = M := hu2.mem.trans r3
  refine ⟨⟨hu2.at', ⟨hu2.err, ?_, fun i => ?_⟩, (hu2.gpr _).trans ((r2 _ (by decide)).trans h0), (hu2.gpr _).trans ((r2 _ (by decide)).trans h29), (hu2.gpr _).trans ((r2 _ (by decide)).trans h31),
    by rw [hm]; exact S.halt, fun x a b c => by rw [hm, S.out x (by omega)]; exact Hd.above x a b c⟩, hm⟩
  · rw [show xCu = 12#5 from rfl, hu2.gpr]; exact (r2 _ (by decide)).trans (h12.trans (by simp))
  · rw [hu2.gpr, r1 i.val i.isLt]; exact congrArg UInt64.toBitVec (regOf_num vm i.isLt).symm

theorem halt_tail (g0 : Ground env sp fb) {vm : VmState} {M : Memory} {F : BitVec 4 → Option Bool} {tgt : UInt32} (Hd : Held ver env sp fb lr HL m (regOf vm) E s) (S : Side env.ctx vm.pc s.mem M)
    (C : LAt base img T n k (ws reload ++ [bTo tgt])) (h : On base img k ⟨G, F, M⟩ t) (h0 : G 0#5 = env.ctx) (h12 : G 12#5 = vm.cu.toBitVec) (h29 : G 29#5 = fb) (h31 : G 31#5 = sp) :
    Go t (Leaving env sp fb lr dep base img vm E (T tgt)) :=
  (halt_tail_mem g0 Hd S C h h0 h12 h29 h31).mono fun _ h => h.1

/-- The pieces of the halts, and the return of a slice's replay. -/
structure HaltAt (base : BitVec 64) (img : ByteArray) (T : UInt32 → Nat) (n : Nat) (P : Par) : Prop where
  ooc : ∃ k, LAt base img T n k (oocL P)
  div : ∃ k, LAt base img T n k (divL (lid n) P)
  av  : ∃ k, LAt base img T n k (avL P)
  back : ∃ k, LAt base img T n k (backL P)

/-- The meter a trap leaves: a slice's replay gives back what is left of the block's debit. -/
def paid (md rf cu : BitVec 64) : BitVec 64 := if md = 1#64 then cu + rf else cu

theorem paid_other (h : md ≠ 1#64) : paid md rf cu = cu := ite_eq_right h

/-- The pop of the return address, and the refund of a slice's replay. -/
theorem refund_run (g0 : Ground env sp fb) {F : BitVec 4 → Option Bool} {M : Memory} (C : LAt base img T n k refundL) (h : On base img k ⟨G, F, M⟩ t)
    (L : Loop env sp fb dep pc md rf cu G) :
    Go t (fun t' => ∃ G', On base img (k + 4) ⟨G', noF, M⟩ t' ∧ Same [12#5, 30#5, 31#5] G G' ∧ G' 31#5 = sp ∧ G' 12#5 = paid md rf cu) := by
  pieces [refundL] at C
  obtain ⟨c1, c2, c3⟩ := C
  refine Go.trans (h.run _ c1 ⟨by show Aligned (G 31#5) 4; rw [L.sp]; exact g0.align16, trivial, trivial⟩) fun u hu => ?_
  have b : evalJcc64 .ne (.ofBitVec (G 3#5)) (.ofBitVec (zeroExtend 64 1#12)) = !decide (md = 1#64) := by rw [jcc_ne, L.md]; rfl
  have e31 : G 31#5 + 16#64 = sp := by rw [L.sp, BitVec.sub_add_cancel]
  unfold paid
  by_cases hmd : md = 1#64
  · rw [ite_eq_left hmd]
    refine Go.trans (hu.skip (n := 2) (b := false) (by decide) c2.1 (congrArg some (b.trans (by rw [decide_eq_true hmd]; first | done | rfl)))) fun u2 hu2 => ?_
    refine ((show On base img (k + 2 + 1) hu.sy u2 from hu2).run _ c3 ⟨trivial, trivial⟩).mono fun u3 hu3 => ⟨hu3.sy.G, hu3.forget, by same, e31, ?_⟩
    show G 12#5 + G 4#5 = _
    rw [L.cu, L.rf]
  · rw [ite_eq_right hmd]
    exact (hu.skip (n := 2) (b := true) (by decide) c2.1 (congrArg some (b.trans (by rw [decide_eq_false hmd]; first | done | rfl)))).mono fun u2 hu2 => ⟨hu2.sy.G, hu2.forget, by same, e31, L.cu⟩

/-- The exit of a halt code. -/
def Par.exit (P : Par) (code : ExitCode) : UInt32 := if code = .outOfCompute then P.ooc else if code = .accessViolation then P.av else P.div

/-- **From the label of a halt to its epilogue entry.** -/
theorem halt_run (N : HaltAt base img T n P) (g0 : Ground env sp fb) {code : ExitCode} {vm : VmState} {j : Nat} (hj : HaltLabel code j) (hmd : code = .outOfCompute → md ≠ 1#64)
    (hcu : vm.cu.toBitVec = paid md rf cu) (h : Cold ver env sp fb lr dep E base img HL m (regOf vm) vm.pc md rf cu rd (T (lid n j)) t) : Go t (Leaving env sp fb lr dep base img vm E (T (P.exit code))) := by
  obtain ⟨G, h, L, -, Hd⟩ := h
  have hc := g0.lines.ctx
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hj⟩
  · obtain ⟨k, C⟩ := N.ooc
    rw [show oocL P = [.lab 10] ++ (ws [popZ 30#5, str64I 2#5 0#5 24#12] ++ (ws reload ++ [bTo P.ooc])) from by kernel_rfl] at C
    obtain ⟨c0, C⟩ := lat_append.mp C
    obtain ⟨c1, c2⟩ := lat_append.mp C
    rw [c0.1] at h
    refine Go.trans (h.run _ c1 ⟨by show Aligned (G 31#5) 4; rw [L.sp]; exact g0.align16, trivial, trivial⟩) fun u hu => ?_
    refine halt_tail g0 (M := hu.sy.M) Hd ?_ c2 hu L.ctx (L.cu.trans (by rw [hcu]; exact (ite_eq_right (hmd rfl)).symm)) L.fb ?_
    · show Side env.ctx vm.pc t.mem (Memory.write_bytes 8 (G 0#5 + zeroExtend 64 24#12 <<< 3) (G 2#5) t.mem)
      rw [L.ctx, L.pc]; exact Side.first hc
    show G 31#5 + 16#64 = _
    rw [L.sp, BitVec.sub_add_cancel]
  · obtain ⟨k, C⟩ := N.av
    rw [show avL P = [.lab 14] ++ (refundL ++ (ws [str64I 2#5 0#5 24#12, str64I 15#5 0#5 31#12, str32I 9#5 0#5 64#12, str32I 14#5 0#5 65#12] ++ (ws reload ++ [bTo P.av]))) from by kernel_rfl] at C
    obtain ⟨c0, C⟩ := lat_append.mp C
    obtain ⟨c1, C⟩ := lat_append.mp C
    obtain ⟨c2, c3⟩ := lat_append.mp C
    rw [c0.1] at h
    refine Go.trans (refund_run g0 c1 h L) fun u ⟨G1, hu, hs, e31, e12⟩ => ?_
    have x0 : G1 0#5 = env.ctx := (hs _ (by decide)).trans L.ctx
    have x2 : G1 2#5 = BitVec.ofNat 64 vm.pc := (hs _ (by decide)).trans L.pc
    refine Go.trans (hu.run _ c2 ⟨trivial, trivial, trivial, trivial, trivial⟩) fun u2 hu2 => ?_
    refine halt_tail g0 (M := hu2.sy.M) Hd ?_ c3 hu2 x0 (e12.trans hcu.symm) ((hs _ (by decide)).trans L.fb) e31
    show Side env.ctx vm.pc t.mem (Memory.write_bytes 4 (G1 0#5 + zeroExtend 64 65#12 <<< 2) (setWidth 32 (G1 14#5)) (Memory.write_bytes 4 (G1 0#5 + zeroExtend 64 64#12 <<< 2) (setWidth 32 (G1 9#5))
      (Memory.write_bytes 8 (G1 0#5 + zeroExtend 64 31#12 <<< 3) (G1 15#5) (Memory.write_bytes 8 (G1 0#5 + zeroExtend 64 24#12 <<< 3) (G1 2#5) t.mem))))
    rw [x0, x2]
    exact (((Side.first hc).more (j := 8) (d := 248) hc (by decide) (by decide) _).more (j := 4) (d := 256) hc (by decide) (by decide) _).more (j := 4) (d := 260) hc (by decide) (by decide) _
  · obtain ⟨k, C⟩ := N.div
    rw [show divL (lid n) P = [.lab 11] ++ (ws [movz 14#5 (BitVec.ofNat 16 faultKindDivByZero.toNat) 0#2] ++ ([bTo (lid n 13), .lab 12] ++ (ws [movz 14#5 (BitVec.ofNat 16 faultKindDivOverflow.toNat) 0#2] ++
      ([.lab 13] ++ (refundL ++ (ws [str64I 2#5 0#5 24#12, str32I 14#5 0#5 65#12] ++ (ws reload ++ [bTo P.div]))))))) from by kernel_rfl] at C
    obtain ⟨c0, C⟩ := lat_append.mp C
    obtain ⟨c1, C⟩ := lat_append.mp C
    obtain ⟨c2, C⟩ := lat_append.mp C
    obtain ⟨c3, C⟩ := lat_append.mp C
    obtain ⟨c4, C⟩ := lat_append.mp C
    obtain ⟨c5, C⟩ := lat_append.mp C
    obtain ⟨c6, c7⟩ := lat_append.mp C
    have tail : ∀ {G0 : Regs} {F : BitVec 4 → Option Bool} {u : ArmState}, On base img (T (lid n 13)) ⟨G0, F, t.mem⟩ u → Same [14#5] G G0 → Go u (Leaving env sp fb lr dep base img vm E (T P.div)) := by
      intro G0 F u hu hs0
      rw [c4.1] at hu
      refine Go.trans (refund_run g0 c5 hu (L.same hs0 (by decide))) fun u ⟨G1, hu, hs, e31, e12⟩ => ?_
      have hs : Same [12#5, 14#5, 30#5, 31#5] G G1 := (hs0.mono (by decide)).trans (hs.mono (by decide))
      have x0 : G1 0#5 = env.ctx := (hs _ (by decide)).trans L.ctx
      have x2 : G1 2#5 = BitVec.ofNat 64 vm.pc := (hs _ (by decide)).trans L.pc
      refine Go.trans (hu.run _ c6 ⟨trivial, trivial, trivial⟩) fun u2 hu2 => ?_
      refine halt_tail g0 (M := hu2.sy.M) Hd ?_ c7 hu2 x0 (e12.trans hcu.symm) ((hs _ (by decide)).trans L.fb) e31
      show Side env.ctx vm.pc t.mem (Memory.write_bytes 4 (G1 0#5 + zeroExtend 64 65#12 <<< 2) (setWidth 32 (G1 14#5)) (Memory.write_bytes 8 (G1 0#5 + zeroExtend 64 24#12 <<< 3) (G1 2#5) t.mem))
      rw [x0, x2]
      exact (Side.first hc).more (j := 4) (d := 260) hc (by decide) (by decide) _
    rcases hj with rfl | rfl
    · rw [c0.1] at h
      refine Go.trans (h.run _ c1 ⟨trivial, trivial⟩) fun u hu => Go.trans (hu.b c2.1) fun u2 hu2 => tail hu2 (by same)
    · rw [c2.2.1] at h
      refine Go.trans (h.run _ c3 ⟨trivial, trivial⟩) fun u hu => ?_
      have hu := hu
      rw [ws_len] at c4 c5 c6 c7
      exact tail (c4.1 ▸ hu) (by same)

end

#trjitt_verify_axioms start_run
#trjitt_verify_axioms refund_run
#trjitt_verify_axioms halt_run

end Trjitt.Backend.Arm64Cold
