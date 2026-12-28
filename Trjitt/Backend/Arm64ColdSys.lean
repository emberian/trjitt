import Trjitt.Backend.Arm64ColdCalls

/-!
# A syscall in the middle of a block, around its helper

`sys_word` takes a decoded syscall word to the shared helper: the guest in its registers, the hash in `x13`, the caller's link and the slot
parked in a pair on the stack. `sys_back` picks them up behind the helper and goes on at the next slot, or to the abort label.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.ColdOp Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64FrameHost Trjitt.Backend.Arm64ExtStepper Trjitt.Backend.Arm64Walk
open Trjitt.Backend.Arm64MemCallProofs (AtWord)
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)

set_option maxHeartbeats 400000
set_option maxRecDepth 16384
set_option autoImplicit false

section
variable {ver : Version} {env : HostEnv} {sp fb lr dep : BitVec 64} {HL : HostLayout} {m : GuestMem}
  {R : Nat → UInt64} {E : Memory} {s t : ArmState}
  {base : BitVec 64} {img : ByteArray} {T : UInt32 → Nat} {n : Nat} {P : Par} {G G' : Regs} {pc : Nat} {md rf cu rd : BitVec 64} {k : Nat} {mc : Arm64ColdMidConfig} {q : Nat} {f : Fields}

/-- The pair on the stack may hold anything beside the link. -/
theorem Held.park (h : Held ver env sp fb lr HL m R E s) (g : Ground env sp fb) {v : BitVec 64} (hm : t.mem = Memory.write_bytes 16 (sp - 16#64) (two lr v) s.mem) :
    Held ver env sp fb lr HL m R E t := by
  obtain ⟨l1, l2, l3, l4⟩ := g.lines
  have g1 := g.lo
  have g2 := g.le
  have g3 := g.hi
  have out : ∀ x : BitVec 64, (x.toNat < sp.toNat - 16 ∨ sp.toNat ≤ x.toNat) → t.mem x = s.mem x := by
    intro x hx
    rw [hm]
    rcases hx with hx | hx
    · exact Memory.write_bytes_eq_of_le (by omega) (by omega)
    · exact Memory.write_bytes_eq_of_ge (by omega) (by omega)
  refine ⟨by rw [hm, read_same (by omega) (by decide), two_lo], fun i hi => ?_, ⟨?_, h.host.tables.congr (fun x a b => out x (by omega)),
    h.host.ready.congr g.wf (fun x hx => out x (by have := (g.wf.ready_apart hx).1; omega))⟩, fun x a b c => (out x (by omega)).trans (h.above x a b c)⟩
  · have hb : (env.ctx + BitVec.ofNat 64 (8 * i)).toNat = env.ctx.toNat + 8 * i := add_toNat (by omega)
    rw [read_keep (by decide) (by omega) (fun x a b => out x (by omega))]; exact h.regs i hi
  · refine h.host.mapped.frame (fun o ho a h1 h2 => out a ?_) (fun i hi => out _ ?_)
    · have hd := (h.host.mapped.owned_sep o ho).2
      unfold HostSpan.disjoint at hd
      omega
    · rw [add_toNat (by omega)]; omega

/-- **At the syscall helper**, out of a syscall word. -/
structure AtHelper (ver : Version) (env : HostEnv) (sp fb lr dep : BitVec 64) (E : Memory) (base : BitVec 64) (img : ByteArray) (T : UInt32 → Nat) (n : Nat) (mc : Arm64ColdMidConfig) (HL : HostLayout) (m : GuestMem)
    (R : Nat → UInt64) (pc : Nat) (cu : BitVec 64) (hash : UInt32) (ks : Nat) (G : Regs) (u : ArmState) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  held  : Held ver env sp fb lr HL m R E u
  on    : On base img (T mc.helperSyscall) ⟨G, noF, u.mem⟩ u
  pair  : Memory.read_bytes 16 (sp - 16#64) u.mem = two lr (BitVec.ofNat 64 pc)
  ctx   : G 0#5 = env.ctx
  regs  : RegsG R G
  cu    : G 12#5 = cu
  dep   : G 19#5 = dep
  fb    : G 29#5 = fb
  sp    : G 31#5 = sp - 16#64
  hash  : G 13#5 = hash.toBitVec.setWidth 64
  ret   : G 30#5 = wordAddr base ks
  code  : LAt base img T n ks (ws [pop' 30#5 14#5 2#7] ++ ([cnz 13#5 (lid n 21)] ++ (ws [addI 13#5 14#5 1#12] ++ [bTo (lid n 19)])))

/-- Two registers' room below the stack pointer. -/
theorem below16 (x : BitVec 64) : x + signExtend 64 (BitVec.ofInt 7 (-2)) <<< 3 = x - 16#64 := by
  rw [show (signExtend 64 (BitVec.ofInt 7 (-2)) <<< 3 : BitVec 64) = -16#64 by decide, ← BitVec.sub_eq_add_neg]

theorem sys_find (n : Nat) (hsys : mc.hasSyscalls = true) : (midCases n mc).find? (fun x => x.tag == coldOpcCallSys) = some ⟨coldOpcCallSys, callSysL mc.helperSyscall (lid n 21), lid n 19⟩ := by
  unfold midCases midB; rw [hsys]; rfl

theorem sys_list (h a d : UInt32) : callSysL h a ++ [bTo d] = ws [popZ 30#5, push' 30#5 2#5 (BitVec.ofInt 7 (-2)), movR 13#5 9#5] ++ (ws reload ++ ([blTo h] ++
    (ws [pop' 30#5 14#5 2#7] ++ ([cnz 13#5 a] ++ (ws [addI 13#5 14#5 1#12] ++ [bTo d]))))) := by
  unfold callSysL
  rw [show ws ([popZ 30#5, push' 30#5 2#5 (BitVec.ofInt 7 (-2)), movR 13#5 9#5] ++ reload) = ws [popZ 30#5, push' 30#5 2#5 (BitVec.ofInt 7 (-2)), movR 13#5 9#5] ++ ws reload from List.map_append]
  simp only [List.append_assoc]

/-- The guest loaded over any registers. -/
theorem reload_on {F : BitVec 4 → Option Bool} (C : LAt base img T n k (ws reload)) (h : On base img k ⟨G, F, t.mem⟩ t) (h0 : G 0#5 = env.ctx) (hR : RegsAt env.ctx R t.mem) :
    Go t (fun u => ∃ G', On base img (k + 6) ⟨G', noF, u.mem⟩ u ∧ u.mem = t.mem ∧ RegsG R G' ∧ ∀ rn, rn ∉ guestRegs → G' rn = G rn) := by
  obtain ⟨r1, r2, r3⟩ := reload_val (F := F) h0 hR
  refine (h.run _ C ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩).mono fun u hu => ?_
  have hm : u.mem = t.mem := hu.mem.trans r3
  exact ⟨_, hu.weak (z' := ⟨(exec reload ⟨G, F, t.mem⟩).G, noF, u.mem⟩) (fun _ => rfl) hu.mem.symm (fun _ _ h => (by cases h)), hm, r1, r2⟩

/-- **A syscall word**, up to the helper. -/
theorem sys_word (C : CoreAt base img T n P) (M : MidAt base img T n P mc) (g0 : Ground env sp fb) (hsys : mc.hasSyscalls = true) (hf : f.opc = coldOpcCallSys)
    (A : AtOp ver env sp fb lr dep E base img HL m R pc md rf cu rd q f (T (lid n 5) + 1) G t) :
    Go t (fun u => ∃ G' ks, AtHelper ver env sp fb lr dep E base img T n mc HL m R pc cu f.imm ks G' u) := by
  obtain ⟨G0, D⟩ := A.dec
  refine Go.trans (mid_case C M A (tag := coldOpcCallSys) (by rw [hf]; decide) rfl rfl rfl (sys_find n hsys)) fun u ⟨kb, hu, cb⟩ => ?_
  have cb : LAt base img T n kb (callSysL mc.helperSyscall (lid n 21) ++ [bTo (lid n 19)]) := cb
  rw [sys_list] at cb
  obtain ⟨c1, cb⟩ := lat_append.mp cb
  obtain ⟨c2, cb⟩ := lat_append.mp cb
  obtain ⟨c3, c4⟩ := lat_append.mp cb
  rw [ws_len] at c2 c3 c4
  rw [ws_len] at c3 c4
  have L := A.loop
  have Hd := A.held
  have e31 : G 31#5 + 16#64 = sp := by rw [L.sp, BitVec.sub_add_cancel]
  have esp : G 31#5 + 16#64 + signExtend 64 (BitVec.ofInt 7 (-2)) <<< 3 = sp - 16#64 := by rw [e31, below16]
  refine Go.trans (hu.run _ c1 ⟨by show Aligned (G 31#5) 4; rw [L.sp]; exact g0.align16, by show Aligned (G 31#5 + 16#64) 4; rw [e31]; exact g0.align, trivial, trivial⟩) fun u1 hu1 => ?_
  let lk := extractLsb' 0 64 (Memory.read_bytes 16 (G 31#5) t.mem)
  have elk : lk = lr := by show extractLsb' 0 64 (Memory.read_bytes 16 (G 31#5) t.mem) = _; rw [L.sp]; exact Hd.link
  let G1 := up (up (up (up G 30#5 lk) 31#5 (G 31#5 + 16#64)) 31#5 (G 31#5 + 16#64 + signExtend 64 (BitVec.ofInt 7 (-2)) <<< 3)) 13#5 (G 9#5)
  have hm1 : u1.mem = Memory.write_bytes 16 (sp - 16#64) (two lr (BitVec.ofNat 64 pc)) t.mem := by
    refine hu1.mem.trans ?_
    show Memory.write_bytes 16 (G 31#5 + 16#64 + signExtend 64 (BitVec.ofInt 7 (-2)) <<< 3) (two lk (G 2#5)) t.mem = _
    rw [esp, elk, L.pc]
  have H1 : Held ver env sp fb lr HL m R E u1 := Hd.park g0 hm1
  have hu1 : On base img (kb + 3) ⟨G1, noF, u1.mem⟩ u1 := hu1.weak (fun _ => rfl) hu1.mem.symm (fun _ _ h => (by cases h))
  refine Go.trans (reload_on c2 hu1 (show G 0#5 = _ from L.ctx) H1.regs) fun u2 ⟨G2, hu2, hm2, r1, old⟩ => ?_
  refine ((hu2.cast (j := kb + 3 + 6) rfl).bl (show FixIs base img (kb + 3 + 6) _ _ _ from c3.1)).mono fun u3 hu3 => ⟨up G2 30#5 (wordAddr base (kb + 3 + 6 + 1)), kb + 3 + 6 + 1, ?_⟩
  have hm3 : u3.mem = u1.mem := hu3.mem.trans hm2
  refine ⟨H1.congr g0 hm3, hu3.weak (fun _ => rfl) hu3.mem.symm (fun _ _ h => (by cases h)), ?_, (old _ (by decide)).trans L.ctx, fun i hi => ?_, (old _ (by decide)).trans L.cu, (old _ (by decide)).trans L.dep,
    (old _ (by decide)).trans L.fb, (old _ (by decide)).trans esp, (old _ (by decide)).trans D.imm, rfl, c4⟩
  · obtain ⟨l1, l2, l3, l4⟩ := g0.lines
    rw [hm3, hm1, read_same (by have := g0.lo; have := g0.hi; have := g0.le; omega) (by decide)]
  · have key : ∀ i : Fin 11, sbpfGpr i.val ≠ 30#5 := by decide
    rw [up_ne _ _ (key ⟨i, hi⟩)]; exact r1 i hi

/-- **Behind the helper.** `x13` is the exit code the host left. -/
theorem sys_back (g0 : Ground env sp fb) {ks : Nat} (C : LAt base img T n ks (ws [pop' 30#5 14#5 2#7] ++ ([cnz 13#5 (lid n 21)] ++ (ws [addI 13#5 14#5 1#12] ++ [bTo (lid n 19)]))))
    (h : On base img ks ⟨G, noF, t.mem⟩ t) (hs : G 31#5 = sp - 16#64) (pair : Memory.read_bytes 16 (sp - 16#64) t.mem = two lr (BitVec.ofNat 64 pc)) :
    Go t (fun u => ∃ G', Same [13#5, 14#5, 30#5, 31#5] G G' ∧ G' 30#5 = lr ∧ G' 31#5 = sp ∧
      ((G 13#5 = 0#64 ∧ G' 13#5 = BitVec.ofNat 64 (pc + 1) ∧ On base img (T (lid n 19)) ⟨G', noF, t.mem⟩ u) ∨
       (G 13#5 ≠ 0#64 ∧ G' 14#5 = BitVec.ofNat 64 pc ∧ On base img (T (lid n 21)) ⟨G', noF, t.mem⟩ u))) := by
  obtain ⟨c1, C⟩ := lat_append.mp C
  obtain ⟨c2, C⟩ := lat_append.mp C
  obtain ⟨c3, c4⟩ := lat_append.mp C
  refine Go.trans (h.run _ c1 ⟨by show Aligned (G 31#5) 4; rw [hs]; exact g0.align16, trivial⟩) fun u hu => ?_
  have e30 : hu.sy.G 30#5 = lr := by
    show extractLsb' 0 64 (Memory.read_bytes 16 (G 31#5) t.mem) = _
    rw [hs, pair, two_lo]
  have e14 : hu.sy.G 14#5 = BitVec.ofNat 64 pc := by
    show extractLsb' 64 64 (Memory.read_bytes 16 (G 31#5) t.mem) = _
    rw [hs, pair, two_hi]
  have e31 : hu.sy.G 31#5 = sp := by
    show G 31#5 + signExtend 64 2#7 <<< 3 = _
    rw [hs, show (signExtend 64 2#7 <<< 3 : BitVec 64) = 16#64 by decide, BitVec.sub_add_cancel]
  have e13 : hu.sy.G 13#5 = G 13#5 := rfl
  have s1 : Same [13#5, 14#5, 30#5, 31#5] G hu.sy.G := by same
  have hu : On base img (ks + 1) ⟨hu.sy.G, noF, t.mem⟩ u := hu.forget
  revert hu
  generalize hu.sy.G = G1 at e30 e14 e31 e13 s1
  intro hu
  by_cases hz : G 13#5 = 0#64
  · refine Go.trans (hu.nzero c2.1 (e13.trans hz)) fun u1 hu1 => Go.trans (hu1.run _ c3 ⟨trivial, trivial⟩) fun u2 hu2 => ?_
    refine (hu2.b c4.1).mono fun u3 hu3 => ⟨up G1 13#5 (G1 14#5 + zeroExtend 64 1#12), s1.trans ((Same.refl _ _).up (by decide) _), e30, e31, .inl ⟨hz, ?_, hu3.forget⟩⟩
    show G1 14#5 + zeroExtend 64 1#12 = _
    rw [e14, BitVec.ofNat_add]; rfl
  · exact (hu.nnonzero c2.1 (by rw [show Sy.G _ 13#5 = _ from e13]; exact hz)).mono fun u1 hu1 => ⟨G1, s1, e30, e31, .inr ⟨hz, e14, hu1⟩⟩

end

#trjitt_verify_axioms Held.park
#trjitt_verify_axioms sys_word
#trjitt_verify_axioms sys_back

end Trjitt.Backend.Arm64Cold
