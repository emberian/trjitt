import Trjitt.Backend.Arm64ColdEnds

/-!
# Calls and `exit` in the middle of a block, up to the way out of the stepper

`callImm_word` and `callReg_word` check the depth and the target and stand at the shared call sequence, with the guest in its registers, the slot
to go on from in `x16` and the callee's in `x17`; or they stand at a trap label. `exit_word` stands at the return helper, or at the label of
the program's own `exit`.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.MemAndCallSim Trjitt.Emit.Arm64Stepper Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.ColdOp Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem Trjitt.Backend.Arm64FrameHost Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64Call (maxDepth maxDepth_le)
open Trjitt.Backend.Arm64MemCallProofs (AtWord)
open Trjitt.Backend.X64HostOracle (HostLayout HostSide)
open Trjitt.Backend.X64ColdSim (regOf)
open Trjitt.Backend.BitVecBridges

set_option maxHeartbeats 400000
set_option maxRecDepth 16384
set_option autoImplicit false

section
variable {ver : Version} {env : HostEnv} {sp fb lr dep : BitVec 64} {HL : HostLayout} {m : GuestMem}
  {R : Nat → UInt64} {E : Memory} {s t : ArmState}
  {base : BitVec 64} {img : ByteArray} {T : UInt32 → Nat} {n : Nat} {P : Par} {G G' : Regs} {pc : Nat} {md rf cu rd : BitVec 64} {k : Nat} {mc : Arm64ColdMidConfig} {q : Nat} {f : Fields}

/-- `SUBS x13, x10, x13`: the difference, and the borrow. -/
theorem On.subs {i : Nat} {z : Sy} (o : On base img i z t) (h : WordIs base img i (encodeSubsReg64 13#5 10#5 13#5)) :
    Go t (On base img (i + 1) ⟨up z.G 13#5 (z.G 10#5 - z.G 13#5), fun c => if c = Cond.cc then some (decide ((z.G 10#5).toNat < (z.G 13#5).toNat)) else none, z.M⟩) := by
  obtain ⟨a, p, v, -, c⟩ := (stepSpec_subsReg64 defaultZoneMap (wordAddr base i) 13#5 10#5 13#5 (by decide) (by decide) (by decide)).sound t o.err ⟨o.at'.2, h t o.at'.1⟩
  refine ⟨1, _, stepN_arm64HostMachine_of_runSteps 1 t, a.err, atWord_next o.at' a.prog (p.trans (wordAddr_succ _ _)), fun rn => ?_, fun cc b hb => ?_, a.mem_eq_of_pure.trans o.mem⟩
  · show _ = up z.G 13#5 _ rn
    by_cases e : rn = 13#5
    · subst e; rw [up_self, v, o.gpr, o.gpr]
    · rw [up_ne _ _ e]
      by_cases e31 : rn = 31#5
      · subst e31; exact a.sp.trans (o.gpr _)
      have key : ∀ f : Fin 32, BitVec.ofFin f ≠ 13#5 → BitVec.ofFin f ≠ 31#5 → (((regBit (13#5 : BitVec 5).toNat ||| flagsBit) &&& regBit f.val) == 0) = true := by decide
      rw [a.gpr rn (key rn.toFin e e31)]; exact o.gpr rn
  · dsimp only at hb
    by_cases e : cc = Cond.cc
    · subst e
      rw [ite_eq_left rfl] at hb
      injection hb with hb
      subst hb
      rw [IndexedWinGuard.condHolds_cc_eq_not_cs, c, ← decide_not, decide_eq_decide, o.gpr, o.gpr]
      exact Nat.not_le
    · rw [ite_eq_right e] at hb; cases hb

/-- **The depth check.** -/
theorem depth_run {cfg : AgaveConfig} {trap : UInt32} {d : Nat} (hmax : cfg.maxCallDepth < 2 ^ 63) (hd : d < 2 ^ 63) {F : BitVec 4 → Option Bool} {M : Memory}
    (C : LAt base img T n k (depthL cfg trap)) (h : On base img k ⟨G, F, M⟩ t) (h19 : G 19#5 = BitVec.ofNat 64 d) :
    Go t (fun u => ∃ G', Same [13#5] G G' ∧ ((d + 1 ≥ cfg.maxCallDepth ∧ On base img (T trap) ⟨G', noF, M⟩ u) ∨
      (¬ d + 1 ≥ cfg.maxCallDepth ∧ On base img (k + len (depthL cfg trap)) ⟨G', noF, M⟩ u))) := by
  have hle : maxDepth cfg < 2 ^ 63 := by unfold maxDepth; split <;> omega
  have e19 : (G 19#5).toNat = d := by rw [h19, BitVec.toNat_ofNat]; omega
  rw [show depthL cfg trap = (if maxDepth cfg < 4096 then ws [cmpI 19#5 (BitVec.ofNat 12 (maxDepth cfg))] else L.mv 13#5 (UInt64.ofNat (maxDepth cfg)) :: ws [cmpR 19#5 13#5]) ++ [bc Cond.cs trap] from rfl] at C ⊢
  have fin : ∀ {k' : Nat} {G' : Regs} {F' : BitVec 4 → Option Bool} {u : ArmState}, Same [13#5] G G' → F' Cond.cs = some (decide (maxDepth cfg ≤ d)) →
      FixIs base img k' (encodeBcond Cond.cs 0#19) fixupBcond19 (T trap) → On base img k' ⟨G', F', M⟩ u → ∀ {j : Nat}, j = k' + 1 →
      Go u (fun u => ∃ G', Same [13#5] G G' ∧ ((d + 1 ≥ cfg.maxCallDepth ∧ On base img (T trap) ⟨G', noF, M⟩ u) ∨ (¬ d + 1 ≥ cfg.maxCallDepth ∧ On base img j ⟨G', noF, M⟩ u))) := by
    intro k' G' F' u hs hF c hu j hj
    subst hj
    by_cases hx : maxDepth cfg ≤ d
    · exact (hu.yes c (hF.trans (congrArg some (decide_eq_true hx)))).mono fun v hv => ⟨G', hs, .inl ⟨maxDepth_le.mp hx, hv.forget⟩⟩
    · exact (hu.no c (hF.trans (congrArg some (decide_eq_false hx)))).mono fun v hv => ⟨G', hs, .inr ⟨fun h => hx (maxDepth_le.mpr h), hv.forget⟩⟩
  by_cases hs : maxDepth cfg < 4096
  · simp only [hs, ↓reduceIte] at C ⊢
    obtain ⟨c1, c2⟩ := lat_append.mp C
    refine Go.trans (h.run _ c1 ⟨trivial, trivial⟩) fun u hu => fin (Same.refl _ _) ?_ c2.1 hu (by simp only [len_append, ws_len, len, L.len, List.length_cons, List.length_nil] <;> omega)
    refine congrArg some ((jcc_ge _ _).trans ?_)
    rw [e19]; congr 2
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  · simp only [hs, ↓reduceIte] at C ⊢
    obtain ⟨c1, c2⟩ := lat_append.mp C
    obtain ⟨c0, c1⟩ := c1
    refine Go.trans (h.mov (by decide) c0) fun u hu => Go.trans (hu.run _ c1 ⟨trivial, trivial⟩) fun u hu => fin (by same) ?_ c2.1 (hu.cast (by
      simp only [ws_len, len, L.len, List.length_cons, List.length_nil]; omega)) (by simp only [len_append, ws_len, len, L.len, List.length_cons, List.length_nil]; omega)
    refine congrArg some ((jcc_ge _ _).trans ?_)
    show decide ((UInt64.ofNat (maxDepth cfg)).toBitVec.toNat ≤ (G 19#5).toNat) = _
    rw [e19, show (UInt64.ofNat (maxDepth cfg)).toBitVec.toNat = maxDepth cfg from by show maxDepth cfg % 2 ^ 64 = _; omega]

/-! ## At the shared call sequence -/

/-- **At the call sequence**, with the guest in its registers, about to call slot `tgt` and to go on at slot `next`. -/
def CallAt (ver : Version) (env : HostEnv) (sp fb lr dep : BitVec 64) (E : Memory) (base : BitVec 64) (img : ByteArray) (HL : HostLayout) (m : GuestMem) (R : Nat → UInt64) (cu : BitVec 64) (f : Bool)
    (next tgt k : Nat) (u : ArmState)
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop :=
  ∃ G, On base img k ⟨G, noF, u.mem⟩ u ∧ Outside ver env sp fb lr dep E HL m R cu G u ∧ G 20#5 = topOf HL f (R 10) ∧ G 16#5 = BitVec.ofNat 64 next ∧ G 17#5 = BitVec.ofNat 64 tgt

/-- What both call words end with: `x16` is the slot behind the call, `x17` the callee. -/
theorem park_run (g0 : Ground env sp fb) {r : BitVec 5} (hr : (17#5 : BitVec 5) ≠ 31#5 ∧ r ≠ 31#5) (hr16 : r ≠ 16#5) {f : Bool} {tgt : Nat} {F : BitVec 4 → Option Bool}
    (C : LAt base img T n k (ws ([addI 16#5 2#5 1#12, movR 17#5 r hr, popZ 30#5] ++ reload) ++ (refresh f ++ [bTo (lid n 18)]))) (h : On base img k ⟨G, F, t.mem⟩ t)
    (L : Loop env sp fb dep pc md rf cu G) (Hd : Held ver env sp fb lr HL m R E t) (htgt : G r = BitVec.ofNat 64 tgt) :
    Go t (fun u => CallAt ver env sp fb lr dep E base img HL m R cu f (pc + 1) tgt (T (lid n 18)) u) := by
  rw [show ws ([addI 16#5 2#5 1#12, movR 17#5 r hr, popZ 30#5] ++ reload) = ws [addI 16#5 2#5 1#12, movR 17#5 r hr] ++ ws (popZ 30#5 :: reload) from rfl, List.append_assoc] at C
  obtain ⟨c1, C⟩ := lat_append.mp C
  obtain ⟨c2, C⟩ := lat_append.mp C
  obtain ⟨c3, c4⟩ := lat_append.mp C
  rw [ws_len] at c2 c3 c4
  rw [ws_len] at c3 c4
  refine Go.trans (h.run _ c1 ⟨trivial, trivial, trivial⟩) fun u hu => ?_
  let G1 := up (up G 16#5 (G 2#5 + zeroExtend 64 1#12)) 17#5 (up G 16#5 (G 2#5 + zeroExtend 64 1#12) r)
  have hu1 : On base img (k + 2) ⟨G1, F, u.mem⟩ u := hu.weak (fun _ => rfl) hu.mem.symm (fun _ _ h => h)
  have hm : u.mem = t.mem := hu.mem
  have s1 : Same [16#5, 17#5] G G1 := (Same.refl _ _ |>.up (by decide) _).up (by decide) _
  refine Go.trans (back_run g0 c2 hu1 (L.same s1 (by decide)) (Hd.congr g0 hm)) fun u2 ⟨G2, hu2, o2, s2, m2⟩ => ?_
  refine Go.trans (refresh_run g0 c3 (hu2.cast rfl) o2) fun u3 ⟨G3, hu3, o3, s3, top⟩ => ?_
  refine (hu3.b c4.1).mono fun u4 hu4 => ⟨G3, hu4.weak (z' := ⟨G3, noF, u4.mem⟩) (fun _ => rfl) hu4.mem.symm (fun _ _ h => h), o3.congr g0 (Same.refl _ _) hu4.mem, top, ?_, ?_⟩
  · rw [s3 _ (by decide), s2 _ (by decide)]
    show G 2#5 + zeroExtend 64 1#12 = _
    rw [L.pc, BitVec.ofNat_add]; rfl
  · rw [s3 _ (by decide), s2 _ (by decide)]
    show up G 16#5 _ r = _
    rw [up_ne _ _ hr16]; exact htgt

/-- **A direct call.** -/
theorem callImm_word (C : CoreAt base img T n P) (M : MidAt base img T n P mc) (g0 : Ground env sp fb) (hf : f.opc = coldOpcCallImm) (hN : mc.numSlots < 2 ^ 32) (hlt : f.imm.toNat < mc.numSlots)
    (hmax : mc.cfg.maxCallDepth < 2 ^ 63) {d : Nat} (hd : d < 2 ^ 63) (hdep : dep = BitVec.ofNat 64 d)
    (A : AtOp ver env sp fb lr dep E base img HL m R pc md rf cu rd q f (T (lid n 5) + 1) G t) :
    Go t (fun u => (d + 1 ≥ mc.cfg.maxCallDepth ∧ Cold ver env sp fb lr dep E base img HL m R pc md rf cu rd (T (lid n 23)) u) ∨
      (¬ d + 1 ≥ mc.cfg.maxCallDepth ∧ CallAt ver env sp fb lr dep E base img HL m R cu (fixedFrame4K mc.ver mc.cfg) (pc + 1) f.imm.toNat (T (lid n 18)) u)) := by
  obtain ⟨G0, D⟩ := A.dec
  refine Go.trans (mid_case C M A (tag := coldOpcCallImm) (by rw [hf]; decide) rfl rfl rfl (x := ⟨coldOpcCallImm, callImmL mc (lid n 22) (lid n 23), lid n 18⟩) rfl) fun u ⟨kb, hu, cb⟩ => ?_
  rw [show callImmL mc (lid n 22) (lid n 23) ++ [bTo (lid n 18)] = [.mv 13#5 (UInt64.ofNat mc.numSlots)] ++ (ws [cmpR 9#5 13#5] ++ ([bc Cond.cs (lid n 22)] ++ (depthL mc.cfg (lid n 23) ++
    (ws ([addI 16#5 2#5 1#12, movR 17#5 9#5, popZ 30#5] ++ reload) ++ (refresh (fixedFrame4K mc.ver mc.cfg) ++ [bTo (lid n 18)]))))) from by
      unfold callImmL; simp only [List.append_assoc, List.cons_append, List.nil_append]] at cb
  obtain ⟨c1, cb⟩ := lat_append.mp cb
  obtain ⟨c2, cb⟩ := lat_append.mp cb
  obtain ⟨c3, cb⟩ := lat_append.mp cb
  obtain ⟨c4, c5⟩ := lat_append.mp cb
  refine Go.trans (hu.mov (by decide) c1.1) fun u1 hu1 => Go.trans (hu1.run _ c2 ⟨trivial, trivial⟩) fun u2 hu2 => ?_
  have e9 : (G 9#5).toNat = f.imm.toNat := by
    rw [D.imm, BitVec.toNat_setWidth]; have := f.imm.toBitVec.isLt; exact Nat.mod_eq_of_lt (by omega)
  have b : evalJcc64 .ge (.ofBitVec (G 9#5)) (.ofBitVec (UInt64.ofNat mc.numSlots).toBitVec) = false := by
    rw [jcc_ge, e9, show (UInt64.ofNat mc.numSlots).toBitVec.toNat = mc.numSlots from by show mc.numSlots % 2 ^ 64 = _; omega]
    exact decide_eq_false (by omega)
  refine Go.trans (hu2.no c3.1 (congrArg some b)) fun u3 hu3 => ?_
  have m3 : u3.mem = t.mem := hu3.mem
  refine Go.trans (depth_run hmax hd c4 (hu3.weak (z' := ⟨up G 13#5 (UInt64.ofNat mc.numSlots).toBitVec, _, u3.mem⟩) (fun _ => rfl) hu3.mem.symm (fun _ _ h => h)) (show G 19#5 = _ from A.loop.dep.trans hdep)) fun u4 ⟨G4, s4, h4⟩ => ?_
  have s4 : Same [13#5] G G4 := (show Same [13#5] G _ by same).trans s4
  have L4 := A.loop.same s4 (by decide)
  rcases h4 with ⟨hx, h4⟩ | ⟨hx, h4⟩
  · exact .refl (.inl ⟨hx, Cold.of_on g0 (h4.weak (z' := ⟨G4, noF, u4.mem⟩) (fun _ => rfl) h4.mem.symm (fun _ _ h => h)) L4 ((s4 _ (by decide)).trans A.rd) (A.held.congr g0 (h4.mem.trans m3))⟩)
  · refine (park_run g0 (by decide) (by decide) c5 (h4.weak (z' := ⟨G4, noF, u4.mem⟩) (fun _ => rfl) h4.mem.symm (fun _ _ h => h)) L4 (A.held.congr g0 (h4.mem.trans m3)) (tgt := f.imm.toNat) ?_).mono fun u h => .inr ⟨hx, h⟩
    rw [s4 _ (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [e9, BitVec.toNat_ofNat]; omega

/-- **An indirect call.** `x10` holds the target's address. -/
theorem callReg_word (C : CoreAt base img T n P) (M : MidAt base img T n P mc) (g0 : Ground env sp fb) (hf : f.opc = coldOpcCallReg) (hN : mc.numSlots < 2 ^ 32)
    (hmax : mc.cfg.maxCallDepth < 2 ^ 63) {d : Nat} (hd : d < 2 ^ 63) (hdep : dep = BitVec.ofNat 64 d)
    (A : AtOp ver env sp fb lr dep E base img HL m R pc md rf cu rd q f (T (lid n 5) + 1) G t) :
    Go t (fun u => (d + 1 ≥ mc.cfg.maxCallDepth ∧ Cold ver env sp fb lr dep E base img HL m R pc md rf cu rd (T (lid n 23)) u) ∨
      (¬ d + 1 ≥ mc.cfg.maxCallDepth ∧ (R f.dst.toNat < mc.cfg.textVaddr ∨ mc.numSlots ≤ (R f.dst.toNat - mc.cfg.textVaddr).toNat / 8) ∧
        Cold ver env sp fb lr dep E base img HL m R pc md rf cu rd (T (lid n 24)) u) ∨
      (¬ d + 1 ≥ mc.cfg.maxCallDepth ∧ ¬ R f.dst.toNat < mc.cfg.textVaddr ∧ (R f.dst.toNat - mc.cfg.textVaddr).toNat / 8 < mc.numSlots ∧
        CallAt ver env sp fb lr dep E base img HL m R cu (fixedFrame4K mc.ver mc.cfg) (pc + 1) ((R f.dst.toNat - mc.cfg.textVaddr).toNat / 8) (T (lid n 18)) u)) := by
  obtain ⟨G0, D⟩ := A.dec
  have hfind : (midCases n mc).find? (fun x => x.tag == coldOpcCallReg) = some ⟨coldOpcCallReg, callRegL mc (lid n 23) (lid n 24), lid n 18⟩ := by
    unfold midCases midB; cases mc.hasSyscalls <;> rfl
  refine Go.trans (mid_case C M A (tag := coldOpcCallReg) (by rw [hf]; decide) rfl rfl rfl hfind) fun u ⟨kb, hu, cb⟩ => ?_
  rw [show callRegL mc (lid n 23) (lid n 24) ++ [bTo (lid n 18)] = depthL mc.cfg (lid n 23) ++ ([.mv 13#5 mc.cfg.textVaddr] ++ ([.w (encodeSubsReg64 13#5 10#5 13#5)] ++ ([bc Cond.cc (lid n 24)] ++
    (ws [lsrI 13#5 13#5 3#6] ++ ([.mv 14#5 (UInt64.ofNat mc.numSlots)] ++ (ws [cmpR 13#5 14#5] ++ ([bc Cond.cs (lid n 24)] ++
    (ws ([addI 16#5 2#5 1#12, movR 17#5 13#5, popZ 30#5] ++ reload) ++ (refresh (fixedFrame4K mc.ver mc.cfg) ++ [bTo (lid n 18)]))))))))) from by
      unfold callRegL; simp only [List.append_assoc, List.cons_append, List.nil_append]] at cb
  obtain ⟨c1, cb⟩ := lat_append.mp cb
  obtain ⟨c2, cb⟩ := lat_append.mp cb
  obtain ⟨c3, cb⟩ := lat_append.mp cb
  obtain ⟨c4, cb⟩ := lat_append.mp cb
  obtain ⟨c5, cb⟩ := lat_append.mp cb
  obtain ⟨c6, cb⟩ := lat_append.mp cb
  obtain ⟨c7, cb⟩ := lat_append.mp cb
  obtain ⟨c8, c9⟩ := lat_append.mp cb
  refine Go.trans (depth_run hmax hd c1 hu (A.loop.dep.trans hdep)) fun u1 ⟨G1, s1, h1⟩ => ?_
  have trap : ∀ {j : Nat} {G' : Regs} {F : BitVec 4 → Option Bool} {v : ArmState}, Same [13#5, 14#5] G G' → On base img (T (lid n j)) ⟨G', F, t.mem⟩ v → Cold ver env sp fb lr dep E base img HL m R pc md rf cu rd (T (lid n j)) v :=
    fun hs hv => Cold.of_on g0 (hv.weak (z' := ⟨_, noF, _⟩) (fun _ => rfl) hv.mem.symm (fun _ _ h => (by cases h))) (A.loop.same hs (by decide)) ((hs _ (by decide)).trans A.rd) (A.held.congr g0 hv.mem)
  rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1⟩
  · exact .refl (.inl ⟨hx, trap (s1.mono (by decide)) h1⟩)
  refine Go.trans (h1.mov (by decide) c2.1) fun u2 hu2 => Go.trans (hu2.subs c3.1) fun u3 hu3 => ?_
  have e10 : G1 10#5 = (R f.dst.toNat).toBitVec := (s1 _ (by decide)).trans D.x
  let v := R f.dst.toNat
  have b : (decide ((G1 10#5).toNat < (mc.cfg.textVaddr.toBitVec).toNat)) = decide (v < mc.cfg.textVaddr) := by rw [e10]; rfl
  have s3 : Same [13#5, 14#5] G (up (up G1 13#5 mc.cfg.textVaddr.toBitVec) 13#5 (G1 10#5 - mc.cfg.textVaddr.toBitVec)) := ((s1.mono (by decide)).up (by decide) _).up (by decide) _
  have fl : ∀ {b' : Bool}, decide (v < mc.cfg.textVaddr) = b' → (if Cond.cc = Cond.cc then some (decide ((G1 10#5).toNat < (mc.cfg.textVaddr.toBitVec).toNat)) else none) = some b' := fun h => by
    rw [ite_eq_left rfl, b, h]
  by_cases hlo : v < mc.cfg.textVaddr
  · exact (hu3.yes c4.1 (fl (decide_eq_true hlo))).mono fun u4 hu4 => .inr (.inl ⟨hx, .inl hlo, trap s3 hu4⟩)
  refine Go.trans (hu3.no c4.1 (fl (decide_eq_false hlo))) fun u4 hu4 => ?_
  refine Go.trans (hu4.run _ c5 ⟨trivial, trivial⟩) fun u5 hu5 => Go.trans (hu5.mov (by decide) c6.1) fun u6 hu6 => Go.trans (hu6.run _ c7 ⟨trivial, trivial⟩) fun u7 hu7 => ?_
  have hsub : (G1 10#5 - mc.cfg.textVaddr.toBitVec) = (v - mc.cfg.textVaddr).toBitVec := by rw [e10]; rfl
  have e13 : (G1 10#5 - mc.cfg.textVaddr.toBitVec) >>> (3#6 : BitVec 6).toNat = BitVec.ofNat 64 ((v - mc.cfg.textVaddr).toNat / 8) := by
    rw [hsub]
    apply BitVec.eq_of_toNat_eq
    have := (v - mc.cfg.textVaddr).toBitVec.isLt
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    show (v - mc.cfg.textVaddr).toNat / 8 = _
    exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) this)).symm
  let G7 := up (up (up (up G1 13#5 mc.cfg.textVaddr.toBitVec) 13#5 (G1 10#5 - mc.cfg.textVaddr.toBitVec)) 13#5 ((G1 10#5 - mc.cfg.textVaddr.toBitVec) >>> (3#6 : BitVec 6).toNat)) 14#5 (UInt64.ofNat mc.numSlots).toBitVec
  have s7 : Same [13#5, 14#5] G G7 := (s3.up (by decide) _).up (by decide) _
  have h2 : (v - mc.cfg.textVaddr).toNat < 2 ^ 64 := (v - mc.cfg.textVaddr).toBitVec.isLt
  have b7 : evalJcc64 .ge (.ofBitVec (G7 13#5)) (.ofBitVec (G7 14#5)) = decide (mc.numSlots ≤ (v - mc.cfg.textVaddr).toNat / 8) := by
    rw [jcc_ge, show G7 14#5 = (UInt64.ofNat mc.numSlots).toBitVec from rfl, show G7 13#5 = _ from e13,
      show (UInt64.ofNat mc.numSlots).toBitVec.toNat = mc.numSlots from by show mc.numSlots % 2 ^ 64 = _; omega, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  by_cases hhi : mc.numSlots ≤ (v - mc.cfg.textVaddr).toNat / 8
  · exact (hu7.yes c8.1 (congrArg some (b7.trans (decide_eq_true hhi)))).mono fun u8 hu8 => .inr (.inl ⟨hx, .inr hhi, trap s7 hu8⟩)
  refine Go.trans (hu7.no c8.1 (congrArg some (b7.trans (decide_eq_false hhi)))) fun u8 hu8 => ?_
  refine (park_run g0 (by decide) (by decide) c9 (hu8.weak (z' := ⟨G7, _, u8.mem⟩) (fun _ => rfl) hu8.mem.symm (fun _ _ h => h)) (A.loop.same s7 (by decide)) (A.held.congr g0 hu8.mem) e13).mono fun u h =>
    .inr (.inr ⟨hx, hlo, Nat.lt_of_not_le hhi, h⟩)

/-- **`exit`.** -/
theorem exit_word (C : CoreAt base img T n P) (M : MidAt base img T n P mc) (g0 : Ground env sp fb) (hf : f.opc = coldOpcExit) {d : Nat} (hd : d < 2 ^ 63) (hdep : dep = BitVec.ofNat 64 d)
    (A : AtOp ver env sp fb lr dep E base img HL m R pc md rf cu rd q f (T (lid n 5) + 1) G t) :
    Go t (fun u => (d = 0 ∧ Cold ver env sp fb lr dep E base img HL m R pc md rf cu rd (T (lid n 20)) u) ∨
      (0 < d ∧ ∃ G', On base img (T mc.helperCalleeRet) ⟨G', noF, u.mem⟩ u ∧ Outside ver env sp fb lr dep E HL m R cu G' u)) := by
  have hfind : (midCases n mc).find? (fun x => x.tag == coldOpcExit) = some ⟨coldOpcExit, exitX (lid n 20), mc.helperCalleeRet⟩ := by
    unfold midCases midB; cases mc.hasSyscalls <;> rfl
  refine Go.trans (mid_case C M A (tag := coldOpcExit) (by rw [hf]; decide) rfl rfl rfl hfind) fun u ⟨kb, hu, cb⟩ => ?_
  rw [show exitX (lid n 20) ++ [bTo mc.helperCalleeRet] = [cz 19#5 (lid n 20)] ++ (ws (popZ 30#5 :: reload) ++ [bTo mc.helperCalleeRet]) from by unfold exitX; rw [List.append_assoc]] at cb
  obtain ⟨c1, cb⟩ := lat_append.mp cb
  obtain ⟨c2, c3⟩ := lat_append.mp cb
  rw [ws_len] at c3
  have h19 : G 19#5 = BitVec.ofNat 64 d := A.loop.dep.trans hdep
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · subst h0
    exact (hu.zero c1.1 h19).mono fun u1 h1 => .inl ⟨rfl, Cold.of_on g0 (h1.weak (z' := ⟨G, noF, u1.mem⟩) (fun _ => rfl) h1.mem.symm (fun _ _ h => h)) A.loop A.rd (A.held.congr g0 h1.mem)⟩
  · refine Go.trans (hu.nonzero c1.1 (by
      show G 19#5 ≠ _
      rw [h19]; intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega)) fun u1 h1 => ?_
    refine Go.trans (back_run g0 c2 (h1.weak (z' := ⟨G, noF, u1.mem⟩) (fun _ => rfl) h1.mem.symm (fun _ _ h => h)) A.loop (A.held.congr g0 h1.mem)) fun u2 ⟨G2, h2, o2, _, _⟩ => ?_
    exact (h2.b c3.1).mono fun u3 h3 => .inr ⟨h0, G2, h3.weak (z' := ⟨G2, noF, u3.mem⟩) (fun _ => rfl) h3.mem.symm (fun _ _ h => h), o2.congr g0 (Same.refl _ _) h3.mem⟩

end

#trjitt_verify_axioms callImm_word
#trjitt_verify_axioms callReg_word
#trjitt_verify_axioms exit_word

end Trjitt.Backend.Arm64Cold
