import Trjitt.Backend.Arm64OpSimAlu
import Trjitt.Backend.Arm64StoreRestore
import Trjitt.Backend.Arm64StoreCow

/-!
# The fast path in front of the ARM64 lookup helpers

The driver puts `emitArm64ExtFast` in front of both region lookup helpers. It resolves an access that
lies inside one ext region: first with the entry the previous lookup found, whose index it keeps in
`ctx->exit_code`, then by binary search. Everything else falls through into the helper.

`fastPath` runs it for every table. A hit names an entry that holds the access, and for a store one
that is writable and not copy-on-write. Whatever the search does it ends inside the table, so a hit is
sound even for an arbitrary remembered index; no completeness is claimed, because the helper behind the
fast path is complete.
-/

namespace Trjitt.Backend.Arm64SlowMem

open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.X64HostOracle (HostLayout)
open Trjitt.Backend.Arm64ColdStepper (emitArm64ExtFast measureArm64ExtFastWords)

/-! ## The words -/

/-- Leave for the helper without a table; save two registers; leave below the first entry. -/
def fastHead (x : Nat) : List (BitVec 32) :=
  [encodeLdr64 xTmp3 xCtx 34#12, encodeCbz64 xTmp3 (BitVec.ofNat 19 (52 + x)),
   encodeLdr64 xTmp3 xCtx 33#12, encodeCbz64 xTmp3 (BitVec.ofNat 19 (50 + x)),
   encodeStp64Pre xCallDepth xFrameTop 31#5 (BitVec.ofInt 7 (-4)),
   encodeLdr64 xCallDepth xTmp3 0#12, encodeCmpReg64 xTmp1 xCallDepth,
   encodeBcond Cond.cc (BitVec.ofNat 19 (45 + x)), encodeStp64Signed xWin0 xWin1 31#5 2#7]

/-- Load an entry's bounds and compare them with the access. -/
def checkWords (rn : BitVec 5) (d1 d2 : Nat) : List (BitVec 32) :=
  [encodeLdp64Signed xWin0 xWin1 rn 0#7, encodeSubsReg64 xWin0 xTmp1 xWin0,
   encodeBcond Cond.cc (BitVec.ofNat 19 d1), encodeSubsReg64 xWin1 xWin1 xWin0,
   encodeBcond Cond.cc (BitVec.ofNat 19 d2), encodeCmpReg64 xWin1 xTmp2]

/-- The guessed entry. -/
def hintWords : List (BitVec 32) :=
  [encodeUbfx64 xCallDepth xTmp1 13 9, encodeAddReg64 xCallDepth xCtx xCallDepth 0#2 2#6,
   encodeLdr32 xCallDepth xCallDepth 70#12, encodeLdr64 xFrameTop xCtx 34#12, encodeCmpReg64 xCallDepth xFrameTop,
   encodeBcond Cond.cs 9#19, encodeAddReg64 xCallDepth xTmp3 xCallDepth 0#2 5#6] ++
  (checkWords xCallDepth 5 3 ++ [encodeBcond Cond.cs 24#19])

/-- One round of the binary search. -/
def searchLoop : List (BitVec 32) :=
  [Arm64Emit.encodeCmpImm64 xFrameTop 1#12, encodeBcond Cond.ls 9#19, encodeLsrImm64 xWin0 xFrameTop 1#6,
   encodeAddReg64 xWin1 xCallDepth xWin0, encodeSubReg64 xFrameTop xFrameTop xWin0,
   encodeAddReg64 xWin0 xTmp3 xWin1 0#2 5#6, encodeLdr64 xWin0 xWin0 0#12, encodeCmpReg64 xTmp1 xWin0,
   encodeCsel64 xCallDepth xWin1 xCallDepth Cond.cs, encodeB (BitVec.ofInt 26 (-9))]

/-- The entry the search ends at; a hit is remembered. -/
def foundWords (x : Nat) : List (BitVec 32) :=
  encodeAddReg64 xFrameTop xTmp3 xCallDepth 0#2 5#6 :: (checkWords xFrameTop (14 + x) (12 + x) ++
    [encodeBcond Cond.cc (BitVec.ofNat 19 (10 + x)), encodeUbfx64 xWin1 xTmp1 13 9,
     encodeAddReg64 xWin1 xCtx xWin1 0#2 2#6, encodeStr32 xCallDepth xWin1 70#12,
     encodeMovReg64 xCallDepth xFrameTop])

/-- A store wants a writable entry with no pending copy. -/
def flagWords : List (BitVec 32) :=
  [encodeLdr32 xWin1 xCallDepth 6#12, encodeUbfx64 xWin1 xWin1 0 2, Arm64Emit.encodeCmpImm64 xWin1 1#12,
   encodeBcond Cond.ne 6#19]

def hitWords : List (BitVec 32) :=
  [encodeLdr64 xWin1 xCallDepth 2#12, encodeAddReg64 xTmp1 xWin1 xWin0, encodeLdp64Signed xWin0 xWin1 31#5 2#7,
   encodeLdp64Post xCallDepth xFrameTop 31#5 4#7, encodeRet 30#5]

def outWords : List (BitVec 32) :=
  [encodeLdp64Signed xWin0 xWin1 31#5 2#7, encodeLdp64Post xCallDepth xFrameTop 31#5 4#7]

/-- The words the store form has in addition. -/
def fastExtra (writable : Bool) : Nat := if writable then 4 else 0

/-- `emitArm64ExtFast`. -/
def fastWords (writable : Bool) : List (BitVec 32) :=
  fastHead (fastExtra writable) ++ (hintWords ++ ([encodeMovz64 xCallDepth 0#16 0#2] ++ (searchLoop ++
    (foundWords (fastExtra writable) ++ ((if writable then flagWords else []) ++ (hitWords ++ outWords))))))

theorem fastWords_length (writable : Bool) : (fastWords writable).length = measureArm64ExtFastWords writable := by
  cases writable <;> decide

/-- They are the words the emitter writes. -/
theorem fastWords_emitted (b : CodeBuf) (writable : Bool) :
    b.emitArm64Words (fastWords writable) = emitArm64ExtFast b writable := by
  cases writable <;> rfl

/-! ## Memory -/

/-- The guess table behind the context, where the index a search found is kept. -/
def Hint (ctx a : BitVec 64) : Prop := ctx.toNat + 0x118 ≤ a.toNat ∧ a.toNat < ctx.toNat + 0x918

/-- Memory after the fast path: nothing changed but the 32 bytes below `sp` and the guess table. -/
def Quieted (ctx sp : BitVec 64) (s t : ArmState) : Prop :=
  ∀ a, ¬ Below sp a → ¬ Hint ctx a → t.mem a = s.mem a

variable {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem}

theorem mapped_quieted {s t : ArmState} (hm : GuestMapped ver env L m s) (hwf : EnvWf env) {sp : BitVec 64}
    (room : env.stack.base.toNat + 32 ≤ sp.toNat ∧ sp.toNat ≤ env.stack.base.toNat + env.stack.len)
    (h : Quieted env.ctx sp s t) : GuestMapped ver env L m t := by
  have hcs := hwf.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  dsimp only at hcs
  refine hm.frame (fun sp' hsp' a h1 h2 => h a ?_ ?_) (fun j hj => h _ ?_ ?_)
  · have hdj := (hm.owned_sep sp' hsp').2
    unfold HostSpan.disjoint at hdj
    unfold Below; omega
  · have hdj := (hm.owned_sep sp' hsp').1
    unfold HostSpan.disjoint HostEnv.ctxSpan at hdj
    dsimp only at hdj
    unfold Hint; omega
  · unfold Below; rw [hwf.ctx_add (by omega)]; omega
  · unfold Hint; rw [hwf.ctx_add (by omega)]; omega

/-- Entry `i` of the table, as the helpers read it. -/
theorem entry_of_mapped {s : ArmState} (hm : GuestMapped ver env L m s) {i : Nat} (hi : i < m.extRegions.size) :
    EntryIs s (L.extPtr + BitVec.ofNat 64 (32 * i)) (L.ext i).vmAddr (L.ext i).len (L.ext i).hostPtr ∧
      read_mem_bytes 4 (L.extPtr + BitVec.ofNat 64 (32 * i) + 24#64) s = (L.ext i).flags := by
  obtain ⟨h1, h2, h3, h4⟩ := hm.ext_at i hi
  exact ⟨⟨by rw [read16_split, h1, h2], h3⟩, h4⟩

/-! ## Between the pushes and the pops -/

/-- `u` is inside a call entered at `s`, with the caller's `x19` and `x20` pushed. `a` is what `xTmp1` holds. -/
structure Low (s : ArmState) (a : BitVec 64) (u : ArmState) : Prop where
  err     : r .ERR u = .None
  program : u.program = s.program
  sp      : r (.GPR 31#5) u = r (.GPR 31#5) s - 32#64
  addr    : r (.GPR xTmp1) u = a
  gpr     : ∀ rn, rn ≠ 31#5 → rn ≠ xTmp1 → rn ≠ xTmp3 → rn ≠ xCallDepth → rn ≠ xFrameTop →
              r (.GPR rn) u = r (.GPR rn) s
  low     : read_mem_bytes 16 (r (.GPR 31#5) s - 32#64) u =
              (r (.GPR xFrameTop) s ++ r (.GPR xCallDepth) s).cast (by decide)
  mem     : Quieted (r (.GPR xCtx) s) (r (.GPR 31#5) s) s u

/-- The same with the window registers pushed too. -/
structure Mids (s u : ArmState) : Prop where
  err     : r .ERR u = .None
  program : u.program = s.program
  sp      : r (.GPR 31#5) u = r (.GPR 31#5) s - 32#64
  gpr     : ∀ rn, rn ≠ 31#5 → rn ≠ xTmp1 → rn ≠ xTmp3 → rn ≠ xWin0 → rn ≠ xWin1 → rn ≠ xCallDepth →
              rn ≠ xFrameTop → r (.GPR rn) u = r (.GPR rn) s
  low     : read_mem_bytes 16 (r (.GPR 31#5) s - 32#64) u =
              (r (.GPR xFrameTop) s ++ r (.GPR xCallDepth) s).cast (by decide)
  high    : read_mem_bytes 16 (r (.GPR 31#5) s - 16#64) u =
              (r (.GPR xWin1) s ++ r (.GPR xWin0) s).cast (by decide)
  mem     : Quieted (r (.GPR xCtx) s) (r (.GPR 31#5) s) s u

/-- After the pops. -/
structure Popped (s : ArmState) (a : BitVec 64) (u : ArmState) : Prop where
  err     : r .ERR u = .None
  program : u.program = s.program
  addr    : r (.GPR xTmp1) u = a
  gpr     : ∀ rn, rn ≠ xTmp1 → rn ≠ xTmp3 → r (.GPR rn) u = r (.GPR rn) s
  mem     : Quieted (r (.GPR xCtx) s) (r (.GPR 31#5) s) s u

/-- Registers the fast path uses between its pushes and pops. -/
def fastMask : UInt32 := regBit 13 ||| regBit 15 ||| regBit 16 ||| regBit 17 ||| regBit 19 ||| regBit 20 ||| flagsBit

theorem Mids.run {base : BitVec 64} {mk : UInt32} {s u t : ArmState} {i : Nat} (h : Mids s u)
    (c : Cur base mk u i t) (hk : ((mk &&& fastMask) == mk) = true) : Mids s t := by
  have cw : Cur base fastMask u i t := c.widen hk
  have hmem : t.mem = u.mem := cw.frame.mem_eq_of_pure
  have rd : ∀ a, read_mem_bytes 16 a t = read_mem_bytes 16 a u :=
    fun a => read_congr (by decide) (fun k _ => congrFun hmem _)
  refine ⟨cw.frame.err, cw.frame.prog.trans h.program, cw.frame.sp.trans h.sp,
    fun rn h0 h1 h2 h3 h4 h5 h6 => ?_, (rd _).trans h.low, (rd _).trans h.high,
    fun a h1 h2 => (congrFun hmem a).trans (h.mem a h1 h2)⟩
  have key : ∀ f : Fin 32, ((fastMask &&& regBit f.val) == 0) = true ∨
      BitVec.ofFin f ∈ ([31#5, xTmp1, xTmp3, xWin0, xWin1, xCallDepth, xFrameTop] : List (BitVec 5)) := by
    decide
  refine (cw.frame.gpr rn ?_).trans (h.gpr rn h0 h1 h2 h3 h4 h5 h6)
  refine (key rn.toFin).resolve_right fun hin => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
  rcases hin with e | e | e | e | e | e | e
  · exact h0 e
  · exact h1 e
  · exact h2 e
  · exact h3 e
  · exact h4 e
  · exact h5 e
  · exact h6 e

theorem sub32 (x : BitVec 64) : x - 32#64 = x + BitVec.ofInt 64 (16 * (-2)) := by
  rw [show (16 : Int) * (-2) = -32 by decide, show BitVec.ofInt 64 (-32) = -32#64 by decide, ← BitVec.sub_eq_add_neg]

/-- `LDP X19, X20, [SP], #32`. -/
theorem Low.pop {base : BitVec 64} {i : Nat} {s u : ArmState} {a : BitVec 64} (h : Low s a u)
    (hpc : r .PC u = wordAddr base i) (hsp : CheckSPAlignment s)
    (hf : fetch_inst (wordAddr base i) s = some (encodeLdp64Post xCallDepth xFrameTop 31#5 4#7)) :
    ∃ t, arm64HostMachine.step u t ∧ r .PC t = wordAddr base (i + 1) ∧ Popped s a t := by
  obtain ⟨t, st, p, e, g, sp, x19, x20, o, hm⟩ := ldpPost (a := xCallDepth) (b := xFrameTop) 4#7 (by decide) (by decide)
    (by decide) hpc h.err (aligned_sub s hsp u (-2) (h.sp.trans (sub32 _))) (fetch_prog h.program hf)
    (by rw [h.sp]; exact h.low)
  have sp' : r (.GPR 31#5) t = r (.GPR 31#5) s := by
    rw [sp, h.sp, show (BitVec.signExtend 64 4#7 <<< 3 : BitVec 64) = 32#64 by decide, BitVec.sub_add_cancel]
  refine ⟨t, st, p, e, g.trans h.program, (o _ (by decide) (by decide) (by decide)).trans h.addr, fun rn n1 n3 => ?_,
    fun x h1 h2 => (congrFun hm x).trans (h.mem x h1 h2)⟩
  by_cases q0 : rn = 31#5
  · subst q0; exact sp'
  by_cases q1 : rn = xCallDepth
  · subst q1; exact x19
  by_cases q2 : rn = xFrameTop
  · subst q2; exact x20
  exact (o rn q0 q1 q2).trans (h.gpr rn q0 n1 n3 q1 q2)

/-- `LDP X16, X17, [SP, #16]`. -/
theorem Mids.window {base : BitVec 64} {i : Nat} {s u : ArmState} (h : Mids s u)
    (hpc : r .PC u = wordAddr base i) (hsp : CheckSPAlignment s)
    (hf : fetch_inst (wordAddr base i) s = some (encodeLdp64Signed xWin0 xWin1 31#5 2#7)) :
    ∃ t, StepN arm64HostMachine 1 u t ∧ r .PC t = wordAddr base (i + 1) ∧ Low s (r (.GPR xTmp1) u) t := by
  have al : CheckSPAlignment u := aligned_sub s hsp u (-2) (h.sp.trans (sub32 _))
  obtain ⟨f, p, a, b⟩ := (stepSpec_ldp64Signed defaultZoneMap (wordAddr base i) xWin0 xWin1 31#5 2#7
    (by decide) (by decide) (by decide)).sound u h.err ⟨hpc, fetch_prog h.program hf, fun _ => al⟩
  have hs := stepN_arm64HostMachine_of_runSteps 1 u
  generalize runSteps stepi_arm64_ext 1 u = t at f p a b hs
  have hm : t.mem = u.mem := f.mem_eq_of_pure
  have at16 : r (.GPR 31#5) u + (BitVec.signExtend 64 2#7 <<< 3) = r (.GPR 31#5) s - 16#64 := by
    rw [h.sp, show (BitVec.signExtend 64 2#7 <<< 3 : BitVec 64) = 16#64 by decide]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [at16, h.high] at a b
  have a := a.trans (pair_lo _ _)
  have b := b.trans (pair_hi _ _)
  have o : ∀ rn, rn ≠ xWin0 → rn ≠ xWin1 → r (.GPR rn) t = r (.GPR rn) u := by
    intro rn n1 n2
    refine f.gpr rn ?_
    have k1 := regBit_disj_of_ne (a := xWin0) (b := rn) (Ne.symm n1)
    have k2 := regBit_disj_of_ne (a := xWin1) (b := rn) (Ne.symm n2)
    simp only [beq_iff_eq] at k1 k2 ⊢
    rw [u32_or_and_eq_zero k1 k2]
  refine ⟨t, hs, p.trans (wordAddr_succ _ _), f.err, f.prog.trans h.program, f.sp.trans h.sp,
    o _ (by decide) (by decide), fun rn n0 n1 n3 n4 n5 => ?_,
    (read_congr (by decide) (fun k _ => congrFun hm _)).trans h.low, fun x h1 h2 => (congrFun hm x).trans (h.mem x h1 h2)⟩
  by_cases q1 : rn = xWin0
  · subst q1; exact a
  by_cases q2 : rn = xWin1
  · subst q2; exact b
  exact (o rn q1 q2).trans (h.gpr rn n0 n1 n3 q1 q2 n4 n5)

/-! ## The range check and the search -/

theorem uge (x y : BitVec 64) : evalJcc64 .ge (.ofBitVec x) (.ofBitVec y) = decide (y.toNat ≤ x.toNat) := rfl

/-- The bounds of the entry at `xE` against `[xTmp1, xTmp1 + xTmp2)`. Either the host leaves, or it is
    past the comparison with the offset in `xWin0` and the verdict in the carry. -/
theorem rangeCheck (base : BitVec 64) (i d1 d2 : Nat) (rn : BitVec 5) (hrn : rn ≠ 31#5) (hd : d1 = d2 + 2)
    (hs : d1 < 2 ^ 18) (u : ArmState) (hpc : r .PC u = wordAddr base i) (herr : r .ERR u = .None)
    (hw : HasWords base i u (checkWords rn d1 d2)) {vm len : BitVec 64}
    (he : read_mem_bytes 16 (r (.GPR rn) u) u = (len ++ vm).cast (by decide)) :
    (∃ t, Cur base (regBit 16 ||| regBit 17 ||| flagsBit) u (i + 2 + d1) t) ∨
    ∃ t, Cur base (regBit 16 ||| regBit 17 ||| flagsBit) u (i + 6) t ∧
      r (.GPR xWin0) t = r (.GPR xTmp1) u - vm ∧
      ConditionHolds Cond.cs t = decide (InRegion vm len (r (.GPR xTmp1) u) (r (.GPR xTmp2) u)) := by
  generalize hv : r (.GPR xTmp1) u = v
  generalize hn : r (.GPR xTmp2) u = n
  obtain ⟨s1, c1, g1, _, a1, b1⟩ := (Cur.start hpc herr).step (j := i + 1)
    (stepSpec_ldp64Signed _ (wordAddr base i) xWin0 xWin1 rn 0#7 (by decide) (by decide) (by decide))
    ⟨hpc, hw 0 (by simp [checkWords]), fun h => absurd h hrn⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [show (BitVec.signExtend 64 0#7 <<< 3 : BitVec 64) = 0#64 by decide, BitVec.add_zero, he] at a1 b1
  have a1 := a1.trans (pair_lo len vm)
  have b1 := b1.trans (pair_hi len vm)
  obtain ⟨s2, c2, g2, _, e2, _, f2⟩ := c1.step (j := i + 2)
    (stepSpec_subsReg64 _ (wordAddr base (i + 1)) xWin0 xTmp1 xWin0 (by decide) (by decide) (by decide))
    ⟨c1.pc, c1.fetch (hw 1 (by simp [checkWords]))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [c1.frame.gpr xTmp1 (by decide), hv, a1] at e2 f2
  have cc2 : ConditionHolds Cond.cc s2 = !decide (vm.toNat ≤ v.toNat) := by
    rw [IndexedWinGuard.condHolds_cc_eq_not_cs, f2]
  have j2 := stepSpec_bcond defaultZoneMap (wordAddr base (i + 2)) Cond.cc (BitVec.ofNat 19 d1)
  by_cases h1 : vm.toNat ≤ v.toNat
  case neg =>
    obtain ⟨s3, c3, _⟩ := c2.step (j := i + 2 + d1) j2 ⟨c2.pc, c2.fetch (hw 2 (by simp [checkWords]))⟩ (fun u hu => by
      rw [hu, cc2, decide_eq_false h1]; exact branch19 base (i + 2) d1 hs)
    exact .inl ⟨s3, c3.widen (by decide)⟩
  obtain ⟨s3, c3, g3, _⟩ := c2.step (j := i + 3) j2 ⟨c2.pc, c2.fetch (hw 2 (by simp [checkWords]))⟩ (fun u hu => by
    rw [hu, cc2, decide_eq_true h1]; exact wordAddr_succ _ _)
  obtain ⟨s4, c4, g4, _, e4, _, f4⟩ := c3.step (j := i + 4)
    (stepSpec_subsReg64 _ (wordAddr base (i + 3)) xWin1 xWin1 xWin0 (by decide) (by decide) (by decide))
    ⟨c3.pc, c3.fetch (hw 3 (by simp [checkWords]))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have x3 : r (.GPR xWin0) s3 = v - vm := (g3.gpr _ (by decide)).trans e2
  have y3 : r (.GPR xWin1) s3 = len := (g3.gpr _ (by decide)).trans ((g2.gpr _ (by decide)).trans b1)
  rw [x3, y3] at e4 f4
  have cc4 : ConditionHolds Cond.cc s4 = !decide ((v - vm).toNat ≤ len.toNat) := by
    rw [IndexedWinGuard.condHolds_cc_eq_not_cs, f4]
  have j4 := stepSpec_bcond defaultZoneMap (wordAddr base (i + 4)) Cond.cc (BitVec.ofNat 19 d2)
  by_cases h2 : (v - vm).toNat ≤ len.toNat
  case neg =>
    obtain ⟨s5, c5, _⟩ := c4.step (j := i + 2 + d1) j4 ⟨c4.pc, c4.fetch (hw 4 (by simp [checkWords]))⟩ (fun u hu => by
      rw [hu, cc4, decide_eq_false h2, show i + 2 + d1 = i + 4 + d2 by omega]
      exact branch19 base (i + 4) d2 (by omega))
    exact .inl ⟨s5, c5.widen (by decide)⟩
  obtain ⟨s5, c5, g5, _⟩ := c4.step (j := i + 5) j4 ⟨c4.pc, c4.fetch (hw 4 (by simp [checkWords]))⟩ (fun u hu => by
    rw [hu, cc4, decide_eq_true h2]; exact wordAddr_succ _ _)
  obtain ⟨s6, c6, g6, _, q6⟩ := c5.step (j := i + 6)
    (stepSpec_cmpReg64 _ (wordAddr base (i + 5)) xWin1 xTmp2 (by decide) (by decide))
    ⟨c5.pc, c5.fetch (hw 5 (by simp [checkWords]))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  refine .inr ⟨s6, c6.widen (by decide), ?_, ?_⟩
  · rw [g6.gpr _ (by decide), g5.gpr _ (by decide), g4.gpr _ (by decide), x3]
  · have h := q6 .ge (by decide)
    rw [g5.gpr _ (by decide), e4, c5.frame.gpr xTmp2 (by decide), hn] at h
    refine h.trans ((uge _ _).trans ?_)
    congr 1
    exact propext ⟨fun h3 => ⟨h1, h2, h3⟩, fun h => h.2.2⟩

/-- **The binary search ends inside the table**, whatever it reads. -/
theorem search (base : BitVec 64) (i N : Nat) (hN : N < 2 ^ 64) :
    ∀ (size lo : Nat) (u : ArmState), r .PC u = wordAddr base i → r .ERR u = .None →
      HasWords base i u searchLoop → 1 ≤ size → lo + size ≤ N →
      r (.GPR xCallDepth) u = BitVec.ofNat 64 lo → r (.GPR xFrameTop) u = BitVec.ofNat 64 size →
      ∃ t k, Cur base fastMask u (i + 10) t ∧ k < N ∧ r (.GPR xCallDepth) t = BitVec.ofNat 64 k ∧
        r (.GPR xTmp3) t = r (.GPR xTmp3) u ∧ r (.GPR xTmp1) t = r (.GPR xTmp1) u := by
  intro size
  induction size using Nat.strongRecOn with
  | ind size ih =>
    intro lo u hpc herr hw h1 hle hlo hsz
    have nsz : (BitVec.ofNat 64 size).toNat = size := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨s1, c1, g1, _, q1⟩ := (Cur.start hpc herr).step (j := i + 1)
      (stepSpec_cmpImm64 _ (wordAddr base i) xFrameTop 1#12)
      ⟨hpc, hw 0 (by decide)⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    have z1 : ConditionHolds Cond.ls s1 = decide (size ≤ 1) := by
      refine (q1 .le (by decide)).trans ?_
      rw [hsz]
      show decide ((BitVec.ofNat 64 size).toNat ≤ (BitVec.zeroExtend 64 1#12).toNat) = _
      rw [nsz]; rfl
    have j1 := stepSpec_bcond defaultZoneMap (wordAddr base (i + 1)) Cond.ls 9#19
    by_cases hs : size ≤ 1
    · obtain ⟨s2, c2, g2, _⟩ := c1.step (j := i + 10) j1 ⟨c1.pc, c1.fetch (hw 1 (by decide))⟩ (fun u hu => by
        rw [hu, z1, decide_eq_true hs, ite_eq_left rfl]; exact branch19 base (i + 1) 9 (by decide))
      exact ⟨s2, lo, c2.widen (by decide), by omega, (c2.frame.gpr _ (by decide)).trans hlo,
        c2.frame.gpr _ (by decide), c2.frame.gpr _ (by decide)⟩
    obtain ⟨s2, c2, g2, _⟩ := c1.step (j := i + 2) j1 ⟨c1.pc, c1.fetch (hw 1 (by decide))⟩ (fun u hu => by
      rw [hu, z1, decide_eq_false hs, ite_eq_right (by decide)]; exact wordAddr_succ _ _)
    have lsr : Arm64StepSpec stepi_arm64_ext defaultZoneMap 1 (regBit xWin0.toNat) 0
        (fun s => r .PC s = wordAddr base (i + 2) ∧ fetch_inst (wordAddr base (i + 2)) s =
          some (encodeLsrImm64 xWin0 xFrameTop 1#6))
        (fun s s' => r .PC s' = wordAddr base (i + 2) + 4#64 ∧ r (.GPR xWin0) s' = r (.GPR xFrameTop) s >>> 1) :=
      Arm64StepSpec.of_single fun s he ⟨hp, hf⟩ => Arm64OpSimAlu.word_lsrImm64 1#6 (by decide) (by decide) _ s he hp hf
    obtain ⟨s3, c3, g3, _, e3⟩ := c2.step (j := i + 3) lsr
      ⟨c2.pc, c2.fetch (hw 2 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    have half : r (.GPR xWin0) s3 = BitVec.ofNat 64 (size / 2) := by
      rw [e3, c2.frame.gpr xFrameTop (by decide), hsz]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, nsz, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨s4, c4, g4, _, e4⟩ := c3.step (j := i + 4)
      (stepSpec_addReg64 _ (wordAddr base (i + 3)) xWin1 xCallDepth xWin0 (by decide) (by decide) (by decide))
      ⟨c3.pc, c3.fetch (hw 3 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    rw [half, c3.frame.gpr xCallDepth (by decide), hlo, ← BitVec.ofNat_add] at e4
    obtain ⟨s5, c5, g5, _, e5⟩ := c4.step (j := i + 5)
      (stepSpec_subReg64 _ (wordAddr base (i + 4)) xFrameTop xFrameTop xWin0 (by decide) (by decide) (by decide))
      ⟨c4.pc, c4.fetch (hw 4 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    rw [g4.gpr xWin0 (by decide), half, c4.frame.gpr xFrameTop (by decide), hsz] at e5
    have rest : r (.GPR xFrameTop) s5 = BitVec.ofNat 64 (size - size / 2) := by
      rw [e5]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    obtain ⟨s6, c6, g6, _, _⟩ := c5.step (j := i + 6)
      (stepSpec_addReg64Lsl _ (wordAddr base (i + 5)) xWin0 xTmp3 xWin1 5#6 (by decide) (by decide) (by decide))
      ⟨c5.pc, c5.fetch (hw 5 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    obtain ⟨s7, c7, g7, _, _⟩ := c6.step (j := i + 7)
      (stepSpec_ldr64 _ (wordAddr base (i + 6)) xWin0 xWin0 0#12 (by decide) (by decide))
      ⟨c6.pc, c6.fetch (hw 6 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    obtain ⟨s8, c8, g8, _, _⟩ := c7.step (j := i + 8)
      (stepSpec_cmpReg64 _ (wordAddr base (i + 7)) xTmp1 xWin0 (by decide) (by decide))
      ⟨c7.pc, c7.fetch (hw 7 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    obtain ⟨s9, c9, g9, _, e9⟩ := c8.step (j := i + 9)
      (stepSpec_csel64 _ (wordAddr base (i + 8)) xCallDepth xWin1 xCallDepth Cond.cs (by decide) (by decide) (by decide))
      ⟨c8.pc, c8.fetch (hw 8 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    have k8 := g5.trans (g6.trans (g7.trans g8))
    rw [k8.gpr xWin1 (by decide), e4, c8.frame.gpr xCallDepth (by decide), hlo] at e9
    obtain ⟨s10, c10, g10, _⟩ := c9.step (j := i) (stepSpec_b _ (wordAddr base (i + 9)) _)
      ⟨c9.pc, c9.fetch (hw 9 (by decide))⟩ (fun u hu => by
        rw [hu]
        have h := Arm64CoreSpecs.wordAddr_add_imm26 base (i + 9) i (by omega) (by omega)
        rwa [show ((i : Nat) : Int) - ((i + 9 : Nat) : Int) = -9 by omega] at h)
    have c10' : Cur base fastMask u i s10 := c10.widen (by decide)
    have next : ∃ lo', lo' + (size - size / 2) ≤ N ∧ r (.GPR xCallDepth) s10 = BitVec.ofNat 64 lo' := by
      rw [g10.gpr _ (by decide), e9]
      split
      · exact ⟨lo + size / 2, by omega, rfl⟩
      · exact ⟨lo, by omega, rfl⟩
    obtain ⟨lo', hle', hlo'⟩ := next
    obtain ⟨t, k, ct, hk, h19, h15, h13⟩ := ih (size - size / 2) (by omega) lo' s10 c10.pc c10.frame.err (hw.keep c10)
      (by omega) hle' hlo' (by
        rw [g10.gpr _ (by decide), g9.gpr _ (by decide), g8.gpr _ (by decide), g7.gpr _ (by decide), g6.gpr _ (by decide)]
        exact rest)
    exact ⟨t, k, c10'.then ct, hk, h19, h15.trans (c10.frame.gpr _ (by decide)), h13.trans (c10.frame.gpr _ (by decide))⟩

/-! ## The fast path -/

/-- A call of the fast path at word `j`, entered at `s`. -/
structure FastCall (ver : Version) (env : HostEnv) (L : HostLayout) (m : GuestMem) (writable : Bool)
    (base : BitVec 64) (j : Nat) (s : ArmState) : Prop where
  words  : HasWords base j s (fastWords writable)
  align  : CheckSPAlignment s
  mapped : GuestMapped ver env L m s
  wf     : EnvWf env
  ctx    : r (.GPR xCtx) s = env.ctx
  room   : env.stack.base.toNat + 32 ≤ (r (.GPR 31#5) s).toNat ∧
             (r (.GPR 31#5) s).toNat ≤ env.stack.base.toNat + env.stack.len

/-- The host has fallen through to the helper behind the fast path, as if it had been called itself. -/
def FellThrough (writable : Bool) (base : BitVec 64) (j : Nat) (s u : ArmState) : Prop :=
  ∃ k t, StepN arm64HostMachine k u t ∧ r .PC t = wordAddr base (j + measureArm64ExtFastWords writable) ∧
    Popped s (r (.GPR xTmp1) s) t

/-- The host has returned with the address of the access inside entry `i`. -/
def FastHit (L : HostLayout) (m : GuestMem) (writable : Bool) (s u : ArmState) : Prop :=
  ∃ k t i, StepN arm64HostMachine k u t ∧ r .PC t = r (.GPR 30#5) s ∧ i < m.extRegions.size ∧
    InRegion (L.ext i).vmAddr (L.ext i).len (r (.GPR xTmp1) s) (r (.GPR xTmp2) s) ∧
    (writable = true → (L.ext i).flags &&& 3 = 1) ∧
    Popped s ((L.ext i).hostPtr + (r (.GPR xTmp1) s - (L.ext i).vmAddr)) t

theorem FellThrough.after {writable : Bool} {base : BitVec 64} {j k : Nat} {s u v : ArmState}
    (h : StepN arm64HostMachine k u v) (g : FellThrough writable base j s v) : FellThrough writable base j s u := by
  obtain ⟨k', t, hk, rest⟩ := g; exact ⟨_, t, h.trans hk, rest⟩

theorem FastHit.after {writable : Bool} {k : Nat} {s u v : ArmState} (h : StepN arm64HostMachine k u v)
    (g : FastHit L m writable s v) : FastHit L m writable s u := by
  obtain ⟨k', t, i, hk, rest⟩ := g; exact ⟨_, t, i, h.trans hk, rest⟩

section
variable {writable : Bool} {base : BitVec 64} {j : Nat} {s u : ArmState}

theorem FastCall.parts (C : FastCall ver env L m writable base j s) :
    HasWords base j s (fastHead (fastExtra writable)) ∧ HasWords base (j + 9) s hintWords ∧
    HasWords base (j + 23) s [encodeMovz64 xCallDepth 0#16 0#2] ∧ HasWords base (j + 24) s searchLoop ∧
    HasWords base (j + 34) s (foundWords (fastExtra writable)) ∧
    HasWords base (j + 46) s (if writable then flagWords else []) ∧
    HasWords base (j + 46 + fastExtra writable) s hitWords ∧ HasWords base (j + 51 + fastExtra writable) s outWords := by
  obtain ⟨w0, hw⟩ := C.words.append
  obtain ⟨w1, hw⟩ := hw.append
  obtain ⟨w2, hw⟩ := hw.append
  obtain ⟨w3, hw⟩ := hw.append
  obtain ⟨w4, hw⟩ := hw.append
  obtain ⟨w5, hw⟩ := hw.append
  obtain ⟨w6, w7⟩ := hw.append
  refine ⟨w0, w1, w2, w3, w4, w5, ?_, ?_⟩
  · cases writable <;> exact w6
  · cases writable <;> exact w7

theorem FastCall.keep (C : FastCall ver env L m writable base j s) (h : Quieted (r (.GPR xCtx) s) (r (.GPR 31#5) s) s u) :
    GuestMapped ver env L m u := mapped_quieted C.mapped C.wf C.room (C.ctx ▸ h)

/-- From the pop of `x19` and `x20`. -/
theorem lowOut (C : FastCall ver env L m writable base j s) (h : Low s (r (.GPR xTmp1) s) u)
    (hpc : r .PC u = wordAddr base (j + 52 + fastExtra writable)) : FellThrough writable base j s u := by
  obtain ⟨-, -, -, -, -, -, -, w⟩ := C.parts
  obtain ⟨t, st, p, hp⟩ := h.pop hpc C.align
    (by have := w 1 (by decide); rwa [show j + 51 + fastExtra writable + 1 = j + 52 + fastExtra writable by omega] at this)
  refine ⟨1, t, .succ st (.zero _), p.trans ?_, hp⟩
  congr 1
  cases writable <;> rfl

/-- From the first pop. -/
theorem midsOut (C : FastCall ver env L m writable base j s) (h : Mids s u) (h1 : r (.GPR xTmp1) u = r (.GPR xTmp1) s)
    (hpc : r .PC u = wordAddr base (j + 51 + fastExtra writable)) : FellThrough writable base j s u := by
  obtain ⟨-, -, -, -, -, -, -, w⟩ := C.parts
  obtain ⟨t, st, p, hl⟩ := h.window hpc C.align (w 0 (by decide))
  rw [h1] at hl
  exact .after st (lowOut C hl (p.trans (by congr 1; omega)))

/-- **An entry that holds the access**: its address in `x19`, the offset in `x16`. -/
theorem atHit (C : FastCall ver env L m writable base j s) (h : Mids s u) (hpc : r .PC u = wordAddr base (j + 46))
    (h1 : r (.GPR xTmp1) u = r (.GPR xTmp1) s) {i : Nat} (hi : i < m.extRegions.size)
    (hx : r (.GPR xCallDepth) u = L.extPtr + BitVec.ofNat 64 (32 * i))
    (ho : r (.GPR xWin0) u = r (.GPR xTmp1) s - (L.ext i).vmAddr)
    (hin : InRegion (L.ext i).vmAddr (L.ext i).len (r (.GPR xTmp1) s) (r (.GPR xTmp2) s)) :
    FellThrough writable base j s u ∨ FastHit L m writable s u := by
  obtain ⟨-, -, -, -, -, wf, wh, -⟩ := C.parts
  obtain ⟨he, hfl⟩ := entry_of_mapped (C.keep h.mem) hi
  -- the permission check of a store
  have flags : (∃ t, Cur base (regBit 17 ||| flagsBit) u (j + 51 + fastExtra writable) t) ∨
      ((writable = true → (L.ext i).flags &&& 3 = 1) ∧
        ∃ t, Cur base (regBit 17 ||| flagsBit) u (j + 46 + fastExtra writable) t) := by
    cases writable
    · exact .inr ⟨fun h => absurd h (by decide), u, (Cur.start hpc h.err).widen (by decide)⟩
    simp only [↓reduceIte] at wf
    have wf : HasWords base (j + 46) u flagWords := fun k hk => fetch_prog h.program (wf k hk)
    obtain ⟨t1, c1, g1, _, e1⟩ := (Cur.start hpc h.err).step (j := j + 47)
      (stepSpec_ldr32 _ (wordAddr base (j + 46)) xWin1 xCallDepth 6#12 (by decide) (by decide))
      ⟨hpc, wf 0 (by decide)⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    rw [hx, show (BitVec.zeroExtend 64 6#12 <<< 2 : BitVec 64) = 24#64 by decide, hfl] at e1
    obtain ⟨t2, c2, g2, _, e2⟩ := c1.step (j := j + 48)
      (stepSpec_ubfx64 _ (wordAddr base (j + 47)) xWin1 xWin1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide))
      ⟨c1.pc, c1.fetch (wf 1 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    rw [e1] at e2
    obtain ⟨t3, c3, g3, _, q3⟩ := c2.step (j := j + 49)
      (stepSpec_cmpImm64 _ (wordAddr base (j + 48)) xWin1 1#12)
      ⟨c2.pc, c2.fetch (wf 2 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    have z3 : ConditionHolds Cond.ne t3 = !decide ((L.ext i).flags &&& 3 = 1) := by
      refine (q3 .ne (by decide)).trans ?_
      rw [e2, Bool.eq_iff_iff]
      simp only [evalJcc64, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_false_iff_not]
      exact not_congr ⟨fun h => (ubfx_low _ 1 (by decide)).mp (congrArg UInt64.toBitVec h),
        fun h => congrArg UInt64.ofBitVec ((ubfx_low _ 1 (by decide)).mpr h)⟩
    have j3 := stepSpec_bcond defaultZoneMap (wordAddr base (j + 49)) Cond.ne 6#19
    by_cases hf : (L.ext i).flags &&& 3 = 1
    · obtain ⟨t4, c4, _⟩ := c3.step (j := j + 50) j3 ⟨c3.pc, c3.fetch (wf 3 (by decide))⟩ (fun u hu => by
        rw [hu, z3, decide_eq_true hf]; exact wordAddr_succ _ _)
      exact .inr ⟨fun _ => hf, t4, c4.widen (by decide)⟩
    · obtain ⟨t4, c4, _⟩ := c3.step (j := j + 55) j3 ⟨c3.pc, c3.fetch (wf 3 (by decide))⟩ (fun u hu => by
        rw [hu, z3, decide_eq_false hf]; exact branch19 base (j + 49) 6 (by decide))
      exact .inl ⟨t4, c4.widen (by decide)⟩
  rcases flags with ⟨t, c⟩ | ⟨hf, t, c⟩
  · obtain ⟨k, hk⟩ := c.run
    exact .inl (.after hk (midsOut C (h.run c (by decide)) ((c.frame.gpr _ (by decide)).trans h1) c.pc))
  have wh : HasWords base (j + 46 + fastExtra writable) u hitWords := fun k hk => fetch_prog h.program (wh k hk)
  obtain ⟨t1, c1, g1, _, e1⟩ := c.step (j := j + 46 + fastExtra writable + 1)
    (stepSpec_ldr64 _ (wordAddr base (j + 46 + fastExtra writable)) xWin1 xCallDepth 2#12 (by decide) (by decide))
    ⟨c.pc, c.fetch (wh 0 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [c.frame.gpr xCallDepth (by decide), hx, show (BitVec.zeroExtend 64 2#12 <<< 3 : BitVec 64) = 16#64 by decide,
    read_congr (s := u) (by decide) (fun _ _ => congrFun c.frame.mem_eq_of_pure _), he.host] at e1
  obtain ⟨t2, c2, g2, _, e2⟩ := c1.step (j := j + 46 + fastExtra writable + 2)
    (stepSpec_addReg64 _ (wordAddr base (j + 46 + fastExtra writable + 1)) xTmp1 xWin1 xWin0 (by decide) (by decide) (by decide))
    ⟨c1.pc, c1.fetch (wh 1 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [e1, c1.frame.gpr xWin0 (by decide), ho] at e2
  have h2 := h.run c2 (by decide)
  obtain ⟨k2, r2⟩ := c2.run
  obtain ⟨t3, r3, p3, l3⟩ := h2.window c2.pc C.align (fetch_prog h.program.symm (wh 2 (by decide)))
  rw [e2] at l3
  obtain ⟨t4, r4, p4, l4⟩ := l3.pop p3 C.align (fetch_prog h.program.symm (wh 3 (by decide)))
  obtain ⟨f5, p5⟩ := (stepSpec_ret defaultZoneMap (wordAddr base (j + 46 + fastExtra writable + 2 + 1 + 1)) 30#5).sound t4 l4.err
    ⟨p4, fetch_prog (l4.program.trans h.program.symm) (wh 4 (by decide))⟩
  have r5 := stepN_arm64HostMachine_of_runSteps 1 t4
  generalize runSteps stepi_arm64_ext 1 t4 = t5 at f5 p5 r5
  refine .inr ⟨_, t5, i, ((r2.trans r3).trans (.succ r4 (.zero _))).trans r5, p5.trans (l4.gpr _ (by decide) (by decide)), hi,
    hin, hf, f5.err, f5.prog.trans l4.program, (f5.gpr _ (by simp)).trans l4.addr,
    fun rn n1 n2 => (f5.gpr rn (by simp)).trans (l4.gpr rn n1 n2),
    fun a h1 h2 => (congrFun f5.mem_eq_of_pure a).trans (l4.mem a h1 h2)⟩

/-- Whatever the address, its word of the guess table is one of the 512. -/
theorem guess_page (a : BitVec 64) : ∃ p, p < 512 ∧
    (BitVecBridges.evalUbfx64 (UInt64.ofBitVec a) 13 9).toBitVec <<< (2#6 : BitVec 6).toNat = BitVec.ofNat 64 (4 * p) := by
  have hv : (BitVecBridges.evalUbfx64 (UInt64.ofBitVec a) 13 9).toBitVec = (a >>> 13) &&& 511#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVecBridges.evalUbfx64]
    simp
  have hle : ((a >>> 13) &&& 511#64).toNat ≤ 511 := by
    rw [BitVec.toNat_and]; exact Nat.and_le_right
  refine ⟨((a >>> 13) &&& 511#64).toNat, by omega, ?_⟩
  rw [hv]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMod]
  omega

theorem shl5 (tab : BitVec 64) (k : Nat) : tab + (BitVec.ofNat 64 k <<< (5#6 : BitVec 6).toNat) = tab + BitVec.ofNat 64 (32 * k) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMod]
  omega

/-- **The binary search**, and the check of the entry it ends at. -/
theorem atSearch (C : FastCall ver env L m writable base j s) (h : Mids s u) (hpc : r .PC u = wordAddr base (j + 23))
    (h1 : r (.GPR xTmp1) u = r (.GPR xTmp1) s) (h3 : r (.GPR xTmp3) u = L.extPtr) (hn : m.extRegions.size ≠ 0)
    (hN : m.extRegions.size < 2 ^ 64) (hc : r (.GPR xFrameTop) u = BitVec.ofNat 64 m.extRegions.size) :
    FellThrough writable base j s u ∨ FastHit L m writable s u := by
  obtain ⟨-, -, wz, ws, wr, -, -, -⟩ := C.parts
  have to : ∀ {i : Nat} {ws : List (BitVec 32)} {t : ArmState}, Mids s t → HasWords base i s ws → HasWords base i t ws :=
    fun h hw k hk => fetch_prog h.program (hw k hk)
  obtain ⟨t1, c1, g1, _, e1⟩ := (Cur.start hpc h.err).step (j := j + 24)
    (stepSpec_movz64 _ (wordAddr base (j + 23)) xCallDepth 0#16 0#2 (by decide))
    ⟨hpc, to h wz 0 (by decide)⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have m1 := h.run c1 (by decide)
  obtain ⟨t2, k, c2, hk, x2, y2, z2⟩ := search base (j + 24) m.extRegions.size hN m.extRegions.size 0 t1 c1.pc c1.frame.err
    (to m1 ws) (by omega) (by omega) (e1.trans (by decide)) ((g1.gpr _ (by decide)).trans hc)
  have m2 := m1.run c2 (by decide)
  obtain ⟨t3, c3, g3, _, e3⟩ := (Cur.start c2.pc c2.frame.err).step (j := j + 35)
    (stepSpec_addReg64Lsl _ (wordAddr base (j + 34)) xFrameTop xTmp3 xCallDepth 5#6 (by decide) (by decide) (by decide))
    ⟨c2.pc, to m2 wr 0 (by simp [foundWords])⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [x2, y2, g1.gpr _ (by decide), h3, shl5] at e3
  have m3 := m2.run c3 (by decide)
  have a3 : r (.GPR xTmp1) t3 = r (.GPR xTmp1) s := (g3.gpr _ (by decide)).trans (z2.trans ((g1.gpr _ (by decide)).trans h1))
  have n3 : r (.GPR xTmp2) t3 = r (.GPR xTmp2) s :=
    m3.gpr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k3 : r (.GPR xCallDepth) t3 = BitVec.ofNat 64 k := (g3.gpr _ (by decide)).trans x2
  obtain ⟨he, _⟩ := entry_of_mapped (C.keep m3.mem) hk
  have wr3 := to m3 wr
  have wc : HasWords base (j + 35) t3 (checkWords xFrameTop (14 + fastExtra writable) (12 + fastExtra writable)) := by
    intro i hi
    have hi' : i < 6 := hi
    have := wr3 (i + 1) (by simp [foundWords, checkWords]; omega)
    rw [show j + 34 + (i + 1) = j + 35 + i by omega] at this
    rw [this]
    match i, hi' with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
  have hx4 : fastExtra writable ≤ 4 := by cases writable <;> decide
  obtain ⟨k1, r1⟩ := c1.run
  obtain ⟨k2, r2⟩ := c2.run
  obtain ⟨k3', r3⟩ := c3.run
  have run3 := (r1.trans r2).trans r3
  rcases rangeCheck base (j + 35) (14 + fastExtra writable) (12 + fastExtra writable) xFrameTop (by decide) (by omega) (by omega)
      t3 c3.pc c3.frame.err wc (by rw [e3]; exact he.pair) with ⟨t4, c4⟩ | ⟨t4, c4, o4, q4⟩
  · obtain ⟨k4, r4⟩ := c4.run
    exact .inl (.after (run3.trans r4) (midsOut C (m3.run c4 (by decide)) ((c4.frame.gpr _ (by decide)).trans a3)
      (c4.pc.trans (by congr 1; omega))))
  rw [a3, n3] at q4
  rw [a3] at o4
  have cc4 : ConditionHolds Cond.cc t4 = !decide (InRegion (L.ext k).vmAddr (L.ext k).len (r (.GPR xTmp1) s) (r (.GPR xTmp2) s)) := by
    rw [IndexedWinGuard.condHolds_cc_eq_not_cs, q4]
  have m4 := m3.run c4 (by decide)
  have j4 := stepSpec_bcond defaultZoneMap (wordAddr base (j + 41)) Cond.cc (BitVec.ofNat 19 (10 + fastExtra writable))
  have f4 : fetch_inst (wordAddr base (j + 41)) t4 = some (encodeBcond Cond.cc (BitVec.ofNat 19 (10 + fastExtra writable))) :=
    to m4 wr 7 (by simp [foundWords, checkWords])
  by_cases hin : InRegion (L.ext k).vmAddr (L.ext k).len (r (.GPR xTmp1) s) (r (.GPR xTmp2) s)
  case neg =>
    obtain ⟨t5, c5, _⟩ := c4.step (j := j + 51 + fastExtra writable) j4 ⟨c4.pc, f4⟩ (fun u hu => by
      rw [hu, cc4, decide_eq_false hin]
      exact (branch19 base (j + 41) (10 + fastExtra writable) (by omega)).trans (by congr 1; omega))
    obtain ⟨k5, r5⟩ := c5.run
    exact .inl (.after (run3.trans r5) (midsOut C (m3.run c5 (by decide)) ((c5.frame.gpr _ (by decide)).trans a3) c5.pc))
  obtain ⟨t5, c5, g5, _⟩ := c4.step (j := j + 42) j4 ⟨c4.pc, f4⟩ (fun u hu => by
    rw [hu, cc4, decide_eq_true hin]; exact wordAddr_succ _ _)
  -- remember the index
  obtain ⟨p, hp, hpage⟩ := guess_page (r (.GPR xTmp1) s)
  obtain ⟨u1, d1, i1, _, v1⟩ := c5.step (j := j + 43)
    (stepSpec_ubfx64 _ (wordAddr base (j + 42)) xWin1 xTmp1 13 9 (by decide) (by decide) (by decide) (by decide) (by decide))
    ⟨c5.pc, to (m3.run c5 (by decide)) wr 8 (by simp [foundWords, checkWords])⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  obtain ⟨u2, d2, i2, _, v2⟩ := d1.step (j := j + 44)
    (stepSpec_addReg64Lsl _ (wordAddr base (j + 43)) xWin1 xCtx xWin1 2#6 (by decide) (by decide) (by decide))
    ⟨d1.pc, to (m3.run d1 (by decide)) wr 9 (by simp [foundWords, checkWords])⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have m5 := m3.run d2 (by decide)
  have x3 : r (.GPR xCtx) t3 = env.ctx :=
    (m3.gpr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans C.ctx
  rw [d1.frame.gpr xCtx (by decide), x3, v1, c5.frame.gpr xTmp1 (by decide), a3, hpage] at v2
  obtain ⟨t6, w6⟩ := str32 (rt := xCallDepth) (rn := xWin1) 70#12 (by decide) (by decide) d2.pc d2.frame.err
    (to m5 wr 10 (by simp [foundWords, checkWords]))
  have hcc := C.wf.ctx_canon
  have hcs := C.wf.ctx_stack
  unfold HostSpan.canonicalLa48 la48UserLimit HostEnv.ctxSpan at hcc
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  dsimp only at hcc hcs
  have hroom := C.room
  have ha : (r (.GPR xWin1) u2 + (BitVec.zeroExtend 64 70#12 <<< 2)).toNat = env.ctx.toNat + (4 * p + 0x118) := by
    rw [v2, show (BitVec.zeroExtend 64 70#12 <<< 2 : BitVec 64) = BitVec.ofNat 64 0x118 by decide, BitVec.add_assoc,
      ← BitVec.ofNat_add]
    exact C.wf.ctx_add (by omega)
  have mm6 : ∀ a : BitVec 64, ¬ Hint env.ctx a → t6.mem a = u2.mem a := fun a h => by
    unfold Hint at h
    rw [w6.mem]
    exact mem_write_other _ a _ u2 (by omega) (by omega)
  have n32 : (r (.GPR 31#5) s - 32#64).toNat = (r (.GPR 31#5) s).toNat - 32 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have n16 : (r (.GPR 31#5) s - 16#64).toNat = (r (.GPR 31#5) s).toNat - 16 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have m6 : Mids s t6 := by
    refine ⟨w6.err, w6.program.trans m5.program, (w6.gpr _).trans m5.sp,
      fun rn a1 a2 a3 a4 a5 a6 a7 => (w6.gpr rn).trans (m5.gpr rn a1 a2 a3 a4 a5 a6 a7), ?_, ?_,
      fun a h1 h2 => (mm6 a (C.ctx ▸ h2)).trans (m5.mem a h1 h2)⟩
    · refine (read_congr (by decide) (fun i hi => mm6 _ ?_)).trans m5.low
      unfold Hint; rw [add_toNat (by omega), n32]; omega
    · refine (read_congr (by decide) (fun i hi => mm6 _ ?_)).trans m5.high
      unfold Hint; rw [add_toNat (by omega), n16]; omega
  obtain ⟨t7, c7, g7, _, e7⟩ := (Cur.start w6.pc w6.err).step (j := j + 46)
    (stepSpec_movReg64 _ (wordAddr base (j + 45)) xCallDepth xFrameTop (by decide) (by decide))
    ⟨w6.pc, to m6 wr 11 (by simp [foundWords, checkWords])⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  obtain ⟨k5, r5⟩ := d2.run
  obtain ⟨k7, r7⟩ := c7.run
  have run7 := (run3.trans r5).trans (.succ w6.step r7)
  rcases atHit C (m6.run c7 (by decide)) c7.pc
      (by rw [g7.gpr _ (by decide), w6.gpr, d2.frame.gpr _ (by decide), a3]) hk
      (by rw [e7, w6.gpr, d2.frame.gpr _ (by decide), e3])
      (by rw [g7.gpr _ (by decide), w6.gpr, i2.gpr _ (by decide), i1.gpr _ (by decide), g5.gpr _ (by decide), o4]) hin with g | g
  · exact .inl (.after run7 g)
  · exact .inr (.after run7 g)

/-- **The guessed entry.** Its index comes from memory the caller does not control; it is used only
    when it is below the number of entries. -/
theorem atHint (C : FastCall ver env L m writable base j s) (h : Mids s u) (hpc : r .PC u = wordAddr base (j + 9))
    (h1 : r (.GPR xTmp1) u = r (.GPR xTmp1) s) (h3 : r (.GPR xTmp3) u = L.extPtr) (hn : m.extRegions.size ≠ 0)
    (hN : m.extRegions.size < 2 ^ 64) : FellThrough writable base j s u ∨ FastHit L m writable s u := by
  obtain ⟨-, wh, -, -, -, -, -, -⟩ := C.parts
  have wh : HasWords base (j + 9) u hintWords := fun k hk => fetch_prog h.program (wh k hk)
  have hm := C.keep h.mem
  have x0 : r (.GPR xCtx) u = env.ctx :=
    (h.gpr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans C.ctx
  have n0 : r (.GPR xTmp2) u = r (.GPR xTmp2) s :=
    h.gpr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have nsz : (BitVec.ofNat 64 m.extRegions.size).toNat = m.extRegions.size := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hN
  obtain ⟨v1, d1, _, _, _⟩ := (Cur.start hpc h.err).step (j := j + 10)
    (stepSpec_ubfx64 _ (wordAddr base (j + 9)) xCallDepth xTmp1 13 9 (by decide) (by decide) (by decide) (by decide) (by decide))
    ⟨hpc, wh 0 (by decide)⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  obtain ⟨v2, d2, _, _, _⟩ := d1.step (j := j + 11)
    (stepSpec_addReg64Lsl _ (wordAddr base (j + 10)) xCallDepth xCtx xCallDepth 2#6 (by decide) (by decide) (by decide))
    ⟨d1.pc, d1.fetch (wh 1 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  obtain ⟨t1, c1, g1, _, e1⟩ := d2.step (j := j + 12)
    (stepSpec_ldr32 _ (wordAddr base (j + 11)) xCallDepth xCallDepth 70#12 (by decide) (by decide))
    ⟨d2.pc, d2.fetch (wh 2 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  generalize hidx : read_mem_bytes 4 (r (.GPR xCallDepth) v2 + (BitVec.zeroExtend 64 70#12 <<< 2)) v2 = idx at e1
  obtain ⟨t2, c2, g2, _, e2⟩ := c1.step (j := j + 13)
    (stepSpec_ldr64 _ (wordAddr base (j + 12)) xFrameTop xCtx 34#12 (by decide) (by decide))
    ⟨c1.pc, c1.fetch (wh 3 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [c1.frame.gpr xCtx (by decide), x0, show (BitVec.zeroExtend 64 34#12 <<< 3 : BitVec 64) = BitVec.ofNat 64 0x110 by decide,
    read_congr (s := u) (by decide) (fun _ _ => congrFun c1.frame.mem_eq_of_pure _)] at e2
  have e2 : r (.GPR xFrameTop) t2 = BitVec.ofNat 64 m.extRegions.size := e2.trans hm.ext_count
  -- every way to the search
  have go : ∀ {mk : UInt32} {t : ArmState}, Cur base mk u (j + 23) t →
      ((mk &&& (regBit 16 ||| regBit 17 ||| regBit 19 ||| regBit 20 ||| flagsBit)) == mk) = true →
      r (.GPR xFrameTop) t = BitVec.ofNat 64 m.extRegions.size →
      FellThrough writable base j s u ∨ FastHit L m writable s u := by
    intro mk t c hk hc
    have c := c.widen hk
    obtain ⟨k, hk⟩ := c.run
    exact (atSearch C (h.run c (by decide)) c.pc ((c.frame.gpr _ (by decide)).trans h1)
      ((c.frame.gpr _ (by decide)).trans h3) hn hN hc).imp (.after hk) (.after hk)
  obtain ⟨t3, c3, g3, _, q3⟩ := c2.step (j := j + 14)
    (stepSpec_cmpReg64 _ (wordAddr base (j + 13)) xCallDepth xFrameTop (by decide) (by decide))
    ⟨c2.pc, c2.fetch (wh 4 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have z3 : ConditionHolds Cond.cs t3 = decide (m.extRegions.size ≤ idx.toNat) := by
    refine (q3 .ge (by decide)).trans ((uge _ _).trans ?_)
    rw [e2, nsz, g2.gpr _ (by decide), e1, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (by decide))]
  have j3 := stepSpec_bcond defaultZoneMap (wordAddr base (j + 14)) Cond.cs 9#19
  by_cases hi : m.extRegions.size ≤ idx.toNat
  · obtain ⟨t4, c4, g4, _⟩ := c3.step (j := j + 23) j3 ⟨c3.pc, c3.fetch (wh 5 (by decide))⟩ (fun u hu => by
      rw [hu, z3, decide_eq_true hi, ite_eq_left rfl]; exact branch19 base (j + 14) 9 (by decide))
    exact go c4 (by decide) ((g4.gpr _ (by decide)).trans ((g3.gpr _ (by decide)).trans e2))
  have hi : idx.toNat < m.extRegions.size := by omega
  obtain ⟨t4, c4, g4, _⟩ := c3.step (j := j + 15) j3 ⟨c3.pc, c3.fetch (wh 5 (by decide))⟩ (fun u hu => by
    rw [hu, z3, decide_eq_false (by omega), ite_eq_right (by decide)]; exact wordAddr_succ _ _)
  obtain ⟨t5, c5, g5, _, e5⟩ := c4.step (j := j + 16)
    (stepSpec_addReg64Lsl _ (wordAddr base (j + 15)) xCallDepth xTmp3 xCallDepth 5#6 (by decide) (by decide) (by decide))
    ⟨c4.pc, c4.fetch (wh 6 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have k4 : r (.GPR xCallDepth) t4 = BitVec.ofNat 64 idx.toNat := by
    rw [g4.gpr _ (by decide), g3.gpr _ (by decide), g2.gpr _ (by decide), e1]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [c4.frame.gpr xTmp3 (by decide), h3, k4, shl5] at e5
  have f5 : r (.GPR xFrameTop) t5 = BitVec.ofNat 64 m.extRegions.size := by
    rw [g5.gpr _ (by decide), g4.gpr _ (by decide), g3.gpr _ (by decide), e2]
  have m5 := h.run c5 (by decide)
  obtain ⟨he, _⟩ := entry_of_mapped (C.keep m5.mem) hi
  have wc : HasWords base (j + 16) t5 (checkWords xCallDepth 5 3) := by
    intro i hi
    have hi' : i < 6 := hi
    have := c5.fetch (wh (i + 7) (by simp [hintWords, checkWords]; omega))
    rw [show j + 9 + (i + 7) = j + 16 + i by omega] at this
    rw [this]
    match i, hi' with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
  have a5 : r (.GPR xTmp1) t5 = r (.GPR xTmp1) s := (c5.frame.gpr _ (by decide)).trans h1
  have n5 : r (.GPR xTmp2) t5 = r (.GPR xTmp2) s := (c5.frame.gpr _ (by decide)).trans n0
  rcases rangeCheck base (j + 16) 5 3 xCallDepth (by decide) rfl (by decide) t5 c5.pc c5.frame.err wc
      (by rw [e5]; exact he.pair) with ⟨t6, c6⟩ | ⟨t6, c6, o6, q6⟩
  · exact go (c5.widen (m' := regBit 16 ||| regBit 17 ||| regBit 19 ||| regBit 20 ||| flagsBit) (by decide)
      |>.then (c6.widen (by decide))) (by decide) ((c6.frame.gpr _ (by decide)).trans f5)
  rw [a5, n5] at q6
  rw [a5] at o6
  have c56 := (c5.widen (m' := regBit 16 ||| regBit 17 ||| regBit 19 ||| regBit 20 ||| flagsBit) (by decide)).then (c6.widen (by decide))
  have j6 := stepSpec_bcond defaultZoneMap (wordAddr base (j + 22)) Cond.cs 24#19
  by_cases hin : InRegion (L.ext idx.toNat).vmAddr (L.ext idx.toNat).len (r (.GPR xTmp1) s) (r (.GPR xTmp2) s)
  · obtain ⟨t7, c7, g7, _⟩ := c56.step (j := j + 46) j6 ⟨c56.pc, c56.fetch (wh 13 (by decide))⟩ (fun u hu => by
      rw [hu, q6, decide_eq_true hin, ite_eq_left rfl]; exact branch19 base (j + 22) 24 (by decide))
    obtain ⟨k7, r7⟩ := c7.run
    exact (atHit C (h.run c7 (by decide)) c7.pc ((c7.frame.gpr _ (by decide)).trans h1) hi
      ((g7.gpr _ (by decide)).trans ((c6.frame.gpr _ (by decide)).trans e5)) ((g7.gpr _ (by decide)).trans o6) hin).imp
      (.after r7) (.after r7)
  · obtain ⟨t7, c7, g7, _⟩ := c56.step (j := j + 23) j6 ⟨c56.pc, c56.fetch (wh 13 (by decide))⟩ (fun u hu => by
      rw [hu, q6, decide_eq_false hin, ite_eq_right (by decide)]; exact wordAddr_succ _ _)
    exact go c7 (by decide) ((g7.gpr _ (by decide)).trans ((c6.frame.gpr _ (by decide)).trans f5))

/-- **The fast path.** Called with a guest address in `xTmp1` and a width in `xTmp2`, it returns the host
    address inside an entry that holds the access, or it leaves for the helper behind it with every
    register but `xTmp3` as it was. -/
theorem fastPath (C : FastCall ver env L m writable base j s) (hpc : r .PC s = wordAddr base j)
    (herr : r .ERR s = .None) : FellThrough writable base j s s ∨ FastHit L m writable s s := by
  obtain ⟨w0, -, -, -, -, -, -, -⟩ := C.parts
  have hx4 : fastExtra writable ≤ 4 := by cases writable <;> decide
  have hlt := (r (.GPR 31#5) s).isLt
  have hroom := C.room
  have hN : m.extRegions.size < 2 ^ 64 := by
    have h := C.mapped.owned_canon _ .table
    unfold HostSpan.canonicalLa48 la48UserLimit at h
    dsimp only at h
    omega
  have hcs := C.wf.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  dsimp only at hcs
  -- both ways out before anything is pushed
  have out0 : ∀ {t : ArmState}, Cur base (regBit 15) s (j + 53 + fastExtra writable) t → FellThrough writable base j s s := by
    intro t c
    obtain ⟨k, hk⟩ := c.run
    refine ⟨k, t, hk, c.pc.trans (by congr 1; cases writable <;> rfl), c.frame.err, c.frame.prog, c.frame.gpr _ (by decide),
      fun rn _ n3 => c.frame.gpr rn (regBit_disj_of_ne (a := xTmp3) (b := rn) (Ne.symm n3)),
      fun a _ _ => congrFun c.frame.mem_eq_of_pure a⟩
  obtain ⟨t1, c1, g1, _, e1⟩ := (Cur.start hpc herr).step (j := j + 1)
    (stepSpec_ldr64 _ (wordAddr base j) xTmp3 xCtx 34#12 (by decide) (by decide))
    ⟨hpc, w0 0 (by simp [fastHead])⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [C.ctx, show (BitVec.zeroExtend 64 34#12 <<< 3 : BitVec 64) = BitVec.ofNat 64 0x110 by decide] at e1
  have e1 : r (.GPR xTmp3) t1 = BitVec.ofNat 64 m.extRegions.size := e1.trans C.mapped.ext_count
  have j1 := stepSpec_cbz64 defaultZoneMap (wordAddr base (j + 1)) xTmp3 (BitVec.ofNat 19 (52 + fastExtra writable)) (by decide)
  by_cases h0 : BitVec.ofNat 64 m.extRegions.size = 0#64
  · obtain ⟨t2, c2, _⟩ := c1.step (j := j + 53 + fastExtra writable) j1 ⟨c1.pc, c1.fetch (w0 1 (by simp [fastHead]))⟩
      (fun u hu => by
        rw [hu, e1, ite_eq_left h0]
        exact (branch19 base (j + 1) (52 + fastExtra writable) (by omega)).trans (by congr 1; omega))
    exact .inl (out0 (c2.widen (by decide)))
  have hn : m.extRegions.size ≠ 0 := fun h => h0 (by rw [h])
  obtain ⟨t2, c2, g2, _⟩ := c1.step (j := j + 2) j1 ⟨c1.pc, c1.fetch (w0 1 (by simp [fastHead]))⟩ (fun u hu => by
    rw [hu, e1, ite_eq_right h0]; exact wordAddr_succ _ _)
  obtain ⟨t3, c3, g3, _, e3⟩ := c2.step (j := j + 3)
    (stepSpec_ldr64 _ (wordAddr base (j + 2)) xTmp3 xCtx 33#12 (by decide) (by decide))
    ⟨c2.pc, c2.fetch (w0 2 (by simp [fastHead]))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [c2.frame.gpr xCtx (by decide), C.ctx, show (BitVec.zeroExtend 64 33#12 <<< 3 : BitVec 64) = BitVec.ofNat 64 0x108 by decide,
    read_congr (s := s) (by decide) (fun _ _ => congrFun c2.frame.mem_eq_of_pure _)] at e3
  have e3 : r (.GPR xTmp3) t3 = L.extPtr := e3.trans C.mapped.ext_ptr
  obtain ⟨t4, c4, g4, _⟩ := c3.step (j := j + 4)
    (stepSpec_cbz64 _ (wordAddr base (j + 3)) xTmp3 (BitVec.ofNat 19 (50 + fastExtra writable)) (by decide))
    ⟨c3.pc, c3.fetch (w0 3 (by simp [fastHead]))⟩ (fun u hu => by
      rw [hu, e3, ite_eq_right (show L.extPtr ≠ 0#64 from C.mapped.ext_ptr_ne hn)]; exact wordAddr_succ _ _)
  have m4 : t4.mem = s.mem := c4.frame.mem_eq_of_pure
  have sp4 : r (.GPR 31#5) t4 = r (.GPR 31#5) s := c4.frame.sp
  have n32 : (r (.GPR 31#5) s - 32#64).toNat = (r (.GPR 31#5) s).toNat - 32 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  -- `x19` and `x20`
  obtain ⟨t5, r5, p5, er5, pg5, sp5, o5, m5⟩ := stpPre (a := xCallDepth) (b := xFrameTop) (BitVec.ofInt 7 (-4)) (by decide) (by decide)
    (CheckSPAlignment_of_r_sp_eq sp4 C.align) c4.pc c4.frame.err (c4.fetch (w0 4 (by simp [fastHead])))
    (sp' := r (.GPR 31#5) s - 32#64) (by
      rw [sp4, show (BitVec.signExtend 64 (BitVec.ofInt 7 (-4)) <<< 3 : BitVec 64) = -32#64 by decide, ← BitVec.sub_eq_add_neg])
  rw [c4.frame.gpr xCallDepth (by decide), c4.frame.gpr xFrameTop (by decide)] at m5
  have l5 : Low s (r (.GPR xTmp1) s) t5 := by
    refine ⟨er5, pg5.trans c4.frame.prog, sp5, (o5 _ (by decide)).trans (c4.frame.gpr _ (by decide)), fun rn a1 a2 a3 a4 a5 =>
      (o5 rn a1).trans (c4.frame.gpr rn ?_), ?_, fun a h1 _ => ?_⟩
    · have h := regBit_disj_of_ne (a := xTmp3) (b := rn) (Ne.symm a3)
      exact mask_mono h (by decide)
    · exact (read_congr (by decide) (fun i _ => congrFun m5 _)).trans (read16_write16_same _ _ _ (by omega))
    · unfold Below at h1
      exact (congrFun m5 a).trans ((mem_write16_other _ _ _ _ (by omega) (by omega)).trans (congrFun m4 a))
  have w5 : HasWords base j t5 (fastHead (fastExtra writable)) := fun k hk => fetch_prog l5.program (w0 k hk)
  obtain ⟨k4, r4⟩ := c4.run
  have run5 := r4.trans (.succ r5 (.zero _))
  -- below the first entry?
  obtain ⟨t6, c6, g6, _, _⟩ := (Cur.start p5 er5).step (j := j + 6)
    (stepSpec_ldr64 _ (wordAddr base (j + 5)) xCallDepth xTmp3 0#12 (by decide) (by decide))
    ⟨p5, w5 5 (by simp [fastHead])⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  obtain ⟨t7, c7, g7, _, _⟩ := c6.step (j := j + 7)
    (stepSpec_cmpReg64 _ (wordAddr base (j + 6)) xTmp1 xCallDepth (by decide) (by decide))
    ⟨c6.pc, c6.fetch (w5 6 (by simp [fastHead]))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have low : ∀ {mk : UInt32} {t : ArmState} {i : Nat}, Cur base mk t5 i t → ((mk &&& (regBit 19 ||| flagsBit)) == mk) = true →
      Low s (r (.GPR xTmp1) s) t := by
    intro mk t i c hk
    have c := c.widen hk
    have hm : t.mem = t5.mem := c.frame.mem_eq_of_pure
    refine ⟨c.frame.err, c.frame.prog.trans l5.program, c.frame.sp.trans l5.sp, (c.frame.gpr _ (by decide)).trans l5.addr,
      fun rn a1 a2 a3 a4 a5 => (c.frame.gpr rn ?_).trans (l5.gpr rn a1 a2 a3 a4 a5),
      (read_congr (by decide) (fun i _ => congrFun hm _)).trans l5.low, fun a h1 h2 => (congrFun hm a).trans (l5.mem a h1 h2)⟩
    have key : ∀ f : Fin 32, BitVec.ofFin f ≠ 31#5 → BitVec.ofFin f ≠ xCallDepth → (((regBit 19 ||| flagsBit) &&& regBit f.val) == 0) = true := by decide
    exact key rn.toFin a1 a4
  have j7 := stepSpec_bcond defaultZoneMap (wordAddr base (j + 7)) Cond.cc (BitVec.ofNat 19 (45 + fastExtra writable))
  cases hc : ConditionHolds Cond.cc t7
  case true =>
    obtain ⟨t8, c8, _⟩ := c7.step (j := j + 52 + fastExtra writable) j7 ⟨c7.pc, c7.fetch (w5 7 (by simp [fastHead]))⟩ (fun u hu => by
      rw [hu, hc, ite_eq_left rfl]
      exact (branch19 base (j + 7) (45 + fastExtra writable) (by omega)).trans (by congr 1; omega))
    obtain ⟨k8, r8⟩ := c8.run
    exact .inl (.after (run5.trans r8) (lowOut C (low c8 (by decide)) c8.pc))
  obtain ⟨t8, c8, g8, _⟩ := c7.step (j := j + 8) j7 ⟨c7.pc, c7.fetch (w5 7 (by simp [fastHead]))⟩ (fun u hu => by
    rw [hu, hc, ite_eq_right (by decide)]; exact wordAddr_succ _ _)
  have l8 := low c8 (by decide)
  -- `x16` and `x17`
  have al8 : CheckSPAlignment t8 := aligned_sub s C.align t8 (-2) (l8.sp.trans (sub32 _))
  obtain ⟨t9, w9⟩ := stpsp (a := xWin0) (b := xWin1) 2#7 (by decide) (by decide) al8 c8.pc l8.err
    (c8.fetch (w5 8 (by simp [fastHead])))
  have n16 : (r (.GPR 31#5) s - 16#64).toNat = (r (.GPR 31#5) s).toNat - 16 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have at16 : r (.GPR 31#5) t8 + (BitVec.signExtend 64 2#7 <<< 3) = r (.GPR 31#5) s - 16#64 := by
    rw [l8.sp, show (BitVec.signExtend 64 2#7 <<< 3 : BitVec 64) = 16#64 by decide]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have m9 := w9.mem
  rw [at16, l8.gpr xWin0 (by decide) (by decide) (by decide) (by decide) (by decide),
    l8.gpr xWin1 (by decide) (by decide) (by decide) (by decide) (by decide)] at m9
  have mid : Mids s t9 := by
    refine ⟨w9.err, w9.program.trans l8.program, (w9.gpr _).trans l8.sp, fun rn a1 a2 a3 _ _ a6 a7 =>
      (w9.gpr rn).trans (l8.gpr rn a1 a2 a3 a6 a7), ?_, ?_, fun a h1 h2 => ?_⟩
    · refine (read_congr (by decide) (fun i hi => (congrFun m9 _).trans (mem_write16_other _ _ _ _ (by omega) ?_))).trans l8.low
      rw [add_toNat (by omega)]; omega
    · exact (read_congr (by decide) (fun i _ => congrFun m9 _)).trans (read16_write16_same _ _ _ (by omega))
    · refine (congrFun m9 a).trans ((mem_write16_other _ _ _ _ (by omega) ?_).trans (l8.mem a h1 h2))
      unfold Below at h1; omega
  obtain ⟨k8, r8⟩ := c8.run
  have run9 := (run5.trans r8).trans (.succ w9.step (.zero _))
  have x9 : r (.GPR xTmp3) t9 = L.extPtr := by
    rw [w9.gpr, c8.frame.gpr _ (by decide), o5 _ (by decide), g4.gpr _ (by simp), e3]
  exact (atHint C mid w9.pc ((w9.gpr _).trans l8.addr) x9 hn hN).imp (.after run9) (.after run9)

end

#trjitt_verify_axioms fastWords_emitted
#trjitt_verify_axioms rangeCheck
#trjitt_verify_axioms search
#trjitt_verify_axioms atHit
#trjitt_verify_axioms atSearch
#trjitt_verify_axioms atHint
#trjitt_verify_axioms fastPath

end Trjitt.Backend.Arm64SlowMem
