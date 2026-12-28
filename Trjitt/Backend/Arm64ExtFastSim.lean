import Trjitt.Backend.Arm64OpSimAlu
import Trjitt.Backend.Arm64StoreRestore
import Trjitt.Backend.Arm64StoreCow

/-!
# The fast path in front of the ARM64 lookup helpers

The driver puts `emitArm64ExtFast` in front of both region lookup helpers. It resolves an access that
lies inside one ext region: first with the entry the guess table names for the page (`tryPath`), then by
binary search (`lookPath`). A store whose guessed entry holds it but calls the host goes on to the search,
since entries may overlap. Everything else falls through into the helper.

`fastPath` runs it for every table. A hit names an entry that holds the access, and for a store one
that is writable and not copy-on-write. Whatever the search reads it ends inside the table, so a hit is
sound even for an arbitrary guess. Starting with the entire nonempty sorted table, the search selects
the last start at or below the address, or index zero if all starts exceed it. A partial interval
needs both bounds in `search` for that conclusion. The range check still decides whether the entry
covers the access. `fastPath` claims no completeness.
-/

namespace Trjitt.Backend.Arm64SlowMem
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.X64HostOracle (HostLayout)
open Trjitt.Backend.Arm64ColdStepper (emitArm64ExtSearch emitArm64ExtFast emitArm64GuessTry measureArm64ExtSearchWords measureArm64GuessTryWords measureArm64ExtFastWords)

/-! ## The words -/

/-- The words a permission check takes. The store form has two, of the guessed entry and of the found one. -/
def fastExtra (writable : Bool) : Nat := if writable then 4 else 0

/-- Leave for the helper without a table; save two registers; leave below the first entry. -/
def fastHead (x : Nat) : List (BitVec 32) :=
  [encodeLdr64 xTmp3 xCtx 34#12, encodeCbz64 xTmp3 (BitVec.ofNat 19 (63 + x)),
   encodeLdr64 xTmp3 xCtx 33#12, encodeCbz64 xTmp3 (BitVec.ofNat 19 (61 + x)),
   encodeStp64Pre xCallDepth xFrameTop 31#5 (BitVec.ofInt 7 (-4)),
   encodeLdr64 xCallDepth xTmp3 0#12, encodeCmpReg64 xTmp1 xCallDepth,
   encodeBcond Cond.cc (BitVec.ofNat 19 (56 + x)), encodeStp64Signed xWin0 xWin1 31#5 2#7]

/-- Load an entry's bounds and compare them with the access. -/
def checkWords (rn : BitVec 5) (d1 d2 : Nat) : List (BitVec 32) :=
  [encodeLdp64Signed xWin0 xWin1 rn 0#7, encodeSubsReg64 xWin0 xTmp1 xWin0,
   encodeBcond Cond.cc (BitVec.ofNat 19 d1), encodeSubsReg64 xWin1 xWin1 xWin0,
   encodeBcond Cond.cc (BitVec.ofNat 19 d2), encodeCmpReg64 xWin1 xTmp2]

/-- The secondary guessed entry (`row1 = word >> 16` at `+0x11A`), rotating `(row0, row1) -> (row1, row0)` on hit. -/
def hintWords (writable : Bool) : List (BitVec 32) :=
  [encodeUbfx64 xCallDepth xTmp1 13 9, encodeAddReg64 xCallDepth xCtx xCallDepth 0#2 2#6,
   encodeLdrh xCallDepth xCallDepth 141#12, encodeLdr64 xFrameTop xCtx 34#12, encodeCmpReg64 xCallDepth xFrameTop,
   encodeBcond Cond.cs (BitVec.ofNat 19 (16 + fastExtra writable)), encodeAddReg64 xCallDepth xTmp3 xCallDepth 0#2 5#6] ++
  (checkWords xCallDepth (12 + fastExtra writable) (10 + fastExtra writable) ++ (if writable then
    [encodeBcond Cond.cc 12#19, encodeLdr32 xWin1 xCallDepth 6#12, encodeUbfx64 xWin1 xWin1 0 2,
     Arm64Emit.encodeCmpImm64 xWin1 1#12, encodeBcond Cond.ne 8#19,
     encodeUbfx64 xWin1 xTmp1 13 9, encodeAddReg64 xWin1 xCtx xWin1 0#2 2#6,
     encodeLdr32 xTmp3 xWin1 70#12, encodeLsrImm64 xFrameTop xTmp3 16#6,
     encodeAddReg64 xTmp3 xFrameTop xTmp3 0#2 16#6, encodeStr32 xTmp3 xWin1 70#12,
     encodeB 32#26]
    else
    [encodeBcond Cond.cc 8#19,
     encodeUbfx64 xWin1 xTmp1 13 9, encodeAddReg64 xWin1 xCtx xWin1 0#2 2#6,
     encodeLdr32 xTmp3 xWin1 70#12, encodeLsrImm64 xFrameTop xTmp3 16#6,
     encodeAddReg64 xTmp3 xFrameTop xTmp3 0#2 16#6, encodeStr32 xTmp3 xWin1 70#12,
     encodeB 28#26]))

/-- One round of the binary search. -/
def searchLoop : List (BitVec 32) :=
  [Arm64Emit.encodeCmpImm64 xFrameTop 1#12, encodeBcond Cond.ls 9#19, encodeLsrImm64 xWin0 xFrameTop 1#6,
   encodeAddReg64 xWin1 xCallDepth xWin0, encodeSubReg64 xFrameTop xFrameTop xWin0,
   encodeAddReg64 xWin0 xTmp3 xWin1 0#2 5#6, encodeLdr64 xWin0 xWin0 0#12, encodeCmpReg64 xTmp1 xWin0,
   encodeCsel64 xCallDepth xWin1 xCallDepth Cond.cs, encodeB (BitVec.ofInt 26 (-9))]

/-- The entry the search ends at; a hit `< 65536` shifts `old_row0` into `row1` and writes `(old_row0 << 16) | found`. -/
def foundWords (x : Nat) : List (BitVec 32) :=
  encodeAddReg64 xFrameTop xTmp3 xCallDepth 0#2 5#6 :: (checkWords xFrameTop (18 + x) (16 + x) ++
    [encodeBcond Cond.cc (BitVec.ofNat 19 (14 + x)),
     encodeLsrImm64 xTmp3 xCallDepth 16#6, encodeCbnz64 xTmp3 6#19,
     encodeUbfx64 xWin1 xTmp1 13 9, encodeAddReg64 xWin1 xCtx xWin1 0#2 2#6,
     encodeLdr32 xTmp3 xWin1 70#12, encodeAddReg64 xTmp3 xCallDepth xTmp3 0#2 16#6,
     encodeStr32 xTmp3 xWin1 70#12, encodeMovReg64 xCallDepth xFrameTop])

/-- A store wants a writable entry with no pending copy. -/
def flagWords : List (BitVec 32) :=
  [encodeLdr32 xWin1 xCallDepth 6#12, encodeUbfx64 xWin1 xWin1 0 2, Arm64Emit.encodeCmpImm64 xWin1 1#12,
   encodeBcond Cond.ne 6#19]

def hitWords : List (BitVec 32) :=
  [encodeLdr64 xWin1 xCallDepth 2#12, encodeAddReg64 xTmp1 xWin1 xWin0, encodeLdp64Signed xWin0 xWin1 31#5 2#7,
   encodeLdp64Post xCallDepth xFrameTop 31#5 4#7, encodeRet 30#5]

def outWords : List (BitVec 32) :=
  [encodeLdp64Signed xWin0 xWin1 31#5 2#7, encodeLdp64Post xCallDepth xFrameTop 31#5 4#7]

/-- `emitArm64ExtSearch`. -/
def lookWords (writable : Bool) : List (BitVec 32) :=
  fastHead (2 * fastExtra writable) ++ (hintWords writable ++ ([encodeMovz64 xCallDepth 0#16 0#2] ++ (searchLoop ++
    (foundWords (fastExtra writable) ++ ((if writable then flagWords else []) ++ (hitWords ++ outWords))))))

theorem lookWords_length (writable : Bool) : (lookWords writable).length = measureArm64ExtSearchWords writable := by
  cases writable <;> decide

/-- They are the words the emitter writes. -/
theorem lookWords_emitted (b : CodeBuf) (writable : Bool) :
    b.emitArm64Words (lookWords writable) = emitArm64ExtSearch b writable := by
  cases writable <;> rfl

/-! ## Memory -/

/-- The guess table behind the context, where the index a search found is kept. -/
def Hint (ctx a : BitVec 64) : Prop := ctx.toNat + 0x118 ≤ a.toNat ∧ a.toNat < ctx.toNat + 0x918

/-- Memory after the fast path: nothing changed but the 32 bytes below `sp` and the guess table. -/
def Quieted (ctx sp : BitVec 64) (s t : ArmState) : Prop :=
  ∀ a, ¬ Below sp a → ¬ Hint ctx a → t.mem a = s.mem a

variable {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem}

theorem mapped_quieted {P : HostLayout → GuestMem → Prop} {s t : ArmState} (hm : GuestMapped ver env L m s P) (hwf : EnvWf env) {sp : BitVec 64}
    (room : env.stack.base.toNat + 32 ≤ sp.toNat ∧ sp.toNat ≤ env.stack.base.toNat + env.stack.len)
    (h : Quieted env.ctx sp s t) : GuestMapped ver env L m t P := by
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
theorem entry_of_mapped {P : HostLayout → GuestMem → Prop} {s : ArmState} (hm : GuestMapped ver env L m s P) {i : Nat} (hi : i < L.count) :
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

/-- Even for arbitrary reads, the machine selects an index inside the initial nonempty
    interval. With sorted keys in memory, the global `EndsAt` conclusion also needs a valid
    left candidate (or index zero) and every discarded suffix start above the query. -/
theorem search_interval (base : BitVec 64) (i N : Nat) (hN : N < 2 ^ 64) :
    ∀ (size lo : Nat) (u : ArmState), r .PC u = wordAddr base i → r .ERR u = .None →
      HasWords base i u searchLoop → 1 ≤ size → lo + size ≤ N →
      r (.GPR xCallDepth) u = BitVec.ofNat 64 lo → r (.GPR xFrameTop) u = BitVec.ofNat 64 size →
      ∃ t k, Cur base fastMask u (i + 10) t ∧ lo ≤ k ∧ k < lo + size ∧ r (.GPR xCallDepth) t = BitVec.ofNat 64 k ∧
        r (.GPR xTmp3) t = r (.GPR xTmp3) u ∧ r (.GPR xTmp1) t = r (.GPR xTmp1) u ∧
        ∀ key, Keys u (r (.GPR xTmp3) u) N key → (lo = 0 ∨ (key lo).toNat ≤ (r (.GPR xTmp1) u).toNat) →
          (∀ j, lo + size ≤ j → j < N → (r (.GPR xTmp1) u).toNat < (key j).toNat) → EndsAt key N (r (.GPR xTmp1) u) k := by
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
      exact ⟨s2, lo, c2.widen (by decide), Nat.le_refl _, by omega, (c2.frame.gpr _ (by decide)).trans hlo,
        c2.frame.gpr _ (by decide), c2.frame.gpr _ (by decide),
        fun key _ e1 e2 => ⟨by omega, e1, fun j h3 h4 => e2 j (by omega) h4⟩⟩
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
    obtain ⟨s6, c6, g6, _, e6⟩ := c5.step (j := i + 6)
      (stepSpec_addReg64Lsl _ (wordAddr base (i + 5)) xWin0 xTmp3 xWin1 5#6 (by decide) (by decide) (by decide))
      ⟨c5.pc, c5.fetch (hw 5 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    rw [c5.frame.gpr xTmp3 (by decide), g5.gpr xWin1 (by decide), e4, shl5] at e6
    obtain ⟨s7, c7, g7, _, e7⟩ := c6.step (j := i + 7)
      (stepSpec_ldr64 _ (wordAddr base (i + 6)) xWin0 xWin0 0#12 (by decide) (by decide))
      ⟨c6.pc, c6.fetch (hw 6 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    rw [e6, show (BitVec.zeroExtend 64 0#12 <<< 3 : BitVec 64) = 0#64 by decide, BitVec.add_zero] at e7
    obtain ⟨s8, c8, g8, _, q8⟩ := c7.step (j := i + 8)
      (stepSpec_cmpReg64 _ (wordAddr base (i + 7)) xTmp1 xWin0 (by decide) (by decide))
      ⟨c7.pc, c7.fetch (hw 7 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    obtain ⟨s9, c9, g9, _, e9⟩ := c8.step (j := i + 9)
      (stepSpec_csel64 _ (wordAddr base (i + 8)) xCallDepth xWin1 xCallDepth Cond.cs (by decide) (by decide) (by decide))
      ⟨c8.pc, c8.fetch (hw 8 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    have k8 := g5.trans (g6.trans (g7.trans g8))
    have z8 : ∀ key, Keys u (r (.GPR xTmp3) u) N key →
        ConditionHolds Cond.cs s8 = decide ((key (lo + size / 2)).toNat ≤ (r (.GPR xTmp1) u).toNat) := fun key hk => by
      have h := q8 .ge (by decide)
      rw [e7, (hk.keep c6.frame.mem_eq_of_pure).at_ _ (by omega), c7.frame.gpr xTmp1 (by decide)] at h
      exact h
    rw [k8.gpr xWin1 (by decide), e4, c8.frame.gpr xCallDepth (by decide), hlo] at e9
    obtain ⟨s10, c10, g10, _⟩ := c9.step (j := i) (stepSpec_b _ (wordAddr base (i + 9)) _)
      ⟨c9.pc, c9.fetch (hw 9 (by decide))⟩ (fun u hu => by
        rw [hu]
        have h := Arm64CoreSpecs.wordAddr_add_imm26 base (i + 9) i (by omega) (by omega)
        rwa [show ((i : Nat) : Int) - ((i + 9 : Nat) : Int) = -9 by omega] at h)
    have c10' : Cur base fastMask u i s10 := c10.widen (by decide)
    have next : ∃ lo', lo ≤ lo' ∧ lo' ≤ lo + size / 2 ∧ r (.GPR xCallDepth) s10 = BitVec.ofNat 64 lo' ∧
        ∀ key, Keys u (r (.GPR xTmp3) u) N key →
          (if (key (lo + size / 2)).toNat ≤ (r (.GPR xTmp1) u).toNat then lo + size / 2 else lo) = lo' := by
      rw [g10.gpr _ (by decide), e9]
      cases hc : ConditionHolds Cond.cs s8
      · exact ⟨lo, by omega, by omega, rfl, fun key hk => ite_eq_right (of_decide_eq_false ((z8 key hk).symm.trans hc))⟩
      · exact ⟨lo + size / 2, by omega, by omega, rfl, fun key hk => ite_eq_left (of_decide_eq_true ((z8 key hk).symm.trans hc))⟩
    obtain ⟨lo', left, right, hlo', hkey⟩ := next
    have a10 : r (.GPR xTmp1) s10 = r (.GPR xTmp1) u := c10.frame.gpr _ (by decide)
    have b10 : r (.GPR xTmp3) s10 = r (.GPR xTmp3) u := c10.frame.gpr _ (by decide)
    obtain ⟨t, k, ct, kl, kr, h19, h15, h13, hend⟩ := ih (size - size / 2) (by omega) lo' s10 c10.pc c10.frame.err (hw.keep c10)
      (by omega) (by omega) hlo' (by
        rw [g10.gpr _ (by decide), g9.gpr _ (by decide), g8.gpr _ (by decide), g7.gpr _ (by decide), g6.gpr _ (by decide)]
        exact rest)
    refine ⟨t, k, c10'.then ct, by omega, by omega, h19, h15.trans b10, h13.trans a10, fun key hk e1 e2 => ?_⟩
    obtain ⟨-, n2, n3⟩ := halve hk.mono (by omega) hle e1 e2
    rw [hkey key hk] at n2 n3
    rw [a10, b10] at hend
    exact hend key (hk.keep c10.frame.mem_eq_of_pure) n2 n3

/-- The returned index is in the table regardless of the keys. For `EndsAt`, supply
    `Keys`, either `lo = 0` or a start at `lo` no greater than the query, and strict
    exclusion of every index from `lo + size` to `N - 1`. For the full table the bounds
    are automatic. If the query precedes every key, `EndsAt` selects index zero. -/
theorem search (base : BitVec 64) (i N : Nat) (hN : N < 2 ^ 64) :
    ∀ (size lo : Nat) (u : ArmState), r .PC u = wordAddr base i → r .ERR u = .None →
      HasWords base i u searchLoop → 1 ≤ size → lo + size ≤ N →
      r (.GPR xCallDepth) u = BitVec.ofNat 64 lo → r (.GPR xFrameTop) u = BitVec.ofNat 64 size →
      ∃ t k, Cur base fastMask u (i + 10) t ∧ k < N ∧ r (.GPR xCallDepth) t = BitVec.ofNat 64 k ∧
        r (.GPR xTmp3) t = r (.GPR xTmp3) u ∧ r (.GPR xTmp1) t = r (.GPR xTmp1) u ∧
        ∀ key, Keys u (r (.GPR xTmp3) u) N key → (lo = 0 ∨ (key lo).toNat ≤ (r (.GPR xTmp1) u).toNat) →
          (∀ j, lo + size ≤ j → j < N → (r (.GPR xTmp1) u).toNat < (key j).toNat) → EndsAt key N (r (.GPR xTmp1) u) k := by
  intro size lo u pc err words pos fits low len
  obtain ⟨t, k, run, _, upper, idx, tab, query, ends⟩ :=
    search_interval base i N hN size lo u pc err words pos fits low len
  exact ⟨t, k, run, Nat.lt_of_lt_of_le upper fits, idx, tab, query, ends⟩

/-! ## The fast path -/

/-- A call of the fast path at word `j`, entered at `s`. -/
structure LookCall (ver : Version) (env : HostEnv) (L : HostLayout) (m : GuestMem) (writable : Bool)
    (base : BitVec 64) (j : Nat) (s : ArmState) (P : HostLayout → GuestMem → Prop := by table_policy) : Prop where
  words  : HasWords base j s (lookWords writable)
  align  : CheckSPAlignment s
  mapped : GuestMapped ver env L m s P
  wf     : EnvWf env
  ctx    : r (.GPR xCtx) s = env.ctx
  room   : env.stack.base.toNat + 32 ≤ (r (.GPR 31#5) s).toNat ∧
             (r (.GPR 31#5) s).toNat ≤ env.stack.base.toNat + env.stack.len

/-- The host has fallen through to the helper behind the fast path, as if it had been called itself. -/
def LookedOn (writable : Bool) (base : BitVec 64) (j : Nat) (s u : ArmState) : Prop :=
  ∃ k t, StepN arm64HostMachine k u t ∧ r .PC t = wordAddr base (j + measureArm64ExtSearchWords writable) ∧
    Popped s (r (.GPR xTmp1) s) t

/-- The host has returned with the address of the access inside entry `i`. -/
def FastHit (L : HostLayout) (m : GuestMem) (writable : Bool) (s u : ArmState) : Prop :=
  ∃ k t i, StepN arm64HostMachine k u t ∧ r .PC t = r (.GPR 30#5) s ∧ i < L.count ∧
    InRegion (L.ext i).vmAddr (L.ext i).len (r (.GPR xTmp1) s) (r (.GPR xTmp2) s) ∧
    (writable = true → (L.ext i).flags &&& 3 = 1) ∧
    Popped s ((L.ext i).hostPtr + (r (.GPR xTmp1) s - (L.ext i).vmAddr)) t

theorem LookedOn.after {writable : Bool} {base : BitVec 64} {j k : Nat} {s u v : ArmState}
    (h : StepN arm64HostMachine k u v) (g : LookedOn writable base j s v) : LookedOn writable base j s u := by
  obtain ⟨k', t, hk, rest⟩ := g; exact ⟨_, t, h.trans hk, rest⟩

theorem FastHit.after {writable : Bool} {k : Nat} {s u v : ArmState} (h : StepN arm64HostMachine k u v)
    (g : FastHit L m writable s v) : FastHit L m writable s u := by
  obtain ⟨k', t, i, hk, rest⟩ := g; exact ⟨_, t, i, h.trans hk, rest⟩

section
variable {writable : Bool} {base : BitVec 64} {j : Nat} {s u : ArmState}

theorem LookCall.parts {P : HostLayout → GuestMem → Prop} (C : LookCall ver env L m writable base j s P) :
    HasWords base j s (fastHead (2 * fastExtra writable)) ∧ HasWords base (j + 9) s (hintWords writable) ∧
    HasWords base (j + fastExtra writable + 30) s [encodeMovz64 xCallDepth 0#16 0#2] ∧
    HasWords base (j + fastExtra writable + 31) s searchLoop ∧
    HasWords base (j + fastExtra writable + 41) s (foundWords (fastExtra writable)) ∧
    HasWords base (j + fastExtra writable + 57) s (if writable then flagWords else []) ∧
    HasWords base (j + fastExtra writable + 57 + fastExtra writable) s hitWords ∧
    HasWords base (j + fastExtra writable + 62 + fastExtra writable) s outWords := by
  obtain ⟨w0, hw⟩ := C.words.append
  obtain ⟨w1, hw⟩ := hw.append
  obtain ⟨w2, hw⟩ := hw.append
  obtain ⟨w3, hw⟩ := hw.append
  obtain ⟨w4, hw⟩ := hw.append
  obtain ⟨w5, hw⟩ := hw.append
  obtain ⟨w6, w7⟩ := hw.append
  cases writable
  · exact ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩
  · exact ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩

theorem LookCall.keep {P : HostLayout → GuestMem → Prop} (C : LookCall ver env L m writable base j s P) (h : Quieted (r (.GPR xCtx) s) (r (.GPR 31#5) s) s u) :
    GuestMapped ver env L m u P := mapped_quieted C.mapped C.wf C.room (C.ctx ▸ h)

/-- From the pop of `x19` and `x20`. -/
theorem lowOut {P : HostLayout → GuestMem → Prop} (C : LookCall ver env L m writable base j s P) (h : Low s (r (.GPR xTmp1) s) u)
    (hpc : r .PC u = wordAddr base (j + fastExtra writable + 63 + fastExtra writable)) : LookedOn writable base j s u := by
  obtain ⟨-, -, -, -, -, -, -, w⟩ := C.parts
  obtain ⟨t, st, p, hp⟩ := h.pop hpc C.align
    (by have := w 1 (by decide); rwa [show j + fastExtra writable + 62 + fastExtra writable + 1 = j + fastExtra writable + 63 + fastExtra writable by omega] at this)
  refine ⟨1, t, .succ st (.zero _), p.trans ?_, hp⟩
  congr 1
  cases writable <;> rfl

/-- From the first pop. -/
theorem midsOut {P : HostLayout → GuestMem → Prop} (C : LookCall ver env L m writable base j s P) (h : Mids s u) (h1 : r (.GPR xTmp1) u = r (.GPR xTmp1) s)
    (hpc : r .PC u = wordAddr base (j + fastExtra writable + 62 + fastExtra writable)) : LookedOn writable base j s u := by
  obtain ⟨-, -, -, -, -, -, -, w⟩ := C.parts
  obtain ⟨t, st, p, hl⟩ := h.window hpc C.align (w 0 (by decide))
  rw [h1] at hl
  exact .after st (lowOut C hl (p.trans (by congr 1; omega)))

/-- **The permission check** of an entry: the condition is `eq` where a store needs no call. -/
theorem flagTest (base : BitVec 64) (i : Nat) (u : ArmState) (hpc : r .PC u = wordAddr base i) (herr : r .ERR u = .None)
    (w0 : fetch_inst (wordAddr base i) u = some (encodeLdr32 xWin1 xCallDepth 6#12))
    (w1 : fetch_inst (wordAddr base (i + 1)) u = some (encodeUbfx64 xWin1 xWin1 0 2))
    (w2 : fetch_inst (wordAddr base (i + 2)) u = some (Arm64Emit.encodeCmpImm64 xWin1 1#12)) {fl : BitVec 32}
    (hfl : read_mem_bytes 4 (r (.GPR xCallDepth) u + 24#64) u = fl) :
    ∃ t, Cur base (regBit 17 ||| flagsBit) u (i + 3) t ∧ ConditionHolds Cond.eq t = decide (fl &&& 3 = 1) ∧
      ConditionHolds Cond.ne t = !decide (fl &&& 3 = 1) := by
  obtain ⟨t1, c1, g1, _, e1⟩ := (Cur.start hpc herr).step (j := i + 1)
    (stepSpec_ldr32 _ (wordAddr base i) xWin1 xCallDepth 6#12 (by decide) (by decide))
    ⟨hpc, w0⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [show (BitVec.zeroExtend 64 6#12 <<< 2 : BitVec 64) = 24#64 by decide, hfl] at e1
  obtain ⟨t2, c2, g2, _, e2⟩ := c1.step (j := i + 2)
    (stepSpec_ubfx64 _ (wordAddr base (i + 1)) xWin1 xWin1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide))
    ⟨c1.pc, c1.fetch w1⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [e1] at e2
  obtain ⟨t3, c3, g3, _, q3⟩ := c2.step (j := i + 3)
    (stepSpec_cmpImm64 _ (wordAddr base (i + 2)) xWin1 1#12)
    ⟨c2.pc, c2.fetch w2⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have bits : UInt64.ofBitVec (r (.GPR xWin1) t2) = UInt64.ofBitVec (BitVec.zeroExtend 64 1#12) ↔ fl &&& 3 = 1 := by
    rw [e2]
    exact ⟨fun h => (ubfx_low _ 1 (by decide)).mp (congrArg UInt64.toBitVec h),
      fun h => congrArg UInt64.ofBitVec ((ubfx_low _ 1 (by decide)).mpr h)⟩
  refine ⟨t3, c3.widen (by decide), (q3 .eq (by decide)).trans ?_, (q3 .ne (by decide)).trans ?_⟩
  · rw [Bool.eq_iff_iff]
    simp only [evalJcc64, beq_iff_eq, decide_eq_true_eq]
    exact bits
  · rw [Bool.eq_iff_iff]
    simp only [evalJcc64, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    exact not_congr bits

/-- **An entry that serves the access**: its address in `x19`, the offset in `x16`. -/
theorem atTake {P : HostLayout → GuestMem → Prop} (C : LookCall ver env L m writable base j s P) (h : Mids s u)
    (hpc : r .PC u = wordAddr base (j + fastExtra writable + 57 + fastExtra writable))
    {i : Nat} (hi : i < L.count)
    (hx : r (.GPR xCallDepth) u = L.extPtr + BitVec.ofNat 64 (32 * i))
    (ho : r (.GPR xWin0) u = r (.GPR xTmp1) s - (L.ext i).vmAddr)
    (hin : InRegion (L.ext i).vmAddr (L.ext i).len (r (.GPR xTmp1) s) (r (.GPR xTmp2) s))
    (hf : writable = true → (L.ext i).flags &&& 3 = 1) : FastHit L m writable s u := by
  obtain ⟨-, -, -, -, -, -, wh, -⟩ := C.parts
  obtain ⟨he, -⟩ := entry_of_mapped (C.keep h.mem) hi
  have wh : HasWords base (j + fastExtra writable + 57 + fastExtra writable) u hitWords := fun k hk => fetch_prog h.program (wh k hk)
  obtain ⟨t1, c1, g1, _, e1⟩ := (Cur.start hpc h.err).step (j := j + fastExtra writable + 57 + fastExtra writable + 1)
    (stepSpec_ldr64 _ (wordAddr base (j + fastExtra writable + 57 + fastExtra writable)) xWin1 xCallDepth 2#12 (by decide) (by decide))
    ⟨hpc, wh 0 (by decide)⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [hx, show (BitVec.zeroExtend 64 2#12 <<< 3 : BitVec 64) = 16#64 by decide, he.host] at e1
  obtain ⟨t2, c2, g2, _, e2⟩ := c1.step (j := j + fastExtra writable + 57 + fastExtra writable + 2)
    (stepSpec_addReg64 _ (wordAddr base (j + fastExtra writable + 57 + fastExtra writable + 1)) xTmp1 xWin1 xWin0 (by decide) (by decide) (by decide))
    ⟨c1.pc, c1.fetch (wh 1 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [e1, c1.frame.gpr xWin0 (by decide), ho] at e2
  have h2 := h.run c2 (by decide)
  obtain ⟨k2, r2⟩ := c2.run
  obtain ⟨t3, r3, p3, l3⟩ := h2.window c2.pc C.align (fetch_prog h.program.symm (wh 2 (by decide)))
  rw [e2] at l3
  obtain ⟨t4, r4, p4, l4⟩ := l3.pop p3 C.align (fetch_prog h.program.symm (wh 3 (by decide)))
  obtain ⟨f5, p5⟩ := (stepSpec_ret defaultZoneMap (wordAddr base (j + fastExtra writable + 57 + fastExtra writable + 2 + 1 + 1)) 30#5).sound t4 l4.err
    ⟨p4, fetch_prog (l4.program.trans h.program.symm) (wh 4 (by decide))⟩
  have r5 := stepN_arm64HostMachine_of_runSteps 1 t4
  generalize runSteps stepi_arm64_ext 1 t4 = t5 at f5 p5 r5
  refine ⟨_, t5, i, ((r2.trans r3).trans (.succ r4 (.zero _))).trans r5, p5.trans (l4.gpr _ (by decide) (by decide)), hi,
    hin, hf, f5.err, f5.prog.trans l4.program, (f5.gpr _ (by simp)).trans l4.addr,
    fun rn n1 n2 => (f5.gpr rn (by simp)).trans (l4.gpr rn n1 n2),
    fun a h1 h2 => (congrFun f5.mem_eq_of_pure a).trans (l4.mem a h1 h2)⟩

/-- **An entry that holds the access**: its address in `x19`, the offset in `x16`. -/
theorem atHit {P : HostLayout → GuestMem → Prop} (C : LookCall ver env L m writable base j s P) (h : Mids s u) (hpc : r .PC u = wordAddr base (j + fastExtra writable + 57))
    (h1 : r (.GPR xTmp1) u = r (.GPR xTmp1) s) {i : Nat} (hi : i < L.count)
    (hx : r (.GPR xCallDepth) u = L.extPtr + BitVec.ofNat 64 (32 * i))
    (ho : r (.GPR xWin0) u = r (.GPR xTmp1) s - (L.ext i).vmAddr)
    (hin : InRegion (L.ext i).vmAddr (L.ext i).len (r (.GPR xTmp1) s) (r (.GPR xTmp2) s)) :
    LookedOn writable base j s u ∨ FastHit L m writable s u := by
  obtain ⟨-, -, -, -, -, wf, -, -⟩ := C.parts
  obtain ⟨he, hfl⟩ := entry_of_mapped (C.keep h.mem) hi
  -- the permission check of a store
  have flags : (∃ t, Cur base (regBit 17 ||| flagsBit) u (j + fastExtra writable + 62 + fastExtra writable) t) ∨
      ((writable = true → (L.ext i).flags &&& 3 = 1) ∧
        ∃ t, Cur base (regBit 17 ||| flagsBit) u (j + fastExtra writable + 57 + fastExtra writable) t) := by
    cases writable
    · exact .inr ⟨fun h => absurd h (by decide), u, (Cur.start hpc h.err).widen (by decide)⟩
    simp only [↓reduceIte] at wf
    have wf : HasWords base (j + fastExtra true + 57) u flagWords := fun k hk => fetch_prog h.program (wf k hk)
    obtain ⟨t3, c3, -, z3⟩ := flagTest base (j + fastExtra true + 57) u hpc h.err (wf 0 (by decide)) (wf 1 (by decide)) (wf 2 (by decide))
      (fl := (L.ext i).flags) (by rw [hx]; exact hfl)
    have j3 := stepSpec_bcond defaultZoneMap (wordAddr base (j + fastExtra true + 60)) Cond.ne 6#19
    by_cases hf : (L.ext i).flags &&& 3 = 1
    · obtain ⟨t4, c4, _⟩ := c3.step (j := j + fastExtra true + 61) j3 ⟨c3.pc, c3.fetch (wf 3 (by decide))⟩ (fun u hu => by
        rw [hu, z3, decide_eq_true hf]; exact wordAddr_succ _ _)
      exact .inr ⟨fun _ => hf, t4, c4.widen (by decide)⟩
    · obtain ⟨t4, c4, _⟩ := c3.step (j := j + fastExtra true + 66) j3 ⟨c3.pc, c3.fetch (wf 3 (by decide))⟩ (fun u hu => by
        rw [hu, z3, decide_eq_false hf]; exact branch19 base (j + fastExtra true + 60) 6 (by decide))
      exact .inl ⟨t4, c4.widen (by decide)⟩
  rcases flags with ⟨t, c⟩ | ⟨hf, t, c⟩
  · obtain ⟨k, hk⟩ := c.run
    exact .inl (.after hk (midsOut C (h.run c (by decide)) ((c.frame.gpr _ (by decide)).trans h1) c.pc))
  · obtain ⟨k, hk⟩ := c.run
    exact .inr (.after hk (atTake C (h.run c (by decide)) c.pc hi ((c.frame.gpr _ (by decide)).trans hx)
      ((c.frame.gpr _ (by decide)).trans ho) hin hf))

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

/-- **The binary search**, and the check of the entry it ends at. -/
theorem atSearch {P : HostLayout → GuestMem → Prop} (C : LookCall ver env L m writable base j s P) (h : Mids s u) (hpc : r .PC u = wordAddr base (j + fastExtra writable + 30))
    (h1 : r (.GPR xTmp1) u = r (.GPR xTmp1) s) (h3 : r (.GPR xTmp3) u = L.extPtr) (hn : L.count ≠ 0)
    (hN : L.count < 2 ^ 64) (hc : r (.GPR xFrameTop) u = BitVec.ofNat 64 L.count) :
    LookedOn writable base j s u ∨ FastHit L m writable s u := by
  obtain ⟨-, -, wz, ws, wr, -, -, -⟩ := C.parts
  have to : ∀ {i : Nat} {ws : List (BitVec 32)} {t : ArmState}, Mids s t → HasWords base i s ws → HasWords base i t ws :=
    fun h hw k hk => fetch_prog h.program (hw k hk)
  obtain ⟨t1, c1, g1, _, e1⟩ := (Cur.start hpc h.err).step (j := j + fastExtra writable + 31)
    (stepSpec_movz64 _ (wordAddr base (j + fastExtra writable + 30)) xCallDepth 0#16 0#2 (by decide))
    ⟨hpc, to h wz 0 (by decide)⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have m1 := h.run c1 (by decide)
  obtain ⟨t2, k, c2, hk, x2, y2, z2, _⟩ := search base (j + fastExtra writable + 31) L.count hN L.count 0 t1 c1.pc c1.frame.err
    (to m1 ws) (by omega) (by omega) (e1.trans (by decide)) ((g1.gpr _ (by decide)).trans hc)
  have m2 := m1.run c2 (by decide)
  obtain ⟨t3, c3, g3, _, e3⟩ := (Cur.start c2.pc c2.frame.err).step (j := j + fastExtra writable + 42)
    (stepSpec_addReg64Lsl _ (wordAddr base (j + fastExtra writable + 41)) xFrameTop xTmp3 xCallDepth 5#6 (by decide) (by decide) (by decide))
    ⟨c2.pc, to m2 wr 0 (by simp [foundWords])⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [x2, y2, g1.gpr _ (by decide), h3, shl5] at e3
  have m3 := m2.run c3 (by decide)
  have a3 : r (.GPR xTmp1) t3 = r (.GPR xTmp1) s := (g3.gpr _ (by decide)).trans (z2.trans ((g1.gpr _ (by decide)).trans h1))
  have n3 : r (.GPR xTmp2) t3 = r (.GPR xTmp2) s :=
    m3.gpr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k3 : r (.GPR xCallDepth) t3 = BitVec.ofNat 64 k := (g3.gpr _ (by decide)).trans x2
  obtain ⟨he, _⟩ := entry_of_mapped (C.keep m3.mem) hk
  have wr3 := to m3 wr
  have wc : HasWords base (j + fastExtra writable + 42) t3 (checkWords xFrameTop (18 + fastExtra writable) (16 + fastExtra writable)) := by
    intro i hi
    have hi' : i < 6 := hi
    have := wr3 (i + 1) (by simp [foundWords, checkWords]; omega)
    rw [show j + fastExtra writable + 41 + (i + 1) = j + fastExtra writable + 42 + i by omega] at this
    rw [this]
    match i, hi' with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
  have hx4 : fastExtra writable ≤ 4 := by cases writable <;> decide
  obtain ⟨k1, r1⟩ := c1.run
  obtain ⟨k2, r2⟩ := c2.run
  obtain ⟨k3', r3⟩ := c3.run
  have run3 := (r1.trans r2).trans r3
  rcases rangeCheck base (j + fastExtra writable + 42) (18 + fastExtra writable) (16 + fastExtra writable) xFrameTop (by decide) (by omega) (by omega)
      t3 c3.pc c3.frame.err wc (by rw [e3]; exact he.pair) with ⟨t4, c4⟩ | ⟨t4, c4, o4, q4⟩
  · obtain ⟨k4, r4⟩ := c4.run
    exact .inl (.after (run3.trans r4) (midsOut C (m3.run c4 (by decide)) ((c4.frame.gpr _ (by decide)).trans a3)
      (c4.pc.trans (by congr 1; omega))))
  rw [a3, n3] at q4
  rw [a3] at o4
  have cc4 : ConditionHolds Cond.cc t4 = !decide (InRegion (L.ext k).vmAddr (L.ext k).len (r (.GPR xTmp1) s) (r (.GPR xTmp2) s)) := by
    rw [IndexedWinGuard.condHolds_cc_eq_not_cs, q4]
  have m4 := m3.run c4 (by decide)
  have j4 := stepSpec_bcond defaultZoneMap (wordAddr base (j + fastExtra writable + 48)) Cond.cc (BitVec.ofNat 19 (14 + fastExtra writable))
  have f4 : fetch_inst (wordAddr base (j + fastExtra writable + 48)) t4 = some (encodeBcond Cond.cc (BitVec.ofNat 19 (14 + fastExtra writable))) :=
    to m4 wr 7 (by simp [foundWords, checkWords])
  by_cases hin : InRegion (L.ext k).vmAddr (L.ext k).len (r (.GPR xTmp1) s) (r (.GPR xTmp2) s)
  case neg =>
    obtain ⟨t5, c5, _⟩ := c4.step (j := j + fastExtra writable + 62 + fastExtra writable) j4 ⟨c4.pc, f4⟩ (fun u hu => by
      rw [hu, cc4, decide_eq_false hin]
      exact (branch19 base (j + fastExtra writable + 48) (14 + fastExtra writable) (by omega)).trans (by congr 1; omega))
    obtain ⟨k5, r5⟩ := c5.run
    exact .inl (.after (run3.trans r5) (midsOut C (m3.run c5 (by decide)) ((c5.frame.gpr _ (by decide)).trans a3) c5.pc))
  obtain ⟨t5, c5, g5, _⟩ := c4.step (j := j + fastExtra writable + 49) j4 ⟨c4.pc, f4⟩ (fun u hu => by
    rw [hu, cc4, decide_eq_true hin]; exact wordAddr_succ _ _)
  -- shift `old_row0` into `row1` and write `(old_row0 << 16) | k` when `k < 65536`
  have lsr16 : Arm64StepSpec stepi_arm64_ext defaultZoneMap 1 (regBit xTmp3.toNat) 0
      (fun s => r .PC s = wordAddr base (j + fastExtra writable + 49) ∧ fetch_inst (wordAddr base (j + fastExtra writable + 49)) s =
        some (encodeLsrImm64 xTmp3 xCallDepth 16#6))
      (fun s s' => r .PC s' = wordAddr base (j + fastExtra writable + 49) + 4#64 ∧ r (.GPR xTmp3) s' = r (.GPR xCallDepth) s >>> 16) :=
    Arm64StepSpec.of_single fun s he ⟨hp, hf⟩ => Arm64OpSimAlu.word_lsrImm64 16#6 (by decide) (by decide) _ s he hp hf
  obtain ⟨u0, d0, i0, _, v0⟩ := c5.step (j := j + fastExtra writable + 50) lsr16
    ⟨c5.pc, to (m3.run c5 (by decide)) wr 8 (by simp [foundWords, checkWords])⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have j43 := stepSpec_cbnz64 defaultZoneMap (wordAddr base (j + fastExtra writable + 50)) xTmp3 6#19 (by decide)
  have afterWrite : ∃ k6 t6, StepN arm64HostMachine k6 t3 t6 ∧ Mids s t6 ∧
      r .PC t6 = wordAddr base (j + fastExtra writable + 56) ∧
      r (.GPR xTmp1) t6 = r (.GPR xTmp1) s ∧
      r (.GPR xFrameTop) t6 = L.extPtr + BitVec.ofNat 64 (32 * k) ∧
      r (.GPR xWin0) t6 = r (.GPR xTmp1) s - (L.ext k).vmAddr := by
    by_cases hk16 : r (.GPR xTmp3) u0 = 0#64
    · obtain ⟨u0', d0', i0', _⟩ := d0.step (j := j + fastExtra writable + 51) j43
        ⟨d0.pc, to (m3.run d0 (by decide)) wr 9 (by simp [foundWords, checkWords])⟩
        (fun u hu => by rw [hu, ite_eq_right (fun h => h hk16)]; exact wordAddr_succ _ _)
      obtain ⟨p, hp, hpage⟩ := guess_page (r (.GPR xTmp1) s)
      obtain ⟨u1, d1, i1, _, v1⟩ := d0'.step (j := j + fastExtra writable + 52)
        (stepSpec_ubfx64 _ (wordAddr base (j + fastExtra writable + 51)) xWin1 xTmp1 13 9 (by decide) (by decide) (by decide) (by decide) (by decide))
        ⟨d0'.pc, to (m3.run d0' (by decide)) wr 10 (by simp [foundWords, checkWords])⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
      obtain ⟨u2, d2, i2, _, v2⟩ := d1.step (j := j + fastExtra writable + 53)
        (stepSpec_addReg64Lsl _ (wordAddr base (j + fastExtra writable + 52)) xWin1 xCtx xWin1 2#6 (by decide) (by decide) (by decide))
        ⟨d1.pc, to (m3.run d1 (by decide)) wr 11 (by simp [foundWords, checkWords])⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
      have x3 : r (.GPR xCtx) t3 = env.ctx :=
        (m3.gpr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans C.ctx
      rw [d1.frame.gpr xCtx (by decide), x3, v1, d0'.frame.gpr xTmp1 (by decide), a3, hpage] at v2
      obtain ⟨u3, d3, i3, _, _⟩ := d2.step (j := j + fastExtra writable + 54)
        (stepSpec_ldr32 _ (wordAddr base (j + fastExtra writable + 53)) xTmp3 xWin1 70#12 (by decide) (by decide))
        ⟨d2.pc, to (m3.run d2 (by decide)) wr 12 (by simp [foundWords, checkWords])⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
      obtain ⟨u4, d4, i4, _, _⟩ := d3.step (j := j + fastExtra writable + 55)
        (stepSpec_addReg64Lsl _ (wordAddr base (j + fastExtra writable + 54)) xTmp3 xCallDepth xTmp3 16#6 (by decide) (by decide) (by decide))
        ⟨d3.pc, to (m3.run d3 (by decide)) wr 13 (by simp [foundWords, checkWords])⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
      have m5 := m3.run d4 (by decide)
      obtain ⟨t6, w6⟩ := str32 (rt := xTmp3) (rn := xWin1) 70#12 (by decide) (by decide) d4.pc d4.frame.err
        (to m5 wr 14 (by simp [foundWords, checkWords]))
      have hcc := C.wf.ctx_canon
      have hcs := C.wf.ctx_stack
      unfold HostSpan.canonicalLa48 la48UserLimit HostEnv.ctxSpan at hcc
      unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
      dsimp only at hcc hcs
      have hroom := C.room
      have w1_u4 : r (.GPR xWin1) u4 = env.ctx + BitVec.ofNat 64 (4 * p) := by
        rw [i4.gpr _ (by decide), i3.gpr _ (by decide), v2]
      have ha : (r (.GPR xWin1) u4 + (BitVec.zeroExtend 64 70#12 <<< 2)).toNat = env.ctx.toNat + (4 * p + 0x118) := by
        rw [w1_u4, show (BitVec.zeroExtend 64 70#12 <<< 2 : BitVec 64) = BitVec.ofNat 64 0x118 by decide, BitVec.add_assoc,
          ← BitVec.ofNat_add]
        exact C.wf.ctx_add (by omega)
      have mm6 : ∀ a : BitVec 64, ¬ Hint env.ctx a → t6.mem a = u4.mem a := fun a h => by
        unfold Hint at h
        rw [w6.mem]
        exact mem_write_other _ a _ u4 (by omega) (by omega)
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
      obtain ⟨kd4, rd4⟩ := d4.run
      exact ⟨_, t6, rd4.trans (.succ w6.step (.zero _)), m6, w6.pc,
        by rw [w6.gpr, d4.frame.gpr _ (by decide), a3],
        by rw [w6.gpr, d4.frame.gpr _ (by decide), e3],
        by rw [w6.gpr, i4.gpr _ (by decide), i3.gpr _ (by decide), i2.gpr _ (by decide),
               i1.gpr _ (by decide), i0'.gpr _ (by decide), i0.gpr _ (by decide), g5.gpr _ (by decide), o4]⟩
    · obtain ⟨t6, d6, i6, _⟩ := d0.step (j := j + fastExtra writable + 56) j43
        ⟨d0.pc, to (m3.run d0 (by decide)) wr 9 (by simp [foundWords, checkWords])⟩
        (fun u hu => by
          rw [hu, ite_eq_left hk16]
          exact branch19 base (j + fastExtra writable + 50) 6 (by decide))
      obtain ⟨kd6, rd6⟩ := d6.run
      exact ⟨kd6, t6, rd6, m3.run d6 (by decide), d6.pc,
        (d6.frame.gpr _ (by decide)).trans a3,
        (d6.frame.gpr _ (by decide)).trans e3,
        by rw [i6.gpr _ (by decide), i0.gpr _ (by decide), g5.gpr _ (by decide), o4]⟩
  obtain ⟨k6, t6, r6, m6, pc6, a6, ft6, o6⟩ := afterWrite
  obtain ⟨t7, c7, g7, _, e7⟩ := (Cur.start pc6 m6.err).step (j := j + fastExtra writable + 57)
    (stepSpec_movReg64 _ (wordAddr base (j + fastExtra writable + 56)) xCallDepth xFrameTop (by decide) (by decide))
    ⟨pc6, to m6 wr 15 (by simp [foundWords, checkWords])⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  obtain ⟨k7, r7⟩ := c7.run
  have run7 := (run3.trans r6).trans r7
  rcases atHit C (m6.run c7 (by decide)) c7.pc
      ((g7.gpr _ (by decide)).trans a6) hk
      (e7.trans ft6)
      ((g7.gpr _ (by decide)).trans o6) hin with g | g
  · exact .inl (.after run7 g)
  · exact .inr (.after run7 g)

/-- **The guessed entry.** Its index comes from memory the caller does not control; it is used only
    when it is below the number of entries. On hit, rotates `(row0, row1) -> (row1, row0)` in
    `region_guess[page]` before branching to `hitWords`. -/
theorem atHint {P : HostLayout → GuestMem → Prop} (C : LookCall ver env L m writable base j s P) (h : Mids s u) (hpc : r .PC u = wordAddr base (j + 9))
    (h1 : r (.GPR xTmp1) u = r (.GPR xTmp1) s) (h3 : r (.GPR xTmp3) u = L.extPtr) (hn : L.count ≠ 0)
    (hN : L.count < 2 ^ 64) : LookedOn writable base j s u ∨ FastHit L m writable s u := by
  obtain ⟨-, whs, -, -, -, -, -, -⟩ := C.parts
  have wh : HasWords base (j + 9) u (hintWords writable) := fun k hk => fetch_prog h.program (whs k hk)
  have hx4 : fastExtra writable ≤ 4 := by cases writable <;> decide
  have hl : ∀ {k}, k < 13 → k < (hintWords writable).length := fun h => by
    cases writable <;> simp [hintWords, checkWords] <;> omega
  have hm := C.keep h.mem
  have x0 : r (.GPR xCtx) u = env.ctx :=
    (h.gpr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans C.ctx
  have n0 : r (.GPR xTmp2) u = r (.GPR xTmp2) s :=
    h.gpr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have nsz : (BitVec.ofNat 64 L.count).toNat = L.count := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hN
  obtain ⟨v1, d1, _, _, _⟩ := (Cur.start hpc h.err).step (j := j + 10)
    (stepSpec_ubfx64 _ (wordAddr base (j + 9)) xCallDepth xTmp1 13 9 (by decide) (by decide) (by decide) (by decide) (by decide))
    ⟨hpc, wh 0 (hl (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  obtain ⟨v2, d2, _, _, _⟩ := d1.step (j := j + 11)
    (stepSpec_addReg64Lsl _ (wordAddr base (j + 10)) xCallDepth xCtx xCallDepth 2#6 (by decide) (by decide) (by decide))
    ⟨d1.pc, d1.fetch (wh 1 (hl (by decide)))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  obtain ⟨t1, c1, g1, _, e1⟩ := d2.step (j := j + 12)
    (stepSpec_loadWidth _ (wordAddr base (j + 11)) .b2 xCallDepth xCallDepth 141#12 (by decide) (by decide))
    ⟨d2.pc, d2.fetch (wh 2 (hl (by decide)))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have e1 : r (.GPR xCallDepth) t1 =
      BitVec.setWidth 64 (read_mem_bytes 2 (r (.GPR xCallDepth) v2 + (BitVec.zeroExtend 64 141#12 <<< 1)) v2) := e1
  generalize hidx : read_mem_bytes 2 (r (.GPR xCallDepth) v2 + (BitVec.zeroExtend 64 141#12 <<< 1)) v2 = idx at e1
  obtain ⟨t2, c2, g2, _, e2⟩ := c1.step (j := j + 13)
    (stepSpec_ldr64 _ (wordAddr base (j + 12)) xFrameTop xCtx 34#12 (by decide) (by decide))
    ⟨c1.pc, c1.fetch (wh 3 (hl (by decide)))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [c1.frame.gpr xCtx (by decide), x0, show (BitVec.zeroExtend 64 34#12 <<< 3 : BitVec 64) = BitVec.ofNat 64 0x110 by decide,
    read_congr (s := u) (by decide) (fun _ _ => congrFun c1.frame.mem_eq_of_pure _)] at e2
  have e2 : r (.GPR xFrameTop) t2 = BitVec.ofNat 64 L.count := e2.trans hm.ext_count
  -- every way to the search
  have go : ∀ {mk : UInt32} {t : ArmState}, Cur base mk u (j + fastExtra writable + 30) t →
      ((mk &&& (regBit 16 ||| regBit 17 ||| regBit 19 ||| regBit 20 ||| flagsBit)) == mk) = true →
      r (.GPR xFrameTop) t = BitVec.ofNat 64 L.count →
      LookedOn writable base j s u ∨ FastHit L m writable s u := by
    intro mk t c hk hc
    have c := c.widen hk
    obtain ⟨k, hk⟩ := c.run
    exact (atSearch C (h.run c (by decide)) c.pc ((c.frame.gpr _ (by decide)).trans h1)
      ((c.frame.gpr _ (by decide)).trans h3) hn hN hc).imp (.after hk) (.after hk)
  obtain ⟨t3, c3, g3, _, q3⟩ := c2.step (j := j + 14)
    (stepSpec_cmpReg64 _ (wordAddr base (j + 13)) xCallDepth xFrameTop (by decide) (by decide))
    ⟨c2.pc, c2.fetch (wh 4 (hl (by decide)))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have z3 : ConditionHolds Cond.cs t3 = decide (L.count ≤ idx.toNat) := by
    refine (q3 .ge (by decide)).trans ((uge _ _).trans ?_)
    rw [e2, nsz, g2.gpr _ (by decide), e1, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (by decide))]
  have j3 := stepSpec_bcond defaultZoneMap (wordAddr base (j + 14)) Cond.cs (BitVec.ofNat 19 (16 + fastExtra writable))
  by_cases hi : L.count ≤ idx.toNat
  · obtain ⟨t4, c4, g4, _⟩ := c3.step (j := j + fastExtra writable + 30) j3 ⟨c3.pc, c3.fetch (wh 5 (hl (by decide)))⟩ (fun u hu => by
      rw [hu, z3, decide_eq_true hi, ite_eq_left rfl]; exact (branch19 base (j + 14) (16 + fastExtra writable) (by omega)).trans (by congr 1; omega))
    exact go c4 (by decide) ((g4.gpr _ (by decide)).trans ((g3.gpr _ (by decide)).trans e2))
  have hi : idx.toNat < L.count := by omega
  obtain ⟨t4, c4, g4, _⟩ := c3.step (j := j + 15) j3 ⟨c3.pc, c3.fetch (wh 5 (hl (by decide)))⟩ (fun u hu => by
    rw [hu, z3, decide_eq_false (by omega), ite_eq_right (by decide)]; exact wordAddr_succ _ _)
  obtain ⟨t5, c5, g5, _, e5⟩ := c4.step (j := j + 16)
    (stepSpec_addReg64Lsl _ (wordAddr base (j + 15)) xCallDepth xTmp3 xCallDepth 5#6 (by decide) (by decide) (by decide))
    ⟨c4.pc, c4.fetch (wh 6 (hl (by decide)))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have k4 : r (.GPR xCallDepth) t4 = BitVec.ofNat 64 idx.toNat := by
    rw [g4.gpr _ (by decide), g3.gpr _ (by decide), g2.gpr _ (by decide), e1]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [c4.frame.gpr xTmp3 (by decide), h3, k4, shl5] at e5
  have f5 : r (.GPR xFrameTop) t5 = BitVec.ofNat 64 L.count := by
    rw [g5.gpr _ (by decide), g4.gpr _ (by decide), g3.gpr _ (by decide), e2]
  have m5 := h.run c5 (by decide)
  obtain ⟨he, _⟩ := entry_of_mapped (C.keep m5.mem) hi
  have wc : HasWords base (j + 16) t5 (checkWords xCallDepth (12 + fastExtra writable) (10 + fastExtra writable)) := by
    intro i hi
    have hi' : i < 6 := hi
    have := c5.fetch (wh (i + 7) (hl (by omega)))
    rw [show j + 9 + (i + 7) = j + 16 + i by omega] at this
    rw [this]
    match i, hi' with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
  have a5 : r (.GPR xTmp1) t5 = r (.GPR xTmp1) s := (c5.frame.gpr _ (by decide)).trans h1
  have n5 : r (.GPR xTmp2) t5 = r (.GPR xTmp2) s := (c5.frame.gpr _ (by decide)).trans n0
  rcases rangeCheck base (j + 16) (12 + fastExtra writable) (10 + fastExtra writable) xCallDepth (by decide) (by omega) (by omega) t5 c5.pc c5.frame.err wc
      (by rw [e5]; exact he.pair) with ⟨t6, c6⟩ | ⟨t6, c6, o6, q6⟩
  · have c6 : Cur base _ t5 (j + fastExtra writable + 30) t6 := ⟨c6.pc.trans (by congr 1; omega), c6.frame, c6.run⟩
    exact go (c5.widen (m' := regBit 16 ||| regBit 17 ||| regBit 19 ||| regBit 20 ||| flagsBit) (by decide)
      |>.then (c6.widen (by decide))) (by decide) ((c6.frame.gpr _ (by decide)).trans f5)
  rw [a5, n5] at q6
  rw [a5] at o6
  have c56 := (c5.widen (m' := regBit 16 ||| regBit 17 ||| regBit 19 ||| regBit 20 ||| flagsBit) (by decide)).then (c6.widen (by decide))
  have x6 : r (.GPR xCallDepth) t6 = L.extPtr + BitVec.ofNat 64 (32 * idx.toNat) := (c6.frame.gpr _ (by decide)).trans e5
  have f6 : r (.GPR xFrameTop) t6 = BitVec.ofNat 64 L.count := (c6.frame.gpr _ (by decide)).trans f5
  -- rotate `(row0, row1) -> (row1, row0)` in `region_guess[page]` and branch to `hitWords`
  have wrot : ∀ i (hi' : i < 7),
      fetch_inst (wordAddr base (j + 23 + fastExtra writable + i)) s =
        some ([encodeUbfx64 xWin1 xTmp1 13 9,
               encodeAddReg64 xWin1 xCtx xWin1 0#2 2#6,
               encodeLdr32 xTmp3 xWin1 70#12,
               encodeLsrImm64 xFrameTop xTmp3 16#6,
               encodeAddReg64 xTmp3 xFrameTop xTmp3 0#2 16#6,
               encodeStr32 xTmp3 xWin1 70#12,
               encodeB (BitVec.ofInt 26 (Int.ofNat (28 + fastExtra writable)))][i]'hi') := by
    intro i hi'
    have := whs (14 + fastExtra writable + i) (by cases writable <;> simp [hintWords, checkWords, fastExtra] <;> omega)
    rw [show j + 9 + (14 + fastExtra writable + i) = j + 23 + fastExtra writable + i by omega] at this
    rw [this]
    cases writable <;> (match i, hi' with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl)
  have rotHit : ∀ {t0 : ArmState}, Mids s t0 →
      r .PC t0 = wordAddr base (j + 23 + fastExtra writable) →
      r (.GPR xTmp1) t0 = r (.GPR xTmp1) s →
      r (.GPR xCallDepth) t0 = L.extPtr + BitVec.ofNat 64 (32 * idx.toNat) →
      r (.GPR xWin0) t0 = r (.GPR xTmp1) s - (L.ext idx.toNat).vmAddr →
      InRegion (L.ext idx.toNat).vmAddr (L.ext idx.toNat).len (r (.GPR xTmp1) s) (r (.GPR xTmp2) s) →
      (writable = true → (L.ext idx.toNat).flags &&& 3 = 1) →
      FastHit L m writable s t0 := by
    intro t0 m0 hpc0 ha0 hx0 ho0 hin hf
    obtain ⟨p, hp, hpage⟩ := guess_page (r (.GPR xTmp1) s)
    obtain ⟨r1, d1, _, _, v1⟩ := (Cur.start hpc0 m0.err).step (j := j + 23 + fastExtra writable + 1)
      (stepSpec_ubfx64 _ (wordAddr base (j + 23 + fastExtra writable)) xWin1 xTmp1 13 9
        (by decide) (by decide) (by decide) (by decide) (by decide))
      ⟨hpc0, fetch_prog m0.program (wrot 0 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    obtain ⟨r2, d2, _, _, v2⟩ := d1.step (j := j + 23 + fastExtra writable + 2)
      (stepSpec_addReg64Lsl _ (wordAddr base (j + 23 + fastExtra writable + 1)) xWin1 xCtx xWin1 2#6
        (by decide) (by decide) (by decide))
      ⟨d1.pc, d1.fetch (fetch_prog m0.program (wrot 1 (by decide)))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    have xctx0 : r (.GPR xCtx) t0 = env.ctx :=
      (m0.gpr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans C.ctx
    rw [d1.frame.gpr xCtx (by decide), xctx0, v1, ha0, hpage] at v2
    obtain ⟨r3, d3, i3, _, _⟩ := d2.step (j := j + 23 + fastExtra writable + 3)
      (stepSpec_ldr32 _ (wordAddr base (j + 23 + fastExtra writable + 2)) xTmp3 xWin1 70#12
        (by decide) (by decide))
      ⟨d2.pc, d2.fetch (fetch_prog m0.program (wrot 2 (by decide)))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    have lsrRot : Arm64StepSpec stepi_arm64_ext defaultZoneMap 1 (regBit xFrameTop.toNat) 0
        (fun s => r .PC s = wordAddr base (j + 23 + fastExtra writable + 3) ∧
          fetch_inst (wordAddr base (j + 23 + fastExtra writable + 3)) s =
            some (encodeLsrImm64 xFrameTop xTmp3 16#6))
        (fun s s' => r .PC s' = wordAddr base (j + 23 + fastExtra writable + 3) + 4#64 ∧
          r (.GPR xFrameTop) s' = r (.GPR xTmp3) s >>> 16) :=
      Arm64StepSpec.of_single fun s he ⟨hp, hf⟩ =>
        Arm64OpSimAlu.word_lsrImm64 16#6 (by decide) (by decide) _ s he hp hf
    obtain ⟨r4, d4, i4, _, _⟩ := d3.step (j := j + 23 + fastExtra writable + 4) lsrRot
      ⟨d3.pc, d3.fetch (fetch_prog m0.program (wrot 3 (by decide)))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    obtain ⟨r5, d5, i5, _, _⟩ := d4.step (j := j + 23 + fastExtra writable + 5)
      (stepSpec_addReg64Lsl _ (wordAddr base (j + 23 + fastExtra writable + 4)) xTmp3 xFrameTop xTmp3 16#6
        (by decide) (by decide) (by decide))
      ⟨d4.pc, d4.fetch (fetch_prog m0.program (wrot 4 (by decide)))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    have m5' := m0.run d5 (by decide)
    obtain ⟨r6, w6⟩ := str32 (rt := xTmp3) (rn := xWin1) 70#12 (by decide) (by decide) d5.pc d5.frame.err
      (fetch_prog m5'.program (wrot 5 (by decide)))
    have hcc := C.wf.ctx_canon
    have hcs := C.wf.ctx_stack
    unfold HostSpan.canonicalLa48 la48UserLimit HostEnv.ctxSpan at hcc
    unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
    dsimp only at hcc hcs
    have hroom := C.room
    have w1_r5 : r (.GPR xWin1) r5 = env.ctx + BitVec.ofNat 64 (4 * p) := by
      rw [i5.gpr _ (by decide), i4.gpr _ (by decide), i3.gpr _ (by decide), v2]
    have ha : (r (.GPR xWin1) r5 + (BitVec.zeroExtend 64 70#12 <<< 2)).toNat = env.ctx.toNat + (4 * p + 0x118) := by
      rw [w1_r5, show (BitVec.zeroExtend 64 70#12 <<< 2 : BitVec 64) = BitVec.ofNat 64 0x118 by decide,
        BitVec.add_assoc, ← BitVec.ofNat_add]
      exact C.wf.ctx_add (by omega)
    have mm6 : ∀ a : BitVec 64, ¬ Hint env.ctx a → r6.mem a = r5.mem a := fun a h => by
      unfold Hint at h
      rw [w6.mem]
      exact mem_write_other _ a _ r5 (by omega) (by omega)
    have n32 : (r (.GPR 31#5) s - 32#64).toNat = (r (.GPR 31#5) s).toNat - 32 := by
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    have n16 : (r (.GPR 31#5) s - 16#64).toNat = (r (.GPR 31#5) s).toNat - 16 := by
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    have m6 : Mids s r6 := by
      refine ⟨w6.err, w6.program.trans m5'.program, (w6.gpr _).trans m5'.sp,
        fun rn a1 a2 a3 a4 a5 a6 a7 => (w6.gpr rn).trans (m5'.gpr rn a1 a2 a3 a4 a5 a6 a7), ?_, ?_,
        fun a h1 h2 => (mm6 a (C.ctx ▸ h2)).trans (m5'.mem a h1 h2)⟩
      · refine (read_congr (by decide) (fun i hi => mm6 _ ?_)).trans m5'.low
        unfold Hint; rw [add_toNat (by omega), n32]; omega
      · refine (read_congr (by decide) (fun i hi => mm6 _ ?_)).trans m5'.high
        unfold Hint; rw [add_toNat (by omega), n16]; omega
    obtain ⟨r7, d7, _⟩ := (Cur.start w6.pc w6.err).step (j := j + fastExtra writable + 57 + fastExtra writable)
      (stepSpec_b _ (wordAddr base (j + 23 + fastExtra writable + 6)) (BitVec.ofInt 26 (Int.ofNat (28 + fastExtra writable))))
      ⟨w6.pc, fetch_prog m6.program (wrot 6 (by decide))⟩ (fun u hu => by
        rw [hu]
        exact (branch26 base (j + 23 + fastExtra writable + 6) (28 + fastExtra writable) (by omega)).trans (by congr 1; omega))
    obtain ⟨kd5, rd5⟩ := d5.run
    obtain ⟨kd7, rd7⟩ := d7.run
    exact .after ((rd5.trans (.succ w6.step (.zero _))).trans rd7)
      (atTake C (m6.run d7 (by decide)) d7.pc hi
        (by rw [d7.frame.gpr _ (by decide), w6.gpr, d5.frame.gpr _ (by decide), hx0])
        (by rw [d7.frame.gpr _ (by decide), w6.gpr, d5.frame.gpr _ (by decide), ho0])
        hin hf)
  cases writable
  case false =>
    have cc6 : ConditionHolds Cond.cc t6 = !decide (InRegion (L.ext idx.toNat).vmAddr (L.ext idx.toNat).len (r (.GPR xTmp1) s) (r (.GPR xTmp2) s)) := by
      rw [IndexedWinGuard.condHolds_cc_eq_not_cs, q6]
    have j6 := stepSpec_bcond defaultZoneMap (wordAddr base (j + 22)) Cond.cc 8#19
    by_cases hin : InRegion (L.ext idx.toNat).vmAddr (L.ext idx.toNat).len (r (.GPR xTmp1) s) (r (.GPR xTmp2) s)
    case neg =>
      obtain ⟨t7, c7, g7, _⟩ := c56.step (j := j + fastExtra false + 30) j6 ⟨c56.pc, c56.fetch (wh 13 (by decide))⟩ (fun u hu => by
        rw [hu, cc6, decide_eq_false hin]; exact branch19 base (j + 22) 8 (by decide))
      exact go c7 (by decide) ((g7.gpr _ (by decide)).trans f6)
    obtain ⟨t7, c7, g7, _⟩ := c56.step (j := j + 23 + fastExtra false) j6 ⟨c56.pc, c56.fetch (wh 13 (by decide))⟩ (fun u hu => by
      rw [hu, cc6, decide_eq_true hin]; exact wordAddr_succ _ _)
    obtain ⟨k7, r7⟩ := c7.run
    exact .inr (.after r7 (rotHit (h.run c7 (by decide)) c7.pc
      ((c7.frame.gpr _ (by decide)).trans h1)
      ((g7.gpr _ (by decide)).trans x6)
      ((g7.gpr _ (by decide)).trans o6)
      hin fun h => absurd h (by decide)))
  case true =>
    have cc6 : ConditionHolds Cond.cc t6 = !decide (InRegion (L.ext idx.toNat).vmAddr (L.ext idx.toNat).len (r (.GPR xTmp1) s) (r (.GPR xTmp2) s)) := by
      rw [IndexedWinGuard.condHolds_cc_eq_not_cs, q6]
    have j6 := stepSpec_bcond defaultZoneMap (wordAddr base (j + 22)) Cond.cc 12#19
    by_cases hin : InRegion (L.ext idx.toNat).vmAddr (L.ext idx.toNat).len (r (.GPR xTmp1) s) (r (.GPR xTmp2) s)
    case neg =>
      obtain ⟨t7, c7, g7, _⟩ := c56.step (j := j + fastExtra true + 30) j6 ⟨c56.pc, c56.fetch (wh 13 (by decide))⟩ (fun u hu => by
        rw [hu, cc6, decide_eq_false hin]; exact branch19 base (j + 22) 12 (by decide))
      exact go c7 (by decide) ((g7.gpr _ (by decide)).trans f6)
    obtain ⟨t7, c7, g7, _⟩ := c56.step (j := j + 23) j6 ⟨c56.pc, c56.fetch (wh 13 (by decide))⟩ (fun u hu => by
      rw [hu, cc6, decide_eq_true hin]; exact wordAddr_succ _ _)
    have m7 := h.run c7 (by decide)
    have x7 : r (.GPR xCallDepth) t7 = L.extPtr + BitVec.ofNat 64 (32 * idx.toNat) := (g7.gpr _ (by decide)).trans x6
    obtain ⟨t8, c8, _, z8⟩ := flagTest base (j + 23) t7 c7.pc c7.frame.err (c7.fetch (wh 14 (by decide))) (c7.fetch (wh 15 (by decide)))
      (c7.fetch (wh 16 (by decide))) (fl := (L.ext idx.toNat).flags) (by rw [x7]; exact (entry_of_mapped (C.keep m7.mem) hi).2)
    have c78 := (c7.widen (m' := regBit 16 ||| regBit 17 ||| regBit 19 ||| regBit 20 ||| flagsBit) (by decide)).then (c8.widen (by decide))
    have j8 := stepSpec_bcond defaultZoneMap (wordAddr base (j + 26)) Cond.ne 8#19
    by_cases hf : (L.ext idx.toNat).flags &&& 3 = 1
    case neg =>
      obtain ⟨t9, c9, g9, _⟩ := c78.step (j := j + fastExtra true + 30) j8 ⟨c78.pc, c78.fetch (wh 17 (by decide))⟩ (fun u hu => by
        rw [hu, z8, decide_eq_false hf]; exact branch19 base (j + 26) 8 (by decide))
      exact go c9 (by decide) ((g9.gpr _ (by decide)).trans ((c8.frame.gpr _ (by decide)).trans ((g7.gpr _ (by decide)).trans f6)))
    obtain ⟨t9, c9, g9, _⟩ := c78.step (j := j + 23 + fastExtra true) j8 ⟨c78.pc, c78.fetch (wh 17 (by decide))⟩ (fun u hu => by
      rw [hu, z8, decide_eq_true hf]; exact wordAddr_succ _ _)
    obtain ⟨k9, r9⟩ := c9.run
    exact .inr (.after r9 (rotHit (h.run c9 (by decide)) c9.pc
      ((c9.frame.gpr _ (by decide)).trans h1)
      ((g9.gpr _ (by decide)).trans ((c8.frame.gpr _ (by decide)).trans x7))
      ((g9.gpr _ (by decide)).trans ((c8.frame.gpr _ (by decide)).trans ((g7.gpr _ (by decide)).trans o6)))
      hin fun _ => hf))

/-- **The fast path.** Called with a guest address in `xTmp1` and a width in `xTmp2`, it returns the host
    address inside an entry that holds the access, or it leaves for the helper behind it with every
    register but `xTmp3` as it was. -/
theorem lookPath {P : HostLayout → GuestMem → Prop} (C : LookCall ver env L m writable base j s P) (hpc : r .PC s = wordAddr base j)
    (herr : r .ERR s = .None) : LookedOn writable base j s s ∨ FastHit L m writable s s := by
  obtain ⟨w0, -, -, -, -, -, -, -⟩ := C.parts
  have hx4 : fastExtra writable ≤ 4 := by cases writable <;> decide
  have hlt := (r (.GPR 31#5) s).isLt
  have hroom := C.room
  have hN : L.count < 2 ^ 64 := by
    have h := C.mapped.owned_canon _ .table
    unfold HostSpan.canonicalLa48 la48UserLimit at h
    dsimp only at h
    omega
  have hcs := C.wf.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  dsimp only at hcs
  -- both ways out before anything is pushed
  have out0 : ∀ {t : ArmState}, Cur base (regBit 15) s (j + fastExtra writable + 64 + fastExtra writable) t → LookedOn writable base j s s := by
    intro t c
    obtain ⟨k, hk⟩ := c.run
    refine ⟨k, t, hk, c.pc.trans (by congr 1; cases writable <;> rfl), c.frame.err, c.frame.prog, c.frame.gpr _ (by decide),
      fun rn _ n3 => c.frame.gpr rn (regBit_disj_of_ne (a := xTmp3) (b := rn) (Ne.symm n3)),
      fun a _ _ => congrFun c.frame.mem_eq_of_pure a⟩
  obtain ⟨t1, c1, g1, _, e1⟩ := (Cur.start hpc herr).step (j := j + 1)
    (stepSpec_ldr64 _ (wordAddr base j) xTmp3 xCtx 34#12 (by decide) (by decide))
    ⟨hpc, w0 0 (by simp [fastHead])⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [C.ctx, show (BitVec.zeroExtend 64 34#12 <<< 3 : BitVec 64) = BitVec.ofNat 64 0x110 by decide] at e1
  have e1 : r (.GPR xTmp3) t1 = BitVec.ofNat 64 L.count := e1.trans C.mapped.ext_count
  have j1 := stepSpec_cbz64 defaultZoneMap (wordAddr base (j + 1)) xTmp3 (BitVec.ofNat 19 (63 + 2 * fastExtra writable)) (by decide)
  by_cases h0 : BitVec.ofNat 64 L.count = 0#64
  · obtain ⟨t2, c2, _⟩ := c1.step (j := j + fastExtra writable + 64 + fastExtra writable) j1 ⟨c1.pc, c1.fetch (w0 1 (by simp [fastHead]))⟩
      (fun u hu => by
        rw [hu, e1, ite_eq_left h0]
        exact (branch19 base (j + 1) (63 + 2 * fastExtra writable) (by omega)).trans (by congr 1; omega))
    exact .inl (out0 (c2.widen (by decide)))
  have hn : L.count ≠ 0 := fun h => h0 (by rw [h])
  obtain ⟨t2, c2, g2, _⟩ := c1.step (j := j + 2) j1 ⟨c1.pc, c1.fetch (w0 1 (by simp [fastHead]))⟩ (fun u hu => by
    rw [hu, e1, ite_eq_right h0]; exact wordAddr_succ _ _)
  obtain ⟨t3, c3, g3, _, e3⟩ := c2.step (j := j + 3)
    (stepSpec_ldr64 _ (wordAddr base (j + 2)) xTmp3 xCtx 33#12 (by decide) (by decide))
    ⟨c2.pc, c2.fetch (w0 2 (by simp [fastHead]))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [c2.frame.gpr xCtx (by decide), C.ctx, show (BitVec.zeroExtend 64 33#12 <<< 3 : BitVec 64) = BitVec.ofNat 64 0x108 by decide,
    read_congr (s := s) (by decide) (fun _ _ => congrFun c2.frame.mem_eq_of_pure _)] at e3
  have e3 : r (.GPR xTmp3) t3 = L.extPtr := e3.trans C.mapped.ext_ptr
  obtain ⟨t4, c4, g4, _⟩ := c3.step (j := j + 4)
    (stepSpec_cbz64 _ (wordAddr base (j + 3)) xTmp3 (BitVec.ofNat 19 (61 + 2 * fastExtra writable)) (by decide))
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
  have w5 : HasWords base j t5 (fastHead (2 * fastExtra writable)) := fun k hk => fetch_prog l5.program (w0 k hk)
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
  have j7 := stepSpec_bcond defaultZoneMap (wordAddr base (j + 7)) Cond.cc (BitVec.ofNat 19 (56 + 2 * fastExtra writable))
  cases hc : ConditionHolds Cond.cc t7
  case true =>
    obtain ⟨t8, c8, _⟩ := c7.step (j := j + fastExtra writable + 63 + fastExtra writable) j7 ⟨c7.pc, c7.fetch (w5 7 (by simp [fastHead]))⟩ (fun u hu => by
      rw [hu, hc, ite_eq_left rfl]
      exact (branch19 base (j + 7) (56 + 2 * fastExtra writable) (by omega)).trans (by congr 1; omega))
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

/-! ## The guessed entry, tried first -/

/-- To the comparison of an access with the guessed entry; `x` are the words of a store's permission check. -/
def tryHead (x : Nat) : List (BitVec 32) :=
  [encodeLdr64 xTmp3 xCtx 34#12, encodeCbz64 xTmp3 (BitVec.ofNat 19 (21 + x)), encodeStp64Pre xCallDepth 30#5 31#5 (BitVec.ofInt 7 (-2)),
   encodeLdp64Signed xTmp3 30#5 xCtx 33#7, encodeUbfx64 xCallDepth xTmp1 13 9, encodeAddReg64 xCallDepth xCtx xCallDepth 0#2 2#6,
   encodeLdrh xCallDepth xCallDepth 140#12, encodeCmpReg64 xCallDepth 30#5, encodeBcond Cond.cs (BitVec.ofNat 19 (13 + x)),
   encodeAddReg64 xTmp3 xTmp3 xCallDepth 0#2 5#6, encodeLdp64Signed xCallDepth 30#5 xTmp3 0#7, encodeSubsReg64 xCallDepth xTmp1 xCallDepth,
   encodeBcond Cond.cc (BitVec.ofNat 19 (9 + x)), encodeSubsReg64 30#5 30#5 xCallDepth, encodeBcond Cond.cc (BitVec.ofNat 19 (7 + x)),
   encodeCmpReg64 30#5 xTmp2, encodeBcond Cond.cc (BitVec.ofNat 19 (5 + x))]

def tryFlags : List (BitVec 32) :=
  [encodeLdr32 30#5 xTmp3 6#12, encodeUbfx64 30#5 30#5 0 2, Arm64Emit.encodeCmpImm64 30#5 1#12, encodeBcond Cond.ne 5#19]

def tryHit : List (BitVec 32) :=
  [encodeLdr64 30#5 xTmp3 2#12, encodeAddReg64 xTmp1 30#5 xCallDepth, encodeLdp64Post xCallDepth 30#5 31#5 2#7, encodeRet 30#5,
   encodeLdp64Post xCallDepth 30#5 31#5 2#7]

/-- `emitArm64GuessTry`. -/
def tryWords (writable : Bool) : List (BitVec 32) :=
  tryHead (fastExtra writable) ++ ((if writable then tryFlags else []) ++ tryHit)

/-- `emitArm64ExtFast`. -/
def fastWords (writable : Bool) : List (BitVec 32) := tryWords writable ++ lookWords writable

theorem fastWords_length (writable : Bool) : (fastWords writable).length = measureArm64ExtFastWords writable := by
  cases writable <;> decide

/-- They are the words the emitter writes. -/
theorem fastWords_emitted (b : CodeBuf) (writable : Bool) :
    b.emitArm64Words (fastWords writable) = emitArm64ExtFast b writable := by
  cases writable <;> rfl

/-- `u` is inside a call entered at `s`, with the caller's `x19` and `x30` pushed. -/
structure Tried (s u : ArmState) : Prop where
  err     : r .ERR u = .None
  program : u.program = s.program
  sp      : r (.GPR 31#5) u = r (.GPR 31#5) s - 16#64
  gpr     : ∀ rn, rn ≠ 31#5 → rn ≠ xTmp1 → rn ≠ xTmp3 → rn ≠ xCallDepth → rn ≠ 30#5 → r (.GPR rn) u = r (.GPR rn) s
  low     : read_mem_bytes 16 (r (.GPR 31#5) s - 16#64) u = (r (.GPR 30#5) s ++ r (.GPR xCallDepth) s).cast (by decide)
  mem     : Quieted (r (.GPR xCtx) s) (r (.GPR 31#5) s) s u

/-- Registers the try uses between its push and its pop. -/
def tryMask : UInt32 := regBit 13 ||| regBit 15 ||| regBit 19 ||| regBit 30 ||| flagsBit

theorem Tried.run {base : BitVec 64} {mk : UInt32} {s u t : ArmState} {i : Nat} (h : Tried s u)
    (c : Cur base mk u i t) (hk : ((mk &&& tryMask) == mk) = true) : Tried s t := by
  have cw : Cur base tryMask u i t := c.widen hk
  have hmem : t.mem = u.mem := cw.frame.mem_eq_of_pure
  refine ⟨cw.frame.err, cw.frame.prog.trans h.program, cw.frame.sp.trans h.sp, fun rn h0 h1 h2 h3 h4 => ?_,
    (read_congr (by decide) (fun k _ => congrFun hmem _)).trans h.low, fun a h1 h2 => (congrFun hmem a).trans (h.mem a h1 h2)⟩
  have key : ∀ f : Fin 32, BitVec.ofFin f ≠ 31#5 → BitVec.ofFin f ≠ xTmp1 → BitVec.ofFin f ≠ xTmp3 → BitVec.ofFin f ≠ xCallDepth →
      BitVec.ofFin f ≠ 30#5 → ((tryMask &&& regBit f.val) == 0) = true := by decide
  exact (cw.frame.gpr rn (key rn.toFin h0 h1 h2 h3 h4)).trans (h.gpr rn h0 h1 h2 h3 h4)

theorem sub16 (x : BitVec 64) : x - 16#64 = x + BitVec.ofInt 64 (16 * (-1)) := by
  rw [show (16 : Int) * (-1) = -16 by decide, show BitVec.ofInt 64 (-16) = -16#64 by decide, ← BitVec.sub_eq_add_neg]

/-- `LDP X19, X30, [SP], #16`. -/
theorem Tried.pop {base : BitVec 64} {i : Nat} {s u : ArmState} (h : Tried s u) (hpc : r .PC u = wordAddr base i) (hsp : CheckSPAlignment s)
    (hf : fetch_inst (wordAddr base i) s = some (encodeLdp64Post xCallDepth 30#5 31#5 2#7)) :
    ∃ t, arm64HostMachine.step u t ∧ r .PC t = wordAddr base (i + 1) ∧ Popped s (r (.GPR xTmp1) u) t := by
  obtain ⟨t, st, p, e, g, sp, x19, x30, o, hm⟩ := ldpPost (a := xCallDepth) (b := 30#5) 2#7 (by decide) (by decide)
    (by decide) hpc h.err (aligned_sub s hsp u (-1) (h.sp.trans (sub16 _))) (fetch_prog h.program hf) (by rw [h.sp]; exact h.low)
  have sp' : r (.GPR 31#5) t = r (.GPR 31#5) s := by
    rw [sp, h.sp, show (BitVec.signExtend 64 2#7 <<< 3 : BitVec 64) = 16#64 by decide, BitVec.sub_add_cancel]
  refine ⟨t, st, p, e, g.trans h.program, o _ (by decide) (by decide) (by decide), fun rn n1 n3 => ?_,
    fun x h1 h2 => (congrFun hm x).trans (h.mem x h1 h2)⟩
  by_cases q0 : rn = 31#5
  · subst q0; exact sp'
  by_cases q1 : rn = xCallDepth
  · subst q1; exact x19
  by_cases q2 : rn = 30#5
  · subst q2; exact x30
  exact (o rn q0 q1 q2).trans (h.gpr rn q0 n1 n3 q1 q2)

section
variable {writable : Bool} {base : BitVec 64} {j : Nat} {s : ArmState}

/-- A call of what stands in front of a helper, at word `j`, entered at `s`. -/
structure FastCall (ver : Version) (env : HostEnv) (L : HostLayout) (m : GuestMem) (writable : Bool)
    (base : BitVec 64) (j : Nat) (s : ArmState) (P : HostLayout → GuestMem → Prop := by table_policy) : Prop where
  words  : HasWords base j s (fastWords writable)
  align  : CheckSPAlignment s
  mapped : GuestMapped ver env L m s P
  wf     : EnvWf env
  ctx    : r (.GPR xCtx) s = env.ctx
  room   : env.stack.base.toNat + 32 ≤ (r (.GPR 31#5) s).toNat ∧
             (r (.GPR 31#5) s).toNat ≤ env.stack.base.toNat + env.stack.len

/-- The host has fallen through to the helper, as if it had been called itself. -/
def FellThrough (writable : Bool) (base : BitVec 64) (j : Nat) (s u : ArmState) : Prop :=
  ∃ k t, StepN arm64HostMachine k u t ∧ r .PC t = wordAddr base (j + measureArm64ExtFastWords writable) ∧
    Popped s (r (.GPR xTmp1) s) t

/-- **The try.** It returns the address of the access inside the guessed entry, or goes on behind itself with every register but `xTmp3` as it was. -/
theorem tryPath {P : HostLayout → GuestMem → Prop} (C : FastCall ver env L m writable base j s P) (hpc : r .PC s = wordAddr base j) (herr : r .ERR s = .None) :
    (∃ k t, StepN arm64HostMachine k s t ∧ r .PC t = wordAddr base (j + (22 + fastExtra writable)) ∧ Popped s (r (.GPR xTmp1) s) t) ∨
      FastHit L m writable s s := by
  have hx4 : fastExtra writable ≤ 4 := by cases writable <;> decide
  obtain ⟨w, -⟩ := C.words.append
  unfold tryWords at w
  obtain ⟨w0, w⟩ := w.append
  obtain ⟨wf, w⟩ := w.append
  have wf : HasWords base (j + 17) s (if writable then tryFlags else []) := wf
  have wh : HasWords base (j + 17 + fastExtra writable) s tryHit := by cases writable <;> exact w
  have hroom := C.room
  have hlt := (r (.GPR 31#5) s).isLt
  have hN : L.count < 2 ^ 64 := by
    have h := C.mapped.owned_canon _ .table
    unfold HostSpan.canonicalLa48 la48UserLimit at h
    dsimp only at h
    omega
  obtain ⟨t1, c1, g1, _, e1⟩ := (Cur.start hpc herr).step (j := j + 1)
    (stepSpec_ldr64 _ (wordAddr base j) xTmp3 xCtx 34#12 (by decide) (by decide))
    ⟨hpc, w0 0 (by simp [tryHead])⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [C.ctx, show (BitVec.zeroExtend 64 34#12 <<< 3 : BitVec 64) = BitVec.ofNat 64 0x110 by decide] at e1
  have e1 : r (.GPR xTmp3) t1 = BitVec.ofNat 64 L.count := e1.trans C.mapped.ext_count
  have j1 := stepSpec_cbz64 defaultZoneMap (wordAddr base (j + 1)) xTmp3 (BitVec.ofNat 19 (21 + fastExtra writable)) (by decide)
  by_cases h0 : BitVec.ofNat 64 L.count = 0#64
  · obtain ⟨t2, c2, _⟩ := c1.step (j := j + (22 + fastExtra writable)) j1 ⟨c1.pc, c1.fetch (w0 1 (by simp [tryHead]))⟩ (fun u hu => by
      rw [hu, e1, ite_eq_left h0]
      exact (branch19 base (j + 1) (21 + fastExtra writable) (by omega)).trans (by congr 1; omega))
    have c2 := c2.widen (m' := regBit 15) (by decide)
    obtain ⟨k, hk⟩ := c2.run
    exact .inl ⟨k, t2, hk, c2.pc, c2.frame.err, c2.frame.prog, c2.frame.gpr _ (by decide),
      fun rn _ n3 => c2.frame.gpr rn (regBit_disj_of_ne (a := xTmp3) (b := rn) (Ne.symm n3)), fun a _ _ => congrFun c2.frame.mem_eq_of_pure a⟩
  obtain ⟨t2, c2, g2, _⟩ := c1.step (j := j + 2) j1 ⟨c1.pc, c1.fetch (w0 1 (by simp [tryHead]))⟩ (fun u hu => by
    rw [hu, e1, ite_eq_right h0]; exact wordAddr_succ _ _)
  have c2 := c2.widen (m' := regBit 15) (by decide)
  have m2 : t2.mem = s.mem := c2.frame.mem_eq_of_pure
  have sp2 : r (.GPR 31#5) t2 = r (.GPR 31#5) s := c2.frame.sp
  have n16 : (r (.GPR 31#5) s - 16#64).toNat = (r (.GPR 31#5) s).toNat - 16 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  -- `x19` and the return address
  obtain ⟨t3, r3, p3, er3, pg3, sp3, o3, m3⟩ := stpPre (a := xCallDepth) (b := 30#5) (BitVec.ofInt 7 (-2)) (by decide) (by decide)
    (CheckSPAlignment_of_r_sp_eq sp2 C.align) c2.pc c2.frame.err (c2.fetch (w0 2 (by simp [tryHead])))
    (sp' := r (.GPR 31#5) s - 16#64) (by
      rw [sp2, show (BitVec.signExtend 64 (BitVec.ofInt 7 (-2)) <<< 3 : BitVec 64) = -16#64 by decide, ← BitVec.sub_eq_add_neg])
  rw [c2.frame.gpr xCallDepth (by decide), c2.frame.gpr 30#5 (by decide)] at m3
  have l3 : Tried s t3 := by
    refine ⟨er3, pg3.trans c2.frame.prog, sp3, fun rn a1 a2 a3 a4 a5 =>
      (o3 rn a1).trans (c2.frame.gpr rn (regBit_disj_of_ne (a := xTmp3) (b := rn) (Ne.symm a3))), ?_, fun a h1 _ => ?_⟩
    · exact (read_congr (by decide) (fun i _ => congrFun m3 _)).trans (read16_write16_same _ _ _ (by omega))
    · unfold Below at h1
      exact (congrFun m3 a).trans ((mem_write16_other _ _ _ _ (by omega) (by omega)).trans (congrFun m2 a))
  obtain ⟨k2, r2⟩ := c2.run
  have run3 := r2.trans (.succ r3 (.zero _))
  have hm := mapped_quieted C.mapped C.wf C.room (C.ctx ▸ l3.mem)
  have w3 : HasWords base j t3 (tryHead (fastExtra writable)) := fun k hk => fetch_prog l3.program (w0 k hk)
  have x3 : r (.GPR xCtx) t3 = env.ctx := (l3.gpr _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans C.ctx
  have v3 : r (.GPR xTmp1) t3 = r (.GPR xTmp1) s := (o3 _ (by decide)).trans (c2.frame.gpr _ (by decide))
  have n3 : r (.GPR xTmp2) t3 = r (.GPR xTmp2) s := l3.gpr _ (by decide) (by decide) (by decide) (by decide) (by decide)
  -- every way out: the pop
  have out : ∀ {mk : UInt32} {t : ArmState}, Cur base mk t3 (j + 21 + fastExtra writable) t →
      ((mk &&& (regBit 15 ||| regBit 19 ||| regBit 30 ||| flagsBit)) == mk) = true →
      ∃ k t, StepN arm64HostMachine k s t ∧ r .PC t = wordAddr base (j + (22 + fastExtra writable)) ∧ Popped s (r (.GPR xTmp1) s) t := by
    intro mk t c hk
    have c := c.widen hk
    have h := l3.run c (by decide)
    obtain ⟨u, st, p, hp⟩ := h.pop c.pc C.align (by
      have := wh 4 (by decide)
      rwa [show j + 17 + fastExtra writable + 4 = j + 21 + fastExtra writable by omega] at this)
    rw [c.frame.gpr _ (by decide), v3] at hp
    obtain ⟨k, hk⟩ := c.run
    exact ⟨_, u, (run3.trans hk).trans (.succ st (.zero _)), p.trans (by congr 1; omega), hp⟩
  -- table and count
  obtain ⟨t4, c4, g4, _, a4, b4⟩ := (Cur.start p3 er3).step (j := j + 4)
    (stepSpec_ldp64Signed _ (wordAddr base (j + 3)) xTmp3 30#5 xCtx 33#7 (by decide) (by decide) (by decide))
    ⟨p3, w3 3 (by simp [tryHead]), fun h => absurd h (by decide)⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have pair : read_mem_bytes 16 (r (.GPR xCtx) t3 + (BitVec.signExtend 64 33#7 <<< 3)) t3 =
      (BitVec.ofNat 64 L.count ++ L.extPtr).cast (by decide) := by
    rw [x3, show (BitVec.signExtend 64 33#7 <<< 3 : BitVec 64) = BitVec.ofNat 64 0x108 by decide, read16_split,
      show env.ctx + BitVec.ofNat 64 0x108 + 8#64 = env.ctx + BitVec.ofNat 64 0x110 by rw [BitVec.add_assoc]; rfl]
    rw [show read_mem_bytes 8 (env.ctx + BitVec.ofNat 64 0x108) t3 = L.extPtr from hm.ext_ptr,
      show read_mem_bytes 8 (env.ctx + BitVec.ofNat 64 0x110) t3 = _ from hm.ext_count]
  rw [pair] at a4 b4
  have a4 := a4.trans (pair_lo _ _)
  have b4 := b4.trans (pair_hi _ _)
  -- the guess
  obtain ⟨t5, c5, g5, _, _⟩ := c4.step (j := j + 5)
    (stepSpec_ubfx64 _ (wordAddr base (j + 4)) xCallDepth xTmp1 13 9 (by decide) (by decide) (by decide) (by decide) (by decide))
    ⟨c4.pc, c4.fetch (w3 4 (by simp [tryHead]))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  obtain ⟨t6, c6, g6, _, _⟩ := c5.step (j := j + 6)
    (stepSpec_addReg64Lsl _ (wordAddr base (j + 5)) xCallDepth xCtx xCallDepth 2#6 (by decide) (by decide) (by decide))
    ⟨c5.pc, c5.fetch (w3 5 (by simp [tryHead]))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  obtain ⟨t7, c7, g7, _, e7⟩ := c6.step (j := j + 7)
    (stepSpec_loadWidth _ (wordAddr base (j + 6)) .b2 xCallDepth xCallDepth 140#12 (by decide) (by decide))
    ⟨c6.pc, c6.fetch (w3 6 (by simp [tryHead]))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have e7 : r (.GPR xCallDepth) t7 =
      BitVec.setWidth 64 (read_mem_bytes 2 (r (.GPR xCallDepth) t6 + (BitVec.zeroExtend 64 140#12 <<< 1)) t6) := e7
  generalize read_mem_bytes 2 (r (.GPR xCallDepth) t6 + (BitVec.zeroExtend 64 140#12 <<< 1)) t6 = idx at e7
  have a7 : r (.GPR xTmp3) t7 = L.extPtr := by rw [g7.gpr _ (by decide), g6.gpr _ (by decide), g5.gpr _ (by decide), a4]
  have b7 : r (.GPR 30#5) t7 = BitVec.ofNat 64 L.count := by rw [g7.gpr _ (by decide), g6.gpr _ (by decide), g5.gpr _ (by decide), b4]
  obtain ⟨t8, c8, g8, _, q8⟩ := c7.step (j := j + 8)
    (stepSpec_cmpReg64 _ (wordAddr base (j + 7)) xCallDepth 30#5 (by decide) (by decide))
    ⟨c7.pc, c7.fetch (w3 7 (by simp [tryHead]))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have z8 : ConditionHolds Cond.cs t8 = decide (L.count ≤ idx.toNat) := by
    refine (q8 .ge (by decide)).trans ((uge _ _).trans ?_)
    rw [b7, e7, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (by decide))]
  have c8 := c8.widen (m' := regBit 15 ||| regBit 19 ||| regBit 30 ||| flagsBit) (by decide)
  have j8 := stepSpec_bcond defaultZoneMap (wordAddr base (j + 8)) Cond.cs (BitVec.ofNat 19 (13 + fastExtra writable))
  by_cases hi : L.count ≤ idx.toNat
  · obtain ⟨t9, c9, _⟩ := c8.step (j := j + 21 + fastExtra writable) j8 ⟨c8.pc, c8.fetch (w3 8 (by simp [tryHead]))⟩ (fun u hu => by
      rw [hu, z8, decide_eq_true hi, ite_eq_left rfl]
      exact (branch19 base (j + 8) (13 + fastExtra writable) (by omega)).trans (by congr 1; omega))
    exact .inl (out c9 (by decide))
  have hi : idx.toNat < L.count := by omega
  obtain ⟨t9, c9, g9, _⟩ := c8.step (j := j + 9) j8 ⟨c8.pc, c8.fetch (w3 8 (by simp [tryHead]))⟩ (fun u hu => by
    rw [hu, z8, decide_eq_false (by omega), ite_eq_right (by decide)]; exact wordAddr_succ _ _)
  obtain ⟨t10, c10, g10, _, e10⟩ := c9.step (j := j + 10)
    (stepSpec_addReg64Lsl _ (wordAddr base (j + 9)) xTmp3 xTmp3 xCallDepth 5#6 (by decide) (by decide) (by decide))
    ⟨c9.pc, c9.fetch (w3 9 (by simp [tryHead]))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have k9 : r (.GPR xCallDepth) t9 = BitVec.ofNat 64 idx.toNat := by
    rw [g9.gpr _ (by decide), g8.gpr _ (by decide), e7]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [k9, g9.gpr xTmp3 (by decide), g8.gpr xTmp3 (by decide), a7, shl5] at e10
  have c10 := c10.widen (m' := regBit 15 ||| regBit 19 ||| regBit 30 ||| flagsBit) (by decide)
  obtain ⟨he, hfl⟩ := entry_of_mapped (mapped_quieted C.mapped C.wf C.room (C.ctx ▸ (l3.run c10 (by decide)).mem)) hi
  generalize hvm : (L.ext idx.toNat).vmAddr = vm at he
  generalize hln : (L.ext idx.toNat).len = len at he
  have v10 : r (.GPR xTmp1) t10 = r (.GPR xTmp1) s := (c10.frame.gpr _ (by decide)).trans v3
  have n10 : r (.GPR xTmp2) t10 = r (.GPR xTmp2) s := (c10.frame.gpr _ (by decide)).trans n3
  generalize hv : r (.GPR xTmp1) s = v at v10
  generalize hn : r (.GPR xTmp2) s = n at n10
  -- its bounds
  obtain ⟨t11, c11, g11, _, a11, b11⟩ := c10.step (j := j + 11)
    (stepSpec_ldp64Signed _ (wordAddr base (j + 10)) xCallDepth 30#5 xTmp3 0#7 (by decide) (by decide) (by decide))
    ⟨c10.pc, c10.fetch (w3 10 (by simp [tryHead])), fun h => absurd h (by decide)⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [show (BitVec.signExtend 64 0#7 <<< 3 : BitVec 64) = 0#64 by decide, BitVec.add_zero, e10, he.pair] at a11 b11
  have a11 := a11.trans (pair_lo len vm)
  have b11 := b11.trans (pair_hi len vm)
  obtain ⟨t12, c12, g12, _, e12, _, f12⟩ := c11.step (j := j + 12)
    (stepSpec_subsReg64 _ (wordAddr base (j + 11)) xCallDepth xTmp1 xCallDepth (by decide) (by decide) (by decide))
    ⟨c11.pc, c11.fetch (w3 11 (by simp [tryHead]))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [g11.gpr xTmp1 (by decide), v10, a11] at e12 f12
  have cc12 : ConditionHolds Cond.cc t12 = !decide (vm.toNat ≤ v.toNat) := by rw [IndexedWinGuard.condHolds_cc_eq_not_cs, f12]
  have c12 := c12.widen (m' := regBit 15 ||| regBit 19 ||| regBit 30 ||| flagsBit) (by decide)
  have j12 := stepSpec_bcond defaultZoneMap (wordAddr base (j + 12)) Cond.cc (BitVec.ofNat 19 (9 + fastExtra writable))
  by_cases h1 : vm.toNat ≤ v.toNat
  case neg =>
    obtain ⟨t13, c13, _⟩ := c12.step (j := j + 21 + fastExtra writable) j12 ⟨c12.pc, c12.fetch (w3 12 (by simp [tryHead]))⟩ (fun u hu => by
      rw [hu, cc12, decide_eq_false h1]
      exact (branch19 base (j + 12) (9 + fastExtra writable) (by omega)).trans (by congr 1; omega))
    exact .inl (by rw [← hv]; exact out c13 (by decide))
  obtain ⟨t13, c13, g13, _⟩ := c12.step (j := j + 13) j12 ⟨c12.pc, c12.fetch (w3 12 (by simp [tryHead]))⟩ (fun u hu => by
    rw [hu, cc12, decide_eq_true h1]; exact wordAddr_succ _ _)
  obtain ⟨t14, c14, g14, _, e14, _, f14⟩ := c13.step (j := j + 14)
    (stepSpec_subsReg64 _ (wordAddr base (j + 13)) 30#5 30#5 xCallDepth (by decide) (by decide) (by decide))
    ⟨c13.pc, c13.fetch (w3 13 (by simp [tryHead]))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have x13 : r (.GPR xCallDepth) t13 = v - vm := (g13.gpr _ (by decide)).trans e12
  have y13 : r (.GPR 30#5) t13 = len := (g13.gpr _ (by decide)).trans ((g12.gpr _ (by decide)).trans b11)
  rw [x13, y13] at e14 f14
  have cc14 : ConditionHolds Cond.cc t14 = !decide ((v - vm).toNat ≤ len.toNat) := by rw [IndexedWinGuard.condHolds_cc_eq_not_cs, f14]
  have c14 := c14.widen (m' := regBit 15 ||| regBit 19 ||| regBit 30 ||| flagsBit) (by decide)
  have j14 := stepSpec_bcond defaultZoneMap (wordAddr base (j + 14)) Cond.cc (BitVec.ofNat 19 (7 + fastExtra writable))
  by_cases h2 : (v - vm).toNat ≤ len.toNat
  case neg =>
    obtain ⟨t15, c15, _⟩ := c14.step (j := j + 21 + fastExtra writable) j14 ⟨c14.pc, c14.fetch (w3 14 (by simp [tryHead]))⟩ (fun u hu => by
      rw [hu, cc14, decide_eq_false h2]
      exact (branch19 base (j + 14) (7 + fastExtra writable) (by omega)).trans (by congr 1; omega))
    exact .inl (by rw [← hv]; exact out c15 (by decide))
  obtain ⟨t15, c15, g15, _⟩ := c14.step (j := j + 15) j14 ⟨c14.pc, c14.fetch (w3 14 (by simp [tryHead]))⟩ (fun u hu => by
    rw [hu, cc14, decide_eq_true h2]; exact wordAddr_succ _ _)
  obtain ⟨t16, c16, g16, _, q16⟩ := c15.step (j := j + 16)
    (stepSpec_cmpReg64 _ (wordAddr base (j + 15)) 30#5 xTmp2 (by decide) (by decide))
    ⟨c15.pc, c15.fetch (w3 15 (by simp [tryHead]))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have n15 : r (.GPR xTmp2) t15 = n := by
    rw [c15.frame.gpr _ (by decide), n3]; exact hn
  have cc16 : ConditionHolds Cond.cc t16 = !decide (n.toNat ≤ (len - (v - vm)).toNat) := by
    rw [IndexedWinGuard.condHolds_cc_eq_not_cs]
    have h := q16 .ge (by decide)
    rw [g15.gpr _ (by decide), e14, n15] at h
    exact congrArg (!·) (h.trans (uge _ _))
  have c16 := c16.widen (m' := regBit 15 ||| regBit 19 ||| regBit 30 ||| flagsBit) (by decide)
  have j16 := stepSpec_bcond defaultZoneMap (wordAddr base (j + 16)) Cond.cc (BitVec.ofNat 19 (5 + fastExtra writable))
  by_cases h3 : n.toNat ≤ (len - (v - vm)).toNat
  case neg =>
    obtain ⟨t17, c17, _⟩ := c16.step (j := j + 21 + fastExtra writable) j16 ⟨c16.pc, c16.fetch (w3 16 (by simp [tryHead]))⟩ (fun u hu => by
      rw [hu, cc16, decide_eq_false h3]
      exact (branch19 base (j + 16) (5 + fastExtra writable) (by omega)).trans (by congr 1; omega))
    exact .inl (by rw [← hv]; exact out c17 (by decide))
  obtain ⟨t17, c17, g17, _⟩ := c16.step (j := j + 17) j16 ⟨c16.pc, c16.fetch (w3 16 (by simp [tryHead]))⟩ (fun u hu => by
    rw [hu, cc16, decide_eq_true h3]; exact wordAddr_succ _ _)
  have c17 := c17.widen (m' := regBit 15 ||| regBit 19 ||| regBit 30 ||| flagsBit) (by decide)
  have x17 : r (.GPR xCallDepth) t17 = v - vm := by
    rw [g17.gpr _ (by decide), g16.gpr _ (by decide), g15.gpr _ (by decide), g14.gpr _ (by decide), x13]
  have y17 : r (.GPR xTmp3) t17 = L.extPtr + BitVec.ofNat 64 (32 * idx.toNat) := by
    rw [g17.gpr _ (by decide), g16.gpr _ (by decide), g15.gpr _ (by decide), g14.gpr _ (by decide), g13.gpr _ (by decide), g12.gpr _ (by decide),
      g11.gpr _ (by decide), e10]
  obtain ⟨he', hfl'⟩ := entry_of_mapped (mapped_quieted C.mapped C.wf C.room (C.ctx ▸ (l3.run c17 (by decide)).mem)) hi
  -- the permission check of a store
  have flags : (∃ t, Cur base (regBit 15 ||| regBit 19 ||| regBit 30 ||| flagsBit) t3 (j + 21 + fastExtra writable) t) ∨
      ((writable = true → (L.ext idx.toNat).flags &&& 3 = 1) ∧ ∃ t, Cur base (regBit 30 ||| flagsBit) t17 (j + 17 + fastExtra writable) t) := by
    cases writable
    · exact .inr ⟨fun h => absurd h (by decide), t17, (Cur.start c17.pc c17.frame.err).widen (by decide)⟩
    simp only [↓reduceIte] at wf
    have wf : HasWords base (j + 17) t17 tryFlags := fun k hk => fetch_prog (l3.run c17 (by decide)).program (wf k hk)
    obtain ⟨u1, d1, i1, _, v1⟩ := (Cur.start c17.pc c17.frame.err).step (j := j + 18)
      (stepSpec_ldr32 _ (wordAddr base (j + 17)) 30#5 xTmp3 6#12 (by decide) (by decide))
      ⟨c17.pc, wf 0 (by decide)⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    rw [y17, show (BitVec.zeroExtend 64 6#12 <<< 2 : BitVec 64) = 24#64 by decide, hfl'] at v1
    obtain ⟨u2, d2, i2, _, v2⟩ := d1.step (j := j + 19)
      (stepSpec_ubfx64 _ (wordAddr base (j + 18)) 30#5 30#5 0 2 (by decide) (by decide) (by decide) (by decide) (by decide))
      ⟨d1.pc, d1.fetch (wf 1 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    rw [v1] at v2
    obtain ⟨u3, d3, i3, _, q3⟩ := d2.step (j := j + 20)
      (stepSpec_cmpImm64 _ (wordAddr base (j + 19)) 30#5 1#12)
      ⟨d2.pc, d2.fetch (wf 2 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
    have z3 : ConditionHolds Cond.ne u3 = !decide ((L.ext idx.toNat).flags &&& 3 = 1) := by
      refine (q3 .ne (by decide)).trans ?_
      rw [v2, Bool.eq_iff_iff]
      simp only [evalJcc64, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_false_iff_not]
      exact not_congr ⟨fun h => (ubfx_low _ 1 (by decide)).mp (congrArg UInt64.toBitVec h),
        fun h => congrArg UInt64.ofBitVec ((ubfx_low _ 1 (by decide)).mpr h)⟩
    have j3 := stepSpec_bcond defaultZoneMap (wordAddr base (j + 20)) Cond.ne 5#19
    by_cases hf : (L.ext idx.toNat).flags &&& 3 = 1
    · obtain ⟨u4, d4, _⟩ := d3.step (j := j + 21) j3 ⟨d3.pc, d3.fetch (wf 3 (by decide))⟩ (fun u hu => by
        rw [hu, z3, decide_eq_true hf]; exact wordAddr_succ _ _)
      exact .inr ⟨fun _ => hf, u4, d4.widen (by decide)⟩
    · obtain ⟨u4, d4, _⟩ := d3.step (j := j + 25) j3 ⟨d3.pc, d3.fetch (wf 3 (by decide))⟩ (fun u hu => by
        rw [hu, z3, decide_eq_false hf]; exact branch19 base (j + 20) 5 (by decide))
      exact .inl ⟨u4, c17.then (d4.widen (by decide))⟩
  rcases flags with ⟨t, c⟩ | ⟨hf, t, c⟩
  · exact .inl (by rw [← hv]; exact out c (by decide))
  -- a hit
  have l17 := l3.run c17 (by decide)
  have wh : HasWords base (j + 17 + fastExtra writable) t17 tryHit := fun k hk => fetch_prog l17.program (wh k hk)
  obtain ⟨u1, d1, i1, _, v1⟩ := c.step (j := j + 17 + fastExtra writable + 1)
    (stepSpec_ldr64 _ (wordAddr base (j + 17 + fastExtra writable)) 30#5 xTmp3 2#12 (by decide) (by decide))
    ⟨c.pc, c.fetch (wh 0 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [c.frame.gpr xTmp3 (by decide), y17, show (BitVec.zeroExtend 64 2#12 <<< 3 : BitVec 64) = 16#64 by decide,
    read_congr (s := t17) (by decide) (fun _ _ => congrFun c.frame.mem_eq_of_pure _), he'.host] at v1
  obtain ⟨u2, d2, i2, _, v2⟩ := d1.step (j := j + 17 + fastExtra writable + 2)
    (stepSpec_addReg64 _ (wordAddr base (j + 17 + fastExtra writable + 1)) xTmp1 30#5 xCallDepth (by decide) (by decide) (by decide))
    ⟨d1.pc, d1.fetch (wh 1 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [v1, d1.frame.gpr xCallDepth (by decide), x17] at v2
  have h2' := l17.run d2 (by decide)
  obtain ⟨u3, s3, q3, P⟩ := h2'.pop d2.pc C.align (fetch_prog l17.program.symm (wh 2 (by decide)))
  rw [v2] at P
  obtain ⟨f5, p5⟩ := (stepSpec_ret defaultZoneMap (wordAddr base (j + 17 + fastExtra writable + 2 + 1)) 30#5).sound u3 P.err
    ⟨q3, fetch_prog (P.program.trans l17.program.symm) (wh 3 (by decide))⟩
  have r5 := stepN_arm64HostMachine_of_runSteps 1 u3
  generalize runSteps stepi_arm64_ext 1 u3 = u4 at f5 p5 r5
  obtain ⟨ka, ra⟩ := c17.run
  obtain ⟨kb, rb⟩ := d2.run
  refine .inr ⟨_, u4, idx.toNat, (((run3.trans ra).trans rb).trans (.succ s3 (.zero _))).trans r5, p5.trans (P.gpr _ (by decide) (by decide)), hi,
    ?_, hf, f5.err, f5.prog.trans P.program, ?_, fun rn n1 n2 => (f5.gpr rn (by simp)).trans (P.gpr rn n1 n2),
    fun a h1 h2 => (congrFun f5.mem_eq_of_pure a).trans (P.mem a h1 h2)⟩
  · rw [hvm, hln, hv, hn]; exact ⟨h1, h2, h3⟩
  · rw [hvm, hv]; exact (f5.gpr _ (by simp)).trans P.addr

/-- One stretch behind another. -/
theorem Popped.trans {s t u : ArmState} {a : BitVec 64} (h : Popped s (r (.GPR xTmp1) s) t) (g : Popped t a u) : Popped s a u :=
  have e0 : r (.GPR xCtx) t = r (.GPR xCtx) s := h.gpr _ (by decide) (by decide)
  have e1 : r (.GPR 31#5) t = r (.GPR 31#5) s := h.gpr _ (by decide) (by decide)
  ⟨g.err, g.program.trans h.program, g.addr, fun rn a b => (g.gpr rn a b).trans (h.gpr rn a b),
    fun x a b => (g.mem x (by rw [e1]; exact a) (by rw [e0]; exact b)).trans (h.mem x a b)⟩

/-- **The fast path.** Called with a guest address in `xTmp1` and a width in `xTmp2`, it returns the host
    address inside an entry that holds the access, or it leaves for the helper behind it with every
    register but `xTmp3` as it was. -/
theorem fastPath {tables : HostLayout → GuestMem → Prop} (C : FastCall ver env L m writable base j s tables) (hpc : r .PC s = wordAddr base j)
    (herr : r .ERR s = .None) : FellThrough writable base j s s ∨ FastHit L m writable s s := by
  rcases tryPath C hpc herr with ⟨k, t, hk, p, P⟩ | h
  · obtain ⟨-, w⟩ := C.words.append
    have w : HasWords base (j + (22 + fastExtra writable)) s (lookWords writable) := by cases writable <;> exact w
    have sp : r (.GPR 31#5) t = r (.GPR 31#5) s := P.gpr _ (by decide) (by decide)
    have C' : LookCall ver env L m writable base (j + (22 + fastExtra writable)) t tables :=
      ⟨fun i hi => fetch_prog P.program (w i hi), CheckSPAlignment_of_r_sp_eq sp C.align, mapped_quieted C.mapped C.wf C.room (C.ctx ▸ P.mem), C.wf,
        (P.gpr _ (by decide) (by decide)).trans C.ctx, by rw [sp]; exact C.room⟩
    rcases lookPath C' p P.err with ⟨k', u, hk', p', Q⟩ | ⟨k', u, i, hk', p', hi, h1, h2, Q⟩
    · refine .inl ⟨_, u, hk.trans hk', p'.trans ?_, P.addr ▸ P.trans Q⟩
      congr 1; cases writable <;> simp [fastExtra, measureArm64ExtFastWords, measureArm64GuessTryWords] <;> omega
    · rw [P.addr, P.gpr xTmp2 (by decide) (by decide)] at h1
      rw [P.addr] at Q
      exact .inr ⟨_, u, i, hk.trans hk', p'.trans (P.gpr _ (by decide) (by decide)), hi, h1, h2, P.trans Q⟩
  · exact .inr h

end

/-- Mechanized 2-way LRU word packing: when `found < 65536` (`found >>> 16 = 0`),
    `ADD X15, X19, X15, LSL #16` + `STR W15` writes `(old_row0 << 16) | found` into `region_guess[p]`. -/
theorem pack_guess_lru (found : BitVec 64) (old : BitVec 32) (h : found >>> 16 = 0#64) :
    BitVec.setWidth 32 (found + (BitVec.setWidth 64 old <<< 16)) =
      ((old &&& 0xFFFF#32) <<< 16) ||| BitVec.setWidth 32 found := by
  have hf : found.toNat < 65536 := by
    have h0 := congrArg BitVec.toNat h
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h0
    have : found.toNat / 2 ^ 16 = 0 := h0
    omega
  let w : BitVec 32 := ((old &&& 0xFFFF#32) <<< 16) ||| BitVec.setWidth 32 found
  have hlo : BitVec.extractLsb' 0 16 w = BitVec.setWidth 16 found := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [w, BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, decide_eq_true hi, decide_eq_true (show i < 32 by omega),
      decide_eq_false (show ¬(32 ≤ i) by omega), Bool.not_false, Bool.not_true,
      Bool.false_and, Bool.and_false, Bool.false_or, Bool.true_and]
  have hhi : BitVec.extractLsb' 16 16 w = BitVec.setWidth 16 old := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hf0 : found.getLsbD (16 + i) = false := by
      have hb := congrArg (fun v => v.getLsbD i) h
      simpa [BitVec.getLsbD_ushiftRight, show i < 64 by omega] using hb
    have h16 : (0xFFFF#32 : BitVec 32).getLsbD i = true := by
      have : ∀ k : Fin 16, (0xFFFF#32 : BitVec 32).getLsbD k.val = true := by decide
      exact this ⟨i, hi⟩
    simp only [w, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_and, BitVec.getLsbD_setWidth, decide_eq_true hi,
      decide_eq_true (show 16 + i < 32 by omega), decide_eq_false (show ¬(32 ≤ 16 + i) by omega),
      decide_eq_false (show ¬(16 + i < 16) by omega), show 16 + i - 16 = i by omega,
      hf0, h16, Bool.not_false, Bool.true_and, Bool.and_true, Bool.or_false]
  have hw0 : w.toNat % 65536 = found.toNat := by
    have := congrArg BitVec.toNat hlo
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_setWidth] at this
    omega
  have hw1 : w.toNat / 65536 = old.toNat % 65536 := by
    have := congrArg BitVec.toNat hhi
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_setWidth] at this
    have := w.isLt
    omega
  apply BitVec.eq_of_toNat_eq
  show (found + (BitVec.setWidth 64 old <<< 16)).toNat % 2 ^ 32 = w.toNat
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  omega

/-- Mechanized 2-way MRU rotation on a `row1` hit:
    `LSR X20, X15, #16` + `ADD X15, X20, X15, LSL #16` + `STR W15` rotates `(row1 << 16) | row0`
    in `region_guess[p]` to `(row0 << 16) | row1`. -/
theorem rotate_guess_mru (old : BitVec 32) :
    BitVec.setWidth 32 ((BitVec.setWidth 64 old >>> 16) + (BitVec.setWidth 64 old <<< 16)) =
      ((old &&& 0xFFFF#32) <<< 16) ||| (old >>> 16) := by
  have hhi : (BitVec.setWidth 64 old >>> 16) >>> 16 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    have := old.isLt
    omega
  rw [pack_guess_lru (BitVec.setWidth 64 old >>> 16) old hhi]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := old.isLt
  omega

#trjitt_verify_axioms pack_guess_lru
#trjitt_verify_axioms rotate_guess_mru
#trjitt_verify_axioms lookWords_emitted
#trjitt_verify_axioms rangeCheck
#trjitt_verify_axioms search_interval
#trjitt_verify_axioms search
#trjitt_verify_axioms atTake
#trjitt_verify_axioms atHit
#trjitt_verify_axioms atSearch
#trjitt_verify_axioms atHint
#trjitt_verify_axioms lookPath
#trjitt_verify_axioms tryPath
#trjitt_verify_axioms fastPath

end Trjitt.Backend.Arm64SlowMem
