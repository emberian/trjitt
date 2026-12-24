import Trjitt.Backend.Arm64Sym
import Trjitt.Backend.Arm64MemFront
import Trjitt.Backend.Arm64Reload

/-!
# One call of the ARM64 syscall helper

`emitSyscallHelperToBuf` writes the guest's registers and meter to the context, calls the host through
`ctx.syscall_trampoline`, fills the region tables again and loads the guest back. A host that left the
hint `TRJITT_HOST_REGIONS_UNCHANGED` keeps the tables as they are (`resume`). `syscallHelper` runs
it over the oracle machine: the state at the callee's first instruction is a `SyscallEntry`, so the
contract says what comes back, and the caller finds the context's guest in the registers and the exit
code in `xTmp1`.

`syscallHelper` is the whole: `Arm64MemRoutine` stands in front and may answer a memory call itself. Behind it, eleven words are an opt-in native leaf for the memory syscalls. It is taken only when the
ext-region table pointer is all ones, which no `GuestMapped` state allows.
-/

namespace Trjitt.Backend.Arm64SlowMem

open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.Arm64HostOracle
open Trjitt.Backend.X64HostOracle (HostLayout HostSide SideResult)
open Trjitt.Backend.Arm64BranchHost (flag_cmp64)

/-- A read sees only the memory. -/
theorem read_of_mem {n : Nat} {s t : ArmState} (h : t.mem = s.mem) (a : BitVec 64) (hn : n < 2 ^ 64) : read_mem_bytes n a t = read_mem_bytes n a s :=
  read_congr hn fun _ _ => congrFun h _

/-! ## The words -/

def leafWords : List (BitVec 32) :=
  [encodeLdr64 xTmp2 xCtx 33#12, encodeAddsImm64 31#5 xTmp2 1#12, encodeBcond Cond.ne 9#19,
   encodeLdr64 xTmp2 xCtx 34#12, encodeCbnz64 xTmp2 7#19, encodeLdr64 xTmp2 xCtx 23#12,
   encodeStp64Pre xCtx 30#5 31#5 (BitVec.ofInt 7 (-2)), encodeBlr xTmp2, encodeLdp64Post xCtx 30#5 31#5 2#7,
   encodeBcond Cond.lo 2#19, encodeRet 30#5]

/-- Write the guest and the request to the context. -/
def syncWords : List (BitVec 32) :=
  [encodeStp64Signed (gprOf 0) (gprOf 1) xCtx 0#7, encodeStp64Signed (gprOf 2) (gprOf 3) xCtx 2#7,
   encodeStp64Signed (gprOf 4) (gprOf 5) xCtx 4#7, encodeStp64Signed (gprOf 6) (gprOf 7) xCtx 6#7,
   encodeStp64Signed (gprOf 8) (gprOf 9) xCtx 8#7, encodeStp64Signed (gprOf 10) xCu xCtx 10#7,
   encodeStr32 31#5 xCtx 24#12, encodeStr32 xTmp1 xCtx 25#12, encodeStr32 31#5 xCtx 65#12]

/-- Without a trampoline the call aborts with code 7. -/
def trampWords : List (BitVec 32) :=
  [encodeLdr64 xTmp2 xCtx 22#12, encodeCbnz64 xTmp2 4#19, encodeMovz64 xTmp1 7#16 0#2, encodeStr32 xTmp1 xCtx 24#12,
   encodeRet 30#5]

def callWords : List (BitVec 32) :=
  [encodeStp64Pre xCtx 30#5 31#5 (BitVec.ofInt 7 (-2)), encodeBlr xTmp2, encodeLdp64Post xCtx 30#5 31#5 2#7]

/-- Take the hint and go on behind the rebuild. -/
def unchangedWords (ver : Version) : List (BitVec 32) :=
  [encodeLdr32 xTmp1 xCtx 65#12, encodeMovz64 xTmp2 0x8000#16 1#2, encodeCmpReg64 xTmp1 xTmp2, encodeBcond Cond.ne 3#19,
   encodeStr32 31#5 xCtx 65#12, encodeB (BitVec.ofInt 26 (Int.ofNat ((tableFillWords ver).length + 1)))]

/-- The call of the host, with the native leaf in front. -/
def helperWords (ver : Version) (fixed : Bool) : List (BitVec 32) :=
  leafWords ++ (syncWords ++ (trampWords ++ (callWords ++ ((unchangedWords ver ++ refillWords ver fixed) ++
    [encodeLdr32 xTmp1 xCtx 24#12, encodeRet 30#5]))))

theorem fill_length (ver : Version) (cfg : AgaveConfig) (hg : cfg.enableStackFrameGaps = false) :
    measureArm64InitRegionTablesWords ver cfg = (tableFillWords ver).length := by
  unfold measureArm64InitRegionTablesWords; rw [hg]; cases ver <;> rfl

def syscallWords (ver : Version) (fixed : Bool) : List (BitVec 32) := Arm64MemRoutine.memWords fixed ++ helperWords ver fixed

theorem emitWords_append (b : CodeBuf) (l l' : List (BitVec 32)) :
    b.emitArm64Words (l ++ l') = (b.emitArm64Words l).emitArm64Words l' := by
  induction l generalizing b with
  | nil => rfl
  | cons x l ih => exact ih _

theorem tableFill_emitted (b : CodeBuf) (ver : Version) (cfg : AgaveConfig) (hg : cfg.enableStackFrameGaps = false) :
    emitArm64InitRegionTables b ver cfg arm64RoWinTblOff arm64WrWinTblOff = b.emitArm64Words (tableFillWords ver) := by
  unfold emitArm64InitRegionTables
  simp only [hg, Bool.false_eq_true, ↓reduceIte]
  cases ver <;> rfl

/-- They are the words the emitter writes. -/
theorem syscallWords_emitted (b : CodeBuf) (ver : Version) (cfg : AgaveConfig) (hg : cfg.enableStackFrameGaps = false) :
    emitSyscallHelperToBuf b ver cfg = b.emitArm64Words (syscallWords ver (fixedFrame4K ver cfg)) := by
  unfold emitSyscallHelperToBuf syscallWords helperWords refillWords unchangedWords
  rw [Arm64MemRoutine.emitMemFront_eq]
  simp only [tableFill_emitted _ ver cfg hg, fill_length ver cfg hg, emitWords_append]
  cases fixedFrame4K ver cfg <;> rfl

/-! ## The guest in the context -/

/-- The bytes the sync writes. -/
def SyncArea (C a : Nat) : Prop := (C ≤ a ∧ a < C + 0x68) ∨ (C + 0x104 ≤ a ∧ a < C + 0x108)

/-- Straight stores to the context from `s`: registers unchanged, the cells `l` written. -/
structure Synced (base : BitVec 64) (j : Nat) (s : ArmState) (C : Nat) (l : List Cell) (t : ArmState) : Prop where
  run   : ∃ k, StepN arm64HostMachine k s t
  pc    : r .PC t = wordAddr base j
  err   : r .ERR t = .None
  prog  : t.program = s.program
  gpr   : ∀ rn, r (.GPR rn) t = r (.GPR rn) s
  cells : Cells t l
  mem   : ∀ x : BitVec 64, ¬ SyncArea C x.toNat → t.mem x = s.mem x

theorem Synced.store {base : BitVec 64} {j C : Nat} {s u : ArmState} {l : List Cell} (h : Synced base j s C l u)
    {a : BitVec 64} {n : Nat} {v : BitVec (n * 8)} (hw : ∃ t, Wrote base j u a n v t) (d : Nat)
    (ha : a = BitVec.ofNat 64 (C + d)) (hfit : C + d + n ≤ 2 ^ 64 ∧ 1 ≤ n ∧ n ≤ 16)
    (hd : ∀ c ∈ l, c.lo + c.n ≤ C + d ∨ C + d + n ≤ c.lo) (hp : ∀ x, C + d ≤ x → x < C + d + n → SyncArea C x) :
    ∃ t, Synced base (j + 1) s C (⟨BitVec.ofNat 64 (C + d), C + d, n, v⟩ :: l) t := by
  obtain ⟨t, w⟩ := hw
  obtain ⟨k, hk⟩ := h.run
  obtain ⟨l', m'⟩ := Track.store h.cells h.mem w.mem (C + d) ha hfit hd hp
  exact ⟨t, ⟨k + 1, hk.trans (.succ w.step (.zero _))⟩, w.pc, w.err, w.program.trans h.prog,
    fun rn => (w.gpr rn).trans (h.gpr rn), l', m'⟩

/-- What the sync leaves in the context at `C`. -/
def syncCells (s : ArmState) (C : Nat) : List Cell :=
  [⟨BitVec.ofNat 64 (C + 0x104), C + 0x104, 4, 0#32⟩,
   ⟨BitVec.ofNat 64 (C + 0x64), C + 0x64, 4, BitVec.setWidth 32 (r (.GPR xTmp1) s)⟩,
   ⟨BitVec.ofNat 64 (C + 0x60), C + 0x60, 4, 0#32⟩,
   ⟨BitVec.ofNat 64 (C + 80), C + 80, 16, pairOf s (gprOf 10) xCu⟩,
   ⟨BitVec.ofNat 64 (C + 64), C + 64, 16, pairOf s (gprOf 8) (gprOf 9)⟩,
   ⟨BitVec.ofNat 64 (C + 48), C + 48, 16, pairOf s (gprOf 6) (gprOf 7)⟩,
   ⟨BitVec.ofNat 64 (C + 32), C + 32, 16, pairOf s (gprOf 4) (gprOf 5)⟩,
   ⟨BitVec.ofNat 64 (C + 16), C + 16, 16, pairOf s (gprOf 2) (gprOf 3)⟩,
   ⟨BitVec.ofNat 64 (C + 0), C + 0, 16, pairOf s (gprOf 0) (gprOf 1)⟩]

/-- **The sync.** -/
theorem sync (base : BitVec 64) (i C : Nat) (s : ArmState) (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None)
    (hw : HasWords base i s syncWords) (hC : (r (.GPR xCtx) s).toNat = C) (hfit : C + 0x118 ≤ 2 ^ 64) :
    ∃ t, Synced base (i + 9) s C (syncCells s C) t := by
  have hCb : r (.GPR xCtx) s = BitVec.ofNat 64 C := by rw [← hC, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have pair : ∀ {j : Nat} {l : List Cell} {u : ArmState} (a b : BitVec 5) (imm : BitVec 7) (d : Nat), Synced base j s C l u →
      a ≠ 31#5 → b ≠ 31#5 → (BitVec.signExtend 64 imm <<< 3 : BitVec 64) = BitVec.ofNat 64 d → d + 16 ≤ 0x60 →
      (∀ c ∈ l, c.lo + c.n ≤ C + d ∨ C + d + 16 ≤ c.lo) →
      fetch_inst (wordAddr base j) s = some (encodeStp64Signed a b xCtx imm) →
      ∃ t, Synced base (j + 1) s C (⟨BitVec.ofNat 64 (C + d), C + d, 16, pairOf s a b⟩ :: l) t := by
    intro j l u a b imm d h ha hb he hd hl hf
    have hv : pairOf u a b = pairOf s a b := by unfold pairOf; rw [h.gpr a, h.gpr b]
    exact h.store (hv ▸ stpAt imm ha hb (by decide) h.pc h.err (fetch_prog h.prog hf)) d
      (by rw [h.gpr, hCb, he, ← BitVec.ofNat_add]) (by omega) hl (fun x h1 h2 => .inl (by omega))
  have h0 : Synced base i s C [] s := ⟨⟨0, .zero s⟩, hpc, herr, rfl, fun _ => rfl, Cells.nil s, fun _ _ => rfl⟩
  obtain ⟨t1, h1⟩ := pair (gprOf 0) (gprOf 1) 0#7 0 h0 (by decide) (by decide) (by decide) (by decide) (by simp) (hw 0 (by decide))
  obtain ⟨t2, h2⟩ := pair (gprOf 2) (gprOf 3) 2#7 16 h1 (by decide) (by decide) (by decide) (by decide) (by simp) (hw 1 (by decide))
  obtain ⟨t3, h3⟩ := pair (gprOf 4) (gprOf 5) 4#7 32 h2 (by decide) (by decide) (by decide) (by decide) (by simp <;> omega) (hw 2 (by decide))
  obtain ⟨t4, h4⟩ := pair (gprOf 6) (gprOf 7) 6#7 48 h3 (by decide) (by decide) (by decide) (by decide) (by simp <;> omega) (hw 3 (by decide))
  obtain ⟨t5, h5⟩ := pair (gprOf 8) (gprOf 9) 8#7 64 h4 (by decide) (by decide) (by decide) (by decide) (by simp <;> omega) (hw 4 (by decide))
  obtain ⟨t6, h6⟩ := pair (gprOf 10) xCu 10#7 80 h5 (by decide) (by decide) (by decide) (by decide) (by simp <;> omega) (hw 5 (by decide))
  obtain ⟨t7, h7⟩ := h6.store (str32zr (rn := xCtx) 24#12 (by decide) h6.pc h6.err (fetch_prog h6.prog (hw 6 (by decide)))) 0x60
    (by rw [h6.gpr, hCb, show (BitVec.zeroExtend 64 24#12 <<< 2 : BitVec 64) = BitVec.ofNat 64 0x60 by decide, ← BitVec.ofNat_add])
    (by omega) (by simp <;> omega) (fun x h1 h2 => .inl (by omega))
  obtain ⟨t8, h8⟩ := h7.store (str32 (rt := xTmp1) (rn := xCtx) 25#12 (by decide) (by decide) h7.pc h7.err
      (fetch_prog h7.prog (hw 7 (by decide)))) 0x64
    (by rw [h7.gpr, hCb, show (BitVec.zeroExtend 64 25#12 <<< 2 : BitVec 64) = BitVec.ofNat 64 0x64 by decide, ← BitVec.ofNat_add])
    (by omega) (by simp <;> omega) (fun x h1 h2 => .inl (by omega))
  rw [h7.gpr] at h8
  obtain ⟨t9, h9⟩ := h8.store (str32zr (rn := xCtx) 65#12 (by decide) h8.pc h8.err (fetch_prog h8.prog (hw 8 (by decide)))) 0x104
    (by rw [h8.gpr, hCb, show (BitVec.zeroExtend 64 65#12 <<< 2 : BitVec 64) = BitVec.ofNat 64 0x104 by decide, ← BitVec.ofNat_add])
    (by omega) (by simp <;> omega) (fun x h1 h2 => .inr (by omega))
  exact ⟨t9, h9⟩

/-- Halves of a stored pair. -/
theorem halves_of_pair {s t : ArmState} {a : BitVec 64} {x y : BitVec 5} (h : read_mem_bytes 16 a t = pairOf s x y) :
    read_mem_bytes 8 a t = r (.GPR x) s ∧ read_mem_bytes 8 (a + 8#64) t = r (.GPR y) s := by
  rw [read16_split] at h
  have h0 := congrArg (BitVec.extractLsb' 0 64) h
  have h1 := congrArg (BitVec.extractLsb' 64 64) h
  unfold pairOf at h0 h1
  rw [pair_lo, pair_lo] at h0
  rw [pair_hi, pair_hi] at h1
  exact ⟨h0, h1⟩

/-! ## The contract's answer -/

variable {ver : Version} {env : HostEnv} {sys : SyscallHandler} {L : HostLayout}

/-- The answer reads the context and the guest's memory, not the native stack, and stays true without the hint. -/
theorem syscallResult_frame {vm : VmState} {hash : UInt32} {t u : ArmState} (hwf : EnvWf env)
    (h : SyscallResult ver env sys L vm hash t)
    (hm : ∀ x : BitVec 64, x.toNat < env.stack.base.toNat ∨ env.stack.base.toNat + env.stack.len ≤ x.toNat →
      x.toNat < env.ctx.toNat + 0x104 ∨ env.ctx.toNat + 0x108 ≤ x.toNat → u.mem x = t.mem x)
    (hk : env.faultKind u = env.faultKind t ∨ env.faultKind u = 0#32) :
    SyscallResult ver env sys L vm hash u := by
  have hcs := hwf.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  dsimp only at hcs
  have cm : ∀ i, i < 0x118 → (i < 0x104 ∨ 0x108 ≤ i) → u.mem (env.ctx + BitVec.ofNat 64 i) = t.mem (env.ctx + BitVec.ofNat 64 i) := fun i hi h =>
    hm _ (by rw [hwf.ctx_add (by omega)]; omega) (by rw [hwf.ctx_add (by omega)]; omega)
  have f64 : ∀ o, o + 8 ≤ 0x100 → env.field64 u o = env.field64 t o := fun o ho => by
    refine read_congr (by decide) (fun k hk => ?_)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact cm _ (by omega) (by omega)
  have ec : env.exitCode u = env.exitCode t := by
    refine read_congr (by decide) (fun k hk => ?_)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact cm _ (by omega) (by omega)
  have holds : ∀ {vm' : VmState}, CtxHolds env vm' t → CtxHolds env vm' u := fun h =>
    ⟨fun i hi => (f64 _ (by omega)).trans (h.1 i hi), (f64 _ (by decide)).trans h.2⟩
  have mapped : ∀ {L' : HostLayout} {m : GuestMem}, GuestMapped ver env L' m t → GuestMapped ver env L' m u := fun h =>
    h.frame (fun sp hsp a h1 h2 => hm a (by
      have hd := (h.owned_sep sp hsp).2
      unfold HostSpan.disjoint at hd
      omega) (by
      have hd := (h.owned_sep sp hsp).1
      unfold HostSpan.disjoint HostEnv.ctxSpan at hd
      dsimp only at hd
      omega)) (fun i hi => cm i (by omega) (by omega))
  unfold SyscallResult at h ⊢
  cases hs : sys hash vm with
  | cont vm' =>
    rw [hs] at h
    obtain ⟨a, b, L', c, d, e, f⟩ := h
    exact ⟨ec.trans a, holds b, L', mapped c, d, e, fun h0 => f (hk.elim (fun h => h.symm.trans h0) fun h => absurd (h.symm.trans h0) (by decide))⟩
  | halt code vm' =>
    rw [hs] at h
    obtain ⟨a, b, c, L', d⟩ := h
    exact ⟨by rw [ec]; exact a, fun hc => ec.trans (b hc), holds c, L', mapped d⟩

/-! ## Behind the call -/

/-- The words that describe the flat regions tell every guest the context may stand for the same. -/
theorem RegionTables.same {L1 L2 : HostLayout} {m1 m2 : GuestMem} {F : Nat} {s t : ArmState} (h : RegionTables ver L1 m1 F t)
    (h1 : GuestMapped ver env L1 m1 s) (h2 : GuestMapped ver env L2 m2 s) : RegionTables ver L2 m2 F t := by
  obtain ⟨W, hW, h⟩ := h
  refine ⟨W, ⟨fun rid => ?_, fun rid => ?_, fun rid hr => ?_, fun rid hr => ?_, fun hv => ?_⟩, h⟩
  · exact (hW.ptr rid).trans ((h1.flat_ptr rid).symm.trans (h2.flat_ptr rid))
  · exact (hW.len rid).trans ((h1.flat_len rid).symm.trans (h2.flat_len rid))
  · exact (hW.wptr rid hr).trans ((h1.flat_ptr rid).symm.trans (h2.flat_ptr rid))
  · exact (hW.wlen rid hr).trans ((h1.flat_wlen rid hr).symm.trans (h2.flat_wlen rid hr))
  · have r1 := h1.rodata_vaddr
    have r2 := h2.rodata_vaddr
    rw [hv, ite_eq_right (by decide)] at r1 r2
    exact (hW.rodata hv).trans (r1.symm.trans r2)

/-- The state behind the loads, for a call that came back at `s`. `P`: the syscall continues. -/
structure Resumed (ver : Version) (env : HostEnv) (base : BitVec 64) (j F : Nat) (fixed : Bool) (P : Prop) (s t : ArmState) : Prop where
  run    : ∃ k, StepN arm64HostMachine k s t
  pc     : r .PC t = wordAddr base j
  err    : r .ERR t = .None
  prog   : t.program = s.program
  sp     : r (.GPR 31#5) t = r (.GPR 31#5) s
  gpr    : ∀ rn ∈ ([xCtx, 18#5, xCallDepth, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5] : List (BitVec 5)),
             r (.GPR rn) t = r (.GPR rn) s
  regs   : ∀ k : Fin 11, r (.GPR (sbpfGpr k.val)) t = env.field64 s (8 * k.val)
  cu     : r (.GPR xCu) t = env.field64 s 88
  top    : r (.GPR xFrameTop) t = env.field64 s 0x78 + (env.field64 s 80 - 0x200000000#64) - (if fixed then 4096#64 else 0#64)
  tables : P → ∀ {L' : HostLayout} {m : GuestMem}, GuestMapped ver env L' m s → RegionTables ver L' m F t
  mem    : ∀ x : BitVec 64, (x.toNat < F ∨ F + 160 ≤ x.toNat) → (x.toNat < env.ctx.toNat + 0x104 ∨ env.ctx.toNat + 0x108 ≤ x.toNat) → t.mem x = s.mem x
  hinted : env.faultKind t = env.faultKind s ∨ env.faultKind t = 0#32

/-- **Rebuild the tables or keep them, and load the guest.** -/
theorem resume (hwf : EnvWf env) (base : BitVec 64) (i F : Nat) (fixed : Bool) (P : Prop) (s : ArmState)
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None) (hw : HasWords base i s (unchangedWords ver ++ refillWords ver fixed))
    (hx : r (.GPR xCtx) s = env.ctx) (hF : (r (.GPR 29#5) s).toNat = F)
    (hlo : env.stack.base.toNat ≤ F) (hhi : F + 160 ≤ env.stack.base.toNat + env.stack.len)
    (keep : P → env.faultKind s = 0x80000000#32 → ∃ L' m, GuestMapped ver env L' m s ∧ RegionTables ver L' m F s) :
    ∃ t, Resumed ver env base (i + 6 + (refillWords ver fixed).length) F fixed P s t := by
  have hcc := hwf.ctx_canon
  have hsc := hwf.stack_canon
  have hcs := hwf.ctx_stack
  unfold HostSpan.canonicalLa48 la48UserLimit HostEnv.ctxSpan at hcc
  unfold HostSpan.canonicalLa48 la48UserLimit at hsc
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  dsimp only at hcc hcs
  obtain ⟨w0, w1⟩ := hw.append
  have w1 : HasWords base (i + 6) s (refillWords ver fixed) := w1
  obtain ⟨t1, c1, g1, _, e1⟩ := (Cur.start hpc herr).step (j := i + 1)
    (stepSpec_ldr32 _ (wordAddr base i) xTmp1 xCtx 65#12 (by decide) (by decide))
    ⟨hpc, w0 0 (by simp [unchangedWords])⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [hx, show (BitVec.zeroExtend 64 65#12 <<< 2 : BitVec 64) = BitVec.ofNat 64 0x104 by decide] at e1
  have e1 : r (.GPR xTmp1) t1 = BitVec.setWidth 64 (env.faultKind s) := e1
  obtain ⟨t2, c2, g2, _, e2⟩ := c1.step (j := i + 2)
    (stepSpec_movz64 _ (wordAddr base (i + 1)) xTmp2 0x8000#16 1#2 (by decide))
    ⟨c1.pc, c1.fetch (w0 1 (by simp [unchangedWords]))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have e2 : r (.GPR xTmp2) t2 = 0x80000000#64 := e2.trans (by decide)
  obtain ⟨t3, c3, g3, q3⟩ := c2.flag (flag_cmp64 (rn := xTmp1) (rm := xTmp2) (by decide) (by decide) (cond := .ne) (by decide)) (w0 2 (by simp [unchangedWords]))
  rw [g2.gpr xTmp1 (by decide), e1, e2] at q3
  have q3 : ConditionHolds Cond.ne t3 = (UInt64.ofBitVec (BitVec.setWidth 64 (env.faultKind s)) != UInt64.ofBitVec 0x80000000#64) := q3
  by_cases hk : env.faultKind s = 0x80000000#32
  · -- the hint: the tables stand
    rw [hk] at q3
    obtain ⟨t4, c4, g4, _⟩ := c3.step (j := i + 4) (stepSpec_bcond _ (wordAddr base (i + 3)) Cond.ne 3#19)
      ⟨c3.pc, c3.fetch (w0 3 (by simp [unchangedWords]))⟩ (fun u hu => by
        rw [hu, q3, ite_eq_right (by decide)]; exact wordAddr_succ _ _)
    have m4 : t4.mem = s.mem := (c4.widen (m' := regBit 13 ||| regBit 14 ||| flagsBit) (by decide)).frame.mem_eq_of_pure
    have o4 : ∀ rn, rn ≠ xTmp1 → rn ≠ xTmp2 → rn ≠ 31#5 → r (.GPR rn) t4 = r (.GPR rn) s := by
      intro rn n1 n2 n3
      have key : ∀ f : Fin 32, BitVec.ofFin f ≠ xTmp1 → BitVec.ofFin f ≠ xTmp2 → BitVec.ofFin f ≠ 31#5 → (((regBit 13 ||| regBit 14 ||| flagsBit) &&& regBit f.val) == 0) = true := by decide
      exact (c4.widen (m' := regBit 13 ||| regBit 14 ||| flagsBit) (by decide)).frame.gpr rn (key rn.toFin n1 n2 n3)
    have x4 : r (.GPR xCtx) t4 = env.ctx := (o4 _ (by decide) (by decide) (by decide)).trans hx
    have at104 : (env.ctx + BitVec.ofNat 64 0x104).toNat = env.ctx.toNat + 0x104 := hwf.ctx_add (by omega)
    obtain ⟨t5, w5⟩ := str32zr (rn := xCtx) 65#12 (by decide) c4.pc c4.frame.err (c4.fetch (w0 4 (by simp [unchangedWords])))
    rw [x4, show (BitVec.zeroExtend 64 65#12 <<< 2 : BitVec 64) = BitVec.ofNat 64 0x104 by decide] at w5
    have p5 : t5.program = s.program := w5.program.trans c4.frame.prog
    have mem5 : ∀ x : BitVec 64, (x.toNat < env.ctx.toNat + 0x104 ∨ env.ctx.toNat + 0x108 ≤ x.toNat) → t5.mem x = s.mem x := fun x h =>
      (congrFun w5.mem x).trans ((mem_write4_other _ _ _ _ (by omega) (by omega)).trans (congrFun m4 x))
    have k5 : env.faultKind t5 = 0#32 :=
      (read_congr (by decide) (fun _ _ => congrFun w5.mem _)).trans (read4_write4_same _ _ _ (by omega))
    have hT : (tableFillWords ver).length ≤ 100 := by cases ver <;> decide
    obtain ⟨t6, c6, g6, _⟩ := (Cur.start w5.pc w5.err).step (j := i + 5 + ((tableFillWords ver).length + 1))
      (stepSpec_b _ (wordAddr base (i + 4 + 1)) _)
      ⟨w5.pc, fetch_prog p5 (w0 5 (by simp [unchangedWords]))⟩ (fun u hu => by
        rw [hu]; exact branch26 base (i + 5) ((tableFillWords ver).length + 1) (by omega))
    have p6 : t6.program = s.program := c6.frame.prog.trans p5
    have m6 : t6.mem = t5.mem := c6.frame.mem_eq_of_pure
    have r6 : ∀ rn, r (.GPR rn) t6 = r (.GPR rn) t4 := fun rn => (g6.gpr rn (by simp)).trans (w5.gpr rn)
    have x6 : r (.GPR xCtx) t6 = env.ctx := (r6 _).trans x4
    have fld : ∀ o, o + 8 ≤ 0x104 → env.field64 t6 o = env.field64 s o := fun o ho =>
      read_congr (by decide) (fun k hk => (congrFun m6 _).trans (mem5 _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add, hwf.ctx_add (by omega)]; omega)))
    obtain ⟨_, w2⟩ := w1.append
    obtain ⟨w3, w4⟩ := w2.append
    have w3 : HasWords base (i + 5 + ((tableFillWords ver).length + 1)) s loadGuestWords := by
      rw [show i + 5 + ((tableFillWords ver).length + 1) = i + 6 + (tableFillWords ver).length by omega]; exact w3
    have w4 : HasWords base (i + 5 + ((tableFillWords ver).length + 1) + 6) s (loadTopWords fixed) := by
      rw [show i + 5 + ((tableFillWords ver).length + 1) + 6 = i + 6 + (tableFillWords ver).length + 6 by omega]; exact w4
    obtain ⟨t7, c7, regs7, cu7⟩ := loadGuest base _ t6 c6.pc c6.frame.err (fun k hk => fetch_prog p6 (w3 k hk)) (fun k => env.field64 s (8 * k))
      (fun k hk => by rw [x6]; exact fld _ (by omega))
    have m7 : t7.mem = t6.mem := c7.frame.mem_eq_of_pure
    obtain ⟨t8, c8, top8⟩ := loadTop base _ fixed t7 c7.pc c7.frame.err (fun k hk => fetch_prog (c7.frame.prog.trans p6) (w4 k hk)) (p := env.field64 s 0x78) (by
      rw [c7.frame.gpr _ (by decide), x6]
      exact (read_congr (by decide) (fun _ _ => congrFun m7 _)).trans (fld 0x78 (by decide)))
    have m8 : t8.mem = t5.mem := c8.frame.mem_eq_of_pure.trans (m7.trans m6)
    obtain ⟨k4, r4'⟩ := c4.run
    obtain ⟨k6, r6'⟩ := c6.run
    obtain ⟨k7, r7'⟩ := c7.run
    obtain ⟨k8, r8'⟩ := c8.run
    refine ⟨t8, ⟨_, ((r4'.trans (.succ w5.step (.zero _))).trans r6').trans (r7'.trans r8')⟩, c8.pc.trans ?_, c8.frame.err,
      c8.frame.prog.trans (c7.frame.prog.trans p6), c8.frame.sp.trans (c7.frame.sp.trans (c6.frame.sp.trans ((w5.gpr _).trans c4.frame.sp))), fun rn hrn => ?_,
      fun k => ?_, (c8.frame.gpr _ (by decide)).trans cu7, ?_, fun hP L' m hm => ?_, fun x _ h => (congrFun m8 x).trans (mem5 x h), .inr ?_⟩
    · congr 1
      simp only [refillWords, List.length_append]
      have : loadGuestWords.length = 6 := rfl
      omega
    · have key : ∀ rn ∈ ([xCtx, 18#5, xCallDepth, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5] : List (BitVec 5)),
          (((regBit 13 ||| regBit 14 ||| regBit 20) &&& regBit rn.toNat) == 0) = true ∧
            ((guestMask &&& regBit rn.toNat) == 0) = true ∧ rn ≠ xTmp1 ∧ rn ≠ xTmp2 ∧ rn ≠ 31#5 := by decide
      obtain ⟨a1, a2, a3, a4, a5⟩ := key rn hrn
      exact (c8.frame.gpr rn a1).trans ((c7.frame.gpr rn a2).trans ((r6 rn).trans (o4 rn a3 a4 a5)))
    · have key : ∀ k : Fin 11, (((regBit 13 ||| regBit 14 ||| regBit 20) &&& regBit (sbpfGpr k.val).toNat) == 0) = true := by decide
      exact (c8.frame.gpr _ (key k)).trans (regs7 k)
    · rw [top8, show r (.GPR (sbpfGpr 10)) t7 = env.field64 s 80 from regs7 10]
    · obtain ⟨L1, m1, h1, ht⟩ := keep hP hk
      exact (ht.congr (t := t8) (fun x a b => (congrFun m8 x).trans (mem5 x (by omega)))).same h1 hm
    · exact (read_congr (by decide) (fun _ _ => congrFun m8 _)).trans k5
  · -- no hint: rebuild
    have hne : (UInt64.ofBitVec (BitVec.setWidth 64 (env.faultKind s)) != UInt64.ofBitVec 0x80000000#64) = true := by
      rw [bne_iff_ne]
      intro h
      have h := congrArg (fun x : UInt64 => x.toBitVec.toNat) h
      have hl := (env.faultKind s).isLt
      simp only [BitVec.toNat_setWidth] at h
      refine hk (BitVec.eq_of_toNat_eq ?_)
      rw [Nat.mod_eq_of_lt (by omega)] at h
      exact h
    rw [hne] at q3
    obtain ⟨t4, c4, g4, _⟩ := c3.step (j := i + 6) (stepSpec_bcond _ (wordAddr base (i + 3)) Cond.ne 3#19)
      ⟨c3.pc, c3.fetch (w0 3 (by simp [unchangedWords]))⟩ (fun u hu => by
        rw [hu, q3]; exact branch19 base (i + 3) 3 (by decide))
    have c4 := c4.widen (m' := regBit 13 ||| regBit 14 ||| flagsBit) (by decide)
    have m4 : t4.mem = s.mem := c4.frame.mem_eq_of_pure
    have o4 : ∀ rn ∈ ([xCtx, 18#5, xCallDepth, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5] : List (BitVec 5)), r (.GPR rn) t4 = r (.GPR rn) s := by
      intro rn hrn
      have key : ∀ rn ∈ ([xCtx, 18#5, xCallDepth, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5] : List (BitVec 5)),
        (((regBit 13 ||| regBit 14 ||| flagsBit) &&& regBit rn.toNat) == 0) = true := by decide
      exact c4.frame.gpr rn (key rn hrn)
    have f4 : ∀ o, env.field64 t4 o = env.field64 s o := fun o => read_of_mem m4 _ (by decide)
    obtain ⟨t, h⟩ := refill ver env hwf base (i + 6) F fixed t4 c4.pc c4.frame.err (fun k hk => c4.fetch (w1 k hk))
      ((o4 _ (by simp)).trans hx) ((congrArg BitVec.toNat (o4 29#5 (by simp))).trans hF) hlo hhi (fun k => env.field64 s (8 * k)) (fun k _ => f4 _)
    obtain ⟨k4, r4⟩ := c4.run
    obtain ⟨k5, r5⟩ := h.run
    have fk : env.faultKind t = env.faultKind s := read_congr (by decide) (fun k hk =>
      (h.mem _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add, hwf.ctx_add (by omega)]; omega)).trans (congrFun m4 _))
    exact ⟨t, ⟨_, r4.trans r5⟩, h.pc, h.err, h.prog.trans c4.frame.prog, h.sp.trans c4.frame.sp, fun rn hrn => (h.gpr rn hrn).trans (o4 rn hrn),
      h.regs, h.cu, by rw [h.top, f4], fun _ _ _ hm => regionTables_of_fields hm (W := fun o => env.field64 t4 o) (fun o _ => (f4 o).symm) h.cells,
      fun x h1 _ => (h.mem x h1).trans (congrFun m4 x), .inl fk⟩

/-- What a call of the host leaves, for a call entered at `s` with the guest `vm`. -/
structure TrampBack (ver : Version) (env : HostEnv) (sys : SyscallHandler) (L : HostLayout) (vm : VmState) (hash : UInt32)
    (F : Nat) (fixed : Bool) (s t : ArmState) (g' : HostSide) : Prop where
  pc     : r .PC t = r (.GPR 30#5) s
  err    : r .ERR t = .None
  prog   : t.program = s.program
  sp     : r (.GPR 31#5) t = r (.GPR 31#5) s
  gpr    : ∀ rn ∈ ([xCtx, xCallDepth, 29#5, 30#5] : List (BitVec 5)), r (.GPR rn) t = r (.GPR rn) s
  -- the guest the context holds
  regs   : ∀ k : Fin 11, r (.GPR (sbpfGpr k.val)) t = env.field64 t (8 * k.val)
  cu     : r (.GPR xCu) t = env.cu t
  top    : r (.GPR xFrameTop) t = env.field64 t 0x78 + (env.field64 t 80 - 0x200000000#64) - (if fixed then 4096#64 else 0#64)
  code   : r (.GPR xTmp1) t = BitVec.setWidth 64 (env.exitCode t)
  result : SyscallResult ver env sys L vm hash t
  side   : SideResult sys vm hash g'
  tables : env.exitCode t = 0 → ∀ {L' : HostLayout} {m : GuestMem}, GuestMapped ver env L' m t → RegionTables ver L' m F t
  ready  : HostReady env t
  /-- The native stack from the caller's stack pointer up, except the region tables. -/
  above  : ∀ x : BitVec 64, (r (.GPR 31#5) s).toNat ≤ x.toNat → x.toNat < env.stack.base.toNat + env.stack.len →
             (x.toNat < F ∨ F + 160 ≤ x.toNat) → t.mem x = s.mem x

/-- **The helper behind the memory routine.** -/
theorem trampolineHelper (H : HostCallContract ver env sys) (base : BitVec 64) (j F : Nat) (fixed : Bool) (s : ArmState)
    {vm : VmState} {hash : UInt32} (hpc : r .PC s = wordAddr base j) (herr : r .ERR s = .None) (hsp : CheckSPAlignment s)
    (hw : HasWords base j s (helperWords ver fixed)) (hwf : EnvWf env) (hm : GuestMapped ver env L vm.mem s)
    (hL : L.Fixed vm.mem) (hrw : RegsWf vm) (htr : HostReady env s) (htab : RegionTables ver L vm.mem F s) (hx : r (.GPR xCtx) s = env.ctx) (hF : (r (.GPR 29#5) s).toNat = F)
    (hlo : env.stack.base.toNat + 16 ≤ (r (.GPR 31#5) s).toNat) (hSF : (r (.GPR 31#5) s).toNat ≤ F)
    (hhi : F + 160 ≤ env.stack.base.toNat + env.stack.len)
    (hregs : ∀ k : Fin 11, r (.GPR (sbpfGpr k.val)) s = (vm.regs[k.val]!).toBitVec) (hcu : r (.GPR xCu) s = vm.cu.toBitVec)
    (hid : BitVec.setWidth 32 (r (.GPR xTmp1) s) = hash.toBitVec) :
    ∃ k t g', StepN (oracleMachine H) k (s, .of vm) (t, g') ∧ TrampBack ver env sys L vm hash F fixed s t g' := by
  have hcc := hwf.ctx_canon
  have hsc := hwf.stack_canon
  have hcs := hwf.ctx_stack
  unfold HostSpan.canonicalLa48 la48UserLimit HostEnv.ctxSpan at hcc
  unfold HostSpan.canonicalLa48 la48UserLimit at hsc
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  dsimp only at hcc hcs
  obtain ⟨w0, hw⟩ := hw.append
  obtain ⟨w1, hw⟩ := hw.append
  obtain ⟨w2, hw⟩ := hw.append
  obtain ⟨w3, hw⟩ := hw.append
  obtain ⟨w4, w5⟩ := hw.append
  have w1 : HasWords base (j + 11) s syncWords := w1
  have w2 : HasWords base (j + 20) s trampWords := w2
  have w3 : HasWords base (j + 25) s callWords := w3
  have w4 : HasWords base (j + 28) s (unchangedWords ver ++ refillWords ver fixed) := w4
  rw [List.length_append, show (unchangedWords ver).length = 6 from rfl, ← Nat.add_assoc] at w5
  have w5 : HasWords base (j + 28 + 6 + (refillWords ver fixed).length) s [encodeLdr32 xTmp1 xCtx 24#12, encodeRet 30#5] := w5
  -- the leaf is not taken
  obtain ⟨t1, c1, g1, _, e1⟩ := (Cur.start hpc herr).step (j := j + 1)
    (stepSpec_ldr64 _ (wordAddr base j) xTmp2 xCtx 33#12 (by decide) (by decide))
    ⟨hpc, w0 0 (by decide)⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [hx, show (BitVec.zeroExtend 64 33#12 <<< 3 : BitVec 64) = BitVec.ofNat 64 0x108 by decide] at e1
  have e1 : r (.GPR xTmp2) t1 = L.extPtr := e1.trans hm.ext_ptr
  have hne : L.extPtr ≠ -1#64 := by
    have h := hm.owned_canon _ .table
    unfold HostSpan.canonicalLa48 la48UserLimit at h
    dsimp only at h
    intro he
    rw [he] at h
    have : (-1#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
    omega
  obtain ⟨t2, c2, g2, q2⟩ := c1.flag Arm64OpSimDiv.flag_cmn64 (w0 1 (by decide))
  rw [e1, decide_eq_false hne] at q2
  obtain ⟨t3, c3, g3, _⟩ := c2.step (j := j + 11) (stepSpec_bcond _ (wordAddr base (j + 2)) Cond.ne 9#19)
    ⟨c2.pc, c2.fetch (w0 2 (by decide))⟩ (fun u hu => by
      rw [hu, q2]; exact branch19 base (j + 2) 9 (by decide))
  have c3 := c3.widen (m' := regBit 14 ||| flagsBit) (by decide)
  have m3 : t3.mem = s.mem := c3.frame.mem_eq_of_pure
  have o3 : ∀ rn, rn ≠ xTmp2 → rn ≠ 31#5 → r (.GPR rn) t3 = r (.GPR rn) s := by
    intro rn n1 n2
    have key : ∀ f : Fin 32, BitVec.ofFin f ≠ xTmp2 → BitVec.ofFin f ≠ 31#5 → (((regBit 14 ||| flagsBit) &&& regBit f.val) == 0) = true := by decide
    exact c3.frame.gpr rn (key rn.toFin n1 n2)
  have sp3 : r (.GPR 31#5) t3 = r (.GPR 31#5) s := c3.frame.sp
  -- the guest goes to the context
  obtain ⟨t4, y4⟩ := sync base (j + 11) env.ctx.toNat t3 c3.pc c3.frame.err (w1.keep c3) (by rw [o3 _ (by decide) (by decide), hx]) (by omega)
  have mem4 : ∀ x : BitVec 64, ¬ SyncArea env.ctx.toNat x.toNat → t4.mem x = s.mem x :=
    fun x hx => (y4.mem x hx).trans (congrFun m3 x)
  have p4 : t4.program = s.program := y4.prog.trans c3.frame.prog
  have x4 : r (.GPR xCtx) t4 = env.ctx := (y4.gpr _).trans ((o3 _ (by decide) (by decide)).trans hx)
  have ctxAt : ∀ d, d ≤ 0x118 → env.ctx + BitVec.ofNat 64 d = BitVec.ofNat 64 (env.ctx.toNat + d) := by
    intro d hd
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have tr4 : env.tramp t4 = env.tramp s := by
    refine read_congr (by decide) (fun k hk => mem4 _ ?_)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hwf.ctx_add (by omega)]
    unfold SyncArea; omega
  obtain ⟨t5, c5, g5, _, e5⟩ := (Cur.start y4.pc y4.err).step (j := j + 21)
    (stepSpec_ldr64 _ (wordAddr base (j + 20)) xTmp2 xCtx 22#12 (by decide) (by decide))
    ⟨y4.pc, fetch_prog p4 (w2 0 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [x4, show (BitVec.zeroExtend 64 22#12 <<< 3 : BitVec 64) = BitVec.ofNat 64 0xB0 by decide] at e5
  have e5 : r (.GPR xTmp2) t5 = env.tramp s := e5.trans tr4
  obtain ⟨t6, c6, g6, _⟩ := c5.step (j := j + 25) (stepSpec_cbnz64 _ (wordAddr base (j + 21)) xTmp2 4#19 (by decide))
    ⟨c5.pc, c5.fetch (fetch_prog p4 (w2 1 (by decide)))⟩ (fun u hu => by
      rw [hu, ite_eq_left (by rw [e5]; exact htr.nonnull)]; exact branch19 base (j + 21) 4 (by decide))
  have m6 : t6.mem = t4.mem := c6.frame.mem_eq_of_pure
  have p6 : t6.program = s.program := c6.frame.prog.trans p4
  have o6 : ∀ rn, rn ≠ xTmp2 → r (.GPR rn) t6 = r (.GPR rn) t4 := fun rn hn =>
    (g6.gpr rn (by simp)).trans (g5.gpr rn (regBit_disj_of_ne (a := xTmp2) (b := rn) (Ne.symm hn)))
  have sp6 : r (.GPR 31#5) t6 = r (.GPR 31#5) s := (o6 _ (by decide)).trans ((y4.gpr _).trans sp3)
  have x6 : r (.GPR xCtx) t6 = env.ctx := (o6 _ (by decide)).trans x4
  -- the frame of the call
  have n16 : (r (.GPR 31#5) s - 16#64).toNat = (r (.GPR 31#5) s).toNat - 16 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
    have := (r (.GPR 31#5) s).isLt
    omega
  obtain ⟨t7, r7, pc7, er7, pg7, sp7, o7, m7⟩ := push base (j + 25) xCtx 30#5 (by decide) (by decide) t6 c6.pc c6.frame.err
    (CheckSPAlignment_of_r_sp_eq sp6 hsp) (fetch_prog p6 (w3 0 (by decide)))
  rw [sp6] at sp7 m7
  have lr6 : r (.GPR 30#5) t6 = r (.GPR 30#5) s := (o6 _ (by decide)).trans ((y4.gpr _).trans (o3 _ (by decide) (by decide)))
  rw [x6, lr6] at m7
  have mem7 : ∀ x : BitVec 64, ¬ SyncArea env.ctx.toNat x.toNat →
      (x.toNat < (r (.GPR 31#5) s).toNat - 16 ∨ (r (.GPR 31#5) s).toNat ≤ x.toNat) → t7.mem x = s.mem x := fun x h1 h2 =>
    (congrFun m7 x).trans ((mem_write16_other _ _ _ _ (by omega) (by omega)).trans ((congrFun m6 x).trans (mem4 x h1)))
  have ctx7 : ∀ d n, d + n ≤ 0x118 → n < 2 ^ 64 → read_mem_bytes n (env.ctx + BitVec.ofNat 64 d) t7 =
      read_mem_bytes n (env.ctx + BitVec.ofNat 64 d) t4 := fun d n hd hn =>
    read_congr hn (fun k hk => (congrFun m7 _).trans ((mem_write16_other _ _ _ _ (by omega) (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, hwf.ctx_add (by omega)]; omega)).trans (congrFun m6 _)))
  have p7 : t7.program = s.program := pg7.trans p6
  -- the callee's first instruction
  generalize hq : w .PC (r (.GPR xTmp2) t7) (w (.GPR 30#5) (r .PC t7 + 4#64) t7) = q
  have qm : q.mem = t7.mem := by rw [← hq]; simp only [ArmState.mem_w_eq_mem]
  have qr : ∀ rn : BitVec 5, rn ≠ 30#5 → r (.GPR rn) q = r (.GPR rn) t7 := by
    intro rn h; rw [← hq, r_of_w_different (by simp), r_of_w_different (by simp [h])]
  have qerr : r .ERR q = .None := by
    rw [← hq, r_of_w_different (by decide), r_of_w_different (by decide)]; exact er7
  have qprog : q.program = t7.program := by rw [← hq]; simp only [w_program]
  have rdq : ∀ d n, d + n ≤ 0x118 → n < 2 ^ 64 → read_mem_bytes n (env.ctx + BitVec.ofNat 64 d) q =
      read_mem_bytes n (env.ctx + BitVec.ofNat 64 d) t4 := fun d n hd hn =>
    (read_congr hn (fun _ _ => congrFun qm _)).trans (ctx7 d n hd hn)
  have cell : ∀ (d n : Nat) (val : BitVec (n * 8)), d + n ≤ 0x118 → n < 2 ^ 64 →
      (⟨BitVec.ofNat 64 (env.ctx.toNat + d), env.ctx.toNat + d, n, val⟩ : Cell) ∈ syncCells t3 env.ctx.toNat →
      read_mem_bytes n (env.ctx + BitVec.ofNat 64 d) q = val := by
    intro d n val hd hn hc
    rw [rdq d n hd hn, ctxAt d (by omega)]
    exact y4.cells.get hc
  have trq : HostReady env q := htr.congr hwf (fun x hx => by
    have := hwf.ready_apart hx
    exact (congrFun qm x).trans (mem7 x (by unfold SyncArea; omega) (by omega)))
  have spq : r (.GPR 31#5) q = r (.GPR 31#5) s - 16#64 := (qr _ (by decide)).trans sp7
  have reg3 : ∀ k : Fin 11, r (.GPR (sbpfGpr k.val)) t3 = (vm.regs[k.val]!).toBitVec := by
    intro k
    have ne : ∀ k : Fin 11, sbpfGpr k.val ≠ xTmp2 ∧ sbpfGpr k.val ≠ 31#5 := by decide
    exact (o3 _ (ne k).1 (ne k).2).trans (hregs k)
  have pairs : ∀ d a b, d + 16 ≤ 0x118 →
      (⟨BitVec.ofNat 64 (env.ctx.toNat + d), env.ctx.toNat + d, 16, pairOf t3 a b⟩ : Cell) ∈ syncCells t3 env.ctx.toNat →
      env.field64 q d = r (.GPR a) t3 ∧ env.field64 q (d + 8) = r (.GPR b) t3 := by
    intro d a b hd hc
    obtain ⟨h1, h2⟩ := halves_of_pair (cell d 16 _ hd (by decide) hc)
    refine ⟨h1, ?_⟩
    unfold HostEnv.field64
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact h2
  have entry : SyscallEntry ver env L vm hash q := by
    refine ⟨⟨(qr _ (by decide)).trans ((o7 _ (by decide)).trans x6), ?_, by rw [spq, n16]; omega, qerr⟩, ?_, ?_, ?_, hrw, ⟨fun i hi => ?_, ?_⟩, ?_, hL⟩
    · have ha : Aligned (r (.GPR 31#5) t7) 4 := by
        have := aligned_sub s hsp t7 (-1) (sp7.trans (sub_ofInt 1 (by decide)))
        simpa only [CheckSPAlignment, read_gpr, BitVec.setWidth_eq] using this
      rw [spq, ← sp7]
      exact aligned4_mod ha
    · exact cell 0x104 4 0#32 (by omega) (by decide) (by simp [syncCells])
    · refine (cell 0x64 4 (BitVec.setWidth 32 (r (.GPR xTmp1) t3)) (by omega) (by decide) (by simp [syncCells])).trans ?_
      rw [o3 _ (by decide) (by decide)]; exact hid
    · exact cell 0x60 4 0#32 (by omega) (by decide) (by simp [syncCells])
    · have a0 := pairs 0 (gprOf 0) (gprOf 1) (by omega) (by simp [syncCells])
      have a2 := pairs 16 (gprOf 2) (gprOf 3) (by omega) (by simp [syncCells])
      have a4 := pairs 32 (gprOf 4) (gprOf 5) (by omega) (by simp [syncCells])
      have a6 := pairs 48 (gprOf 6) (gprOf 7) (by omega) (by simp [syncCells])
      have a8 := pairs 64 (gprOf 8) (gprOf 9) (by omega) (by simp [syncCells])
      have a10 := pairs 80 (gprOf 10) xCu (by omega) (by simp [syncCells])
      match i, hi with
      | 0, _ => exact a0.1.trans (reg3 0)
      | 1, _ => exact a0.2.trans (reg3 1)
      | 2, _ => exact a2.1.trans (reg3 2)
      | 3, _ => exact a2.2.trans (reg3 3)
      | 4, _ => exact a4.1.trans (reg3 4)
      | 5, _ => exact a4.2.trans (reg3 5)
      | 6, _ => exact a6.1.trans (reg3 6)
      | 7, _ => exact a6.2.trans (reg3 7)
      | 8, _ => exact a8.1.trans (reg3 8)
      | 9, _ => exact a8.2.trans (reg3 9)
      | 10, _ => exact a10.1.trans (reg3 10)
    · exact (pairs 80 (gprOf 10) xCu (by omega) (by simp [syncCells])).2.trans ((o3 _ (by decide) (by decide)).trans hcu)
    · refine hm.frame (fun sp hsp' a h1 h2 => (congrFun qm a).trans (mem7 a ?_ ?_)) (fun i hi => (congrFun qm _).trans (mem7 _ ?_ ?_))
      · have hd := (hm.owned_sep sp hsp').1
        unfold HostSpan.disjoint HostEnv.ctxSpan at hd
        dsimp only at hd
        unfold SyncArea; omega
      · have hd := (hm.owned_sep sp hsp').2
        unfold HostSpan.disjoint at hd
        omega
      · unfold SyncArea; rw [hwf.ctx_add (by omega)]; omega
      · rw [hwf.ctx_add (by omega)]; omega
  obtain ⟨t8, g', hc⟩ := H.returns (g := .of vm) (.inr ⟨L, vm, hash, entry, rfl⟩)
  obtain ⟨hres, hside⟩ := H.sys_sound hc entry
  have ab := H.aapcs hc
  have ht7 : r (.GPR xTmp2) t7 = env.tramp t7 := by
    rw [o7 _ (by decide), g6.gpr _ (by simp), e5]
    exact ((ctx7 0xB0 8 (by decide) (by decide)).trans tr4).symm
  obtain ⟨st8, pc8⟩ := blr_call H er7 (by decide) (by rw [pc7]; exact fetch_prog p7 (w3 1 (by decide)))
    ((o7 _ (by decide)).trans x6) ht7 (by
      rw [show env.tramp t7 = env.tramp s from (ctx7 0xB0 8 (by decide) (by decide)).trans tr4]; exact htr.outside)
    (t := t8) (g' := g') (by rw [hq]; exact hc)
  have p8 : t8.program = s.program := ab.program.trans (qprog.trans p7)
  have sp8 : r (.GPR 31#5) t8 = r (.GPR 31#5) s - 16#64 := ab.sp.trans spq
  have high : ∀ x : BitVec 64, (r (.GPR 31#5) s).toNat - 16 ≤ x.toNat → x.toNat < env.stack.base.toNat + env.stack.len →
      t8.mem x = t7.mem x := fun x h1 h2 =>
    (ab.frames x (by rw [spq, n16]; exact h1) h2).trans (congrFun qm x)
  have keep8 : ∀ rn : BitVec 5, 19 ≤ rn.toNat → rn.toNat ≤ 29 → r (.GPR rn) t8 = r (.GPR rn) s := by
    intro rn h1 h2
    have ne : rn ≠ 30#5 ∧ rn ≠ 31#5 ∧ rn ≠ xTmp2 := by
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> revert h1 h2 <;> decide
    exact (ab.saved rn h1 h2).trans ((qr rn ne.1).trans ((o7 rn ne.2.1).trans ((o6 rn ne.2.2).trans ((y4.gpr rn).trans
      (o3 rn ne.2.2 ne.2.1)))))
  -- `x0` and `x30` again
  obtain ⟨t9, r9, pc9, er9, pg9, sp9, a9, b9, o9, m9⟩ := pop base (j + 27) xCtx 30#5 (by decide) (by decide) (by decide) t8
    (pc8.trans (by rw [pc7]; exact wordAddr_succ _ _)) ab.err (aligned_sub s hsp t8 (-1) (sp8.trans (sub_ofInt 1 (by decide))))
    (fetch_prog p8 (w3 2 (by decide))) (x := env.ctx) (y := r (.GPR 30#5) s) (by
      rw [sp8, read_congr (s := t7) (by decide) (fun k hk => high _ (by rw [add_toNat (by rw [n16]; omega), n16]; omega)
        (by rw [add_toNat (by rw [n16]; omega), n16]; omega)), read_congr (by decide) (fun k _ => congrFun m7 _)]
      exact read16_write16_same _ _ _ (by rw [n16]; omega))
  have p9 : t9.program = s.program := pg9.trans p8
  have sp9' : r (.GPR 31#5) t9 = r (.GPR 31#5) s := by rw [sp9, sp8, BitVec.sub_add_cancel]
  have keep9 : ∀ rn : BitVec 5, 19 ≤ rn.toNat → rn.toNat ≤ 29 → r (.GPR rn) t9 = r (.GPR rn) s := by
    intro rn h1 h2
    have ne : rn ≠ 31#5 ∧ rn ≠ xCtx ∧ rn ≠ 30#5 := by
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> revert h1 h2 <;> decide
    exact (o9 rn ne.1 ne.2.1 ne.2.2).trans (keep8 rn h1 h2)
  -- the tables, kept or made again, and the guest
  have at9 : ∀ x : BitVec 64, F ≤ x.toNat → x.toNat < F + 160 → t9.mem x = s.mem x := fun x h1 h2 =>
    (congrFun m9 x).trans ((high x (by omega) (by omega)).trans (mem7 x (by unfold SyncArea; omega) (.inr (by omega))))
  obtain ⟨t10, h10⟩ := resume (ver := ver) hwf base (j + 28) F fixed (env.exitCode t9 = 0) t9 pc9 er9 (fun k hk => fetch_prog p9 (w4 k hk)) a9
    ((congrArg BitVec.toNat (keep9 29#5 (by decide) (by decide))).trans hF) (by omega) hhi (fun h0 hk => by
      have e0 : env.exitCode t8 = 0 := (read_of_mem m9 _ (by decide)).symm.trans h0
      have ek : env.faultKind t8 = 0x80000000#32 := (read_of_mem m9 _ (by decide)).symm.trans hk
      unfold SyscallResult at hres
      cases hs : sys hash vm with
      | halt code vm' => rw [hs] at hres; exact absurd e0 hres.1
      | cont vm' =>
        rw [hs] at hres
        obtain ⟨-, -, L', hmap, -, -, hh⟩ := hres
        obtain ⟨h1, h2⟩ := hh ek
        exact ⟨L', vm'.mem, hmap.frame (fun _ _ a _ _ => congrFun m9 a) (fun _ _ => congrFun m9 _), (htab.congr at9).relayout h1 h2⟩)
  have out10 : ∀ x : BitVec 64, x.toNat < env.stack.base.toNat ∨ env.stack.base.toNat + env.stack.len ≤ x.toNat →
      x.toNat < env.ctx.toNat + 0x104 ∨ env.ctx.toNat + 0x108 ≤ x.toNat → t10.mem x = t8.mem x := fun x hx hk => (h10.mem x (by omega) hk).trans (congrFun m9 x)
  have p10 : t10.program = s.program := h10.prog.trans p9
  -- the exit code
  obtain ⟨t11, c11, g11, _, e11⟩ := (Cur.start h10.pc h10.err).step (j := j + 28 + 6 + (refillWords ver fixed).length + 1)
    (stepSpec_ldr32 _ _ xTmp1 xCtx 24#12 (by decide) (by decide))
    ⟨h10.pc, fetch_prog p10 (w5 0 (by simp))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  have x10 : r (.GPR xCtx) t10 = env.ctx := (h10.gpr _ (by simp)).trans a9
  rw [x10, show (BitVec.zeroExtend 64 24#12 <<< 2 : BitVec 64) = BitVec.ofNat 64 0x60 by decide] at e11
  obtain ⟨g12, pc12⟩ := (stepSpec_ret defaultZoneMap (wordAddr base (j + 28 + 6 + (refillWords ver fixed).length + 1)) 30#5).sound t11
    c11.frame.err ⟨c11.pc, c11.fetch (fetch_prog p10 (w5 1 (by simp)))⟩
  have r12 := stepN_arm64HostMachine_of_runSteps 1 t11
  generalize runSteps stepi_arm64_ext 1 t11 = t12 at g12 pc12 r12
  have m12 : t12.mem = t10.mem := g12.mem_eq_of_pure.trans g11.mem_eq_of_pure
  have o12 : ∀ rn, rn ≠ xTmp1 → r (.GPR rn) t12 = r (.GPR rn) t10 := fun rn hn =>
    (g12.gpr rn (by simp)).trans (g11.gpr rn (regBit_disj_of_ne (a := xTmp1) (b := rn) (Ne.symm hn)))
  have ctxm : ∀ i, i < 0x118 → (i < 0x104 ∨ 0x108 ≤ i) → t12.mem (env.ctx + BitVec.ofNat 64 i) = t9.mem (env.ctx + BitVec.ofNat 64 i) := fun i hi h =>
    (congrFun m12 _).trans (h10.mem _ (by rw [hwf.ctx_add (by omega)]; omega) (by rw [hwf.ctx_add (by omega)]; omega))
  have f12 : ∀ o, o + 8 ≤ 0x100 → env.field64 t12 o = env.field64 t9 o := fun o ho =>
    read_congr (by decide) (fun k hk => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ctxm _ (by omega) (by omega))
  have x12 : env.exitCode t12 = env.exitCode t9 :=
    read_congr (by decide) (fun k hk => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ctxm _ (by omega) (by omega))
  have kind12 : env.faultKind t12 = env.faultKind t8 ∨ env.faultKind t12 = 0#32 := by
    have e : env.faultKind t12 = env.faultKind t10 := read_of_mem m12 _ (by decide)
    rw [e]
    exact h10.hinted.imp (fun h => h.trans (read_of_mem m9 _ (by decide))) id
  have res12 : SyscallResult ver env sys L vm hash t12 :=
    syscallResult_frame hwf hres (fun x hx hk => (congrFun m12 x).trans (out10 x hx hk)) kind12
  obtain ⟨k3, r3⟩ := c3.run
  obtain ⟨k4, r4⟩ := y4.run
  obtain ⟨k6, r6⟩ := c6.run
  obtain ⟨k10, r10⟩ := h10.run
  obtain ⟨k11, r11⟩ := c11.run
  have run7 := ((r3.trans r4).trans r6).trans (.succ r7 (.zero _))
  have run12 := ((StepN.succ r9 (.zero _)).trans r10).trans (r11.trans r12)
  refine ⟨_, t12, g', ((stepN_oracle H _ run7).trans st8).trans (stepN_oracle H _ run12), ?_, g12.err,
    g12.prog.trans (g11.prog.trans p10), (g12.sp.trans g11.sp).trans (h10.sp.trans sp9'), fun rn hrn => ?_, fun k => ?_, ?_, ?_, ?_,
    res12, hside, fun h0 {L' m'} hm' => ?_, ?_, fun x h1 h2 h3 => ?_⟩
  · rw [pc12, g11.gpr _ (by decide), h10.gpr _ (by simp), b9]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrn
    rcases hrn with rfl | rfl | rfl | rfl
    · exact (o12 _ (by decide)).trans (x10.trans hx.symm)
    · exact (o12 _ (by decide)).trans ((h10.gpr _ (by simp)).trans (keep9 _ (by decide) (by decide)))
    · exact (o12 _ (by decide)).trans ((h10.gpr _ (by simp)).trans (keep9 _ (by decide) (by decide)))
    · exact (o12 _ (by decide)).trans ((h10.gpr _ (by simp)).trans b9)
  · have ne : ∀ k : Fin 11, sbpfGpr k.val ≠ xTmp1 := by decide
    exact (o12 _ (ne k)).trans ((h10.regs k).trans (f12 _ (by omega)).symm)
  · exact (o12 _ (by decide)).trans (h10.cu.trans (f12 88 (by decide)).symm)
  · rw [o12 _ (by decide), h10.top, f12 0x78 (by decide), f12 80 (by decide)]
  · refine (g12.gpr _ (by simp)).trans (e11.trans (congrArg _ ?_))
    exact read_congr (by decide) (fun _ _ => (congrFun m12 _).symm)
  · have hm9 : GuestMapped ver env L' m' t9 := hm'.frame (fun sp hsp a h1 h2 => by
      have d1 := (hm'.owned_sep sp hsp).1
      have d2 := (hm'.owned_sep sp hsp).2
      unfold HostSpan.disjoint HostEnv.ctxSpan at d1
      unfold HostSpan.disjoint at d2
      dsimp only at d1
      exact ((congrFun m12 a).trans (h10.mem a (by omega) (by omega))).symm) (fun i hi => (ctxm i (by omega) (by omega)).symm)
    exact (h10.tables (x12.symm.trans h0) hm9).congr (fun x _ _ => congrFun m12 x)
  · refine (ab.ready trq).congr hwf (fun x hx => (congrFun m12 x).trans (out10 x (hwf.ready_apart hx).1 ?_))
    have := (hwf.ready_apart hx).2
    omega
  · refine (congrFun m12 x).trans ((h10.mem x h3 (by omega)).trans ((congrFun m9 x).trans ((high x (by omega) h2).trans (mem7 x ?_ (.inr h1)))))
    unfold SyncArea; omega

#trjitt_verify_axioms RegionTables.same
#trjitt_verify_axioms resume
/-! ## The memory routine in front -/

/-- The registers hold the guest `vm`. -/
def GuestIn (vm : VmState) (t : ArmState) : Prop := (∀ k : Fin 11, r (.GPR (sbpfGpr k.val)) t = (vm.regs[k.val]!).toBitVec) ∧ r (.GPR xCu) t = vm.cu.toBitVec

/-- **What the helper hands back**: the handler's answer in the registers and in the regions, wherever it was worked out. -/
def SysEnd (ver : Version) (env : HostEnv) (sys : SyscallHandler) (L : HostLayout) (vm : VmState) (hash : UInt32) (F : Nat) (fixed : Bool) (t : ArmState) (g' : HostSide) : Prop :=
  match sys hash vm with
  | .cont vm' =>
    r (.GPR xTmp1) t = 0#64 ∧ GuestIn vm' t ∧ g' = .of vm' ∧
    ∃ L' : HostLayout, GuestMapped ver env L' vm'.mem t ∧ (L.Fixed vm.mem → L'.Fixed vm'.mem) ∧ L'.flatPtr .stack = L.flatPtr .stack ∧ RegionTables ver L' vm'.mem F t ∧
      r (.GPR xFrameTop) t = L'.flatPtr .stack + ((vm'.regs[10]!).toBitVec - 0x200000000#64) - (if fixed then 4096#64 else 0#64)
  | .halt code vm' =>
    r (.GPR xTmp1) t = BitVec.setWidth 64 (env.exitCode t) ∧ env.exitCode t ≠ 0 ∧ (code ≠ .syscallAbort → env.exitCode t = code.toUInt32.toBitVec) ∧ GuestIn vm' t

/-- What the caller of the helper finds, for a call entered at `s` with the guest `vm`. -/
structure SysBack (ver : Version) (env : HostEnv) (sys : SyscallHandler) (L : HostLayout) (vm : VmState) (hash : UInt32)
    (F : Nat) (fixed : Bool) (base : BitVec 64) (img : ByteArray) (s t : ArmState) (g' : HostSide) : Prop where
  pc     : r .PC t = r (.GPR 30#5) s
  err    : r .ERR t = .None
  loaded : CodeBuf.LoadedArm64 t base img
  sp     : r (.GPR 31#5) t = r (.GPR 31#5) s
  gpr    : ∀ rn ∈ ([xCtx, xCallDepth, 29#5, 30#5] : List (BitVec 5)), r (.GPR rn) t = r (.GPR rn) s
  done   : SysEnd ver env sys L vm hash F fixed t g'
  ready  : HostReady env t
  /-- The native stack from the caller's stack pointer up, except the region tables. -/
  above  : ∀ x : BitVec 64, (r (.GPR 31#5) s).toNat ≤ x.toNat → x.toNat < env.stack.base.toNat + env.stack.len →
             (x.toNat < F ∨ F + 160 ≤ x.toNat) → t.mem x = s.mem x

/-- The host's answer in the context is what the reload leaves in the registers. -/
theorem TrampBack.done {F : Nat} {fixed : Bool} {s t : ArmState} {g' : HostSide} {vm : VmState} {hash : UInt32} (T : TrampBack ver env sys L vm hash F fixed s t g') :
    SysEnd ver env sys L vm hash F fixed t g' := by
  have res := T.result
  have side := T.side
  have code := T.code
  unfold SyscallResult at res
  unfold SysEnd
  have guest : ∀ {vm' : VmState}, CtxHolds env vm' t → GuestIn vm' t := fun h => ⟨fun k => (T.regs k).trans (h.1 k.val k.isLt), T.cu.trans h.2⟩
  cases hs : sys hash vm with
  | cont vm' =>
    rw [hs] at res
    obtain ⟨h0, hh, L', hm, hf, hp, _⟩ := res
    refine ⟨by rw [code, h0]; rfl, guest hh, side vm' hs, L', hm, hf, hp, T.tables h0 hm, ?_⟩
    rw [T.top, show env.field64 t 0x78 = L'.flatPtr .stack from hm.flat_ptr .stack, show env.field64 t 80 = (vm'.regs[10]!).toBitVec from hh.1 10 (by decide)]
  | halt c vm' =>
    rw [hs] at res
    obtain ⟨h0, hc, hh, _⟩ := res
    exact ⟨code, h0, hc, guest hh⟩

theorem regs_zero (xs : Array UInt64) {j : Nat} (h : j ≠ 0) : (xs.set! 0 0)[j]! = xs[j]! := by
  rw [Array.set!_eq_setIfInBounds]
  simp [getElem!_def, Array.getElem?_setIfInBounds, Ne.symm h]

open Trjitt.Backend.Arm64MemRoutine in
/-- **The syscall helper.** Either the routine in front answers the call as the handler does, or the host does. -/
theorem syscallHelper (H : HostCallContract ver env sys) (base : BitVec 64) (img : ByteArray) (j F : Nat) (fixed : Bool) (s : ArmState)
    {vm : VmState} {hash : UInt32} (hpc : r .PC s = wordAddr base j) (herr : r .ERR s = .None) (hsp : CheckSPAlignment s) (hl : CodeBuf.LoadedArm64 s base img)
    (hw : ∀ s : ArmState, CodeBuf.LoadedArm64 s base img → HasWords base j s (syscallWords ver fixed)) (hwf : EnvWf env) (hm : GuestMapped ver env L vm.mem s) (htab : RegionTables ver L vm.mem F s)
    (hL : L.Fixed vm.mem) (hrw : RegsWf vm) (htr : HostReady env s) (hx : r (.GPR xCtx) s = env.ctx) (hF : (r (.GPR 29#5) s).toNat = F)
    (hlo : env.stack.base.toNat + 48 ≤ (r (.GPR 31#5) s).toNat) (hSF : (r (.GPR 31#5) s).toNat ≤ F)
    (hhi : F + 160 ≤ env.stack.base.toNat + env.stack.len)
    (hregs : ∀ k : Fin 11, r (.GPR (sbpfGpr k.val)) s = (vm.regs[k.val]!).toBitVec) (hcu : r (.GPR xCu) s = vm.cu.toBitVec) (h0 : 0 ≤ vm.cu.toInt)
    (hid : BitVec.setWidth 32 (r (.GPR xTmp1) s) = hash.toBitVec) :
    ∃ k t g', StepN (oracleMachine H) k (s, .of vm) (t, g') ∧ SysBack ver env sys L vm hash F fixed base img s t g' := by
  have hsc := hwf.stack_canon
  have hcs := hwf.ctx_stack
  unfold HostSpan.canonicalLa48 la48UserLimit at hsc
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  dsimp only at hcs
  let S : Site := ⟨base, img, j, fixed, fun s h => (hw s h).append.1⟩
  have al : Aligned (r (.GPR 31#5) s) 4 := by simpa only [CheckSPAlignment, read_gpr, BitVec.setWidth_eq] using hsp
  have o : At S 0 (Arm64Cold.here s) s := Arm64Cold.On.start herr ⟨hl, hpc⟩
  have R : Ready ver env L vm.mem F (Arm64Cold.here s) s := ⟨hm, htab, hwf, hx, by
    show r (.GPR 29#5) s = _
    rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq], al, show env.stack.base.toNat + 32 ≤ (r (.GPR 31#5) s).toNat ∧ _ from ⟨by omega, hSF, hhi⟩⟩
  -- the handler the routine is measured by
  obtain ⟨c, hg, hc⟩ : ∃ c : SvmSyscalls.SyscallCfg, c.vm.enableStackFrameGaps = false ∧
      (env.answers = true → ∀ hash ∈ MemSyscalls.memHashes, ∀ vm, sys hash vm = SvmSyscalls.solanaBuiltinSyscallHandler c hash vm) := by
    by_cases ha : env.answers = true
    · obtain ⟨cfg, hg, c, rfl, h⟩ := H.mem ha
      exact ⟨c, hg, fun _ => h⟩
    · exact ⟨{ vm := { (default : AgaveConfig) with enableStackFrameGaps := false } }, rfl, fun h => absurd h ha⟩
  have arg : ∀ k : Fin 11, k.val.toUInt8.toNat = k.val := by decide
  have reg : ∀ k : Fin 11, r (.GPR (sbpfGpr k.val)) s = (vm.getReg k.val.toUInt8).toBitVec := fun k => by
    rw [hregs k]; unfold VmState.getReg; rw [arg k]
  obtain ⟨k1, u, run, out⟩ := mem_run (c := c) (vm := vm) (hash := hash) (F := F) o R rfl hlo hg (reg 1) (reg 2) (reg 3) (reg 4) hcu hid h0
  have lift := stepN_oracle H (.of vm) run
  rcases out with ⟨z', ou, sm, qu⟩ | ⟨leave, hmem, m', hh, A⟩
  · -- refused: the helper from the word behind the routine
    have same : ∀ rn, rn ∉ ([14#5, 15#5, 16#5, 17#5] : List (BitVec 5)) → r (.GPR rn) u = r (.GPR rn) s := fun rn h => (ou.gpr rn).trans (sm rn h)
    have quiet : ∀ a : BitVec 64, ¬ ((r (.GPR 31#5) s).toNat - 48 ≤ a.toNat ∧ a.toNat < (r (.GPR 31#5) s).toNat) → ¬ Hint env.ctx a → u.mem a = s.mem a := fun a h1 h2 =>
      (congrFun ou.mem a).trans (qu a h1 h2)
    have sp := same 31#5 (by decide)
    have wu := (hw u ou.at'.1).append.2
    rw [memWords_length] at wu
    obtain ⟨k2, t, g', r2, T⟩ := trampolineHelper H base (j + 426) F fixed u (vm := vm) (hash := hash) ou.at'.2 ou.err (CheckSPAlignment_of_r_sp_eq sp hsp) wu hwf
      (hm.frame (fun o ho a h1 h2 => quiet a (by have hd := (hm.owned_sep o ho).2; unfold HostSpan.disjoint at hd; omega)
          (by have hd := (hm.owned_sep o ho).1; unfold HostSpan.disjoint HostEnv.ctxSpan at hd; dsimp only at hd; unfold Hint; omega))
        (fun i hi => quiet _ (by rw [hwf.ctx_add (by omega)]; omega) (by unfold Hint; rw [hwf.ctx_add (by omega)]; omega)))
      hL hrw (htr.congr hwf (fun x hx => by
        have h1 := hwf.ready_apart hx
        have h2 := hwf.ctx_code
        unfold ReadyByte at hx
        unfold HostSpan.disjoint HostEnv.ctxSpan at h2
        dsimp only at h2
        exact quiet x (by omega) (by unfold Hint; omega)))
      (htab.congr (fun x h1 h2 => quiet x (by omega) (by unfold Hint; omega)))
      ((same _ (by decide)).trans hx) (by rw [same _ (by decide)]; exact hF) (by rw [sp]; omega) (by rw [sp]; exact hSF) hhi
      (fun k => (same _ (by revert k; decide)).trans (hregs k)) ((same _ (by decide)).trans hcu) (by rw [same _ (by decide)]; exact hid)
    refine ⟨_, t, g', lift.trans r2, T.pc.trans (same _ (by decide)), T.err, loadedArm64_of_program_eq ou.at'.1 T.prog, T.sp.trans sp, fun rn hrn => (T.gpr rn hrn).trans (same rn ?_), T.done, T.ready,
      fun x h1 h2 h3 => (T.above x (by rw [sp]; exact h1) h2 h3).trans (quiet x (by omega) (by unfold Hint; omega))⟩
    revert hrn
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl) <;> decide
  · -- answered
    have ans : env.answers = true := hm.leave ((Arm64Walk.read_state _ _ _).trans leave)
    have hsys := (hc ans hash hmem vm).trans hh
    have off : ∀ {x : BitVec 64}, ReadyByte env x → u.mem x = s.mem x := fun {x} hx => by
      have h1 := hwf.ready_apart hx
      have h2 := hwf.ctx_code
      have h3 := fun sp ho => hm.ready_apart hx (sp := sp) ho
      unfold ReadyByte at hx
      unfold HostSpan.disjoint HostEnv.ctxSpan at h2
      dsimp only at h2
      exact A.mem x (by show ¬ ((r (.GPR 31#5) s).toNat - 48 ≤ x.toNat ∧ x.toNat < (r (.GPR 31#5) s).toNat); omega) (by unfold Hint; omega) h3
    have stk : ∀ x : BitVec 64, (r (.GPR 31#5) s).toNat ≤ x.toNat → x.toNat < env.stack.base.toNat + env.stack.len → u.mem x = s.mem x := fun x h1 h2 =>
      A.mem x (by show ¬ (_ ∧ x.toNat < (r (.GPR 31#5) s).toNat); omega) (by unfold Hint; omega) (fun sp ho => by have hd := (hm.owned_sep sp ho).2; unfold HostSpan.disjoint at hd; omega)
    refine ⟨_, u, .of vm, lift, A.pc, A.err, A.loaded, A.gpr _ (by decide), fun rn hrn => A.gpr rn ?_, ?_, htr.congr hwf (fun x hx => off hx), fun x h1 h2 _ => stk x h1 h2⟩
    · revert hrn
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl | rfl | rfl) <;> decide
    · unfold SysEnd
      rw [hsys]
      have hz : 11 ≤ vm.regs.size := hrw
      refine ⟨A.code, ⟨fun k => ?_, A.cu.trans ?_⟩, rfl, L, A.mapped, A.fixed, rfl, (htab.congr (fun x h1 h2 => stk x (by omega) (by omega))).relayout rfl A.layout, ?_⟩
      · by_cases e : k = 0
        · subst e
          refine A.r0.trans ?_
          show _ = ((vm.regs.set! 0 0)[0]!).toBitVec
          rw [getElem!_pos _ 0 (by simp [Array.set!_eq_setIfInBounds]; omega)]
          simp [Array.set!_eq_setIfInBounds]
        · have ne : ∀ k : Fin 11, k ≠ 0 → sbpfGpr k.val ∉ ([1#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 20#5] : List (BitVec 5)) := by decide
          refine (A.gpr _ (ne k e)).trans ((hregs k).trans ?_)
          show _ = ((vm.regs.set! 0 0)[k.val]!).toBitVec
          rw [regs_zero _ (fun h => e (Fin.ext h))]
      · show r (.GPR xCu) s - 10#64 = (vm.cu - 10).toBitVec
        rw [hcu]; rfl
      · refine A.top.trans ?_
        show L.flatPtr .stack + (r (.GPR 11#5) s - _) - _ = L.flatPtr .stack + (((vm.regs.set! 0 0)[10]!).toBitVec - _) - _
        rw [regs_zero _ (by decide), show (vm.regs[10]!).toBitVec = r (.GPR 11#5) s from (hregs 10).symm]

#trjitt_verify_axioms syscallWords_emitted
#trjitt_verify_axioms trampolineHelper
#trjitt_verify_axioms sync
#trjitt_verify_axioms syscallResult_frame
#trjitt_verify_axioms syscallHelper

end Trjitt.Backend.Arm64SlowMem
