-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64Funded
import Trjitt.Backend.X64FundedMulti3Memory
import Trjitt.Backend.X64FundedUdiv128

/-!
# Funded unsigned 128-bit multiplication

Both ABIs share one kernel. The low-word product and two halfword carries
are independent. Only the carries enter the price. X16 is available after
the guards because an internal call invalidates both guest windows.
-/
set_option autoImplicit false
namespace Trjitt.Backend.Arm64FundedMulti3
open BitVec Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64BranchFrames Trjitt.Emit.MemAndCallSim
open Arm64Cold hiding Regs
open Trjitt.Emit.Arm64Stepper Arm64Funded Arm64IsaLemmas Arm64Emit Arm64ExtStepper Arm64ProofBase Arm64OpSimAlu
open Trjitt.Backend.FrameGuest
open Trjitt.Decompile Trjitt.Decompile.Summary X64FundedMulti3
open_private Trjitt.Backend.X64FundedMulti3.Native.high_add
  Trjitt.Backend.X64FundedMulti3.Native.rawHigh from Trjitt.Backend.X64FundedMulti3

/-- Nonzero accumulator case of MADD. MUL already has an instruction proof. -/
theorem word_madd {d n m a : X} (h : R3 d n m a) :
    WordSpec (encodeMadd64 d n m a) d (fun s => r (.GPR a) s + r (.GPR n) s * r (.GPR m) s) := by
  refine .of_pcOuter h.1 fun addr s he hp hf => ?_
  rw [stepi_ext_eq_stepi_of_decode he hp hf (decode_encodeMadd64 d n m a)
      ⟨by simp [IsLnsymNativeInst], trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h <;> simp),
    stepi_eq_of_fetch_inst_of_decode_raw_inst s addr _ _ he hp hf (decode_encodeMadd64 d n m a)]
  dsimp only [exec_inst, DPR.exec_data_processing_three_source, DPR.exec_data_processing_madd]
  simp only [Bool.false_eq_true, ↓reduceIte, read_gpr_zr_ds64 n s h.2.1,
    read_gpr_zr_ds64 m s h.2.2.1, read_gpr_zr_ds64 a s h.2.2.2,
    write_gpr_zr_ds64 d _ s h.1, write_pc, read_pc, r_pc_w_gpr, hp]

def madd (d n m a : X) (h : R3 d n m a := by decide) : I :=
  .reg (encodeMadd64 d n m a) d (fun g => g a + g n * g m) h.1 (word_madd h)

def ccBit (d : X) (hd : d ≠ 31 := by decide) : I where
  op := encodeCset64 d Cond.cc
  f z := ⟨up z.G d (if (z.F Cond.cc).getD false then 1 else 0), z.F, z.M⟩
  P z := (z.F Cond.cc).isSome = true
  ok {base img i z t} o hw hp := by
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp hp
    obtain ⟨a,p,v⟩ := (stepSpec_cset64 defaultZoneMap (wordAddr base i) d Cond.cc hd
      (by decide) (by decide)).sound t o.err ⟨o.at'.2,hw⟩
    refine ⟨a.err, atWord_next o.at' a.prog (p.trans (wordAddr_succ _ _)), fun n => ?_,
      fun c x h => (Arm64ProgramSim.flags_word hd a c).trans (o.flg c x h), a.mem_eq_of_pure.trans o.mem⟩
    show r (.GPR n) (runSteps stepi_arm64_ext 1 t) = up z.G d _ n
    by_cases e : n = d
    · subst e
      rw [v, up_self, o.flg _ _ hb, hb]
      cases b <;> rfl
    · rw [up_ne _ _ e]
      exact (a.gpr n (regBit_disj_of_ne (Ne.symm e))).trans (o.gpr n)

def first (q : Shape) := (8192 + q.first.toInt).toNat / 8
def second (q : Shape) := (8192 + q.second.toInt).toNat / 8

def setup (q : Shape) : List I :=
  (if q.byReg then [movR 6 5, movR 5 4, movR 4 3, movR 3 2] else []) ++
  [str64I 4 20 (BitVec.ofNat 12 (first q)), str64I 2 20 (BitVec.ofNat 12 (second q))]

/-- X3..X6 contain a, ah, b, bh. X13 and X15 receive the low and high
    product. X1 and X5..X6 retain the partial products needed by the ABI. -/
def kernel (bound : Nat) : List I :=
  [subI 12 12 (BitVec.ofNat 12 bound),
   movW 13 3, movW 14 5, lsrI 15 5 32, lsrI 16 3 32,
   mulR 15 15 13, madd 16 14 16 15, cmpR 16 15, ccBit 16, addR 12 12 16,
   mulR 14 14 13, mulR 13 3 5, cmpR 13 14, ccBit 14, addR 12 12 14,
   umulhR 1 3 5, mulR 5 5 4, madd 6 6 3 5, addR 15 1 6]

def finish (q : Shape) (off : Nat) : List I :=
  let out := [str64I 13 20 (BitVec.ofNat 12 off), str64I 15 20 (BitVec.ofNat 12 (off+1))]
  match q with
  | .regs _ false => [movR 1 13, movR 2 15, movR 3 14, movR 4 5, movR 5 6, movR 6 15]
  | .regs _ true => [movR 1 13, lsrI 2 3 32, movR 3 15, movR 4 5, movR 5 6, movR 6 15]
  | .ptr _ tail => out ++ [if tail = .swap then movR 6 15 else movR 1 15,
      movR 14 2, movR 2 4, movR 4 14]
  | .spill => [str64I 14 20 1023, addR 12 12 14, movR 1 15, movR 3 14] ++ out

def body (q : Shape) (off : Nat) : List I := setup q ++ kernel q.bound ++ finish q off

/-- Entry follows the block debit for CALL. -/
def code (q : Shape) (off : Nat) : Block :=
  guarded q.bound 0 (!q.byReg) off (.seq (body q off) .done)

def select (ir : PackedIrProg) (f off : Nat) : Option Block := do
  guard (frameOK ir.version ir.cfg)
  let q ← atEntry ir f
  guard (packedCert ir f q && off ≤ 510)
  return code q off

def emitCall (ir : PackedIrProg) (f off : Nat) (stub dst : UInt32) (b : CodeBuf) : CodeBuf :=
  emit ir.version ir.cfg stub dst (select ir f off) b

def flag (b : Bool) : V := if b then 1 else 0

def outcome (q : Shape) (off : Nat) (z : Sy) (r : Regs)
    (lo hi partialHi cu d : V) : View :=
  let a := (argA q r).toBitVec
  let ah := (argAH q r).toBitVec
  let b := (argB q r).toBitVec
  let bh := (argBH q r).toBitVec
  let p := b * ah
  let outer := p + bh*a
  let ret := r.r1.toBitVec
  let put := store (z.G 20)
  let saved := put (put z.M (first q) ah) (second q) ret
  let output := fun m => put (put m off lo) (off+1) hi
  match q with
  | .regs _ false => ⟨lo,hi,d,p,outer,hi,cu,saved⟩
  | .regs _ true => ⟨lo,a >>> 32,hi,p,outer,hi,cu,saved⟩
  | .ptr _ .swap => ⟨partialHi,ah,a,ret,p,hi,cu,output saved⟩
  | .ptr .. => ⟨hi,ah,a,ret,p,outer,cu,output saved⟩
  | .spill => ⟨hi,ret,d,ah,p,outer,cu,output (put saved 1023 d)⟩

def price (q : Shape) (cu c d : V) : V :=
  let x := cu - zeroExtend 64 (BitVec.ofNat 12 q.bound) + c + d
  if q = .spill then x + d else x

def model (q : Shape) (off : Nat) (z : Sy) (r : Regs) : View :=
  let a := (argA q r).toBitVec
  let b := (argB q r).toBitVec
  let la := (a.setWidth 32).setWidth 64
  let lb := (b.setWidth 32).setWidth 64
  let x := (b >>> 32) * la
  let c := flag (decide (x + lb*(a >>> 32) < x))
  let d := flag (decide (a*b < lb*la))
  let h := BitVec.ofNat 64 (a.toNat * b.toNat / 2^64)
  outcome q off z r (a*b) (h + (b * (argAH q r).toBitVec + (argBH q r).toBitVec * a))
    h (price q (z.G 12) c d) d

theorem body_pre (q : Shape) (off : Nat) (z : Sy) : pre (body q off) z := by
  cases q with
  | ptr b t => cases t <;> repeat' first | constructor | rfl
  | regs b w => cases w <;> repeat' first | constructor | rfl
  | _ => repeat' first | constructor | rfl

set_option maxHeartbeats 800000 in
theorem body_eval (q : Shape) (off : Nat) (z : Sy) (r : Regs) :
    view (exec (body q off) (pin z r)) = model q off z r := by
  cases q with
  | ptr b t => cases t <;> rfl
  | regs b w => cases w <;> rfl
  | _ => rfl

theorem body_keeps (q : Shape) (off : Nat) (z : Sy) :
    Same [1,2,3,4,5,6,12,13,14,15,16] z.G (exec (body q off) z).G := by
  cases q with
  | ptr b t => cases t <;> same
  | regs b w => cases w <;> same
  | _ => same

#trjitt_verify_axioms word_madd
#trjitt_verify_axioms ccBit
#trjitt_verify_axioms body_pre
#trjitt_verify_axioms body_eval
#trjitt_verify_axioms body_keeps

theorem limbs (a : UInt64) :
    (a.toBitVec.setWidth 32).setWidth 64 = (Multi3.lo32 a).toBitVec ∧
    a.toBitVec >>> 32 = (Multi3.hi32 a).toBitVec := by
  constructor <;> apply BitVec.eq_of_toNat_eq
  · change _ = (Multi3.lo32 a).toNat
    rw [Multi3.lo32_toNat, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    change a.toNat % 2^32 % 2^64 = _
    omega
  · change _ = (Multi3.hi32 a).toNat
    rw [Multi3.hi32_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl

theorem product (a b : UInt64) :
    a.toBitVec * b.toBitVec = (Multi3.low a b).toBitVec ∧
    BitVec.ofNat 64 (a.toNat * b.toNat / 2^64) = (Multi3.high a 0 b 0).toBitVec := by
  have h := Multi3.low_high a 0 b 0
  simp only [UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero] at h
  have := (Multi3.low a b).toNat_lt
  have := (Multi3.high a 0 b 0).toNat_lt
  constructor <;> apply BitVec.eq_of_toNat_eq
  · rw [BitVec.toNat_mul]
    change (a.toNat * b.toNat) % 2^64 = (Multi3.low a b).toNat
    omega
  · rw [BitVec.toNat_ofNat]
    change _ = (Multi3.high a 0 b 0).toNat
    omega

theorem charge_eq (q : Shape) (cu : V) (c d : Bool) :
    price q cu (flag c) (flag d) = cu - BitVec.ofNat 64 (charge q c d) := by
  apply BitVec.eq_of_toNat_eq
  cases q <;> cases c <;> cases d <;>
    simp [price,charge,flag,Shape.bound,BitVec.toNat_add,BitVec.toNat_sub] <;> omega

theorem combine (a ah b bh : UInt64) :
    (Multi3.high a 0 b 0).toBitVec + (b.toBitVec * ah.toBitVec + bh.toBitVec * a.toBitVec)
      = (Multi3.high a ah b bh).toBitVec := by
  rw [BitVec.add_comm (b.toBitVec * ah.toBitVec)]
  exact congrArg UInt64.toBitVec (high_add a ah b bh)

def log (q : Shape) (off : Nat) (r : Regs) :=
  Native.words q r (8 * first q) (8 * second q) 8184 (8 * off)

def commit (base : V) : Memory → Native.Words → Memory
  | m, [] => m
  | m, (i,x) :: xs => commit base (Memory.write_bytes 8 (base + BitVec.ofNat 64 i) x.toBitVec m) xs

theorem at8_eq (base : V) {n : Nat} (h : n < 4096) : at8 base n = base + BitVec.ofNat 64 (8*n) := by
  unfold at8
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

def result (q : Shape) (off : Nat) (z : Sy) (r : Regs) :=
  tuple ((route q r).result.regs r)
    (z.G 12 - BitVec.ofNat 64 (debit q (argA q r) (argB q r)))
    (commit (z.G 20) z.M (log q off r))

set_option maxHeartbeats 800000 in
theorem outcome_eq (q : Shape) (off : Nat) (z : Sy) (r : Regs) (ho : off ≤ 510) :
    outcome q off z r ((route q r).lo.val r).toBitVec ((route q r).hi.val r).toBitVec
      (Multi3.high (argA q r) 0 (argB q r) 0).toBitVec
      (z.G 12 - BitVec.ofNat 64 (debit q (argA q r) (argB q r)))
      (flag (carryL (argA q r) (argB q r))) = result q off z r := by
  have a : first q < 4096 := by cases q with
    | regs b w => cases b <;> cases w <;> decide
    | ptr b t => cases b <;> cases t <;> decide
    | spill => decide
  have b : second q < 4096 := by cases q with
    | regs b w => cases b <;> cases w <;> decide
    | ptr b t => cases b <;> cases t <;> decide
    | spill => decide
  have raw := rawHigh (argA q r) (argB q r)
  unfold outcome
  dsimp only
  rw [← raw, BitVec.add_comm ((argB q r).toBitVec * (argAH q r).toBitVec)]
  simp only [Arm64Funded.store, at8_eq _ a, at8_eq _ b, at8_eq _ (show off < 4096 by omega),
    at8_eq _ (show off+1 < 4096 by omega), Nat.mul_add, Nat.mul_one]
  have f (d : Bool) : flag d = (if d then (1 : UInt64) else 0).toBitVec := by
    cases d <;> rfl
  rw [f]
  cases q with
  | ptr _ t => cases t <;> rfl
  | regs _ w =>
    cases w
    · rfl
    · have e := (limbs r.r1).2
      change (⟨_, r.r1.toBitVec >>> 32, _, _, _, _, _, _⟩ : View) = _
      rw [e]; rfl
  | spill => rfl

theorem model_eq (q : Shape) (off : Nat) (z : Sy) (r : Regs) (ho : off ≤ 510) :
    model q off z r = result q off z r := by
  let a := argA q r
  let b := argB q r
  unfold model
  dsimp only
  rw [(limbs a).1,(limbs b).1,(limbs a).2,(limbs b).2,(product a b).1]
  have hh : BitVec.ofNat 64 (a.toBitVec.toNat * b.toBitVec.toNat / 2^64) =
      (Multi3.high a 0 b 0).toBitVec := (product a b).2
  rw [hh, combine, charge_eq]
  have h := outcome_eq q off z r ho
  rw [(path_words q r).1, (path_words q r).2] at h
  exact h

#trjitt_verify_axioms limbs
#trjitt_verify_axioms product
#trjitt_verify_axioms charge_eq
#trjitt_verify_axioms combine
#trjitt_verify_axioms at8_eq
#trjitt_verify_axioms outcome_eq
#trjitt_verify_axioms model_eq

def Good (q : Shape) (off : Nat) (z : Sy) := funded q.bound 0 (!q.byReg) off z.G

def Post (q : Shape) (off : Nat) (z : Sy) (r : Regs) (ok : Bool) (u : Sy) : Prop :=
  if ok then Good q off z ∧ view u = result q off z r ∧
    Same [1,2,3,4,5,6,12,13,14,15,16] z.G u.G
  else ¬Good q off z ∧ Preserves z u

theorem correct {z : Sy} {r : Regs} (q : Shape) {off : Nat} (ho : off ≤ 510)
    (h : matchesArgs z r) : Meets (code q off) z (Post q off z r) := by
  apply guards (by cases q <;> simp [Shape.bound]) (fun _ hk hn => ⟨hn,hk⟩)
  intro u keep pass
  have a : matchesArgs u r := ⟨(keep.1 2 (by decide)).trans h.1,
    (keep.1 3 (by decide)).trans h.2.1, (keep.1 4 (by decide)).trans h.2.2.1,
    (keep.1 5 (by decide)).trans h.2.2.2.1, (keep.1 6 (by decide)).trans h.2.2.2.2⟩
  refine Meets.seq (body_pre _ _ _) ⟨trivial,pass,?_,?_⟩
  · change view (exec (body q off) u) = result q off z r
    have e := body_eval q off u r
    rw [pin_eq a,model_eq _ _ _ _ ho] at e
    rw [e]
    unfold result
    rw [keep.1 12 (by decide),keep.1 20 (by decide),keep.2]
  · exact (keep.1.mono (by intro x hx; simp at hx; rcases hx with rfl|rfl <;> decide)).trans
      (body_keeps q off u)

variable {base : V} {img : ByteArray} {i slow off : Nat} {q : Shape} {z : Sy} {t : ArmState}
    {r : Regs}

theorem execute (ho : off ≤ 510) (h : matchesArgs z r)
    (hr : (code q off).size + slow < 2^18)
    (atCode : Placed base img i ((code q off).words 0 slow)) (o : On base img i z t) :
    Go t (fun t' => ∃ ok u, On base img (i + (code q off).size + if ok then slow else 0) u t' ∧
      Post q off z r ok u) :=
  (correct q ho h).run hr atCode o

def stackLog (o : Nat) (q : Shape) (off : Nat) (r : Regs) :=
  Native.words q r (o + 8*first q) (o + 8*second q) (o + 8184) (o + 8*off)

theorem geometry (q : Shape) :
    4096 ≤ 8*first q ∧ 8*first q ≤ 8176 ∧ 8*second q ≤ 8184 ∧
    (8*first q + 8 ≤ 8*second q ∨ 8*second q + 8 ≤ 8*first q) ∧
    (q = .spill → 8*second q ≤ 8176) ∧
    (8*first q : Int) = 8192 + q.first.toInt ∧ (8*second q : Int) = 8192 + q.second.toInt := by
  cases q with
  | regs b w => cases b <;> cases w <;> decide
  | ptr b t => cases b <;> cases t <;> decide
  | spill => decide

theorem address {a : UInt64} {d : Int16} {n : Nat}
    (he : (a.toNat : Int) + d.toInt = (n : Int)) (hn : n < 2^64) :
    (ea a d).toNat = n := by
  change (a.toBitVec + BitVec.ofInt 64 d.toInt).toNat = _
  rw [BitVec.toNat_add,BitVec.toNat_ofInt]
  change (a.toNat + _) % _ = _
  omega

theorem memory {cfg : AgaveConfig} {m : GuestMem} {o : Nat}
    (hg : cfg.enableStackFrameGaps = false) (hv : m.stack.vaddr = stackBase)
    (hw : m.stack.writable = true) (ho : off ≤ 510) (hs : o + 8192 ≤ m.stack.data.size)
    (ht : r.r10.toNat = stackBase.toNat + o + 8192)
    (hp : q.byReg = false → r.r1.toNat = stackBase.toNat + o + 8*off) :
    MemoryOK cfg r (route q r).events m (Native.applyWords m (stackLog o q off r)) := by
  obtain ⟨g1,g2,g3,g4,g5,g6,g7⟩ := geometry q
  have := r.r10.toNat_lt
  refine Native.words_ok hg hv hw (address ?_ (by omega)) (address ?_ (by omega))
    (address ?_ (by omega)) ?_ (by omega) (by omega) (fun h => by specialize g5 h; omega)
    (by omega) (by omega)
  · omega
  · omega
  · rw [show (-8 : Int16).toInt = -8 from rfl]; omega
  · intro hr
    specialize hp hr
    rw [Multi3.ea_0,Multi3.ea_8,UInt64.toNat_add,show (8 : UInt64).toNat = 8 from rfl]
    omega

open X64BlockRun (GPath)

theorem path_fuel {ir : PackedIrProg} {sys : SyscallHandler} {n : Nat} {a b : PackedIrState}
    (h : GPath ir sys n a b) (fuel : Nat) :
    packedSemantics.runState ir sys (fuel+n) a = packedSemantics.runState ir sys fuel b := by
  induction h with
  | refl => rfl
  | @step c n s u v step _ ih =>
    rcases step with ⟨step,rfl⟩ | ⟨short,step,gt⟩
    · rw [← Nat.add_assoc,PackedSemantics.runState]
      change (packedSemantics.step ir sys s = .cont u) at step
      rw [step]
      exact ih
    · rw [show fuel+(n+c) = fuel+n+(c-1)+1 by omega,PackedSemantics.runState]
      change (packedSemantics.step ir sys s = .contSpan (c-1) u short) at step
      rw [step]
      simp only [Nat.le_add_left,↓reduceIte,Nat.add_sub_cancel]
      exact ih

#trjitt_verify_axioms path_fuel

theorem packed_fuel {ir : PackedIrProg} {sys : SyscallHandler} {n : Nat}
    {e : VmState} {R : Regs} {m : GuestMem} (sz : e.regs.size = 11)
    (h : GPath ir sys n (.clearWins e) (.clearWins (backToCaller e n R m))) (fuel : Nat) :
    packedSemantics.runFuel ir sys (fuel+n) e = packedSemantics.runFuel ir sys fuel (leave e n R m) := by
  have ret : backToCaller e n R m = leave e n R m := by
    have empty : e.regs.extract 11 11 = #[] := by
      apply Array.ext
      · simp [sz]
      · intro i _ hi
        simp at hi
    simp [backToCaller,sz,empty]
  rw [ret] at h
  exact path_fuel h fuel

#trjitt_verify_axioms packed_fuel

/-- Both source executions and the complete native result are for the same
    path, memory log and pair of carries. The caller pays one CU on entry. -/
theorem direct {p : VerifiedProgram} {ir : PackedIrProg} {f o : Nat} {c : VmState}
    (sys : SyscallHandler) (hd : Decoded p ir.version ir.rawText ir.version.staticSyscalls)
    (cert : atEntry ir f = some q) (packed : packedCert ir f q = true)
    (wf : OperandWf ir) (cfg : ir.cfg = p.cfg) (call : Fetch p c.pc (.callImm f))
    (ok : CallOk p c f) (sz : c.regs.size = 11)
    (priceIn : (z.G 12).toInt = c.cu.toInt - 1)
    (entry : r = Regs.ofArray (enterCall p c f).regs)
    (hg : p.cfg.enableStackFrameGaps = false) (hv : c.mem.stack.vaddr = stackBase)
    (hw : c.mem.stack.writable = true) (ho : off ≤ 510) (hs : o + 8192 ≤ c.mem.stack.data.size)
    (ht : r.r10.toNat = stackBase.toNat + o + 8192)
    (hp : q.byReg = false → r.r1.toNat = stackBase.toNat + o + 8*off)
    (args : matchesArgs z r) (fund : Good q off z)
    (hr : (code q off).size + slow < 2^18)
    (atCode : Placed base img i ((code q off).words 0 slow)) (start : On base img i z t) :
    let e := enterCall p c f
    let n := debit q (argA q r) (argB q r)
    let m := Native.applyWords c.mem (stackLog o q off r)
    let R := (route q r).result.regs r
    Reaches p sys c (n+1) (leave e n R m) ∧
    GPath ir sys n (.clearWins e) (.clearWins (backToCaller e n R m)) ∧
    (∀ fuel, packedSemantics.runFuel ir sys (fuel+n) e =
      packedSemantics.runFuel ir sys fuel (leave e n R m)) ∧
    Go t (fun u => ∃ y, On base img (i + (code q off).size + slow) y u ∧
      view y = tuple R (z.G 12 - BitVec.ofNat 64 n) (commit (z.G 20) z.M (log q off r)) ∧
      Same [1,2,3,4,5,6,12,13,14,15,16] z.G y.G) := by
  have h : (q.bound : Int) ≤ (z.G 12).toInt := fund.1
  have hb : Budget c (q.bound + 1) := by unfold Budget; omega
  have hb' : Budget (enterCall p c f) q.bound :=
    (X64FundedUdiv128.paid (r15 := Int64.ofBitVec (z.G 12)) priceIn h).2
  have hm := memory hg hv hw ho hs ht hp
  have run := execute ho args hr atCode start
  subst r
  have path := packedCert_sound wf packed sys _ rfl (by simp [enterCall]) (by simp [enterCall,sz]) hb' _
      (by rw [cfg]; exact hm)
  refine ⟨(multi3Cert_sound hd cert sys c call ok sz hb _ hm).1,path,?_,?_⟩
  · exact packed_fuel (by simp [enterCall,sz]) path
  refine run.mono fun u ⟨b,y,e,hy⟩ => ?_
  cases b
  · exact False.elim (hy.1 fund)
  · exact ⟨y,e,hy.2⟩

#trjitt_verify_axioms correct
#trjitt_verify_axioms execute
#trjitt_verify_axioms geometry
#trjitt_verify_axioms address
#trjitt_verify_axioms memory
#trjitt_verify_axioms direct

end Trjitt.Backend.Arm64FundedMulti3
