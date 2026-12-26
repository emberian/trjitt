import Trjitt.Decompile.Token2022Bank
import Trjitt.Decompile.Token2022Payment
import Trjitt.Decompile.Token2022Inputs
import Trjitt.Decompile.Token2022Outcomes
import Trjitt.Decompile.Token2022OwnerPaths
import Trjitt.Decompile.Token2022RejectPaths
import Trjitt.Decompile.Token2022FeeRun
import Trjitt.Decompile.Token2022FeeChecked
import Trjitt.Decompile.Token2022Entry
import Trjitt.Decompile.TokenLoop
import Trjitt.Decompile.Token2022Memo

/-!
# Token-2022 TransferChecked client interface

Use `certify` once on the ELF, `evalTransferCheckedSpec` on an aligned
instruction buffer, and `SpecOutcome.Matches` on the resulting machine run.
The default certificate uses contiguous frames and the full region-1
image. `refineTransferChecked_exact` gives the answer and remaining CU
for both layouts. For the fee layout, `withFeeExact` proves the complete call from ELF entry and `fee_domain` builds
an input for every valid schedule and amount. For other layouts,
`findTransferFeeAmount` starts at the destination scan at PC 3681.
`checkPayment` also certifies individual payments on other layouts, using
the actual fee and CPI boundaries. Unsupported inputs make no assertion
about the VM.

The wire tags here are 8 for MemoTransfer, 11 for CpiGuard, 14 for
TransferHook and 15 for TransferHookAccount. A self-transfer uses the
eight-byte duplicate marker for account zero. It validates the source
and authority and skips both balance stores. Merely giving two independent
buffers the same key does not reproduce the duplicate serialization.
-/
namespace Trjitt.Decompile.Token2022FullSpec
open Sbpf SvmSyscalls Layout Sym Token2022 Token2022Static

variable {elf b : ByteArray} {gaps : Bool}
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

/-- The path checker concretizes the clock to epoch zero. The height
is two on the owner-guard rejection path and one elsewhere. -/
def config (p : VerifiedProgram) (r : Route) : SyscallCfg :=
  { vm := p.cfg, stackHeight := depth r, sysvars := [(SYSVAR_CLOCK_ID,zeroByteArray 40)] }

theorem config_ok (gaps : Bool) (p : VerifiedProgram) (r : Route) (b : ByteArray) :
    SvRel (ctx gaps r) (envOf b) (config p r).sysvars := by
  intro sh hs
  simp only [ctx] at hs
  split at hs
  · rw [List.mem_singleton] at hs
    subst sh
    refine ⟨zeroByteArray 40, ?_, zeroByteArray_size _, ?_⟩
    · simp [config,SysvarTable.find]
    · intro j _
      rw [Ir.zeroByteArray_get!]
      simp [SvShape.byte,E.eval,envOf,List.getD]
  · cases hs

abbrev handler (p : VerifiedProgram) (r : Route) :=
  solanaBuiltinSyscallHandler (config p r)

theorem checked_run (c : Cert elf gaps) {r : Route} {a : Path}
    (h : a.check gaps r) (pre : a.Pre r b) (cu : Int64) (fuel : Nat)
    (budget : (a.used : Int) ≤ cu.toInt) :
    ∃ out, run c b (handler c.prog r) cu (a.steps + fuel) = .halt .ok out ∧
      out.getReg 0 = a.rc ∧ out.cu.toInt = cu.toInt - a.used ∧
      out.mem.input.data = Sym.apply (envOf b) a.stores b :=
  Path.sound (sc := config c.prog r) c h pre rfl rfl rfl rfl (config_ok gaps c.prog r b) cu fuel budget

inductive Rejection where
  | errInsufficientFunds | errDecimalsMismatch | errWrongMint | errFrozen | errCpiGuard | errMemo
  deriving DecidableEq, Repr

def Rejection.route : Rejection → Route
  | .errInsufficientFunds => .insufficient
  | .errDecimalsMismatch => .decimals
  | .errWrongMint => .wrongMint
  | .errFrozen => .frozen
  | .errCpiGuard => .guard
  | .errMemo => .memo

def Rejection.plan : Rejection → Path
  | .errInsufficientFunds => fundsPath
  | .errDecimalsMismatch => decimalsPath
  | .errWrongMint => mintPath
  | .errFrozen => frozenPath
  | .errCpiGuard => guardPath
  | .errMemo => memoPath

def Rejection.sys (e : Rejection) (p : VerifiedProgram) :=
  if e == .errMemo then missing (config p .memo) else handler p e.route

/-- Only structural input bytes and the static comparisons in `guards`. -/
def Rejection.Pre (e : Rejection) (b : ByteArray) := e.plan.Pre e.route b

theorem rejection_inhabited (e : Rejection) :
    ∃ b, e.Pre b ∧ evalTransferCheckedSpec b {height := depth e.route} = model e.route := by
  refine ⟨fixture e.route,?_,model_witness _⟩
  cases e <;> apply pre_witness

theorem rejection (c : Cert elf gaps) (e : Rejection) (h : e.Pre b)
    (cu : Int64) (fuel : Nat) (budget : (e.plan.used : Int) ≤ cu.toInt) :
    ∃ out, run c b (e.sys c.prog) cu (e.plan.steps + fuel) = .halt .ok out ∧
      out.getReg 0 = e.plan.rc ∧ out.getReg 0 ≠ 0 ∧ out.cu.toInt = cu.toInt - e.plan.used := by
  have nz : e.plan.rc ≠ 0 := by cases e <;> decide
  suffices ∃ out, run c b (e.sys c.prog) cu (e.plan.steps + fuel) = .halt .ok out ∧
      out.getReg 0 = e.plan.rc ∧ out.cu.toInt = cu.toInt - e.plan.used by
    obtain ⟨out,hr,rc,spent⟩ := this
    exact ⟨out,hr,rc,by rw [rc]; exact nz,spent⟩
  cases e with
  | errMemo =>
    have ok := missing_valid (config c.prog .memo) rfl
    exact memo_rejected c h ok.2 ok.1 cu fuel budget
  | errInsufficientFunds =>
    obtain ⟨out,hr,rc,spent,_⟩ := checked_run c (funds_checked gaps) h cu fuel budget
    exact ⟨out,hr,rc,spent⟩
  | errDecimalsMismatch =>
    obtain ⟨out,hr,rc,spent,_⟩ := checked_run c (decimals_checked gaps) h cu fuel budget
    exact ⟨out,hr,rc,spent⟩
  | errWrongMint =>
    obtain ⟨out,hr,rc,spent,_⟩ := checked_run c (mint_checked gaps) h cu fuel budget
    exact ⟨out,hr,rc,spent⟩
  | errFrozen =>
    obtain ⟨out,hr,rc,spent,_⟩ := checked_run c (frozen_checked gaps) h cu fuel budget
    exact ⟨out,hr,rc,spent⟩
  | errCpiGuard =>
    obtain ⟨out,hr,rc,spent,_⟩ := checked_run c (guard_checked gaps) h cu fuel budget
    exact ⟨out,hr,rc,spent⟩

def SelfPre (b : ByteArray) : Prop := selfPath.Pre .self b

theorem self_inhabited : ∃ b, SelfPre b ∧ evalTransferCheckedSpec b = .self :=
  ⟨fixture .self,pre_witness .self 1427 1557 0,model_witness .self⟩

/-- Every byte other than the three original-length stamps is unchanged.
There is no stamp for the duplicate account. -/
theorem self_transfer (c : Cert elf gaps) (h : SelfPre b) (cu : Int64) (fuel : Nat)
    (budget : 1557 ≤ cu.toInt) :
    ∃ out, run c b (handler c.prog .self) cu (1427 + fuel) = .halt .ok out ∧
      out.getReg 0 = 0 ∧ out.cu.toInt = cu.toInt - 1557 ∧
      out.mem.input.data = writeBytesLE (writeBytesLE (writeBytesLE b 12 .b4 165)
        10516 .b4 82) 20948 .b4 0 ∧ readU64LE out.mem.input.data src = readU64LE b src := by
  obtain ⟨out,hr,rc,spent,buf⟩ := checked_run c (self_checked gaps) h cu fuel budget
  have eq : out.mem.input.data = writeBytesLE (writeBytesLE (writeBytesLE b 12 .b4 165)
      10516 .b4 82) 20948 .b4 0 := buf
  refine ⟨out,hr,rc,spent,eq,?_⟩
  rw [eq]
  repeat rw [Ir.readU64LE_writeBytesLE_disjoint _ _ src .b4 _ (by decide)]

/-- Static four-account layout, clock epoch zero, newer fee schedule.
The destination has ImmutableOwner followed by TransferFeeAmount. -/
structure FeePre (b : ByteArray) (amt : UInt64) (bps : UInt16) (maxFee : UInt64) : Prop where
  size : b.size = 42050
  layout : ∀ x ∈ known .fee, b.get! x.1 = x.2
  checks : Fees.Holds (envOf b) (guards .fee)
  srcLen : readU64LE b (lengthField first) = 178
  mintLen : readU64LE b (lengthField (offsets .fee).mint) = 278
  dstLen : readU64LE b (lengthField (offsets .fee).dest) = 182
  authLen : readU64LE b (lengthField (offsets .fee).auth) = 0
  requested : request (offsets .fee) b = amt
  rate : readU16LE b (data (offsets .fee).mint+276) = bps
  newer : readU64LE b (data (offsets .fee).mint+260) = 0
  cap : readU64LE b (data (offsets .fee).mint+268) = maxFee
  valid : bps.toNat ≤ 10000
  funds : amt ≤ readU64LE b src
  fits : balance b (dst (offsets .fee)) + (amt.toNat - Fees.price amt bps maxFee) < 2^64
  available : balance b 21406 + Fees.price amt bps maxFee < 2^64

theorem fee_inhabited : ∃ b, FeePre b 101 100 9000 ∧
    evalTransferCheckedSpec b = .paid 2 (some 21406) := by
  refine ⟨fixture .fee, ?_, model_witness .fee⟩
  refine ⟨witness_size .fee,known_witness .fee,guards_witness .fee,?_,?_,?_,?_,?_,?_,?_,?_,
    by decide,?_,?_,?_⟩
  all_goals
    simp (disch := decide) only [request,balance,readU64LE,readU32LE,readU16LE,witness_read]
    decide +kernel

namespace FeeWitness
set_option maxHeartbeats 160000

/-- Use the whole transfer amount as the source balance. Clear both
destination words so even the maximum transfer fits. The upper six
bytes of the rate write fall in the growth allowance. -/
def build (a : UInt64) (r : UInt16) (m : UInt64) :=
  let b := write64 (write64 (write64 (fixture .fee) 160 a) 21296 0) 21406 0
  write64 (write64 (write64 b 10884 m) 10892 r.toUInt64) 42009 a

private def fixed (j : Nat) : Bool :=
  [160,21296,21406,10884,10892,42009].all fun o => decide (¬(o ≤ j ∧ j < o+8))

private theorem same (a : UInt64) (r : UInt16) (m : UInt64) (i : Nat) (h : fixed i) :
    (build a r m).get! i = (fixture .fee).get! i := by
  simp only [fixed,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨h1,h2,h3,h4,h5,h6,_⟩ := h
  unfold build
  rw [write64_outside _ _ h6,write64_outside _ _ h5,write64_outside _ _ h4,
    write64_outside _ _ h3,write64_outside _ _ h2,write64_outside _ _ h1]

private def stable : E → Bool
  | .byte j => fixed j
  | .rd w j => (List.range w.bytes.toNat).all fun k => fixed (j+k)
  | .bsel _ v | .endian _ v => stable v
  | .alu _ _ _ a b => stable a && stable b
  | .cat _ a b c d e f g h =>
    stable a && stable b && stable c && stable d && stable e && stable f && stable g && stable h
  | _ => true

private theorem eval {b c : ByteArray} (eq : ∀ i, fixed i → b.get! i = c.get! i) {e : E} (h : stable e) :
    e.eval (envOf b) = e.eval (envOf c) := by
  induction e with
  | byte i => exact congrArg UInt8.toUInt64 (eq i h)
  | rd w i =>
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro k _
    change (readInput b w i).toBitVec.getLsbD k =
      (readInput c w i).toBitVec.getLsbD k
    rw [readInput_bit,readInput_bit]
    unfold byteBit
    by_cases lt : k < 8*w.bytes.toNat
    · rw [eq _ (List.all_eq_true.mp (show (List.range w.bytes.toNat).all
        (fun j => fixed (i+j)) from h) (k/8) (List.mem_range.mpr (by omega)))]
    · simp [lt]
  | k | var => rfl
  | _ =>
    simp only [stable,Bool.and_eq_true] at h
    simp only [E.eval,envOf] at *
    grind

private def funds := Cond.jcc false .ge (.rd .b8 160) (.rd .b8 42009) true

private def preserved : Cond → Bool
  | .jcc _ _ a b _ => stable a && stable b
  | _ => false

private theorem low16 (b : ByteArray) (i : Nat) (v : UInt16)
    (h : readU64LE b i = v.toUInt64) : readU16LE b i = v := by
  apply UInt16.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have eq := readU64_bit b i k
  rw [h,u16_to64_bit] at eq
  rw [readU16_bit]
  simpa [byteBit,hk,show k < 64 by omega] using eq.symm

end FeeWitness

open FeeWitness in
/-- Construct a valid input for every allowed amount, rate and maximum. -/
theorem fee_domain (a : UInt64) (r : UInt16) (m : UInt64) (valid : r.toNat ≤ 10000) :
    FeePre (build a r m) a r m := by
  have sz : (fixture .fee).size = 42050 := witness_size .fee
  have hs : readU64LE (build a r m) 160 = a := by
    unfold build
    repeat rw [keep _ _ (by decide)]
    rw [read64_write64 _ _ _ (by rw [sz];decide)]
  have ha : readU64LE (build a r m) 42009 = a := by
    unfold build
    rw [read64_write64 _ _ _ (by simp only [write64_size,sz];decide)]
  refine ⟨by simp [build,sz],?_,?_,?_,?_,?_,?_,ha,?_,?_,?_,valid,?_,?_,?_⟩
  · have checked : (known .fee).all (fun p => fixed p.1) := by decide +kernel
    intro p hp
    rw [same a r m _ (List.all_eq_true.mp checked p hp)]
    exact known_witness .fee p hp
  · have checked : (guards .fee).all (fun c => decide (c = funds) || preserved c) :=
      by decide +kernel
    intro c hc
    have test := List.all_eq_true.mp checked c hc
    rw [Bool.or_eq_true,decide_eq_true_eq] at test
    rcases test with rfl|keepTest
    · change decide (readU64LE (build a r m) 160 ≥ readU64LE (build a r m) 42009) = true
      rw [hs,ha,decide_eq_true_eq]; exact UInt64.le_refl _
    · have old := guards_witness .fee c hc
      cases c with
      | call => cases keepTest
      | jcc _ _ _ _ _ =>
        simp only [preserved,Bool.and_eq_true] at keepTest
        rw [Cond.holds,FeeWitness.eval (same a r m) keepTest.1,FeeWitness.eval (same a r m) keepTest.2]
        exact old
  all_goals try (rw [show src = 160 from rfl,hs]; exact UInt64.le_refl _)
  all_goals try (change readU16LE (build a r m) 10892 = r; apply low16)
  all_goals try rw [show data (offsets .fee).mint + 268 = 10884 from rfl]
  all_goals try rw [show dst (offsets .fee) = 21296 from rfl]
  all_goals
    try unfold balance
    unfold build
    repeat rw [keep _ _ (by decide)]
    first
    | (rw [read64_write64 _ _ _ (by simp only [write64_size,sz];decide)]
       first | done | (have := a.toNat_lt; have := Fees.quote_le a m valid; simp; omega))
    | (simp (disch := decide) only [readU64LE, readU32LE, witness_read]
       decide +kernel)

#trjitt_verify_axioms fee_domain

variable {amt maxFee : UInt64} {bps : UInt16}

theorem fee_fields (h : FeePre b amt bps maxFee) : fields b = offsets .fee := by
  have n1 : next b first = (offsets .fee).mint := by unfold next; rw [h.srcLen]; rfl
  have n2 : next b (offsets .fee).mint = (offsets .fee).dest := by unfold next; rw [h.mintLen]; rfl
  have n3 : next b (offsets .fee).dest = (offsets .fee).auth := by unfold next; rw [h.dstLen]; rfl
  unfold fields
  simp only [n1,n2,n3]
  unfold next
  rw [h.authLen]
  rfl

theorem fee_quote (h : FeePre b amt bps maxFee) : charge b 0 = Fees.price amt bps maxFee := by
  have rate : rateOffset b 0 = data (offsets .fee).mint + 260 := by
    unfold rateOffset
    rw [fee_fields h]
    change (if (0 : UInt64) < readU64LE b (data (offsets .fee).mint+260) then _ else _) = _
    rw [h.newer,ite_eq_right (by decide)]
  unfold charge schedule
  rw [rate,fee_fields h]
  change min (readU64LE b (data (offsets .fee).mint+268)).toNat
      (((request (offsets .fee) b).toNat *
      (readU16LE b (data (offsets .fee).mint+276)).toNat + 9999) / 10000) = Fees.price amt bps maxFee
  rw [h.requested,h.rate,h.cap]
  rfl

#trjitt_verify_axioms config_ok
#trjitt_verify_axioms checked_run
#trjitt_verify_axioms rejection_inhabited
#trjitt_verify_axioms rejection
#trjitt_verify_axioms self_inhabited
#trjitt_verify_axioms self_transfer
#trjitt_verify_axioms fee_inhabited
#trjitt_verify_axioms fee_fields
#trjitt_verify_axioms fee_quote

def feePosition (f : Nat) : Option Nat := if f = 0 then none else some 21406

theorem fee_payment (h : FeePre b amt bps maxFee) :
    let q := Fees.price amt bps maxFee
    Payment b (Sym.apply (Fees.env b amt bps maxFee) (Fees.stores (q.toUInt64 == 0)) b)
      q (feePosition q) := by
  let q := Fees.price amt bps maxFee
  let v := q.toUInt64
  let ρ := Fees.env b amt bps maxFee
  have width : v.toNat = q := Fees.price_nat _ _ _
  have f := fee_fields h
  have ssz : (stamp b (fields b)).size = b.size := by simp [stamp,writeBytesLE_size]
  obtain ⟨es,ed,_,ea⟩ := stamp_inputs b
  have req : request (fields b) b = amt := by rw [f]; exact h.requested
  have bounds : Bounds (stamp b (fields b)) (fields b) v := by
    unfold Bounds balance
    rw [es,ed,ssz,ea,req,f,h.size,width]
    exact ⟨by decide,by decide,by decide,UInt64.le_iff_toNat_le.mpr
      (by rw [width]; exact Fees.quote_le _ _ h.valid),h.funds,h.fits⟩
  have paid : Balances b (credited b v) (fields b) v :=
    settle_correct (stamp_inputs b) bounds
  have stampsEq : Sym.apply ρ (stamps .fee) b = stamp b (fields b) := by
    rw [f]
    dsimp only [stamp]
    rw [h.srcLen,h.mintLen,h.dstLen,h.authLen]
    rfl
  have settled : Sym.apply ρ (Fees.stores true) b = credited b v := by
    change write64 (write64 (Sym.apply ρ (stamps .fee) b) src
      (readU64LE b src - request (offsets .fee) b)) (dst (offsets .fee))
      (readU64LE b (dst (offsets .fee)) + (request (offsets .fee) b - v)) = _
    unfold credited settle
    rw [es,ed,ea,stampsEq,f]
  change Payment b (Sym.apply ρ (Fees.stores (v == 0)) b) q (feePosition q)
  by_cases z : v = 0
  · have zero : q = 0 := width.symm.trans (by rw [z];rfl)
    rw [beq_iff_eq.mpr z,settled]
    refine ⟨width,paid,?_⟩
    rw [zero]
    exact ⟨rfl,by rw [z]⟩
  have nz : q ≠ 0 := fun e => z (UInt64.toNat_inj.mp (width.trans e))
  have before : readU64LE (credited b v) 21406 = readU64LE b 21406 := by
    unfold credited settle stamp
    rw [f]
    repeat rw [keep _ _ (by decide)]
    repeat rw [Ir.readU64LE_writeBytesLE_disjoint _ _ 21406 .b4 _ (by decide)]
  have fits : 21406+8 ≤ (credited b v).size := by
    simp only [credited,settle,write64_size,ssz,h.size]
    decide
  have order : src+8 ≤ supply (fields b) ∧ supply (fields b)+8 ≤ dst (fields b) ∧
      dst (fields b)+8 ≤ 21406 := by rw [f]; decide
  have law := withhold_correct paid order
    ⟨fits,by unfold balance; rw [before,width]; exact h.available⟩ before
  have image : Sym.apply ρ (Fees.stores false) b = withhold 21406 (credited b v) v := by
    change write64 (Sym.apply ρ (Fees.stores true) b) 21406 (readU64LE b 21406 + v) = _
    rw [settled]
    unfold withhold
    rw [before]
  rw [beq_eq_false_iff_ne.mpr z,image,feePosition,ite_eq_right nz]
  exact ⟨width,law.1,rfl,law.2.trans (by rw [width])⟩

/-- The calculated CU suffice even at exact exhaustion. The charge includes
the two multiplier carry tests, rounding, division, cap and withheld store. -/
theorem withFeeExact (c : Cert elf gaps) (h : FeePre b amt bps maxFee) (cu : Int64) (fuel : Nat)
    (budget : (Fees.feeCu amt bps maxFee : Int) ≤ cu.toInt) :
    ∃ out, runFuel c.prog (handler c.prog .fee) (3220+fuel)
        (t22Vm gaps c.image c.prog b cu) = .halt .ok out ∧
      out.getReg 0 = 0 ∧ out.cu.toInt = cu.toInt - Fees.feeCu amt bps maxFee ∧
      charge b 0 = min maxFee.toNat ((amt.toNat*bps.toNat + 9999)/10000) ∧
      Payment b out.mem.input.data (charge b 0) (feePosition (charge b 0)) := by
  have ha : Agrees (Fees.cx gaps) c.prog :=
    ⟨c.decoded.1.version.symm,c.decoded.2.2.symm,fun _ _ e => fetchRows c.rows e⟩
  let sc := config c.prog .fee
  have builtin := sys_ok_builtin_on (Fees.cx gaps).keys sc rfl
  rw [show sc.vm = c.prog.cfg from rfl,← ha.cfg] at builtin
  have mach : Fees.Machine gaps c.prog (handler c.prog .fee) (Fees.env b amt bps maxFee) sc.sysvars :=
    ⟨ha,rfl,builtin,Fees.clock _ _ _ _,rfl⟩
  obtain ⟨out,hr,rc,buf,spent⟩ := Fees.execute mach
    (Fees.initial c amt maxFee bps cu h.size h.layout) (Fees.fee_checked gaps) h.size h.layout h.checks
    h.requested h.rate h.cap h.valid h.fits h.available budget fuel
  exact ⟨out,hr,rc,spent,fee_quote h,by rw [buf,fee_quote h]; exact fee_payment h⟩

/-- Uniform sufficient budget for callers that do not compute the exact charge. -/
theorem withFee (c : Cert elf gaps) (h : FeePre b amt bps maxFee) (cu : Int64) (fuel : Nat)
    (budget : 3500 ≤ cu.toInt) :
    ∃ out, run c b (handler c.prog .fee) cu (3220+fuel) = .halt .ok out ∧
      out.getReg 0 = 0 ∧ cu.toInt - 3500 ≤ out.cu.toInt ∧
      charge b 0 = min maxFee.toNat ((amt.toNat*bps.toNat + 9999)/10000) ∧
      Payment b out.mem.input.data (charge b 0) (feePosition (charge b 0)) := by
  have bound := Fees.feeCu_le amt bps maxFee
  obtain ⟨out,hr,rc,spent,q,pay⟩ := withFeeExact c h cu fuel (by omega)
  exact ⟨out,hr,rc,by omega,q,pay⟩

#trjitt_verify_axioms withFeeExact
#trjitt_verify_axioms fee_payment
#trjitt_verify_axioms withFee

open TlvAlgebra in
theorem firstFeeAfter {pre rest : List TlvSpan} {fee : TlvSpan}
    (skip : ∀ e ∈ pre.map TlvSpan.toRecord, e.ty ≠ 2) (tag : fee.ty = 2) (len : fee.len = 8) :
    findFeeSpan (pre ++ fee :: rest) = some (fee.off+4) := by
  induction pre with
  | nil => simp [findFeeSpan,tag,len,EXT_TRANSFER_FEE_AMOUNT]
  | cons a pre ih =>
    have h : a.ty ≠ 2 := skip _ List.mem_cons_self
    rw [List.cons_append,findFeeSpan,ite_eq_right (fun e => h (beq_iff_eq.mp e))]
    exact ih (fun r hr => skip r (List.mem_cons_of_mem _ hr))

open TlvAlgebra in
/-- From the interior destination scan, follow any well-formed prefix
of nonzero, non-type-2 records. The continuation starts at the type-2
hit with r4 pointing to the header, four bytes before the payload. -/
theorem findTransferFeeAmount (c : Cert elf) (sys : SyscallHandler) (s : VmState)
    {start limit : Nat} (entry : Scan.At c.prog b start limit start s)
    (exts : List TlvRecord) {pre rest : List TlvSpan} {fee : TlvSpan}
    (well : TlvRegion b limit start (pre ++ fee :: rest))
    (records : pre.map TlvSpan.toRecord = exts)
    (skip : ∀ e ∈ exts, e.ty ≠ 2) (tag : fee.ty = 2) (len : fee.len = 8)
    (budget : (Scan.cost exts.length : Int) ≤ s.cu.toInt) :
    Token2022.FirstFee b limit (fee.off+4) start ∧
    (∀ n, (pre ++ fee :: rest).length + 1 ≤ n →
      findWithheld b limit n start = some (fee.off+4)) ∧
    ∃ t, t.pc = 3722 ∧ t.getReg 4 = Scan.ptr fee.off ∧ t.frames = s.frames ∧
      t.cu.toInt = s.cu.toInt - Scan.cost exts.length ∧
      ∀ fuel, runFuel c.prog sys (Scan.cost exts.length + fuel) s = runFuel c.prog sys fuel t := by
  obtain ⟨t,run,pc,pt,fr,cu⟩ := Scan.lookup (sys := sys) (Scan.code c) entry exts
    well records skip tag len budget
  have found := firstFeeAfter (pre := pre) (rest := rest) (by rw [records]; exact skip) tag len
  exact ⟨well.firstFee_of_find found,fun n hn => (well.findWithheld_agrees n hn).trans found,
    t,pc,pt,fr,cu,fun fuel => by rw [Nat.add_comm]; exact run _⟩

#trjitt_verify_axioms findTransferFeeAmount

/-- A static refinement domain. The final equality is a test of the
independent pure decoder on the original buffer. It never runs the VM. -/
inductive Branch where
  | owner (srcImm dstImm : Bool)
  | kyc (permanent : Bool)
  | self | withFee
  | error (e : Rejection)

def Branch.expected (b : ByteArray) : Branch → SpecOutcome
  | .owner .. | .kyc .. => .paid 0 none
  | .self => .self
  | .withFee => .paid (charge b 0) (feePosition (charge b 0))
  | .error e => model e.route

def Branch.context : Branch → Context
  | .error e => {height := depth e.route}
  | _ => {}

def Branch.shapePre (b : ByteArray) : Branch → Prop
  | .owner s d => Ata170Pre s d b
  | .kyc perm => KycAta170Pre perm b
  | .self => SelfPre b
  | .withFee => ∃ a r m, FeePre b a r m
  | .error e => e.Pre b

def Branch.Pre (br : Branch) (b : ByteArray) :=
  br.shapePre b ∧ evalTransferCheckedSpec b br.context = br.expected b

def Branch.steps : Branch → Nat
  | .owner s d => ataSteps s d
  | .kyc perm => kycSteps perm
  | .self => 1427
  | .withFee => 3220
  | .error e => e.plan.steps

def Branch.budget : Branch → Nat
  | .owner s d => ataCu s d
  | .kyc perm => kycCu perm
  | .self => 1557
  | .withFee => 3500
  | .error e => e.plan.used

def Branch.sys (p : VerifiedProgram) : Branch → SyscallHandler
  | .error e => e.sys p
  | .self => handler p .self
  | .withFee => handler p .fee
  | _ => solanaBuiltinSyscallHandler {vm := p.cfg}

/-- Only the fee branch has a data-dependent charge within a branch. These
are the amount, basis points and maximum at the offsets proved by `FeePre`. -/
def Branch.used (b : ByteArray) (br : Branch) : Nat :=
  match br with
  | .withFee => Fees.feeCu (readU64LE b 42009) (readU16LE b 10892) (readU64LE b 10884)
  | _ => br.budget

theorem Branch.used_le (b : ByteArray) (br : Branch) : br.used b ≤ br.budget := by
  cases br <;> first | exact Nat.le_refl _ | exact Fees.feeCu_le _ _ _

/-- The static domain gives both the functional result and the exact CU
balance on the same execution, including when that balance is zero. -/
theorem refineTransferChecked_exact (c : Cert elf gaps) (br : Branch) (h : br.Pre b)
    (cu : Int64) (fuel : Nat) (budget : (br.used b : Int) ≤ cu.toInt) :
    let result := run c b (br.sys c.prog) cu (br.steps + fuel)
    (evalTransferCheckedSpec b br.context).Matches b c.prog (br.sys c.prog) result ∧
      ∃ out, result = .halt .ok out ∧ out.cu.toInt = cu.toInt - br.used b := by
  rw [h.2]
  have pre := h.1
  cases br with
  | owner s d =>
    obtain ⟨out,hr,rc,spent,bal,buf⟩ := c.toToken2022Cert.transferChecked_ata170 s d pre
      (sc := {vm := c.prog.cfg}) rfl cu fuel budget
    exact ⟨⟨out,hr,rc,rfl,bal,rfl,buf⟩,out,hr,spent⟩
  | kyc perm =>
    obtain ⟨out,hr,rc,spent,bal,buf⟩ := c.toToken2022Cert.transferChecked_kyc_ata170 perm pre
      (sc := {vm := c.prog.cfg}) rfl cu fuel budget
    exact ⟨⟨out,hr,rc,rfl,bal,rfl,buf⟩,out,hr,spent⟩
  | self =>
    obtain ⟨out,hr,rc,spent,_,bal⟩ := self_transfer c pre cu fuel budget
    exact ⟨⟨out,hr,rc,bal⟩,out,hr,spent⟩
  | withFee =>
    obtain ⟨a,r,m,hpre⟩ := pre
    have used : Branch.withFee.used b = Fees.feeCu a r m := by
      change Fees.feeCu (request (offsets .fee) b) (readU16LE b (data (offsets .fee).mint+276))
        (readU64LE b (data (offsets .fee).mint+268)) = _
      rw [hpre.requested,hpre.rate,hpre.cap]
    rw [used] at budget ⊢
    obtain ⟨out,hr,rc,spent,_,pay⟩ := withFeeExact c hpre cu fuel budget
    exact ⟨⟨out,hr,rc,pay⟩,out,hr,spent⟩
  | error e =>
    obtain ⟨out,hr,_,nz,spent⟩ := rejection c e pre cu fuel budget
    refine ⟨?_,out,hr,spent⟩
    cases e <;> exact ⟨out,hr,nz⟩

/-- The bank supplies the instruction data address in r2. Every certified
route overwrites that register in the first instruction. -/
theorem refineTransferChecked_r2 (c : Cert elf gaps) (br : Branch) (h : br.Pre b)
    (r2 : UInt64) (cu : Int64) (fuel : Nat) (budget : (br.used b : Int) ≤ cu.toInt) :
    let result := runFuel c.prog (br.sys c.prog) (br.steps + fuel)
      ((t22Vm gaps c.image c.prog b cu).setReg 2 r2)
    (evalTransferCheckedSpec b br.context).Matches b c.prog (br.sys c.prog) result ∧
      ∃ out, result = .halt .ok out ∧ out.cu.toInt = cu.toInt - br.used b := by
  have pos : 0 < br.used b ∧ 0 < br.steps := by
    cases br with
    | owner s d => cases s <;> cases d <;> exact ⟨by simp only [Branch.used]; decide,by decide⟩
    | kyc p => cases p <;> exact ⟨by simp only [Branch.used]; decide,by decide⟩
    | self => exact ⟨by simp only [Branch.used]; decide,by decide⟩
    | error e => cases e <;> exact ⟨by simp only [Branch.used]; decide,by decide⟩
    | withFee =>
      refine ⟨?_,by decide⟩
      simp only [Branch.used, Fees.feeCu]
      omega
  dsimp only
  rw [c.run_r2 _ _ (by omega) _ _ (by omega)]
  exact refineTransferChecked_exact c br h cu fuel budget

#trjitt_verify_axioms refineTransferChecked_r2

theorem refineTransferChecked (c : Cert elf gaps) (br : Branch) (h : br.Pre b)
    (cu : Int64) (fuel : Nat) (budget : (br.budget : Int) ≤ cu.toInt) :
    (evalTransferCheckedSpec b br.context).Matches b c.prog (br.sys c.prog)
      (run c b (br.sys c.prog) cu (br.steps + fuel)) := by
  have := br.used_le b
  exact (refineTransferChecked_exact c br h cu fuel (by omega)).1

/-- Link the selected verifier setting and the actual initial memory to the
production v0 profile. Text stays at offset 288 of the read-only region. -/
theorem production_layout (c : Cert elf false) (b : ByteArray) (cu : Int64) :
    let v := t22Vm false c.image c.prog b cu
    c.prog.cfg = AgaveConfig.forElf c.image true ∧
    c.prog.cfg.enableStackFrameGaps = false ∧
    c.prog.cfg.maxCallDepth = 64 ∧ c.prog.cfg.stackFrameSize = 4096 ∧
    callFrameBump c.prog.version c.prog.cfg = 4096 ∧
    v.getReg 10 = 0x200001000 ∧ v.mem.stack.data.size = 262144 ∧
    v.mem.rodata.vaddr = 0x100000000 ∧ v.mem.rodata.data.size = 576816 ∧
    v.mem.rodata.data = zeroByteArray 288 ++ c.image.rodata := by
  have hf : c.prog.cfg = AgaveConfig.forElf c.image true := (decoded_config _ c.verified).2.2
  refine ⟨hf,?_⟩
  simp [t22Vm, VmState.getReg, roImage, c.roSize, c.decoded.2.2, c.decoded.1.version,
    t22Cfg, callFrameBump, Version.manualStackFrameBump]

#trjitt_verify_axioms production_layout
#trjitt_verify_axioms Branch.used_le
#trjitt_verify_axioms refineTransferChecked_exact
#trjitt_verify_axioms refineTransferChecked

theorem array_input (n : Nat) (f : Nat → UInt8) :
    input ⟨(List.range n).toArray.map f⟩ = ⟨n,fun i => if i < n then f i else 0⟩ :=
  materialize_input n f

theorem ata_model (s d : Bool) :
    evalTransferCheckedSpec (Witnesses.buildAtaWitness s d) = .paid 0 none := by
  unfold evalTransferCheckedSpec Witnesses.buildAtaWitness
  rw [array_input]
  cases s <;> cases d <;> decide +kernel

theorem kyc_model (p : Bool) :
    evalTransferCheckedSpec (Witnesses.buildKycWitness p) = .paid 0 none := by
  unfold evalTransferCheckedSpec Witnesses.buildKycWitness
  rw [array_input]
  cases p <;> decide +kernel

theorem branch_inhabited (br : Branch) : ∃ b, br.Pre b := by
  cases br with
  | owner s d => exact ⟨_,Witnesses.ata170_all_inhabited s d,ata_model s d⟩
  | kyc p =>
    cases p
    · exact ⟨_,Witnesses.kyc_owner_inhabited,kyc_model false⟩
    · exact ⟨_,Witnesses.kyc_perm_inhabited.1,kyc_model true⟩
  | withFee =>
    obtain ⟨b,h,model⟩ := fee_inhabited
    refine ⟨b,⟨101,100,9000,h⟩,?_⟩
    change evalTransferCheckedSpec b = .paid (charge b 0) (feePosition (charge b 0))
    rw [fee_quote h,model]
    rfl
  | self => exact self_inhabited
  | error e => exact rejection_inhabited e

theorem hook_input_inhabited :
    ∃ b, evalTransferCheckedSpec b = .hook ⟨171,0,0,0⟩ 0 none :=
  ⟨fixture .hook,model_witness .hook⟩

#trjitt_verify_axioms array_input
#trjitt_verify_axioms ata_model
#trjitt_verify_axioms kyc_model
#trjitt_verify_axioms branch_inhabited
#trjitt_verify_axioms hook_input_inhabited

end Trjitt.Decompile.Token2022FullSpec
