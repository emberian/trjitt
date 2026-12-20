import Trjitt.Decompile.Token2022Payment
import Trjitt.Decompile.Token2022Inputs
import Trjitt.Decompile.Token2022Outcomes
import Trjitt.Decompile.Token2022OwnerPaths
import Trjitt.Decompile.Token2022RejectPaths
import Trjitt.Decompile.Token2022FeePaths
import Trjitt.Decompile.Token2022Memo

/-!
# Token-2022 TransferChecked client interface

Use `certify` once on the ELF, `evalTransferCheckedSpec` on an aligned
instruction buffer, and `SpecOutcome.Matches` on the resulting machine run.
The fixed paths below use only input predicates. `checkPayment` also
certifies individual payments on other layouts, using the actual fee
and CPI boundaries. Unsupported inputs make no assertion about the VM.

The wire tags here are 8 for MemoTransfer, 11 for CpiGuard, 14 for
TransferHook and 15 for TransferHookAccount. A self-transfer uses the
eight-byte duplicate marker for account zero. It validates the source
and authority and skips both balance stores. Merely giving two independent
buffers the same key does not reproduce the duplicate serialization.
-/
namespace Trjitt.Decompile.Token2022FullSpec
open Sbpf SvmSyscalls Layout Sym Token2022 Token2022Static

variable {elf b : ByteArray}
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

/-- The path checker concretizes the clock to epoch zero. The height
is two on the owner-guard rejection path and one elsewhere. -/
def config (p : VerifiedProgram) (r : Route) : SyscallCfg :=
  { vm := p.cfg, stackHeight := depth r, sysvars := [(SYSVAR_CLOCK_ID,zeroByteArray 40)] }

theorem config_ok (p : VerifiedProgram) (r : Route) (b : ByteArray) :
    SvRel (ctx r) (envOf b) (config p r).sysvars := by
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

theorem checked_run (c : Cert elf) {r : Route} {a : Path}
    (h : a.check r) (pre : a.Pre r b) (cu : Int64) (fuel : Nat)
    (budget : (a.used : Int) ≤ cu.toInt) :
    ∃ out, run c b (handler c.prog r) cu (a.steps + fuel) = .halt .ok out ∧
      out.getReg 0 = a.rc ∧ out.cu.toInt = cu.toInt - a.used ∧
      out.mem.input.data = Sym.apply (envOf b) a.stores b :=
  Path.sound (sc := config c.prog r) c h pre rfl rfl rfl rfl (config_ok c.prog r b) cu fuel budget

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

theorem rejection (c : Cert elf) (e : Rejection) (h : e.Pre b)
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
    obtain ⟨out,hr,rc,spent,_⟩ := checked_run c funds_checked h cu fuel budget
    exact ⟨out,hr,rc,spent⟩
  | errDecimalsMismatch =>
    obtain ⟨out,hr,rc,spent,_⟩ := checked_run c decimals_checked h cu fuel budget
    exact ⟨out,hr,rc,spent⟩
  | errWrongMint =>
    obtain ⟨out,hr,rc,spent,_⟩ := checked_run c mint_checked h cu fuel budget
    exact ⟨out,hr,rc,spent⟩
  | errFrozen =>
    obtain ⟨out,hr,rc,spent,_⟩ := checked_run c frozen_checked h cu fuel budget
    exact ⟨out,hr,rc,spent⟩
  | errCpiGuard =>
    obtain ⟨out,hr,rc,spent,_⟩ := checked_run c guard_checked h cu fuel budget
    exact ⟨out,hr,rc,spent⟩

def SelfPre (b : ByteArray) : Prop := selfPath.Pre .self b

theorem self_inhabited : ∃ b, SelfPre b ∧ evalTransferCheckedSpec b = .self :=
  ⟨fixture .self,pre_witness .self 1427 1557 0,model_witness .self⟩

/-- Every byte other than the three original-length stamps is unchanged.
There is no stamp for the duplicate account. -/
theorem self_transfer (c : Cert elf) (h : SelfPre b) (cu : Int64) (fuel : Nat)
    (budget : 1557 ≤ cu.toInt) :
    ∃ out, run c b (handler c.prog .self) cu (1427 + fuel) = .halt .ok out ∧
      out.getReg 0 = 0 ∧ out.cu.toInt = cu.toInt - 1557 ∧
      out.mem.input.data = writeBytesLE (writeBytesLE (writeBytesLE b 12 .b4 165)
        10516 .b4 82) 20948 .b4 0 ∧ readU64LE out.mem.input.data src = readU64LE b src := by
  obtain ⟨out,hr,rc,spent,buf⟩ := checked_run c self_checked h cu fuel budget
  have eq : out.mem.input.data = writeBytesLE (writeBytesLE (writeBytesLE b 12 .b4 165)
      10516 .b4 82) 20948 .b4 0 := buf
  refine ⟨out,hr,rc,spent,eq,?_⟩
  rw [eq]
  repeat rw [Ir.readU64LE_writeBytesLE_disjoint _ _ src .b4 _ (by decide)]

/-- Static rounding-up path. The amount is 101, the newer schedule
has 100 basis points and a cap of at least two, and the destination
has an empty ImmutableOwner followed by TransferFeeAmount. The two
balances and existing withheld amount remain symbolic. -/
structure FeePre (b : ByteArray) : Prop where
  path : feePath.Pre .fee b
  srcLen : readU64LE b (lengthField first) = 178
  mintLen : readU64LE b (lengthField (offsets .fee).mint) = 278
  dstLen : readU64LE b (lengthField (offsets .fee).dest) = 182
  authLen : readU64LE b (lengthField (offsets .fee).auth) = 0
  requested : request (offsets .fee) b = 101
  rate : readU16LE b (data (offsets .fee).mint+276) = 100
  newer : readU64LE b (data (offsets .fee).mint+260) = 0
  cap : 2 ≤ (readU64LE b (data (offsets .fee).mint+268)).toNat
  funds : 101 ≤ readU64LE b src
  fits : balance b (dst (offsets .fee)) + 99 < 2^64
  available : balance b 21406 + 2 < 2^64

theorem fee_inhabited : ∃ b, FeePre b ∧ evalTransferCheckedSpec b = .paid 2 (some 21406) := by
  refine ⟨fixture .fee, ?_, model_witness .fee⟩
  constructor
  · exact pre_witness .fee 3152 3432 0
  all_goals
    simp (disch := decide) only [request, balance, readU64LE, readU32LE, readU16LE, witness_read]
    decide +kernel

theorem fee_fields (h : FeePre b) : fields b = offsets .fee := by
  have n1 : next b first = (offsets .fee).mint := by unfold next; rw [h.srcLen]; rfl
  have n2 : next b (offsets .fee).mint = (offsets .fee).dest := by unfold next; rw [h.mintLen]; rfl
  have n3 : next b (offsets .fee).dest = (offsets .fee).auth := by unfold next; rw [h.dstLen]; rfl
  unfold fields
  simp only [n1,n2,n3]
  unfold next
  rw [h.authLen]
  rfl

theorem fee_quote (h : FeePre b) : charge b 0 = 2 := by
  have rate : rateOffset b 0 = data (offsets .fee).mint + 260 := by
    unfold rateOffset
    rw [fee_fields h]
    change (if (0 : UInt64) < readU64LE b (data (offsets .fee).mint+260) then _ else _) = _
    rw [h.newer,ite_eq_right (by decide)]
  unfold charge schedule
  rw [rate,fee_fields h]
  change min (readU64LE b (data (offsets .fee).mint+268)).toNat
      (((request (offsets .fee) b).toNat *
      (readU16LE b (data (offsets .fee).mint+276)).toNat + 9999) / 10000) = 2
  rw [h.requested,h.rate]
  exact Nat.min_eq_right h.cap

#trjitt_verify_axioms config_ok
#trjitt_verify_axioms checked_run
#trjitt_verify_axioms rejection_inhabited
#trjitt_verify_axioms rejection
#trjitt_verify_axioms self_inhabited
#trjitt_verify_axioms self_transfer
#trjitt_verify_axioms fee_inhabited
#trjitt_verify_axioms fee_fields
#trjitt_verify_axioms fee_quote

theorem fee_payment (h : FeePre b) :
    Payment b (Sym.apply (envOf b) feeStores b) 2 (some 21406) := by
  have f := fee_fields h
  have sz : b.size = 42050 := h.path.1
  have ssz : (stamp b (fields b)).size = b.size := by simp [stamp,writeBytesLE_size]
  obtain ⟨es,ed,_,ea⟩ := stamp_inputs b
  have req : request (fields b) b = 101 := by rw [f]; exact h.requested
  have bounds : Bounds (stamp b (fields b)) (fields b) 2 := by
    unfold Bounds balance
    rw [es,ed,ssz,ea,req,f,sz]
    exact ⟨by decide,by decide,by decide,by decide,h.funds,h.fits⟩
  have creditedOk : Balances b (credited b 2) (fields b) 2 :=
    settle_correct (stamp_inputs b) bounds
  have before : readU64LE (credited b 2) 21406 = readU64LE b 21406 := by
    unfold credited settle stamp
    rw [f]
    repeat rw [keep _ _ (by decide)]
    repeat rw [Ir.readU64LE_writeBytesLE_disjoint _ _ 21406 .b4 _ (by decide)]
  have fits : 21406+8 ≤ (credited b 2).size := by
    simp only [credited,settle,write64_size,ssz,sz]
    decide
  have order : src+8 ≤ supply (fields b) ∧ supply (fields b)+8 ≤ dst (fields b) ∧
      dst (fields b)+8 ≤ 21406 := by rw [f]; decide
  have law := withhold_correct creditedOk order ⟨fits,by unfold balance; rw [before]; exact h.available⟩ before
  have stampsEq : Sym.apply (envOf b) (stamps .fee) b = stamp b (fields b) := by
    rw [f]
    dsimp only [stamp]
    rw [h.srcLen,h.mintLen,h.dstLen,h.authLen]
    rfl
  have settled : write64 (write64 (Sym.apply (envOf b) (stamps .fee) b) src
      (readU64LE b src - 101)) (dst (offsets .fee)) (readU64LE b (dst (offsets .fee))+99)
      = credited b 2 := by
    unfold credited settle
    rw [es,ed,ea,req,stampsEq,f]
    rfl
  have image : Sym.apply (envOf b) feeStores b = withhold 21406 (credited b 2) 2 := by
    change write64 (write64 (write64 (Sym.apply (envOf b) (stamps .fee) b) src
      (readU64LE b src - 101)) (dst (offsets .fee)) (readU64LE b (dst (offsets .fee))+99))
      21406 (readU64LE b 21406 + 2) = _
    rw [settled]
    unfold withhold
    rw [before]
  rw [image]
  exact ⟨rfl,law.1,rfl,law.2⟩

theorem withFee (c : Cert elf) (h : FeePre b) (cu : Int64) (fuel : Nat)
    (budget : 3432 ≤ cu.toInt) :
    ∃ out, run c b (handler c.prog .fee) cu (3152+fuel) = .halt .ok out ∧
      out.getReg 0 = 0 ∧ out.cu.toInt = cu.toInt - 3432 ∧ charge b 0 = 2 ∧
      Payment b out.mem.input.data (charge b 0) (some 21406) := by
  obtain ⟨out,hr,rc,spent,buf⟩ := checked_run c fee_checked h.path cu fuel budget
  exact ⟨out,hr,rc,spent,fee_quote h,by rw [buf,fee_quote h]; exact fee_payment h⟩

#trjitt_verify_axioms fee_payment
#trjitt_verify_axioms withFee

/-- A static refinement domain. The final equality is a test of the
independent pure decoder on the original buffer. It never runs the VM. -/
inductive Branch where
  | owner (srcImm dstImm : Bool)
  | kyc (permanent : Bool)
  | self | withFee
  | error (e : Rejection)

def Branch.expected : Branch → SpecOutcome
  | .owner .. | .kyc .. => .paid 0 none
  | .self => .self
  | .withFee => .paid 2 (some 21406)
  | .error e => model e.route

def Branch.context : Branch → Context
  | .error e => {height := depth e.route}
  | _ => {}

def Branch.shapePre (b : ByteArray) : Branch → Prop
  | .owner s d => Ata170Pre s d b
  | .kyc perm => KycAta170Pre perm b
  | .self => SelfPre b
  | .withFee => FeePre b
  | .error e => e.Pre b

def Branch.Pre (br : Branch) (b : ByteArray) :=
  br.shapePre b ∧ evalTransferCheckedSpec b br.context = br.expected

def Branch.steps : Branch → Nat
  | .owner s d => ataSteps s d
  | .kyc perm => kycSteps perm
  | .self => 1427
  | .withFee => 3152
  | .error e => e.plan.steps

def Branch.budget : Branch → Nat
  | .owner s d => ataCu s d
  | .kyc perm => kycCu perm
  | .self => 1557
  | .withFee => 3432
  | .error e => e.plan.used

def Branch.sys (p : VerifiedProgram) : Branch → SyscallHandler
  | .error e => e.sys p
  | .self => handler p .self
  | .withFee => handler p .fee
  | _ => solanaBuiltinSyscallHandler {vm := p.cfg}

theorem refineTransferChecked (c : Cert elf) (br : Branch) (h : br.Pre b)
    (cu : Int64) (fuel : Nat) (budget : (br.budget : Int) ≤ cu.toInt) :
    (evalTransferCheckedSpec b br.context).Matches b c.prog (br.sys c.prog)
      (run c b (br.sys c.prog) cu (br.steps + fuel)) := by
  rw [h.2]
  have pre := h.1
  cases br with
  | owner s d =>
    obtain ⟨out,hr,rc,_,bal,buf⟩ := c.toToken2022Cert.transferChecked_ata170 s d pre
      (sc := {vm := c.prog.cfg}) rfl cu fuel budget
    exact ⟨out,hr,rc,rfl,bal,rfl,buf⟩
  | kyc perm =>
    obtain ⟨out,hr,rc,_,bal,buf⟩ := c.toToken2022Cert.transferChecked_kyc_ata170 perm pre
      (sc := {vm := c.prog.cfg}) rfl cu fuel budget
    exact ⟨out,hr,rc,rfl,bal,rfl,buf⟩
  | self =>
    obtain ⟨out,hr,rc,_,_,bal⟩ := self_transfer c pre cu fuel budget
    exact ⟨out,hr,rc,bal⟩
  | withFee =>
    obtain ⟨out,hr,rc,_,eq,pay⟩ := withFee c pre cu fuel budget
    rw [eq] at pay
    exact ⟨out,hr,rc,pay⟩
  | error e =>
    obtain ⟨out,hr,_,nz,_⟩ := rejection c e pre cu fuel budget
    cases e <;> exact ⟨out,hr,nz⟩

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
  | withFee => exact fee_inhabited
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
