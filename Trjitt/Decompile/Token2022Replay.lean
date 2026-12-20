import Trjitt.Decompile.Token2022FullSpec
import Trjitt.Decompile.TokenLoop
import Trjitt.Decompile.Multi3
import Trjitt.Decompile.Replay

/-! Run the input witnesses through both the pure decoder and the pinned ELF. -/
namespace Trjitt.Decompile.Token2022FullSpec
open Sbpf Token2022 Token2022Static SvmSyscalls

/-- One summary for all 30 calls, including PC 46376 on the fee path. -/
def productBank {elf : ByteArray} (c : Cert elf) (sys : SyscallHandler)
    (code : Multi3.Code c.image.text) : AutoLift.Bank c.prog sys :=
  AutoLift.Bank.install (fun _ => none) (pc := Multi3.entry)
    ⟨Multi3.summary sys (Multi3.prog c.decoded.1 code),rfl⟩

open Summary HigherOrderCF in
theorem product_call {elf : ByteArray} (c : Cert elf) (sys : SyscallHandler)
    (code : Multi3.Code c.image.text) (sites : Multi3.Sites c.image.text)
    {s : VmState} (site : s.pc ∈ Multi3.callers)
    (depth : s.frames.size + 1 < c.prog.cfg.maxCallDepth)
    (pre : Multi3.Pre c.prog.cfg (enterCall c.prog s Multi3.entry)) (hb : Budget s 45)
    (Φ : Post) (next : ∀ (n : Nat) t, n ≤ 45 → CallerFramePreserved s t →
      t.cu = s.cu - Int64.ofInt n →
      Multi3.Post c.prog.cfg (enterCall c.prog s Multi3.entry) t → WP c.prog sys Φ t) :
    WP c.prog sys Φ s := by
  have fetch : Fetch c.prog s.pc (.callImm Multi3.entry) :=
    Multi3.fetches c.decoded.1 sites (s.pc,.callImm Multi3.entry) (List.mem_map_of_mem site)
  have f := Multi3.prog c.decoded.1 code Multi3.entry _ rfl
  have call : AutoLift.Bank.call (productBank c sys code) Multi3.entry
      (fun _ t => WP c.prog sys Φ t) 0 s := by
    simp only [AutoLift.Bank.call, productBank, AutoLift.Bank.install, dite_true]
    exact ⟨⟨⟨f.1, by change c.prog.insns[Multi3.entry]!.isSome = true; rw [f.2]; rfl⟩,depth⟩,
      pre,hb,next⟩
  obtain ⟨_,_,hr,post⟩ := AutoLift.Bank.reaches fetch call
  exact WP.bind_reaches hr post

#trjitt_verify_axioms productBank
#trjitt_verify_axioms product_call

private def replayCase {elf : ByteArray} (c : Cert elf) (br : Branch)
    (b : ByteArray) (expected : UInt64) : IO VmState := do
  let spec := evalTransferCheckedSpec b br.context
  unless spec == br.expected b do throw (IO.userError s!"unexpected result {repr spec}")
  let .halt .ok out := run c b (br.sys c.prog) (Int64.ofNat br.budget) br.steps
    | throw (IO.userError s!"unexpected machine fault for {repr spec}")
  let metered := match br with
    | .withFee => 0 ≤ out.cu
    | _ => out.cu == 0
  unless out.getReg 0 == expected && metered do
    throw (IO.userError s!"return or meter mismatch for {repr spec}")
  return out

open MainnetBench TlvAlgebra in
/-- Exercise the interior scan with uneven payloads and a second hit
after the wanted one. Prefix tags here are opaque to the lookup. -/
private def replayScan {elf : ByteArray} (c : Cert elf) (n : Nat) : IO Unit := do
  let mut bytes := zeroByteArray 166
  for i in [:n] do
    bytes := bytes ++ encodeTlvRecord (7+i).toUInt16 (zeroByteArray (i%6))
  let off := bytes.size
  let hit := encodeTlvRecord EXT_TRANSFER_FEE_AMOUNT (u64Bytes 500)
  let b := bytes ++ hit ++ hit
  let k := Scan.cost n
  let s := scenarioVm c.image c.prog b (Int64.ofNat (k+1))
  let s := { ((s.setReg 2 0).setReg 7 (b.size-166).toUInt64).setReg 9 (Scan.ptr 166)
    with pc := 3681 }
  let .halt .outOfCompute t := runFuel c.prog (handler c.prog .fee) k s
    | throw (IO.userError "unexpected scan exit")
  unless t.pc == 3722 && t.getReg 4 == Scan.ptr off && t.cu == 1 &&
      findWithheld b b.size (n+1) 166 == some (off+4) do
    throw (IO.userError s!"lookup failed after {n} extensions")

def replay (elf : ByteArray) : IO Unit := do
  let c ← IO.ofExcept (certify elf)
  let _ ← IO.ofExcept (TokenLoop54409.checkElf elf)
  for n in [0,1,4,17] do replayScan c n
  for s in [false,true] do
    for d in [false,true] do
      let b := Witnesses.buildAtaWitness s d
      let out ← replayCase c (.owner s d) b 0
      unless out.mem.input.data == credited b 0 do throw (IO.userError "ATA transfer mismatch")
    let b := Witnesses.buildKycWitness s
    let out ← replayCase c (.kyc s) b 0
    unless out.mem.input.data == credited b 0 do throw (IO.userError "KYC transfer mismatch")
  for e in [Rejection.errInsufficientFunds,.errDecimalsMismatch,.errWrongMint,
      .errFrozen,.errCpiGuard,.errMemo] do
    let b := fixture e.route
    let _ ← replayCase c (.error e) b e.plan.rc
  let alias := fixture .self
  let out ← replayCase c .self alias 0
  unless out.mem.input.data == Sym.apply (envOf alias) (stamps .self) alias do
    throw (IO.userError "alias stamps mismatch")
  let b := fixture .fee
  let out ← replayCase c .withFee b 0
  unless out.cu == 68 && out.mem.input.data == withhold 21406 (credited b 2) 2 &&
      balance out.mem.input.data 21406 == 9 do throw (IO.userError "withheld amount mismatch")
  -- Check the zero shortcuts, equal-width division, a cap of zero, a
  -- low-word carry on rounding and the largest possible product.
  let top : UInt64 := 18446744073709551615
  let cases : List (UInt64 × UInt16 × UInt64) :=
    [(0,10000,top),(1,0,top),(1,1,top),(101,100,0),(top,1,top),
      (top,10000,top),(top,9999,42),(4294967297,9999,top)]
  for (a,r,m) in cases do
    let f := FeeWitness.build a r m
    let q := (Fees.price a r m).toUInt64
    let t ← replayCase c .withFee f 0
    let data := credited f q
    unless t.mem.input.data == (if q == 0 then data else withhold 21406 data q) do
      throw (IO.userError s!"fee settlement mismatch for {a} at {r} bps with cap {m}")
  let builtin := handler c.prog .fee
  for amount in ([1,100,101,250000,900001] : List UInt64) do
    let f := exampleInput true true amount
    let _ ← IO.ofExcept (checkPayment c f builtin 200000 10000 {})
  -- Isolate the CPI boundary using an empty extra-account lookup.
  let sys : SyscallHandler := fun k s =>
    if k == SYS_SOL_TRY_FIND_PROGRAM_ADDRESS then .cont (s.setReg 0 0) else builtin k s
  let hook := exampleInput false false 250000 true
  let .hook _ 0 none := evalTransferCheckedSpec hook | throw (IO.userError "hook not decoded")
  let _ ← IO.ofExcept (checkPayment c hook sys 200000 210000 {})
  IO.println "Token-2022 transfers, TLV scans, six errors, duplicate account, zero, capped and wide fees, and hook boundary passed"

end Trjitt.Decompile.Token2022FullSpec
