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
  unless spec == br.expected do throw (IO.userError s!"unexpected result {repr spec}")
  let .halt .ok out := run c b (br.sys c.prog) (Int64.ofNat br.budget) br.steps
    | throw (IO.userError s!"unexpected machine fault for {repr spec}")
  unless out.getReg 0 == expected && out.cu == 0 do
    throw (IO.userError s!"return or meter mismatch for {repr spec}")
  return out

def replay (elf : ByteArray) : IO Unit := do
  let c ← IO.ofExcept (certify elf)
  let _ ← IO.ofExcept (TokenLoop54409.checkElf elf)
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
  unless out.mem.input.data == withhold 21406 (credited b 2) 2 &&
      balance out.mem.input.data 21406 == 9 do throw (IO.userError "withheld amount mismatch")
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
  IO.println "Token-2022 transfers, six errors, duplicate account, rounded and capped fees, and hook boundary passed"

end Trjitt.Decompile.Token2022FullSpec
