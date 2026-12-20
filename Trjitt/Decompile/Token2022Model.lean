import Trjitt.Decompile.TlvAlgebra

/-!
# TransferChecked on aligned account data

The environment supplies the clock epoch, invocation depth and preceding
memo check. The hook result is a request to invoke a program. Its subsequent
effects belong to the CPI contract. Unsupported layouts and extensions are
distinct from a program error. The ordinary authority here is a single signer.
-/
namespace Trjitt.Decompile.Token2022FullSpec
open Sbpf Layout Token TlvAlgebra Token2022

structure Context where
  epoch : UInt64 := 0
  height : Nat := 1
  memo : Bool := false

inductive Failure where
  | insufficient | decimals | wrongMint | frozen | guard | memo
  | authority | overflow | missingFee | uninitialized | nonTransferable
  deriving DecidableEq, Repr

inductive SpecOutcome where
  | reject (why : Failure)
  | self
  | paid (fee : Nat) (withheld : Option Nat)
  | hook (program : Key) (fee : Nat) (withheld : Option Nat)
  | unsupported
  deriving DecidableEq, Repr

/-- A read-only byte view. This lets the same decoder consume a sparse
serializer in closed kernel examples without normalizing the growth pads. -/
structure Input where
  size : Nat
  get : Nat → UInt8

def input (b : ByteArray) : Input := ⟨b.size, fun i => if i < b.size then b.get! i else 0⟩

def Input.slice (b : Input) (start len : Nat) : ByteArray :=
  ⟨(List.range len).toArray.map fun i => b.get (start+i)⟩

def Input.word (b : Input) (i : Nat) : UInt64 :=
  readU64LE (Sym.window (b.get i) (b.get (i+1)) (b.get (i+2)) (b.get (i+3))
    (b.get (i+4)) (b.get (i+5)) (b.get (i+6)) (b.get (i+7))) 0

def Input.key (b : Input) (i : Nat) : Key :=
  ⟨b.word i,b.word (i+8),b.word (i+16),b.word (i+24)⟩

def Input.meta (b : Input) (i : Nat) : Meta :=
  ⟨b.get (i+1),b.get (i+2),b.key (i+8),b.key (i+40),b.word (i+72),b.word (i+80)⟩

def Input.account (b : Input) (i : Nat) : Account :=
  ⟨b.key i,b.key (i+32),b.word (i+64),(b.word (i+72)).toUInt32,b.key (i+76),
    b.get (i+108),(b.word (i+109)).toUInt32,b.word (i+113),b.word (i+121),
    (b.word (i+129)).toUInt32,b.key (i+133)⟩

structure Extensions where
  state : ExtState
  pos : Option Nat
  types : List UInt16

def extensions (b : Input) (h n : Nat) (mint : Bool) : Option Extensions := do
  let base := if mint then 82 else 165
  if n == base then return ⟨{},none,[]⟩
  guard (n ≥ 166 && n != 355 && b.get (data h+165) == (if mint then 1 else 2))
  if mint then guard ((List.range 83).all fun i => b.get (data h+82+i) == 0)
  let start := data h + 166
  let bytes := b.slice start (n-166)
  let spans ← (parseTlvSpans bytes (n-166) (n/4) 0).toOption
  let types := spans.map (·.ty)
  guard (types.eraseDups.length == types.length)
  let allowed : List UInt16 := if mint then [1,3,6,9,10,12,14,18,19,20,21,22,23,25]
    else [2,7,8,11,13,15]
  guard (types.all allowed.contains)
  let state ← (tlvFold extStep {} (spans.map TlvSpan.toRecord)).toOption
  return ⟨state,(findFeeSpan spans).map (start+·),types⟩

structure Transfer where
  srcMeta : Meta
  mintMeta : Meta
  dstMeta : Meta
  auth : Meta
  src : Account
  dst : Account
  srcExt : Extensions
  mintExt : Extensions
  dstExt : Extensions
  initialized : Bool
  decimals : UInt8
  requestedDecimals : UInt8
  amount : UInt64
  alias : Bool

def decode (b : Input) : Option Transfer := do
  guard (b.size ≥ 96 && b.word 0 == 4 && b.get first == 255)
  let s := b.meta first
  let m := after first s.dataLen.toNat
  guard (m + 88 ≤ b.size && b.get m == 255)
  let mint := b.meta m
  let d := after m mint.dataLen.toNat
  guard (d + 8 ≤ b.size && (b.get d == 0 || b.get d == 255))
  let duplicate := b.get d == 0
  guard (duplicate || d + 88 ≤ b.size)
  let dest := if duplicate then first else d
  let t := b.meta dest
  let a := if duplicate then d + 8 else after d t.dataLen.toNat
  guard (a + 88 ≤ b.size && b.get a == 255)
  let auth := b.meta a
  let ix := after a auth.dataLen.toNat + 8
  guard (ix + 42 == b.size && b.word (ix-8) == 10 && b.get ix == 12)
  guard (s.programOwner == token2022Program && mint.programOwner == token2022Program &&
    t.programOwner == token2022Program && b.key (ix+10) == token2022Program)
  guard (auth.dataLen != 355 && s.writable != 0 && t.writable != 0)
  let se ← extensions b first s.dataLen.toNat false
  let me ← extensions b m mint.dataLen.toNat true
  let de ← extensions b dest t.dataLen.toNat false
  return ⟨s,mint,t,auth,b.account (data first),
    b.account (data dest),se,me,de,b.get (data m+45) != 0,
    b.get (data m+44),b.get (ix+9),b.word (ix+1),s.key == t.key⟩

def feeFor (cfg : TransferFeeConfigVal) (epoch amount : UInt64) : Nat :=
  let schedule : Schedule := if epoch < cfg.newerEpoch then ⟨cfg.olderMaxFee,cfg.olderBps.toNat⟩
    else ⟨cfg.newerMaxFee,cfg.newerBps.toNat⟩
  schedule.charge amount

def active (k : Option Key) := k.filter (· != ⟨0,0,0,0⟩)

def evaluate (c : Context) (x : Transfer) : SpecOutcome := Id.run do
  if x.src.state == 2 then return .reject .frozen
  if x.src.state != 1 then return .reject .uninitialized
  if x.src.amount < x.amount then return .reject .insufficient
  if x.srcExt.types.contains 13 then return .reject .nonTransferable
  if x.src.mint != x.mintMeta.key then return .reject .wrongMint
  if !x.initialized then return .reject .uninitialized
  if x.decimals != x.requestedDecimals then return .reject .decimals
  let m := x.mintExt.state
  let owner := x.auth.key == x.src.owner
  if owner && x.srcExt.state.cpiGuard == some true && c.height > 1 then return .reject .guard
  let perm := active m.permanentDelegate == some x.auth.key
  if !perm && x.src.hasDelegate && x.auth.key == x.src.delegate then return .unsupported
  if !(owner || perm) || x.auth.signer == 0 then return .reject .authority
  if x.alias then
    if x.srcExt.state.memoTransfer == some true && !c.memo then return .reject .memo
    return .self
  if x.dst.state == 2 then return .reject .frozen
  if x.dst.state != 1 then return .reject .uninitialized
  if x.dst.mint != x.src.mint then return .reject .wrongMint
  if x.dstExt.state.memoTransfer == some true && !c.memo then return .reject .memo
  if x.src.isNative then return .unsupported
  let fee := (m.transferFeeConfig.map (feeFor · c.epoch x.amount)).getD 0
  if fee > x.amount.toNat || x.dst.amount.toNat + (x.amount.toNat-fee) ≥ 2^64 then
    return .reject .overflow
  let pos := if fee == 0 then none else x.dstExt.pos
  if fee > 0 then
    let some old := x.dstExt.state.transferFeeAmount | return .reject .missingFee
    if old.toNat + fee ≥ 2^64 then return .reject .overflow
  if let some program := active m.transferHook then
    if !(x.srcExt.types.contains 15 && x.dstExt.types.contains 15) then return .unsupported
    return .hook program fee pos
  return .paid fee pos

def evalTransferCheckedSpec (b : ByteArray) (c : Context := {}) : SpecOutcome :=
  ((decode (input b)).map (evaluate c)).getD .unsupported

#trjitt_verify_axioms evalTransferCheckedSpec
end Trjitt.Decompile.Token2022FullSpec
