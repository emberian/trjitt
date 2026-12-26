import Trjitt.Decompile.FissionTape

/-!
# A transaction on the reference machine, with its inner calls

What a kept path stands for: the instructions of one transaction, each program on `Sbpf.runFuel`,
with the calls programs make to each other. It follows the runtime (`sim/trjitt_sim_engine.c`:
`sim_prepare_frame`, `sim_handle_cpi`, `sim_exec_system_program`).

The accounts are one flat memory (`Mem`, addresses `slot * 2^24 + offset`). Account `t` has slot `t`:
its lamports in bytes 0 to 7, its data from byte 8 on. Slot 126 has the addresses, 32 bytes each,
slot 127 the clock, slot `128 + i` the data of instruction `i`. Slot 192 has what else an account is:
32 bytes of owner and 8 bytes of data length for each. A program sees all of this through its input
(`Frame`), and what it writes there is written to the accounts, so nothing has to be copied between
a program and one that it calls.

* `Shape`: what all transactions of a kept path have in common.
* `layOut`: the input a program is entered with.
* `parseCall`: what an inner call asks for, read through an interface (`Look`) that the reference
  machine and the checker both have.
* `runProgram`, `runIxs`: programs, builtins and inner calls to a depth; the instructions in order.

`none`, and a call that stops the program, stand also for what is not modelled here; a path is only
certified when the run is one that is.
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls

/-! ## Shapes -/

/-- An account of the transaction as all runs of a path have it. `key`: its address, when that is
fixed. `prog`: the number of its program, when it is one that is run on the machine. -/
structure Acct where
  key : Option ByteArray
  owner : ByteArray
  dlen : Nat
  exec : Bool
  signer : Bool
  writable : Bool
  rent : UInt64
  prog : Option Nat
  deriving Inhabited

/-- An instruction: the account of its program, its accounts, and its data as recorded. `vary`: the
parts `(offset, length)` of the data that differ between runs. -/
structure Ix where
  pid : Nat
  accts : Array Nat
  data : ByteArray
  vary : Array (Nat × Nat)
  deriving Inhabited

structure Shape where
  accts : Array Acct
  ixs : Array Ix
  heap : Nat
  /-- The rent sysvar. -/
  rentVar : ByteArray
  /-- How deep in calls the instructions are: 1 for those of a transaction, more for one that a program called. -/
  depth : Nat := 1
  /-- Where it matters what an instruction returns: how many bytes, and of which program. They are left at `retAt`. -/
  ret : Option (Nat × ByteArray) := none
  deriving Inhabited

def keyAt (t : Nat) : Nat := 126 * 2 ^ 24 + 32 * t
/-- Where return data goes that somebody will read: behind the clock and the limits (`FX_AT_RET`). -/
def retAt : Nat := 127 * 2 ^ 24 + 1024
def ixAt (i : Nat) : Nat := (128 + i) * 2 ^ 24
def metaAt (t : Nat) : Nat := 192 * 2 ^ 24 + 40 * t

def Shape.acct (T : Shape) (t : Nat) : Acct := T.accts.getD t default

/-- What the shape says of byte `a`: the owners and lengths, and zeros past the end of an account's data. -/
def Shape.known (T : Shape) (a : Nat) : Option UInt8 :=
  let s := a / 2 ^ 24
  let o := a % 2 ^ 24
  if s = 192 then
    let x := T.acct (o / 40)
    some (if o % 40 < 32 then x.owner.get! (o % 40) else byteOf x.dlen.toUInt64 (o % 40 - 32))
  else if s < T.accts.size ∧ 8 + (T.acct s).dlen ≤ o then some 0
  else none

/-- The memory a transaction starts on. -/
def Shape.start (T : Shape) (M : Mem) : Mem := fun a => (T.known a).getD (M a)

/-- The address of account `t`. -/
def keyOf (T : Shape) (M : Mem) (t : Nat) (j : Nat) : UInt8 :=
  match (T.acct t).key with
  | some k => k.get! j
  | none => M (keyAt t + j)

/-- The length of account `t`'s data. -/
def lenOf (M : Mem) (t : Nat) : Nat := (readM M (metaAt t + 32) .b8).toNat

/-! ## The input of a program -/

/-- An account handed to a program, with the rights it has there. -/
structure Use where
  t : Nat
  signer : Bool
  writable : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Where a use lies in the input. `dup`: the first use of the same account. `room`: the bytes its data
may take, all of which are the account's. -/
structure Slot where
  use : Use
  off : Nat
  dup : Option Nat
  room : Nat
  deriving Repr, Inhabited

def GROWTH : Nat := 10240

def align8 (n : Nat) : Nat := (n + 7) / 8 * 8

def firstOf (l : List Slot) (t : Nat) : Option Nat := l.findIdx? fun s => s.use.t = t

/-- The uses one after the other from offset `off` on. `done` has the ones before. -/
def placeUses (len : Nat → Nat) : List Use → Nat → List Slot → List Slot × Nat
  | [], off, done => (done, off)
  | u :: us, off, done =>
    match firstOf done u.t with
    | some i => placeUses len us (off + 8) (done ++ [⟨u, off, some i, 0⟩])
    | none =>
      let room := align8 (len u.t) + GROWTH
      placeUses len us (off + 88 + room + 8) (done ++ [⟨u, off, none, room⟩])

private structure Placed where
  slots : Array Slot
  first : Std.HashMap Nat Nat

private def Placed.push (p : Placed) (s : Slot) : Placed :=
  let i := p.slots.size
  ⟨p.slots.push s, p.first.insertIfNew s.use.t i⟩

private def Placed.Valid (p : Placed) : Prop :=
  ∀ t, p.first[t]? = firstOf p.slots.toList t

private theorem firstOf_snoc (l : List Slot) (s : Slot) (t : Nat) :
    firstOf (l ++ [s]) t =
      (firstOf l t).or (if s.use.t = t then some l.length else none) := by
  unfold firstOf
  rw [List.findIdx?_append]
  by_cases h : s.use.t = t <;> simp [h]

private theorem Placed.Valid.push {p : Placed} (h : p.Valid) (s : Slot) : (p.push s).Valid := by
  intro t
  simp only [Placed.push, Array.toList_push, firstOf_snoc, Array.length_toList,
    Std.HashMap.getElem?_insertIfNew, beq_iff_eq, h t]
  by_cases he : s.use.t = t
  · subst t
    cases he : firstOf p.slots.toList s.use.t <;>
      simp [Std.HashMap.mem_iff_isSome_getElem?, h s.use.t, he]
  · simp [he]

private theorem Placed.Valid.init (l : List Slot) (p : Placed) (hp : p.Valid) :
    (l.foldl Placed.push p).Valid ∧ (l.foldl Placed.push p).slots.toList = p.slots.toList ++ l := by
  induction l generalizing p with
  | nil => exact ⟨hp, by simp⟩
  | cons s l ih =>
    obtain ⟨h, e⟩ := ih (p.push s) (hp.push s)
    exact ⟨h, by rw [List.foldl_cons, e]; simp [Placed.push]⟩

private def placeLoop (len : Nat → Nat) : List Use → Nat → Placed → List Slot × Nat
  | [], off, p => (p.slots.toList, off)
  | u :: us, off, p =>
    match p.first[u.t]? with
    | some i => placeLoop len us (off + 8) (p.push ⟨u, off, some i, 0⟩)
    | none =>
      let room := align8 (len u.t) + GROWTH
      placeLoop len us (off + 88 + room + 8) (p.push ⟨u, off, none, room⟩)

private theorem placeLoop_eq (len : Nat → Nat) (us : List Use) (off : Nat) (p : Placed)
    (hp : p.Valid) : placeLoop len us off p = placeUses len us off p.slots.toList := by
  induction us generalizing off p with
  | nil => rfl
  | cons u us ih =>
    rw [placeLoop, placeUses, hp u.t]
    split <;> rw [ih _ _ (hp.push _)] <;> simp only [Placed.push, Array.toList_push]

/-- One push per use. The first index survives every duplicate, including
    duplicates already present in the supplied prefix. -/
def placeUsesFast (len : Nat → Nat) (us : List Use) (off : Nat) (done : List Slot) :=
  placeLoop len us off (done.foldl Placed.push ⟨#[], ∅⟩)

@[csimp] theorem placeUses_eq_fast : placeUses = placeUsesFast := by
  funext len us off done
  obtain ⟨h, e⟩ := Placed.Valid.init done ⟨#[], ∅⟩ (fun t => by simp [firstOf])
  unfold placeUsesFast
  rw [placeLoop_eq _ _ _ _ h, e]
  rfl

structure Lay where
  slots : Array Slot
  /-- Where the instruction data starts, and how long it is. -/
  dataOff : Nat
  dataLen : Nat
  /-- The account of the program. -/
  pid : Nat
  frame : Frame
  deriving Inhabited

def put64 (b : ByteArray) (o : Nat) (v : UInt64) : ByteArray := writeBytesLE b o .b8 v

def flag (b : Bool) : UInt64 := if b then 1 else 0

/-- What the input holds of one use that is no byte of the accounts. -/
def putSlot (T : Shape) (slots : Array Slot) (b : ByteArray) (s : Slot) : ByteArray :=
  match s.dup with
  | some i => put64 b s.off i.toUInt64
  | none =>
    let x := T.acct s.use.t
    let b := put64 b s.off ((0xFF : UInt64) ||| (flag (s.use.signer) <<< 8) ||| (flag s.use.writable <<< 16) ||| (flag x.exec <<< 24))
    let b := match x.key with | some k => blitBytes b (s.off + 8) k | none => b
    put64 b (s.off + 88 + s.room) x.rent

/-- What it holds of the accounts. The room of an account that the caller `lim` has less of ends there. -/
def spansOf (T : Shape) (lim : Nat → Nat) (s : Slot) : List Span :=
  if s.dup.isSome then [] else
    let t := s.use.t
    (if (T.acct t).key.isSome then [] else [⟨s.off + 8, 32, keyAt t⟩]) ++
      [⟨s.off + 40, 32, metaAt t⟩, ⟨s.off + 72, 8, t * 2 ^ 24⟩, ⟨s.off + 80, 8, metaAt t + 32⟩, ⟨s.off + 88, min s.room (lim t), t * 2 ^ 24 + 8⟩]

/-- `sol_invoke_signed_rust` and `sol_invoke_signed_c`. -/
abbrev INVOKE_RUST : UInt32 := 0xd7449092
abbrev INVOKE_C : UInt32 := 0xa22b9c85

def STACK : Nat := 262144

/-- Where the frame pointer starts. -/
def entryR10 (v : Version) : UInt64 := 0x200000000 + match v with | .v1 | .v2 => 262144 | _ => 4096

/-- The input of the program of account `pid`, number `prog`, called with `uses` and `n` bytes of data,
which are left zero. -/
def layOut (T : Shape) (len lim : Nat → Nat) (uses : List Use) (pid prog : Nat) (v : Version) (n : Nat) : Lay :=
  let (sl, off) := placeUses len uses 8 []
  let slots := sl.toArray
  let dataOff := off + 8
  let tail := align8 (n + 32)
  let size := dataOff + tail + 8 * slots.size
  let b := put64 (zeroByteArray size) 0 slots.size.toUInt64
  let b := slots.foldl (putSlot T slots) b
  let b := put64 b off n.toUInt64
  let b := blitBytes b (dataOff + n) ((T.acct pid).key.getD .empty)
  let b := (List.range slots.size).foldl (fun b i =>
    let s := slots.getD i default
    let o := match s.dup with | some j => (slots.getD j default).off | none => s.off
    put64 b (dataOff + tail + 8 * i) (0x400000000 + o.toUInt64)) b
  { slots, dataOff, dataLen := n, pid
    frame := { prog, regs := #[0, 0x400000000, 0x400000000 + dataOff.toUInt64, 0, 0, 0, 0, 0, 0, 0, entryR10 v]
               stack := STACK, heap := T.heap, base := b, spans := (sl.flatMap (spansOf T lim)).toArray } }

/-- The room an account has in the input, for the inputs of the programs called from there. -/
def Lay.roomOf (L : Lay) (t : Nat) : Nat :=
  match L.slots.find? fun s => s.dup.isNone && s.use.t = t with
  | some s => (L.frame.spans.find? fun q => q.at' = t * 2 ^ 24 + 8).elim 0 (·.len)
  | none => 0

/-- The input with the data `d`. -/
def Lay.withData (L : Lay) (d : ByteArray) : Frame := { L.frame with base := blitBytes L.frame.base L.dataOff d }

/-! ## What a call asks for -/

/-- Reading the caller's memory: `n` bytes at an address; which of its accounts has the address that
lies at `a`; `n` bytes of records of `sz` bytes each, of which only the first `keep` are asked for; whether the seeds that `n` descriptors describe all give the program `self` an address, and whether one of
these is an account's; how long an account's data is now. `no` is a call that fails, or is not modelled. -/
structure Look (m : Type → Type) where
  slice : UInt64 → UInt64 → m ByteArray
  records : Nat → Nat → UInt64 → UInt64 → m ByteArray
  acct : UInt64 → m Nat
  signers : ByteArray → ByteArray → Nat → m Unit
  signed : ByteArray → ByteArray → Nat → Nat → m Bool
  len : Nat → m Nat
  no : ∀ {α : Type}, String → m α

/-- Records of `sz` bytes without what follows their first `keep`: padding, which a program may leave as it was. -/
def dropPad (sz keep : Nat) (b : ByteArray) : ByteArray := ⟨(Array.range b.size).map fun j => if j % sz < keep then b.get! j else 0⟩

/-- An inner call. `back`: where the caller's own length of an account is, to be set after it. -/
structure Call where
  pid : Nat
  uses : List Use
  data : UInt64
  dataLen : UInt64
  back : List (Nat × UInt64)
  cost : Nat
  deriving Inhabited

def u64 (b : ByteArray) (o : Nat) : UInt64 := Sbpf.readU64LE b o

/-! The addresses a caller signs for, from memory that `rd` reads. -/

/-- The bytes of the seeds `(pointer, length)` in `D`. -/
def seedBytes (rd : UInt64 → UInt64 → Option ByteArray) (D : ByteArray) : Nat → Nat → ByteArray → Option ByteArray
  | 0, _, acc => some acc
  | k + 1, i, acc =>
    if u64 D (i * 16 + 8) ≤ 32 then (rd (u64 D (i * 16)) (u64 D (i * 16 + 8))).bind fun b => seedBytes rd D k (i + 1) (acc ++ b) else none

/-- The address of the program `self` with these seeds, when there is one. -/
def signerOf (seeds self : ByteArray) : Option ByteArray :=
  let h := sha256 (seeds ++ self ++ pdaMarker)
  if ed25519OnCurve h then none else some h

/-- The address that the `i`-th of the descriptors `D` gives. -/
def signerAt (rd : UInt64 → UInt64 → Option ByteArray) (self D : ByteArray) (i : Nat) : Option ByteArray :=
  if u64 D (i * 16 + 8) ≤ 16 then
    (rd (u64 D (i * 16)) (u64 D (i * 16 + 8) * 16)).bind fun S => (seedBytes rd S (u64 D (i * 16 + 8)).toNat 0 .empty).bind fun sd => signerOf sd self
  else none

/-- The addresses the caller signs for. -/
def signersOf (rd : UInt64 → UInt64 → Option ByteArray) (self D : ByteArray) : Nat → Nat → Option (List ByteArray)
  | 0, _ => some []
  | k + 1, i => (signerAt rd self D i).bind fun h => (signersOf rd self D k (i + 1)).map fun l => h :: l

section
variable {m : Type → Type} [Monad m] (K : Look m)

def req (p : Bool) (why : String) : m Unit := if p then pure () else K.no why

/-- Among the account infos `I` the one that is the account whose input starts at `a`: where the
caller keeps its length. Its pointers have to be the ones the caller was entered with. -/
def infoOf (rust : Bool) (I : ByteArray) (at' a dlen : UInt64) : Nat → Nat → m UInt64
  | 0, _ => K.no "no account info"
  | k + 1, i => do
    let q := i * (if rust then 48 else 56)
    if u64 I q ≠ a + 8 then infoOf rust I at' a dlen k (i + 1)
    else if rust then
      let lam ← K.slice (u64 I (q + 8) + 24) 8
      let box ← K.slice (u64 I (q + 16) + 24) 16
      req K (u64 lam 0 = a + 72 ∧ u64 box 0 = a + 88 ∧ u64 I (q + 24) = a + 40 ∧ u64 box 8 = dlen) "account info"
      return u64 I (q + 16) + 32
    else
      req K (u64 I (q + 8) = a + 72 ∧ u64 I (q + 16) = dlen ∧ u64 I (q + 24) = a + 88 ∧ u64 I (q + 32) = a + 40) "account info"
      return at' + q.toUInt64 + 16

/-- The accounts of the call from the `i`-th on: the caller must have the rights it gives. -/
def metasOf (L : Lay) (rust : Bool) (I : ByteArray) (nI : Nat) (iAt mAt : UInt64) (self S : ByteArray) (nS : Nat) :
    Nat → Nat → List (Use × UInt64 × Nat) → m (List (Use × UInt64 × Nat))
  | 0, _, acc => pure acc
  | k + 1, i, acc => do
    let e := mAt + (i * (if rust then 34 else 16)).toUInt64
    let (kp, sg, wr) ← (do
      if rust then
        let f ← K.slice (e + 32) 2
        return (e, f.get! 0, f.get! 1)
      else
        let f ← K.slice e 16
        return (u64 f 0, f.get! 9, f.get! 8) : m (UInt64 × UInt8 × UInt8))
    req K (sg ≤ 1 ∧ wr ≤ 1) "account flags"
    let t ← K.acct kp
    let mine := L.slots.toList.filter fun s => s.use.t = t
    let some s := mine.find? (·.dup.isNone) | K.no "account"
    req K (wr = 0 ∨ mine.any (·.use.writable)) "write privilege"
    let pda ← if sg = 0 ∨ mine.any (·.use.signer) then pure true else K.signed self S nS t
    req K pda "signer privilege"
    let dl ← K.len t
    let b ← infoOf K rust I iAt (0x400000000 + s.off.toUInt64) dl.toUInt64 nI 0
    metasOf L rust I nI iAt mAt self S nS k (i + 1) (acc ++ [(⟨t, sg = 1, wr = 1⟩, b, dl)])

/-- A repeated account has everywhere the rights that any of its entries up to there gives, and the
ones before get them too. -/
def merge (l : List Use) : List Use :=
  l.map fun u => ⟨u.t, l.any fun v => v.t = u.t && v.signer, l.any fun v => v.t = u.t && v.writable⟩

/-- The call that the registers `r1` to `r5` describe (`sol_invoke_signed_rust`, or `_c`). -/
def parseCall (T : Shape) (L : Lay) (rust : Bool) (r1 r2 r3 r4 r5 : UInt64) : m Call := do
  req K (r3 ≤ 64 ∧ r5 ≤ 16) "call"
  let some self := (T.acct L.pid).key | K.no "program"
  let S ← K.slice r4 (r5 * 16)
  K.signers self S r5.toNat
  let h ← K.slice r1 (if rust then 48 else 40)
  let (kp, mAt, mN, dAt, dN) := if rust then (r1 + 48, u64 h 0, u64 h 16, u64 h 24, u64 h 40)
    else (u64 h 0, u64 h 8, u64 h 16, u64 h 24, u64 h 32)
  req K (mN ≤ 64 ∧ dN ≤ 1024) "instruction"
  let I ← K.records (if rust then 48 else 56) 40 r2 (r3 * (if rust then 48 else 56))
  let pid ← K.acct kp
  req K (T.acct pid).exec "program"
  let l ← metasOf K L rust I r3.toNat r2 mAt self S r5.toNat mN.toNat 0 []
  let uniq := l.foldl (fun a x => if a.any fun y => y.1.t = x.1.t then a else a ++ [x]) []
  let us := merge (l.map (·.1))
  return { pid, uses := us, data := dAt, dataLen := dN
           back := (l.zip us).filterMap fun (x, u) => if u.writable then some (u.t, x.2.1) else none
           cost := 946 + dN.toNat / 250 + mN.toNat * 34 / 250 + r3.toNat * 80 / 250 + (uniq.map fun x => x.2.2 / 250).sum }

end

/-! ## Builtins -/

def SYSTEM : ByteArray := zeroByteArray 32
/-- `ComputeBudget111111111111111111111111111111`. -/
def BUDGET : ByteArray := ⟨#[3, 6, 70, 111, 229, 33, 23, 50, 255, 236, 173, 186, 114, 195, 155, 231, 188, 140, 229, 187, 197, 247, 18, 107, 44, 67, 155, 58, 64, 0, 0, 0]⟩

def lamOf (M : Mem) (t : Nat) : UInt64 := readM M (t * 2 ^ 24) .b8

/-- Account `t` belongs to the System program. -/
def systemOwned (M : Mem) (t : Nat) : Bool := (List.range 32).all fun j => M (metaAt t + j) = 0

/-- `n` lamports from `a` to `b`. -/
def transfer (M : Mem) (a b : Nat) (n : UInt64) : Option Mem :=
  if lenOf M a = 0 ∧ systemOwned M a ∧ n ≤ lamOf M a ∧ (lamOf M b).toNat + n.toNat < 2 ^ 64 then
    if a = b then some M else some (writeM (writeM M (a * 2 ^ 24) .b8 (lamOf M a - n)) (b * 2 ^ 24) .b8 (lamOf M b + n))
  else none

/-- `n` bytes of zeros for account `t`, which has none. -/
def allocate (M : Mem) (t : Nat) (n : UInt64) : Option Mem :=
  if lenOf M t = 0 ∧ systemOwned M t ∧ n.toNat ≤ 10485760 then
    some (writeM (fun a => if t * 2 ^ 24 + 8 ≤ a ∧ a < t * 2 ^ 24 + 8 + n.toNat then 0 else M a) (metaAt t + 32) .b8 n)
  else none

def assign (M : Mem) (t : Nat) (o : Nat → UInt8) : Option Mem :=
  if systemOwned M t then some fun a => if metaAt t ≤ a ∧ a < metaAt t + 32 then o (a - metaAt t) else M a
  else none

/-- The System program: create an account, assign, transfer, allocate. `d`: the instruction data, `n`
bytes. The other instructions are not modelled. -/
def system (uses : List Use) (d : Nat → UInt8) (n : Nat) (M : Mem) : Option Mem := do
  let w (o : Nat) : UInt64 := readM d o .b8
  let u ← uses[0]?
  guard (4 ≤ n)
  match (readM d 0 .b4).toNat with
  | 0 => do
    let v ← uses[1]?
    guard (52 ≤ n ∧ u.signer ∧ u.writable ∧ v.signer ∧ v.writable ∧ u.t ≠ v.t ∧ lamOf M v.t = 0)
    let M ← transfer M u.t v.t (w 4)
    let M ← allocate M v.t (w 12)
    assign M v.t fun j => d (20 + j)
  | 1 => do guard (36 ≤ n ∧ u.signer ∧ u.writable); assign M u.t fun j => d (4 + j)
  | 2 => do
    let v ← uses[1]?
    guard (12 ≤ n ∧ u.signer ∧ u.writable ∧ v.writable)
    transfer M u.t v.t (w 4)
  | 8 => do guard (12 ≤ n ∧ u.signer ∧ u.writable); allocate M u.t (w 4)
  | _ => none

/-- A transfer of more than there is, which the System program refuses with the error 1 (`ResultWithNegativeLamports`). -/
def overdrawn (uses : List Use) (d : Nat → UInt8) (n : Nat) (M : Mem) : Bool :=
  match uses[0]?, uses[1]? with
  | some u, some v => 12 ≤ n ∧ (readM d 0 .b4).toNat = 2 ∧ u.signer ∧ u.writable ∧ v.writable ∧ lenOf M u.t = 0 ∧ systemOwned M u.t ∧
      lamOf M u.t < readM d 4 .b8
  | _, _ => false

/-! ## Running -/

/-- The first of the accounts with the address `b`. The addresses of a transaction differ. -/
def findKey (T : Shape) (M : Mem) (ts : List Nat) (b : ByteArray) : Option Nat :=
  ts.find? fun t => t < T.accts.size && (List.range 32).all fun j => keyOf T M t j = b.get! j

/-- The caller's memory as the machine reads it. `K` has the transaction's addresses. -/
def machineLook (T : Shape) (K : Mem) (L : Lay) (cfg : AgaveConfig) (M : Mem) (g : GuestMem) : Look Option where
  slice p n := readGuestSlice cfg g p n
  records sz keep p n := (readGuestSlice cfg g p n).map (dropPad sz keep)
  acct p := (readGuestSlice cfg g p 32).bind (findKey T K (L.slots.toList.map (·.use.t)))
  signers self S n := (signersOf (readGuestSlice cfg g) self S n 0).map fun _ => ()
  signed self S n t := (signersOf (readGuestSlice cfg g) self S n 0).map fun l => l.any fun b => (List.range 32).all fun j => keyOf T K t j = b.get! j
  len t := some (lenOf M t)
  no _ := none

/-- After a program: zeros past the end of every account's data. An account may not have outgrown its
room. -/
def settle (L : Lay) (M : Mem) : Option Mem :=
  if L.slots.all fun s => s.dup.isSome || lenOf M s.use.t ≤ L.roomOf s.use.t then
    some fun a => if L.slots.any fun s => s.dup.isNone && s.use.t * 2 ^ 24 + 8 + lenOf M s.use.t ≤ a && a < s.use.t * 2 ^ 24 + 8 + L.roomOf s.use.t then 0 else M a
  else none

/-- How a program ended: the accounts, the units left and what it returned; or the error it returned
and the units left. -/
inductive Ended where
  | ok (M : Mem) (cu : Int) (ret : ByteArray × ByteArray)
  | err (r0 : UInt64) (cu : Int)

/-- Give the caller its input back after a call that left the accounts as `M`, and the lengths of its
accounts. -/
def giveBack (F : Frame) (cfg : AgaveConfig) (M : Mem) (back : List (Nat × UInt64)) (g : GuestMem) : Option GuestMem :=
  let g := { g with input := { g.input with data := ⟨Array.ofFn (n := g.input.data.size) fun j => match F.lay j.val with
    | some a => M a
    | none => g.input.data.get! j.val⟩ } }
  back.foldlM (fun g (t, p) => writeGuestSlice cfg g p (put64 (zeroByteArray 8) 0 (lenOf M t).toUInt64)) g

/-- Reuse the span-driven image builder on return from a nested call.
    Keep the literal image in the spec for clients reasoning under bind. -/
def giveBackFast (F : Frame) (cfg : AgaveConfig) (M : Mem) (back : List (Nat × UInt64)) (g : GuestMem) : Option GuestMem :=
  let g := { g with input := { g.input with data := ({ F with base := g.input.data } : Frame).image M } }
  back.foldlM (fun g (t, p) => writeGuestSlice cfg g p (put64 (zeroByteArray 8) 0 (lenOf M t).toUInt64)) g

@[csimp] theorem giveBack_eq_fast : giveBack = giveBackFast := rfl

/-- The system calls of a program entered with `L`, in the frame `F`, on the accounts `M0`, `depth` deep in calls: `base`, inner
calls, which `run` runs, and `sol_get_stack_height`, which gives the depth for 100 units. -/
def withCalls (T : Shape) (K : Mem) (L : Lay) (F : Frame) (cfg : AgaveConfig) (M0 : Mem) (depth : Nat) (base : SyscallHandler)
    (run : Call → ByteArray → Mem → Int → Option Ended) : SyscallHandler := fun h s =>
  if h = INVOKE_RUST ∨ h = INVOKE_C then
    let M := F.back M0 s.mem.input.data
    match parseCall (machineLook T K L cfg M s.mem) T L (h = INVOKE_RUST) (s.getReg 1) (s.getReg 2) (s.getReg 3) (s.getReg 4) (s.getReg 5) with
    | none => .halt .syscallAbort s
    | some c =>
      match readGuestSlice cfg s.mem c.data c.dataLen with
      | none => .halt .accessViolation s
      | some d =>
        if s.cu.toInt < c.cost then .halt .outOfCompute s else
          match run c d M (s.cu.toInt - c.cost) with
          | some (.ok M' cu ret) =>
            match giveBack F cfg M' c.back s.mem with
            | some g => .cont { s with regs := s.regs.set! 0 0, cu := Int64.ofInt cu, mem := g, returnData := ret.1, returnProgramId := ret.2 }
            | none => .halt .syscallAbort s
          -- the caller ends there too, with its error
          | some (.err r0 cu) => .halt .ok { s with regs := s.regs.set! 0 r0, cu := Int64.ofInt cu }
          | none => .halt .syscallAbort s
  else if h = SYS_SOL_SET_RETURN_DATA then
    match base h s with
    | .cont s' => .cont { s' with returnProgramId := (T.acct L.pid).key.getD .empty }
    | o => o
  else if h = SYS_SOL_GET_STACK_HEIGHT then
    if s.cu.toInt < 100 then .halt .outOfCompute s else .cont { s with regs := s.regs.set! 0 depth.toUInt64, cu := Int64.ofInt (s.cu.toInt - 100) }
  else base h s

/-- The handler for a program at a depth of calls, 1 for the transaction's own. -/
abbrev Handlers := Prog → Nat → SyscallHandler

/-- Account `pid`'s program, called with `uses` and the data `d` on the accounts `M` with `cu` units.
`left`: how much deeper calls may go; `fuel`: steps for each program. `L` has the input's layout; `F`
is it with the data in place. -/
def runProgram (T : Shape) (K : Mem) (Ps : Array Prog) (base : Handlers) (fuel : Nat) (left : Nat) (lim : Nat → Nat) (pid : Nat) (uses : List Use)
    (mk : Lay → Frame) (d : Nat → UInt8) (n : Nat) (M : Mem) (cu : Int) : Option Ended :=
  match (T.acct pid).prog with
  | none =>
    if cu < 150 then none
    else if (T.acct pid).key = some BUDGET then some (.ok M (cu - 150) (.empty, .empty))
    else if (T.acct pid).key = some SYSTEM then
      match system uses d n M with
      | some M => some (.ok M (cu - 150) (.empty, .empty))
      | none => if overdrawn uses d n M then some (.err 1 (cu - 150)) else none
    else none
  | some i =>
    match Ps[i]?, left with
    | some P, left + 1 =>
      let L := layOut T (lenOf M) lim uses pid i P.p.version n
      let F := mk L
      let sys := withCalls T K L F P.p.cfg M (9 - left) (base P (9 - left)) fun c d M cu =>
        runProgram T K Ps base fuel left L.roomOf c.pid c.uses (·.withData d) d.get! d.size M cu
      match runFuel P.p sys fuel (F.entry P M (Int64.ofInt cu)) with
      | .halt .ok s =>
        if s.getReg 0 = 0 then (settle L (F.back M s.mem.input.data)).map fun M => .ok M s.cu.toInt (s.returnData, s.returnProgramId)
        else some (.err (s.getReg 0) s.cu.toInt)
      | _ => none
    | _, _ => none
  termination_by left

/-- Bytes of instruction `i`'s data: those that differ between runs are in the memory. -/
def Shape.ixByte (T : Shape) (M : Mem) (i j : Nat) : UInt8 :=
  let x := T.ixs.getD i default
  if x.vary.any fun v => v.1 ≤ j ∧ j < v.1 + v.2 then M (ixAt i + j) else x.data.get! j

/-- The input of a transaction's own instruction. -/
def Shape.top (T : Shape) (i : Nat) (L : Lay) : Frame :=
  let x := T.ixs.getD i default
  { L.withData x.data with spans := L.frame.spans ++ x.vary.map fun v => ⟨L.dataOff + v.1, v.2, ixAt i + v.1⟩ }

def Shape.useOf (T : Shape) (t : Nat) : Use := ⟨t, (T.acct t).signer, (T.acct t).writable⟩

/-- The return data `r` in the memory `M`, for whoever called. -/
def putRet (M : Mem) (r : ByteArray) : Mem := fun a => if retAt ≤ a ∧ a < retAt + r.size then r.get! (a - retAt) else M a

/-- The memory after an instruction that returned `r`: with what the shape says is wanted of it. `none`: it is not as the shape says. -/
def Shape.keep (T : Shape) (M : Mem) (r : ByteArray × ByteArray) : Option Mem :=
  match T.ret with
  | none => some M
  | some (n, p) => if n ≤ 1024 ∧ r.1.size = n ∧ r.2 = p then some (putRet M r.1) else none

/-- **The transaction's instructions from the `i`-th on**, or the one that a program at depth `T.depth - 1` calls. -/
def runIxs (T : Shape) (K : Mem) (Ps : Array Prog) (base : Handlers) (fuel : Nat) : Nat → List Ix → Mem → Int → Option Result
  | _, [], M, cu => some (.done M cu)
  | i, x :: xs, M, cu =>
    match runProgram T K Ps base fuel (10 - T.depth) (fun _ => 2 ^ 24 - 8) x.pid (x.accts.toList.map T.useOf) (T.top i) (T.ixByte K i) x.data.size M cu with
    | some (.ok M cu r) =>
      match T.keep M r with
      | some M => runIxs T K Ps base fuel (i + 1) xs M cu
      | none => none
    | some (.err r0 cu) => some (.failed i r0 cu)
    | none => none

end Trjitt.Decompile.FissionCert
