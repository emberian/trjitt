-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.X64EmitOps
import Trjitt.Backend.X64MemCall
import Trjitt.Backend.SlotWord
import Trjitt.Backend.StubCode

/-!
# Direct-call recognition and guarded x86-64 code for compiler-builtins multiply

Check both comparisons, ordered memory effects, all six volatile results and the exact
charge on each of the four paths. Keep the encoder below the driver. The downstream
proof identifies these bytes with the executable Zellic sequence.
-/

set_option autoImplicit false
namespace Trjitt.Backend.X64FundedMulti3
open Trjitt.Sbpf
variable {v : Version} {text : ByteArray}

inductive E where
  | reg (i : Nat)
  | lit (x : UInt64)
  | bin (op : AluOp) (x y : E)
  deriving DecidableEq

/-- Only operations with identical nontrapping semantics in all modes. -/
def compute (op : AluOp) (x y : E) : Option E :=
  match op with
  | .mov => some y
  | .add | .mul | .or | .lsh | .rsh => some (.bin op x y)
  | _ => none

inductive Event where
  | store (base : E) (off : Int16) (value : E)
  | load (base : E) (off : Int16) (value : E)
  | test (a b : E) (taken : Bool)

structure Cursor where
  pc : Nat
  file : Nat → E
  todo : List Event

def put (f : Nat → E) (d : Reg) (x : E) : Nat → E :=
  fun i => if d.toNat = i ∧ d.toNat < 11 then x else f i

def cond (j : JmpCond) (x y a b : E) : Bool :=
  match j with
  | .lt => decide (x = a ∧ y = b)
  | .gt => decide (y = a ∧ x = b)
  | _ => false

def advance (c : Cursor) : Insn → Option Cursor
  | .alu64Reg op d a =>
    (compute op (c.file d.toNat) (c.file a.toNat)).map fun z =>
      ⟨c.pc + 1, put c.file d z, c.todo⟩
  | .alu64Imm op d x =>
    (compute op (c.file d.toNat) (.lit (sext32To64 x))).map fun z =>
      ⟨c.pc + 1, put c.file d z, c.todo⟩
  | .ldx .b8 d a o =>
    match c.todo with
    | .load b off v :: es =>
      if c.file a.toNat = b ∧ o = off then some ⟨c.pc + 1, put c.file d v, es⟩ else none
    | _ => none
  | .stx .b8 d a o =>
    match c.todo with
    | .store b off v :: es =>
      if c.file d.toNat = b ∧ o = off ∧ c.file a.toNat = v then
        some ⟨c.pc + 1, c.file, es⟩ else none
    | _ => none
  | .jcc64Reg j d a o =>
    match c.todo with
    | .test x y t :: es =>
      if cond j (c.file d.toNat) (c.file a.toNat) x y then
        some ⟨if t then jumpTargetPc c.pc o else c.pc + 1, c.file, es⟩ else none
    | _ => none
  | _ => none

def raw (v : Version) (text : ByteArray) (pc : Nat) : Option Insn :=
  match readRawWord text pc with
  | some w => if w.opc = 0 then none else (decodeAtWithMode v text pc v.staticSyscalls).toOption
  | none => none

/- The scratch allocation is unconstrained. Only the six caller-visible registers
   have to match the specified expressions at exit. -/
structure Result where
  r0 : E
  r1 : E
  r2 : E
  r3 : E
  r4 : E
  r5 : E
  deriving DecidableEq

def resultOf (f : Nat → E) : Result := ⟨f 0, f 1, f 2, f 3, f 4, f 5⟩

def walk (v : Version) (text : ByteArray) (z : Result) : Nat → Cursor → Bool
  | 0, c => c.todo.isEmpty && decide (raw v text c.pc = some .exit) && decide (resultOf c.file = z)
  | n+1, c =>
    match raw v text c.pc with
    | some i => match advance c i with
      | some u => walk v text z n u
      | none => false
    | none => false

/-! ## The two ABIs and three lengths -/

inductive Tail where
  | early  -- add outer products first
  | late   -- add them last
  | swap   -- store r5, leaving the high half of the low-word multiply in r0
  deriving Repr, DecidableEq, Hashable

inductive Shape where
  /-- `inR2`: newer platform tools return the high word in `r2`, older ones in `r1`. -/
  | regs (bottom inR2 : Bool)
  | ptr (bottom : Bool) (tail : Tail)
  | spill
  deriving Repr, DecidableEq, Hashable

def Shape.bound : Shape → Nat
  | .regs .. => 43
  | .ptr .. => 44
  | .spill => 47

def Shape.byReg : Shape → Bool
  | .regs .. => true
  | _ => false

def Shape.first : Shape → Int16
  | .regs b _ | .ptr b _ => if b then -4088 else -16
  | .spill => -24

def Shape.second : Shape → Int16
  | .regs b _ | .ptr b _ => if b then -4096 else -8
  | .spill => -16

/-- Charges include exit. The direct caller pays a separate unit. -/
def charge (q : Shape) (c d : Bool) : Nat :=
  q.bound - c.toNat - (if q = .spill then 2 else 1) * d.toNat

def shl (a : E) : E := .bin .lsh a (.lit 32)
def shr (a : E) : E := .bin .rsh a (.lit 32)
def plus (a b : E) : E := .bin .add a b
def mul (a b : E) : E := .bin .mul a b
def bit (b : Bool) : E := .lit (if b then 1 else 0)

structure Path where
  events : List Event
  result : Result
  lo : E
  hi : E

/-- Expected syntax of the two comparisons, memory operations and volatile results.
    No intermediate register numbers or code addresses occur in these expressions. -/
def path (q : Shape) (c d : Bool) : Path :=
  let a := E.reg (if q.byReg then 1 else 2)
  let ah := E.reg (if q.byReg then 2 else 3)
  let b := E.reg (if q.byReg then 3 else 4)
  let bh := E.reg (if q.byReg then 4 else 5)
  let ret := E.reg 1
  let fp := E.reg 10
  let l := mul (shr (shl b)) (shr (shl a))
  let x := mul (shr b) (shr (shl a))
  let y := mul (shr (shl b)) (shr a)
  let cross := if q = .spill then plus y x else plus x y
  let low := plus l (shl cross)
  let inner := mul (shr b) (shr a)
  let upper := E.bin .or (shl (bit c)) (shr cross)
  let p := mul b ah
  let outer := plus (mul bh a) p
  let partialHi := plus (plus inner upper) (bit d)
  let high := match q with
    | .ptr _ .swap => plus outer partialHi
    | .ptr _ .late | .spill => plus partialHi outer
    | _ => plus (plus (plus inner outer) upper) (bit d)
  let spills := [Event.store fp q.first ah, .store fp q.second ret]
  let tests := [Event.test cross (if q = .spill then y else x) c, .test low l d]
  let out := [Event.load fp q.second ret, .store ret 0 low, .load fp q.first ah]
  let finish := Event.store ret 8 high
  let events := match q with
    | .regs .. => spills ++ tests ++ [.load fp q.first ah, .load fp q.second a]
    | .ptr .. => spills ++ tests ++ out ++ [finish]
    | .spill => spills ++ [.store fp (-8) (.lit 1)] ++ tests ++
      (if d then [] else [.store fp (-8) (.lit 0)]) ++ out ++ [.load fp (-8) (bit d), finish]
  let result := match q with
    | .regs _ false => Result.mk low high (bit d) p outer high
    | .regs _ true => ⟨low, shr a, high, p, outer, high⟩
    | .ptr _ .swap => ⟨partialHi, ah, a, ret, p, high⟩
    | .ptr .. => ⟨high, ah, a, ret, p, outer⟩
    | .spill => ⟨high, ret, bit d, ah, p, outer⟩
  ⟨events, result, low, high⟩

def checkPath (v : Version) (text : ByteArray) (f : Nat) (q : Shape) (c d : Bool) : Bool :=
  let z := path q c d
  walk v text z.result (charge q c d - 1) ⟨f, E.reg, z.events⟩

/-- Cheap rejection before any symbolic work. Probe offsets and the schedule are
    hints only. The four walks check actual control flow and actual data dependencies. -/
def guess (v : Version) (text : ByteArray) (f : Nat) : Option Shape := do
  if f * 8 + 8 > text.size then return ← none
  let op := text.get! (f * 8)
  if op != (if v.moveMemClasses then 0x9f else 0x7b) then return ← none
  let some (.stx .b8 10 src off) := raw v text f | none
  if src == 2 && (off == -16 || off == -4088) then
    return .regs (off == -4088) (decide (raw v text (f+41) = some (.alu64Reg .mov 2 5)))
  if src != 3 then return ← none
  if off == -24 then return .spill
  if off != -16 && off != -4088 then return ← none
  let tail := match raw v text (f+37), raw v text (f+42) with
    | some (.alu64Reg .add ..), _ => Tail.early
    | _, some (.stx .b8 _ 5 _) => Tail.swap
    | _, _ => Tail.late
  return .ptr (off == -4088) tail

def multi3Cert (v : Version) (text : ByteArray) (f : Nat) : Option Shape :=
  (guess v text f).filter fun q =>
    checkPath v text f q false false && checkPath v text f q false true &&
    checkPath v text f q true false && checkPath v text f q true true

def atEntry (ir : Trjitt.Ir.PackedIrProg) (f : Nat) : Option Shape :=
  multi3Cert ir.version ir.rawText f

/-- The callees of the calls from slot `pc` of the text on that could be the routine. Before version 3 the word of a call says where it goes, and most
    callees do not begin as the routine does. -/
def callees (v : Version) (text : ByteArray) (n : UInt32) : Nat → UInt32 → List Nat → List Nat
  | 0, _, found => found
  | k + 1, pc, found =>
    let q := SlotWord.nextCall text n n.toNat pc
    if q < n then
      let w : UInt64 := FastByteSlab.baReadU64LE text (SlotWord.off 3 q)
      let to : UInt32 := (w >>> 32).toUInt32 + q + 1
      let first : UInt8 := (FastByteSlab.baReadU64LE text (SlotWord.off 3 to)).toUInt8
      if !v.staticSyscalls && first != (if v.moveMemClasses then 0x9f else 0x7b) then callees v text n k (q + 1) found
      else match raw v text q.toNat with
        | some (.callImm f) => callees v text n k (q + 1) (if !found.contains f && (guess v text f).isSome then f :: found else found)
        | _ => callees v text n k (q + 1) found
    else found

/-- Look through raw call words. The verifier requires opcode zero on LDDW
    continuations. Candidates are hints, including when called with unverified input. -/
def candidates (v : Version) (text : ByteArray) : List Nat :=
  callees v text (text.size / 8).toUInt32 (text.size / 8) 0 []

def discover (ir : Trjitt.Ir.PackedIrProg) : List (Nat × Shape) :=
  (candidates ir.version ir.rawText).filterMap fun f => (atEntry ir f).map (f, ·)

theorem discover_sound {ir : Trjitt.Ir.PackedIrProg} {f : Nat} {q : Shape}
    (h : (f,q) ∈ discover ir) : multi3Cert ir.version ir.rawText f = some q := by
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp h
  obtain ⟨s, hs, he⟩ := Option.map_eq_some_iff.mp hi
  cases he
  exact hs

#trjitt_verify_axioms discover_sound



/-! ## Packed paths

The target theorem quantifies over packed IR. Its raw text can be unrelated to the
optimized slots. Re-check the same symbolic trace, including the actual CU charge of
each fused operation. Calls clear both windows and no accepted step establishes one.
-/

open Trjitt.Ir

def scalar : IrOpView → Option Insn
  | .alu64Reg op d a => some (.alu64Reg op d a)
  | .alu64Imm op d x => some (.alu64Imm op d x)
  | .jcc64Reg j d a o => some (.jcc64Reg j d a o)
  | .ldx .b8 d a o => some (.ldx .b8 d a o)
  | .stx .b8 d a o => some (.stx .b8 d a o)
  | .fastFrameLoad .b8 d o => some (.ldx .b8 d 10 o)
  | .fastFrameStoreReg .b8 a o => some (.stx .b8 10 a o)
  | .fastWinStoreReg _ .b8 d a o _ => some (.stx .b8 d a o)
  | _ => none

def packedStep (c : Cursor) (op : IrOpView) : Option (Nat × Cursor) :=
  match op with
  | .macroOp .zextShift64 3 3 3 d a 0 0 32 0 =>
    some (3, ⟨c.pc + 3, put c.file d (shr (shl (c.file a.toNat))), c.todo⟩)
  | .macroOp .boolCset64 3 2 3 d a b 0 tag 0 =>
    match c.todo with
    | .test x y t :: es =>
      if tag < 256 && cond (jmpCondOfU8 tag.toUInt8) (c.file a.toNat) (c.file b.toNat) x y then
        some ((if t then 2 else 3), ⟨c.pc + 3, put c.file d (bit t), es⟩)
      else none
    | _ => none
  | _ => ((scalar op).bind (advance c)).map (1, ·)

def packedWalk (ir : PackedIrProg) (z : Result) : Nat → Nat → Cursor → Bool
  | 0, _, _ => false
  | fuel+1, n, c =>
    if c.pc ≥ ir.numSlots then false else
    if n = 0 then c.todo.isEmpty && decide (ir.getSlot c.pc = .exit) && decide (resultOf c.file = z)
    else match packedStep c (ir.getSlot c.pc) with
      | some (k,u) => decide (k ≤ n) && packedWalk ir z fuel (n-k) u
      | none => false

def packedPath (ir : PackedIrProg) (f : Nat) (q : Shape) (c d : Bool) : Bool :=
  let z := path q c d
  packedWalk ir z.result q.bound (charge q c d - 1) ⟨f, E.reg, z.events⟩

def packedCert (ir : PackedIrProg) (f : Nat) (q : Shape) : Bool :=
  packedPath ir f q false false && packedPath ir f q false true &&
  packedPath ir f q true false && packedPath ir f q true true

namespace Native
open ZellicX86 Trjitt.Emit.X64Encoder Trjitt.Tactics.FrameSpec
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps
open Trjitt.Backend (StubCode)

def bodyBytes (q : Shape) (bias disp : Int32) : List Byte :=
  let align := if q.byReg then
    mov64rr r10 r9 ++ mov64rr r9 r8 ++ mov64rr r8 rsi ++ mov64rr rsi rdi else []
  let out := mov64mr rbp (bias + disp) rax ++ mov64mr rbp (bias + disp + 8) rdx
  let finish := match q with
    | .regs _ false => mov64rr rbx rax ++ mov64rr rdi rdx ++ mov64rr rsi rcx ++
        mov64rr r8 r9 ++ mov64rr r9 r10 ++ mov64rr r10 rdx
    | .regs _ true => mov64rr rbx rax ++ mov64rr rdi rsi ++ shift64imm .shr rdi 32 ++
        mov64rr rsi rdx ++ mov64rr r8 r9 ++ mov64rr r9 r10 ++ mov64rr r10 rdx
    | .ptr _ t => mov64rr (if t = .swap then r10 else rbx) rdx ++
        mov64rr rcx rdi ++ mov64rr rdi r8 ++ mov64rr r8 rcx ++ out
    | .spill => alu64rr .add r15 rcx ++ mov64rr rbx rdx ++ mov64rr rsi rcx ++
        mov64mr rbp (bias + 4088) rcx ++ out
  mov64mr rbp (bias + Int32.ofInt (4096 + q.first.toInt)) (if q.byReg then rsi else r8) ++
    mov64mr rbp (bias + Int32.ofInt (4096 + q.second.toInt)) rdi ++ align ++
    alu64ri32 .sub r15 (Int32.ofInt q.bound) ++ mov32rr rax rsi ++ mov32rr rbx r9 ++
    mov64rr rdx rsi ++ shift64imm .shr rdx 32 ++ mov64rr rcx r9 ++ shift64imm .shr rcx 32 ++
    imul64rr rdx rbx ++ imul64rr rcx rax ++ imul64rr rbx rax ++
    alu64rr .add rdx rcx ++ adc64ri8 r15 0 ++ mov64rr rax rsi ++ mul64 r9 ++
    (match q with
      | .ptr .. => alu64rr .cmp rax rbx ++ adc64ri8 r15 0
      | _ => mov32ri rcx 0 ++ alu64rr .cmp rax rbx ++ adc64ri8 rcx 0 ++ alu64rr .add r15 rcx) ++
    imul64rr r9 r8 ++ imul64rr r10 rsi ++ alu64rr .add r10 r9 ++
    (match q with | .ptr _ .swap => mov64rr rbx rdx | _ => []) ++
    alu64rr .add rdx r10 ++ finish

/-- A forward branch over an already encoded suffix. -/
def guardJcc (cc : X64Cond) (n : Nat) : List Byte :=
  if n < 128 then jccRel8 cc (Int8.ofInt n) else jccRel32 cc (Int32.ofInt n)

/-- `rest` behind a guard to its end. -/
def guardCode (test : List Byte) (cc : X64Cond) (rest : StubCode) : StubCode := .list test +> .list (guardJcc cc rest.size) +> rest

/-- A shared CALL puts its return word in front of the caller header. -/
def guardsAt (pushed : Bool) (q : Shape) (disp : Int32) (hot : Nat) : List Byte :=
  let ptr := if q.byReg then [] else
    mov64rm rax rsp (if pushed then 40 else frameOffGuestR10) ++
    alu64ri32 .add rax disp ++ alu64rr .cmp rax rdi ++ guardJcc .ne hot
  let depth := mov64rm rax rsp (if pushed then 48 else frameOffCallDepth) ++
    alu64ri32 .cmp rax 63 ++ guardJcc .ae (ptr.length + hot)
  alu64ri32 .cmp r15 (Int32.ofInt q.bound) ++
    guardJcc .l (depth.length + ptr.length + hot) ++ depth ++ ptr

abbrev guards := guardsAt false

/-- Mark the context slot of the child frame, 112 - 8 bytes below the
    caller. A shared entry already has the return word on the stack. -/
def watermark (pushed : Bool) : List Byte :=
  mov64mr rsp (if pushed then -96 else -104) rsp

/-- The miss goes to the following rel32 tail jump with the caller PC still
    in ECX. A hit returns without allocating a guest frame. -/
def stubBytes (q : Shape) (bias disp : Int32) : List Byte :=
  let hot := watermark true ++ (bodyBytes q bias disp ++ ret)
  guardsAt true q disp hot.length ++ hot

/-- `bodyBytes`, written straight into the buffer. -/
def bodyWrite (q : Shape) (bias disp : Int32) (b : ByteArray) : ByteArray :=
  let b := StubCode.store b rbp (bias + Int32.ofInt (4096 + q.first.toInt)) (if q.byReg then rsi else r8)
  let b := StubCode.store b rbp (bias + Int32.ofInt (4096 + q.second.toInt)) rdi
  let b := if q.byReg then StubCode.movRR (StubCode.movRR (StubCode.movRR (StubCode.movRR b r10 r9) r9 r8) r8 rsi) rsi rdi else b
  let b := StubCode.aluRI b .sub r15 (Int32.ofInt q.bound)
  let b := pushByteList (pushByteList b (mov32rr rax rsi)) (mov32rr rbx r9)
  let b := StubCode.shiftI (StubCode.movRR b rdx rsi) .shr rdx 32
  let b := StubCode.shiftI (StubCode.movRR b rcx r9) .shr rcx 32
  let b := StubCode.mulRR (StubCode.mulRR (StubCode.mulRR b rdx rbx) rcx rax) rbx rax
  let b := pushByteList (StubCode.aluRR b .add rdx rcx) (adc64ri8 r15 0)
  let b := pushByteList (StubCode.movRR b rax rsi) (mul64 r9)
  let b := match q with
    | .ptr .. => pushByteList (StubCode.aluRR b .cmp rax rbx) (adc64ri8 r15 0)
    | _ => StubCode.aluRR (pushByteList (StubCode.aluRR (StubCode.movI32 b rcx 0) .cmp rax rbx) (adc64ri8 rcx 0)) .add r15 rcx
  let b := StubCode.aluRR (StubCode.mulRR (StubCode.mulRR b r9 r8) r10 rsi) .add r10 r9
  let b := match q with | .ptr _ .swap => StubCode.movRR b rbx rdx | _ => b
  let b := StubCode.aluRR b .add rdx r10
  match q with
  | .regs _ false => StubCode.movRR (StubCode.movRR (StubCode.movRR (StubCode.movRR (StubCode.movRR (StubCode.movRR b rbx rax) rdi rdx) rsi rcx) r8 r9) r9 r10) r10 rdx
  | .regs _ true => StubCode.movRR (StubCode.movRR (StubCode.movRR (StubCode.movRR (StubCode.shiftI (StubCode.movRR (StubCode.movRR b rbx rax) rdi rsi) .shr rdi 32) rsi rdx) r8 r9) r9 r10) r10 rdx
  | .ptr _ t =>
    let b := StubCode.movRR (StubCode.movRR (StubCode.movRR (StubCode.movRR b (if t = .swap then r10 else rbx) rdx) rcx rdi) rdi r8) r8 rcx
    StubCode.store (StubCode.store b rbp (bias + disp) rax) rbp (bias + disp + 8) rdx
  | .spill =>
    let b := StubCode.store (StubCode.movRR (StubCode.movRR (StubCode.aluRR b .add r15 rcx) rbx rdx) rsi rcx) rbp (bias + 4088) rcx
    StubCode.store (StubCode.store b rbp (bias + disp) rax) rbp (bias + disp + 8) rdx

theorem bodyWrite_eq (q : Shape) (bias disp : Int32) (b : ByteArray) : bodyWrite q bias disp b = pushByteList b (bodyBytes q bias disp) := by
  unfold bodyWrite bodyBytes
  simp only [StubCode.store_eq, StubCode.movRR_eq, StubCode.aluRI_eq, StubCode.shiftI_eq, StubCode.mulRR_eq, StubCode.aluRR_eq, StubCode.movI32_eq]
  -- Only the sums are taken apart: the encoders are any functions. (Joining the lists instead overflows the kernel's stack.)
  generalize mov64rr = f1, mov32rr = f2, mov64mr = f3, mov32ri = f4, imul64rr = f5, mul64 = f6, alu64rr = f7, alu64ri32 = f8,
    adc64ri8 = f9, shift64imm = f10
  rcases q with ⟨_, _ | _⟩ | ⟨_, _ | _ | _⟩ | _ <;> simp only [Shape.byReg, Bool.false_eq_true, reduceCtorEq, ite_true, ite_false] <;>
    simp only [pushByteList_append, show ∀ b : ByteArray, pushByteList b [] = b from fun _ => rfl]

/-- The stub at the end of `b`. The part behind the guards is written on the side for its size, and copied. -/
def stubWrite (q : Shape) (bias disp : Int32) (b : ByteArray) : ByteArray :=
  let hot := pushByteList (bodyWrite q bias disp (pushByteList (ByteArray.emptyWithCapacity 256) (watermark true))) ret
  pushByteList b (guardsAt true q disp hot.size) ++ hot

theorem stubWrite_eq (q : Shape) (bias disp : Int32) (b : ByteArray) : stubWrite q bias disp b = pushByteList b (stubBytes q bias disp) := by
  have side (l : List Byte) (b : ByteArray) : pushByteList b l = b ++ pushByteList (ByteArray.emptyWithCapacity 256) l := by
    apply ByteArray.ext
    rw [ByteArray.data_append]
    have h : ∀ (l : List Byte) (b : ByteArray), (pushByteList b l).data = b.data ++ (l.map byteToU8).toArray := by
      intro l
      induction l with
      | nil => intro b; simp [pushByteList]
      | cons x l ih => intro b; rw [pushByteList, ih, ByteArray.data_push]; simp
    rw [h, h]
    change _ = b.data ++ (#[] ++ _)
    rw [Array.empty_append]
  have size (l : List Byte) : (pushByteList (ByteArray.emptyWithCapacity 256) l).size = l.length := by
    rw [pushByteList_eq_pushBytes, CodeBuf.pushBytes_size, List.length_map]; exact Nat.zero_add _
  simp only [stubWrite, stubBytes, bodyWrite_eq, ← pushByteList_append, size]
  rw [← side, ← pushByteList_append]
  simp only [List.append_assoc]

/-- The stub in the buffer. -/
def emitStub (b : CodeBuf) (q : Shape) (bias disp : Int32) : CodeBuf := emitX64List b (stubBytes q bias disp)
@[inline] def emitStubFast (b : CodeBuf) (q : Shape) (bias disp : Int32) : CodeBuf := b.withBytes (stubWrite q bias disp)

@[csimp] theorem emitStub_eq_fast : @emitStub = @emitStubFast := by
  funext b q bias disp
  unfold emitStub emitStubFast emitX64List
  exact congrArg b.withBytes (funext fun bytes => (stubWrite_eq q bias disp bytes).symm)

#trjitt_verify_axioms emitStub_eq_fast

/-- Hot bytes skip the ten-byte slow path (MOV ecx, pc and CALL rel32).
    No relaxable fixup lies inside this span. -/
def guardedBytes (q : Shape) (bias disp : Int32) : List Byte :=
  let hot := watermark false ++ (bodyBytes q bias disp ++ jmpRel8 10)
  guards q disp hot.length ++ hot

def eligible (ir : Trjitt.Ir.PackedIrProg) (q : Shape) (bias : Nat) (disp : Int32) : Bool :=
  bias ≤ 3968 && !ir.version.manualStackFrameBump &&
  !ir.cfg.enableStackFrameGaps && ir.cfg.stackFrameSize == 4096 && ir.cfg.maxCallDepth == 64 &&
  (q.byReg || decide (-4096 ≤ disp.toInt ∧ disp.toInt ≤ -16))

/-- The table is tied only to version and text. It can therefore be
    transported across fusion without any slot comparison. -/
structure Plan (ver : Version) (rawText : ByteArray) where
  entries : List (Nat × Shape)
  valid : ∀ f q, (f,q) ∈ entries → multi3Cert ver rawText f = some q

def plan (ir : Trjitt.Ir.PackedIrProg) : Plan ir.version ir.rawText :=
  ⟨discover ir, fun _ _ h => discover_sound h⟩

theorem selected_sound {table : Plan v text} {f : Nat} {q : Shape}
    (h : table.entries.lookup f = some q) : multi3Cert v text f = some q := by
  apply table.valid
  have mem : ∀ {l : List (Nat × Shape)}, l.lookup f = some q → (f,q) ∈ l := by
    intro l
    induction l with
    | nil => simp [List.lookup]
    | cons a l ih =>
      intro he
      simp only [List.lookup] at he
      split at he
      · rename_i eq
        cases he
        rw [beq_iff_eq.mp eq]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih he)
  exact mem h

#trjitt_verify_axioms selected_sound

/-- Standalone emission for a valid direct target in the zero-refund arm of
    X64Emit. A missing or ineligible certificate falls back to that arm's
    original MOV/CALL. The caller chooses a proposed pointer displacement.
    Its equality guard runs before any writes. -/
def emitCall (ir : Trjitt.Ir.PackedIrProg) (bias : Nat) (disp : Int32)
    (callPc pro : UInt32) (table : Plan ir.version ir.rawText) (target : Nat) (b : CodeBuf) : CodeBuf :=
  let b := match table.entries.lookup target with
    | some q => if eligible ir q bias disp then
        emitX64List b (guardedBytes q (Int32.ofInt bias) disp)
      else b
    | none => b
  emitCallFixup (emitMov32ri b rcx callPc) pro


/-- Candidate collection runs once per layout. A hit requires both the raw certificate
    and a check on the operations that the backend's guest semantics will execute. -/
def targets (ir : Trjitt.Ir.PackedIrProg) : List (Nat × Shape) :=
  (discover ir).filter fun (f,q) => packedCert ir f q

theorem targets_sound {ir : Trjitt.Ir.PackedIrProg} {f : Nat} {q : Shape}
    (h : (targets ir).lookup f = some q) :
    atEntry ir f = some q ∧ packedCert ir f q = true := by
  have mem : ∀ {l : List (Nat × Shape)}, l.lookup f = some q → (f,q) ∈ l := by
    intro l
    induction l with
    | nil => simp [List.lookup]
    | cons a l ih =>
      intro he
      simp only [List.lookup] at he
      split at he
      · rename_i eq
        cases he
        rw [beq_iff_eq.mp eq]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih he)
  have ⟨hraw,hpacked⟩ := List.mem_filter.mp (mem h)
  exact ⟨discover_sound hraw, hpacked⟩

#trjitt_verify_axioms targets_sound

/-- A displacement hint is used only with an exact run-time equality check. -/
def site (ir : Trjitt.Ir.PackedIrProg) (ts : List (Nat × Shape)) (bias : Nat)
    (start : Option Nat) (pc f : Nat) : Option (Shape × Int32) :=
  match start with
  | none => none
  | some first => match ts.lookup f with
    | none => none
    | some q =>
      let d := if q.byReg then (0 : Int32) else
        match (X64MemCall.valuesAt ir first pc)[1]! with
        | .frame o => Int32.ofInt o
        | _ => 0
      if eligible ir q bias d then some (q,d) else none

def siteBytes (ir : Trjitt.Ir.PackedIrProg) (ts : List (Nat × Shape)) (bias : Nat)
    (start : Option Nat) (pc f : Nat) : List Byte :=
  match site ir ts bias start pc f with
  | some (q,d) => guardedBytes q (Int32.ofInt bias) d
  | none => []

end Native

end Trjitt.Backend.X64FundedMulti3
