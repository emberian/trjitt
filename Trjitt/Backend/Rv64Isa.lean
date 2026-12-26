import Trjitt.AxiomGate

/-! RV64IM user integer instructions. Branch and jump payloads count halfwords.
    The execution environment supplies byte memory (including unaligned data
    accesses) and an ECALL handler. Illegal instructions and instruction address
    misalignment stop the machine. There is no compressed extension. -/

set_option autoImplicit false
namespace Trjitt.Backend.Rv64

abbrev X := BitVec 5

inductive Rop where
  | add | sll | slt | sltu | xor | srl | or | and | sub | sra | mul | mulh | mulhsu | mulhu | div | divu | rem | remu | addw | subw | sllw | srlw | sraw | mulw | divw | divuw | remw | remuw
  deriving DecidableEq, Repr

inductive Iop where
  | addi | slti | sltiu | xori | ori | andi | addiw | jalr | lb | lh | lw | ld | lbu | lhu | lwu
  deriving DecidableEq, Repr

inductive Shift where
  | slli | srli | srai
  deriving DecidableEq, Repr

inductive ShiftW where
  | slliw | srliw | sraiw
  deriving DecidableEq, Repr

inductive Store where
  | sb | sh | sw | sd
  deriving DecidableEq, Repr

inductive Branch where
  | beq | bne | blt | bge | bltu | bgeu
  deriving DecidableEq, Repr

inductive Rv64Insn where
  | lui (rd : X) (imm : BitVec 20)
  | auipc (rd : X) (imm : BitVec 20)
  | jal (rd : X) (disp : BitVec 20)
  | rr (op : Rop) (rd rs1 rs2 : X)
  | ri (op : Iop) (rd rs1 : X) (imm : BitVec 12)
  | shift (op : Shift) (rd rs1 : X) (sh : BitVec 6)
  | shiftw (op : ShiftW) (rd rs1 : X) (sh : BitVec 5)
  | store (op : Store) (rs1 rs2 : X) (imm : BitVec 12)
  | branch (op : Branch) (rs1 rs2 : X) (disp : BitVec 12)
  | ecall
  deriving DecidableEq, Repr

def hi (m n : Nat) (v : BitVec (m+n)) : BitVec m := v.extractLsb' n m
def lo (m n : Nat) (v : BitVec (m+n)) : BitVec n := v.extractLsb' 0 n

@[simp] theorem hi_cat {m n : Nat} (a : BitVec m) (b : BitVec n) : hi m n (a ++ b) = a :=
  BitVec.extractLsb'_append_eq_left
@[simp] theorem lo_cat {m n : Nat} (a : BitVec m) (b : BitVec n) : lo m n (a ++ b) = b :=
  BitVec.extractLsb'_append_eq_right
@[simp] theorem cat_parts (m n : Nat) (a : BitVec (m+n)) : hi m n a ++ lo m n a = a :=
  BitVec.extractLsb'_append_extractLsb'

private def encJ (j : BitVec 20) : BitVec 20 :=
  let x := lo 1 19 j
  let y := lo 8 11 x
  ((hi 1 19 j ++ lo 1 10 y) ++ hi 1 10 y) ++ hi 8 11 x

private def decJ (j : BitVec 20) : BitVec 20 :=
  let x := hi 12 8 j
  let y := hi 11 1 x
  hi 1 10 y ++ (lo 12 8 j ++ (lo 11 1 x ++ lo 1 10 y))

private def encB (b : BitVec 12) : BitVec 12 :=
  let x := lo 1 11 b
  let y := lo 1 10 x
  (hi 1 11 b ++ hi 6 4 y) ++ (lo 6 4 y ++ hi 1 10 x)

private def decB (b : BitVec 12) : BitVec 12 :=
  let x := hi 7 5 b
  let y := lo 7 5 b
  hi 1 6 x ++ (lo 4 1 y ++ (lo 1 6 x ++ hi 4 1 y))

private theorem j_round (j : BitVec 20) : decJ (encJ j) = j := by
  unfold decJ encJ
  dsimp only
  rw [hi_cat, hi_cat, hi_cat, lo_cat, lo_cat, lo_cat, cat_parts, cat_parts, cat_parts]
private theorem b_round (b : BitVec 12) : decB (encB b) = b := by
  unfold decB encB
  dsimp only
  rw [hi_cat, lo_cat, hi_cat, lo_cat, lo_cat, hi_cat, cat_parts, cat_parts, cat_parts]

private def form (op : BitVec 7) (d : X) (f : BitVec 3) (a : X) (i : BitVec 12) : BitVec 32 :=
  (((i ++ a) ++ f) ++ d) ++ op

private def regBits (d a b : X) : Rop → BitVec 32
  | .add => form 51 d 0 a (0#7 ++ b)
  | .sll => form 51 d 1 a (0#7 ++ b)
  | .slt => form 51 d 2 a (0#7 ++ b)
  | .sltu => form 51 d 3 a (0#7 ++ b)
  | .xor => form 51 d 4 a (0#7 ++ b)
  | .srl => form 51 d 5 a (0#7 ++ b)
  | .or => form 51 d 6 a (0#7 ++ b)
  | .and => form 51 d 7 a (0#7 ++ b)
  | .sub => form 51 d 0 a (32#7 ++ b)
  | .sra => form 51 d 5 a (32#7 ++ b)
  | .mul => form 51 d 0 a (1#7 ++ b)
  | .mulh => form 51 d 1 a (1#7 ++ b)
  | .mulhsu => form 51 d 2 a (1#7 ++ b)
  | .mulhu => form 51 d 3 a (1#7 ++ b)
  | .div => form 51 d 4 a (1#7 ++ b)
  | .divu => form 51 d 5 a (1#7 ++ b)
  | .rem => form 51 d 6 a (1#7 ++ b)
  | .remu => form 51 d 7 a (1#7 ++ b)
  | .addw => form 59 d 0 a (0#7 ++ b)
  | .subw => form 59 d 0 a (32#7 ++ b)
  | .sllw => form 59 d 1 a (0#7 ++ b)
  | .srlw => form 59 d 5 a (0#7 ++ b)
  | .sraw => form 59 d 5 a (32#7 ++ b)
  | .mulw => form 59 d 0 a (1#7 ++ b)
  | .divw => form 59 d 4 a (1#7 ++ b)
  | .divuw => form 59 d 5 a (1#7 ++ b)
  | .remw => form 59 d 6 a (1#7 ++ b)
  | .remuw => form 59 d 7 a (1#7 ++ b)
private def immBits (d a : X) (u : BitVec 12) : Iop → BitVec 32
  | .addi => form 19 d 0 a u
  | .slti => form 19 d 2 a u
  | .sltiu => form 19 d 3 a u
  | .xori => form 19 d 4 a u
  | .ori => form 19 d 6 a u
  | .andi => form 19 d 7 a u
  | .addiw => form 27 d 0 a u
  | .jalr => form 103 d 0 a u
  | .lb => form 3 d 0 a u
  | .lh => form 3 d 1 a u
  | .lw => form 3 d 2 a u
  | .ld => form 3 d 3 a u
  | .lbu => form 3 d 4 a u
  | .lhu => form 3 d 5 a u
  | .lwu => form 3 d 6 a u
private def storeTag : Store → BitVec 3
  | .sb => 0
  | .sh => 1
  | .sw => 2
  | .sd => 3
private def branchTag : Branch → BitVec 3
  | .beq => 0
  | .bne => 1
  | .blt => 4
  | .bge => 5
  | .bltu => 6
  | .bgeu => 7

def encodeRv64 (i : Rv64Insn) : UInt32 := ⟨match i with
  | .lui d u => (u ++ d) ++ 55#7
  | .auipc d u => (u ++ d) ++ 23#7
  | .jal d u => (encJ u ++ d) ++ 111#7
  | .rr k d a b => regBits d a b k
  | .ri k d a u => immBits d a u k
  | .shift k d a s => form 19 d (if k == .slli then 1 else 5) a
      ((if k == .srai then 16#6 else 0#6) ++ s)
  | .shiftw k d a s => form 27 d (if k == .slliw then 1 else 5) a
      ((if k == .sraiw then 32#7 else 0#7) ++ s)
  | .store k a b u => form 35 (lo 7 5 u) (storeTag k) a (hi 7 5 u ++ b)
  | .branch k a b u => form 99 (lo 7 5 (encB u)) (branchTag k) a (hi 7 5 (encB u) ++ b)
  | .ecall => 115⟩

private def regOp : Nat → Nat → Nat → Option Rop
  | 51, 0, 0 => some .add
  | 51, 0, 1 => some .sll
  | 51, 0, 2 => some .slt
  | 51, 0, 3 => some .sltu
  | 51, 0, 4 => some .xor
  | 51, 0, 5 => some .srl
  | 51, 0, 6 => some .or
  | 51, 0, 7 => some .and
  | 51, 32, 0 => some .sub
  | 51, 32, 5 => some .sra
  | 51, 1, 0 => some .mul
  | 51, 1, 1 => some .mulh
  | 51, 1, 2 => some .mulhsu
  | 51, 1, 3 => some .mulhu
  | 51, 1, 4 => some .div
  | 51, 1, 5 => some .divu
  | 51, 1, 6 => some .rem
  | 51, 1, 7 => some .remu
  | 59, 0, 0 => some .addw
  | 59, 32, 0 => some .subw
  | 59, 0, 1 => some .sllw
  | 59, 0, 5 => some .srlw
  | 59, 32, 5 => some .sraw
  | 59, 1, 0 => some .mulw
  | 59, 1, 4 => some .divw
  | 59, 1, 5 => some .divuw
  | 59, 1, 6 => some .remw
  | 59, 1, 7 => some .remuw
  | _, _, _ => none

private def immOp : Nat → Nat → Option Iop
  | 19, 0 => some .addi
  | 19, 2 => some .slti
  | 19, 3 => some .sltiu
  | 19, 4 => some .xori
  | 19, 6 => some .ori
  | 19, 7 => some .andi
  | 27, 0 => some .addiw
  | 103, 0 => some .jalr
  | 3, 0 => some .lb
  | 3, 1 => some .lh
  | 3, 2 => some .lw
  | 3, 3 => some .ld
  | 3, 4 => some .lbu
  | 3, 5 => some .lhu
  | 3, 6 => some .lwu
  | _, _ => none

private def branchOp : Nat → Option Branch
  | 0 => some .beq
  | 1 => some .bne
  | 4 => some .blt
  | 5 => some .bge
  | 6 => some .bltu
  | 7 => some .bgeu
  | _ => none
private def storeOp : Nat → Option Store
  | 0 => some .sb
  | 1 => some .sh
  | 2 => some .sw
  | 3 => some .sd
  | _ => none

private def decodeFields (w : UInt32) (op : Nat) (d : X) (y : BitVec 20) (f : Nat)
    (a : X) (u : BitVec 12) (h : BitVec 7) (b : X) : Option Rv64Insn :=
  match op with
  | 55 => some (.lui d y)
  | 23 => some (.auipc d y)
  | 111 => some (.jal d (decJ y))
  | 51 | 59 => (regOp op h.toNat f).map fun k => .rr k d a b
  | 99 => (branchOp f).map fun k => .branch k a b (decB (h ++ d))
  | 35 => (storeOp f).map fun k => .store k a b (h ++ d)
  | 115 => if w == 115 then some .ecall else none
  | _ =>
    match op, f with
    | 19, 1 => if hi 6 6 u == 0 then some (.shift .slli d a (lo 6 6 u)) else none
    | 19, 5 =>
      match (hi 6 6 u).toNat with
      | 0 => some (.shift .srli d a (lo 6 6 u))
      | 16 => some (.shift .srai d a (lo 6 6 u))
      | _ => none
    | 27, 1 => if h == 0 then some (.shiftw .slliw d a b) else none
    | 27, 5 =>
      match h.toNat with
      | 0 => some (.shiftw .srliw d a b)
      | 32 => some (.shiftw .sraiw d a b)
      | _ => none
    | _, _ => (immOp op f).map fun k => .ri k d a u

def decodeRv64 (w : UInt32) : Option Rv64Insn :=
  let op := (lo 25 7 w.toBitVec).toNat
  let x := hi 25 7 w.toBitVec
  let d := lo 20 5 x
  let y := hi 20 5 x
  let f := (lo 17 3 y).toNat
  let z := hi 17 3 y
  let a := lo 12 5 z
  let u := hi 12 5 z
  let h := hi 7 5 u
  let b := lo 7 5 u
  decodeFields w op d y f a u h b

private theorem decode_form (op : BitVec 7) (d : X) (f : BitVec 3) (a : X) (u : BitVec 12) :
    decodeRv64 ⟨form op d f a u⟩ =
      decodeFields ⟨form op d f a u⟩ op.toNat d ((u ++ a) ++ f) f.toNat a u (hi 7 5 u) (lo 7 5 u) := by
  simp only [decodeRv64, form, hi_cat, lo_cat]

@[simp] theorem decode_encode (i : Rv64Insn) : decodeRv64 (encodeRv64 i) = some i := by
  cases i with
  | rr k | ri k | shiftw k =>
    cases k <;> simp only [encodeRv64, regBits, immBits, decode_form, hi_cat, lo_cat] <;> rfl
  | branch k | store k | shift k =>
    cases k <;> simp only [encodeRv64, decode_form, decodeFields, storeTag, branchTag,
      hi_cat, lo_cat, cat_parts, b_round] <;> rfl
  | jal => simp only [encodeRv64, decodeRv64, decodeFields, hi_cat, lo_cat, j_round]; rfl
  | lui | auipc => simp only [encodeRv64, decodeRv64, hi_cat, lo_cat]; rfl
  | ecall => rfl

#trjitt_verify_axioms decode_encode

abbrev Memory := UInt64 → UInt8
abbrev Registers := X → UInt64

structure State (H : Type) where
  pc : UInt64
  regs : Registers
  mem : Memory
  host : H

variable {H : Type}

def State.read (s : State H) (i : X) : UInt64 := if i = 0 then 0 else s.regs i

def State.write (s : State H) (i : X) (v : UInt64) : State H :=
  if i = 0 then s else { s with regs := fun r => if r = i then v else s.regs r }

@[simp] theorem read_zero (s : State H) : s.read 0 = 0 := rfl
@[simp] theorem write_zero (s : State H) (v : UInt64) : s.write 0 v = s := rfl

def wordLE (a b c d : UInt8) : UInt32 :=
  ⟨(d.toBitVec ++ c.toBitVec) ++ (b.toBitVec ++ a.toBitVec)⟩

def bytesLE (w : UInt32) : List UInt8 :=
  let l := lo 16 16 w.toBitVec
  let h := hi 16 16 w.toBitVec
  [⟨lo 8 8 l⟩, ⟨hi 8 8 l⟩, ⟨lo 8 8 h⟩, ⟨hi 8 8 h⟩]

@[simp] theorem word_bytes (w : UInt32) :
    wordLE (bytesLE w)[0]! (bytesLE w)[1]! (bytesLE w)[2]! (bytesLE w)[3]! = w := by
  change UInt32.ofBitVec ((hi 8 8 (hi 16 16 w.toBitVec) ++ lo 8 8 (hi 16 16 w.toBitVec)) ++
    (hi 8 8 (lo 16 16 w.toBitVec) ++ lo 8 8 (lo 16 16 w.toBitVec))) = w
  rw [cat_parts, cat_parts, cat_parts]

def fetch (m : Memory) (a : UInt64) : UInt32 :=
  wordLE (m a) (m (a + 1)) (m (a + 2)) (m (a + 3))

def storeLE (m : Memory) (a v : UInt64) (n : Nat) : Memory :=
  fun p => if (p - a).toNat < n then (v >>> ((p - a) * 8)).toUInt8 else m p

def sx {n : Nat} (x : BitVec n) : UInt64 := ⟨x.signExtend 64⟩
def wx (x : UInt32) : UInt64 := (Int64.ofInt (Int32.ofUInt32 x).toInt).toUInt64
def si (x : UInt64) : Int := (Int64.ofUInt64 x).toInt
def sw (x : UInt32) : Int := (Int32.ofUInt32 x).toInt

/-- Logical shift with explicit fill of the vacated high bits. -/
def sar (x y : UInt64) : UInt64 :=
  let s := (y &&& 63).toNat
  let h := x >>> s.toUInt64
  if (x &&& 0x8000000000000000) != 0 && s > 0 then
    h ||| (0xffffffffffffffff <<< (64 - s).toUInt64)
  else h

def sarw (x y : UInt64) : UInt32 :=
  let s := (y &&& 31).toNat
  let h := x.toUInt32 >>> s.toUInt32
  if (x.toUInt32 &&& 0x80000000) != 0 && s > 0 then
    h ||| (0xffffffff <<< (32 - s).toUInt32)
  else h

/-- DIV truncates toward zero. Conversion back to XLEN folds MIN / -1
    to MIN. Remainders for divisor zero are the dividend. -/
def alu (op : Rop) (x y : UInt64) : UInt64 :=
  let a := x.toUInt32
  let b := y.toUInt32
  match op with
  | .add => x + y
  | .sub => x - y
  | .sll => x <<< (y &&& 63)
  | .slt => if Int64.ofUInt64 x < Int64.ofUInt64 y then 1 else 0
  | .sltu => if x < y then 1 else 0
  | .xor => x ^^^ y
  | .srl => x >>> (y &&& 63)
  | .sra => sar x y
  | .or => x ||| y
  | .and => x &&& y
  | .addw => wx (a + b)
  | .subw => wx (a - b)
  | .sllw => wx (a <<< (b &&& 31))
  | .srlw => wx (a >>> (b &&& 31))
  | .sraw => wx (sarw x y)
  | .mul => x * y
  | .mulh => (Int64.ofInt (si x * si y / 2^64)).toUInt64
  | .mulhsu => (Int64.ofInt (si x * (y.toNat : Int) / 2^64)).toUInt64
  | .mulhu => UInt64.ofNat (x.toNat * y.toNat / 2^64)
  | .div => if si y == 0 then 0xffffffffffffffff else (Int64.ofInt ((si x).tdiv (si y))).toUInt64
  | .divu => if y == 0 then 0xffffffffffffffff else x / y
  | .rem => if si y == 0 then x else (Int64.ofInt ((si x).tmod (si y))).toUInt64
  | .remu => if y == 0 then x else x % y
  | .mulw => wx (a * b)
  | .divw => wx (if sw b == 0 then 0xffffffff else (Int32.ofInt ((sw a).tdiv (sw b))).toUInt32)
  | .divuw => wx (if b == 0 then 0xffffffff else a / b)
  | .remw => wx (if sw b == 0 then a else (Int32.ofInt ((sw a).tmod (sw b))).toUInt32)
  | .remuw => wx (if b == 0 then a else a % b)

def test (k : Branch) (x y : UInt64) : Bool :=
  match k with
  | .beq => x == y
  | .bne => x != y
  | .blt => decide (Int64.ofUInt64 x < Int64.ofUInt64 y)
  | .bge => decide (Int64.ofUInt64 x ≥ Int64.ofUInt64 y)
  | .bltu => decide (x < y)
  | .bgeu => decide (x ≥ y)

def calcI (op : Iop) (m : Memory) (x y : UInt64) : UInt64 :=
  let p := x + y
  match op with
  | .addi | .jalr => p
  | .addiw => wx p.toUInt32
  | .slti => alu .slt x y
  | .sltiu => alu .sltu x y
  | .xori => x ^^^ y
  | .ori => x ||| y
  | .andi => x &&& y
  | .lb => sx (m p).toBitVec
  | .lbu => (m p).toUInt64
  | .lh => sx ((m (p+1)).toBitVec ++ (m p).toBitVec)
  | .lhu => (m p).toUInt64 ||| ((m (p+1)).toUInt64 <<< 8)
  | .lw => wx (fetch m p)
  | .lwu => (fetch m p).toUInt64
  | .ld => ⟨(fetch m (p+4)).toBitVec ++ (fetch m p).toBitVec⟩

def State.next (s : State H) : State H := {s with pc := s.pc + 4}

def State.jump (s : State H) (p : UInt64) : Option (State H) :=
  if p.toNat % 4 = 0 then some {s with pc := p} else none

abbrev Oracle (H : Type) := State H → Option (State H)

def executeRv64 (ecall : Oracle H) (s : State H) : Rv64Insn → Option (State H)
  | .ecall => ecall s
  | .lui d u => some (s.next.write d (sx (u ++ 0#12)))
  | .auipc d u => some (s.next.write d (s.pc + sx (u ++ 0#12)))
  | .jal d u => (s.write d (s.pc + 4)).jump (s.pc + sx (u ++ 0#1))
  | .branch k a b u =>
    if test k (s.read a) (s.read b) then s.jump (s.pc + sx (u ++ 0#1)) else some s.next
  | .store k a b u =>
    let n := match k with | .sb => 1 | .sh => 2 | .sw => 4 | .sd => 8
    some {s.next with mem := storeLE s.mem (s.read a + sx u) (s.read b) n}
  | .rr k d a b => some (s.next.write d (alu k (s.read a) (s.read b)))
  | .ri k d a u =>
    if k = .jalr then
      let p := s.read a + sx u
      (s.write d (s.pc + 4)).jump (UInt64.ofNat (p.toNat / 2 * 2))
    else some (s.next.write d (calcI k s.mem (s.read a) (sx u)))
  | .shift k d a u =>
    let op := match k with | .slli => Rop.sll | .srli => .srl | .srai => .sra
    some (s.next.write d (alu op (s.read a) u.toNat.toUInt64))
  | .shiftw k d a u =>
    let op := match k with | .slliw => Rop.sllw | .srliw => .srlw | .sraiw => .sraw
    some (s.next.write d (alu op (s.read a) u.toNat.toUInt64))

def stepRv64 (ecall : Oracle H) (s : State H) : Option (State H) :=
  if s.pc.toNat % 4 = 0 then (decodeRv64 (fetch s.mem s.pc)).bind (executeRv64 ecall s)
  else none

theorem step_encoded (e : Oracle H) (s : State H) (i : Rv64Insn)
    (ha : s.pc.toNat % 4 = 0) (hb : fetch s.mem s.pc = encodeRv64 i) :
    stepRv64 e s = executeRv64 e s i := by
  rw [stepRv64, ite_eq_left ha, hb, decode_encode]
  rfl

#trjitt_verify_axioms step_encoded

end Trjitt.Backend.Rv64
