-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.Udiv128Vm
import Trjitt.PoolFissionClmm

/-!
# Orca Whirlpool, exact input of token B

The `orca_whirlpool.so` in `corpus/mainnet.sha256` calls the step at 39748.
PCs here count eight-byte slots from the relocated text base. `certify` runs the
loader, verifier and arithmetic helper certifiers on the same bytes. The
instruction table covers the caller's arithmetic through the price join, with
the call site and both helper entries. The pinned Whirlpool digest is
`c422b22f3eefe86dd55878a4f505b9c68c26e241dc96af1573ca032b24b8ee3f`.
The proof applies to every image accepted by the checks. The manifest
identifies the deployed instance separately: `tests/ClmmBytecodeCert.lean`
compares the file with the manifest, runs `certify` on it, and runs the step
itself in the interpreter from machines built as `Entry` asks.

* `deployed_price_join` proves the exact `stepPrice` at PC 41681 for a
  positive-liquidity step with a higher target. It covers both arms.
* `deployed_nextB` and `deployed_target` give the arm-specific registers.
* `kernel_price` and `kernel_limit` are about the words the program leaves at
  the join, for full input and limit fills inside a tick: the model's `finish`
  of that price is the kernel's answer and the answer of the whole `swap`.
  Every conjunct names the machine `t` the run ends in. That `kernel` and
  `swap` agree with each other is `PoolFissionClmm.kernel_sound`, a fact of
  the model that holds for any program, and is not restated here.

The proofs start at the step ABI. The caller's choice of target and fee,
the A-input direction and code after the price join remain outside them: the
token amounts, the fee, the pool's books and the settlement that `finish`
computes are the model's, from the program's price.
-/

namespace Trjitt.Decompile.ClmmBytecodeCert
open Sbpf Summary Udiv128 Trjitt.PoolFissionClmm

/-- Index by groups of twelve slots to keep instruction lookup small during proof checking. -/
def table : List (Nat × List (Nat × Insn)) := [
  (3312, [
    (39748, .callImm 41292)]),
  (3441, [
    (41292, .stx .b8 10 3 (-392)), (41293, .stx .b8 10 2 (-320)), (41294, .alu64Reg .mov 7 1),
    (41295, .stx .b8 10 4 (-368)), (41296, .alu64Reg .mov 3 4), (41297, .ldx .b8 9 5 (-4064)),
    (41298, .ldx .b8 4 5 (-4072)), (41299, .ldx .b8 6 5 (-4080)), (41300, .ldx .b8 2 5 (-4088)),
    (41301, .ldx .b8 8 5 (-4096)), (41302, .ldx .b8 1 5 (-4048)), (41303, .ldx .b8 5 5 (-4056))]),
  (3442, [
    (41304, .alu64Reg .mov 0 5), (41305, .alu64Reg .xor 0 1), (41306, .stx .b8 10 4 (-352)),
    (41307, .stx .b8 10 5 (-328)), (41308, .stx .b8 10 8 (-312)), (41309, .stx .b8 10 3 (-376)),
    (41310, .stx .b8 10 2 (-304)), (41311, .stx .b8 10 0 (-384)), (41312, .stx .b8 10 7 (-344)),
    (41313, .stx .b8 10 6 (-336)), (41314, .jcc64Imm .ne 0 127 1), (41315, .alu64Imm .mov 8 1)]),
  (3443, [
    (41316, .alu64Imm .mov 1 1), (41317, .alu64Reg .mov 0 4), (41318, .jcc64Reg .lt 2 4 1),
    (41319, .alu64Imm .mov 1 0), (41320, .alu64Imm .mov 3 1), (41321, .jcc64Reg .lt 6 9 1),
    (41322, .alu64Imm .mov 3 0), (41323, .jcc64Reg .eq 6 9 1), (41324, .alu64Reg .mov 1 3),
    (41325, .alu64Imm .mov 3 1), (41326, .ldx .b8 2 10 (-304)), (41327, .jcc64Reg .gt 2 0 1)]),
  (3444, [
    (41328, .alu64Imm .mov 3 0), (41329, .jcc64Reg .gt 6 9 1), (41330, .alu64Imm .mov 8 0),
    (41331, .jcc64Reg .eq 6 9 1), (41332, .alu64Reg .mov 3 8), (41333, .jcc64Imm .ne 3 1 0),
    (41334, .alu64Reg .mov 6 9), (41335, .ldx .b8 2 10 (-320)), (41336, .ldx .b8 2 10 (-336)),
    (41337, .stx .b8 10 2 (-400)), (41338, .alu64Imm .mov 2 0), (41339, .stx .b8 10 2 (-360))]),
  (3445, [
    (41340, .alu64Reg .mov 8 7), (41341, .jcc64Imm .ne 1 1 0), (41342, .stx .b8 10 9 (-400)),
    (41343, .stx .b8 10 9 (-408)), (41344, .ldx .b8 7 10 (-304)), (41345, .alu64Reg .mov 9 7),
    (41346, .alu64Reg .mov 4 0), (41347, .ldx .b8 5 10 (-328)), (41348, .jcc64Imm .ne 3 1 0),
    (41349, .alu64Reg .mov 9 4), (41350, .ldx .b8 0 10 (-312)), (41351, .jcc64Imm .ne 1 1 0)]),
  (3446, [
    (41352, .alu64Reg .mov 7 4), (41353, .ldx .b8 1 10 (-368)), (41354, .alu64Reg .or 1 0),
    (41355, .jcc64Imm .eq 1 105 0), (41356, .alu64Reg .mov 1 9), (41357, .alu64Reg .xor 1 7),
    (41358, .alu64Reg .mov 2 6), (41359, .ldx .b8 3 10 (-400)), (41360, .alu64Reg .xor 2 3),
    (41361, .alu64Reg .or 1 2), (41362, .alu64Imm .mov 2 0), (41363, .jcc64Imm .eq 1 97 0)]),
  (3447, [
    (41364, .alu64Reg .mov 8 9), (41365, .alu64Reg .sub 8 7), (41366, .alu64Reg .mov 1 10),
    (41367, .alu64Imm .add 1 (-72)), (41368, .alu64Reg .mov 2 0), (41369, .alu64Imm .mov 3 0),
    (41370, .alu64Reg .mov 4 8), (41371, .alu64Imm .mov 5 0), (41372, .callImm 173766),
    (41373, .alu64Imm .mov 1 1), (41374, .jcc64Reg .lt 9 7 1), (41375, .alu64Imm .mov 1 0)]),
  (3448, [
    (41376, .ldx .b8 2 10 (-400)), (41377, .alu64Reg .sub 6 2), (41378, .alu64Reg .sub 6 1),
    (41379, .alu64Reg .mov 1 10), (41380, .alu64Imm .add 1 (-56)), (41381, .alu64Reg .mov 2 6),
    (41382, .alu64Imm .mov 3 0), (41383, .ldx .b8 7 10 (-376)), (41384, .alu64Reg .mov 4 7),
    (41385, .alu64Imm .mov 5 0), (41386, .callImm 173766), (41387, .alu64Reg .mov 1 10)]),
  (3449, [
    (41388, .alu64Imm .add 1 (-40)), (41389, .alu64Reg .mov 2 7), (41390, .alu64Imm .mov 3 0),
    (41391, .alu64Reg .mov 4 8), (41392, .alu64Imm .mov 5 0), (41393, .callImm 173766),
    (41394, .alu64Imm .mov 2 1), (41395, .jcc64Imm .ne 6 1 0), (41396, .alu64Imm .mov 2 0),
    (41397, .alu64Imm .mov 1 1), (41398, .ldx .b8 8 10 (-344)), (41399, .ldx .b8 4 10 (-352))]),
  (3450, [
    (41400, .ldx .b8 5 10 (-328)), (41401, .ldx .b8 6 10 (-312)), (41402, .jcc64Imm .ne 6 1 0),
    (41403, .alu64Imm .mov 1 0), (41404, .alu64Reg .and 1 2), (41405, .ldx .b8 3 10 (-64)),
    (41406, .alu64Imm .mov 2 1), (41407, .jcc64Imm .ne 3 1 0), (41408, .alu64Imm .mov 2 0),
    (41409, .alu64Reg .or 1 2), (41410, .ldx .b8 3 10 (-48)), (41411, .alu64Imm .mov 2 1)]),
  (3451, [
    (41412, .jcc64Imm .ne 3 1 0), (41413, .alu64Imm .mov 2 0), (41414, .alu64Reg .or 1 2),
    (41415, .ldx .b8 2 10 (-72)), (41416, .ldx .b8 3 10 (-56)), (41417, .alu64Reg .add 2 3),
    (41418, .ldx .b8 3 10 (-32)), (41419, .alu64Reg .mov 0 3), (41420, .alu64Reg .add 0 2),
    (41421, .alu64Imm .mov 2 1), (41422, .stx .b8 10 0 (-360)), (41423, .jcc64Reg .lt 0 3 1)]),
  (3452, [
    (41424, .alu64Imm .mov 2 0), (41425, .alu64Reg .or 1 2), (41426, .alu64Imm .and 1 1),
    (41427, .alu64Imm .mov 2 1), (41428, .alu64Reg .mov 0 6), (41429, .jcc64Imm .ne 1 31 0),
    (41430, .alu64Imm .mov 2 0), (41431, .jcc64Imm .eq 5 29 0), (41432, .ldx .b8 1 10 (-40)),
    (41433, .jcc64Imm .eq 1 2 0), (41434, .ldx .b8 3 10 (-360)), (41435, .jcc64Imm .eq 3 229 (-1))]),
  (3453, [
    (41436, .jcc64Imm .ne 1 1 0), (41437, .ja 23), (41438, .ldx .b8 1 10 (-360)),
    (41439, .alu64Imm .add 1 1), (41440, .stx .b8 10 1 (-360)), (41441, .ja 19)]),
  (3455, [
    (41461, .ldx .b8 9 10 (-320)), (41462, .alu64Reg .mov 6 9), (41463, .jcc64Imm .ne 5 1 0),
    (41464, .ja 54), (41465, .stx .b8 10 2 (-416)), (41466, .alu64Reg .mov 8 9),
    (41467, .ldx .b8 7 10 (-392)), (41468, .alu64Imm .lsh 7 32), (41469, .alu64Imm .rsh 7 32),
    (41470, .alu64Imm .mov 6 1), (41471, .alu64Imm .mov 2 1)]),
  (3456, [
    (41472, .jcc64Imm .gt 7 1 1000000), (41473, .alu64Imm .mov 2 0), (41474, .alu64Imm .neg 2 0),
    (41475, .alu64Reg .mov 1 10), (41476, .alu64Imm .add 1 (-104)), (41477, .alu64Imm .mov 3 0),
    (41478, .alu64Reg .mov 9 8), (41479, .alu64Reg .mov 4 9), (41480, .alu64Imm .mov 5 0),
    (41481, .callImm 173766), (41482, .alu64Imm .mov 4 1000000), (41483, .alu64Reg .sub 4 7)]),
  (3457, [
    (41484, .alu64Reg .mov 1 10), (41485, .alu64Imm .add 1 (-88)), (41486, .alu64Reg .mov 2 9),
    (41487, .alu64Imm .mov 3 0), (41488, .alu64Imm .mov 5 0), (41489, .callImm 173766),
    (41490, .ldx .b8 2 10 (-96)), (41491, .alu64Imm .mov 1 1), (41492, .jcc64Imm .ne 2 1 0),
    (41493, .alu64Imm .mov 1 0), (41494, .ldx .b8 2 10 (-80)), (41495, .ldx .b8 4 10 (-104))]),
  (3458, [
    (41496, .alu64Reg .mov 3 2), (41497, .alu64Reg .add 3 4), (41498, .jcc64Reg .lt 3 2 1),
    (41499, .alu64Imm .mov 6 0), (41500, .alu64Reg .or 1 6), (41501, .alu64Imm .mov 2 31),
    (41502, .alu64Imm .and 1 1), (41503, .jcc64Imm .ne 1 98 0), (41504, .alu64Imm .mov 2 7),
    (41505, .jcc64Imm .gt 3 96 999999), (41506, .ldx .b8 2 10 (-88)), (41507, .alu64Reg .mov 1 10)]),
  (3459, [
    (41508, .alu64Imm .add 1 (-120)), (41509, .alu64Imm .mov 4 1000000), (41510, .alu64Imm .mov 5 0),
    (41511, .callImm 172964), (41512, .ldx .b8 6 10 (-120)), (41513, .ldx .b8 4 10 (-352)),
    (41514, .ldx .b8 5 10 (-328)), (41515, .ldx .b8 0 10 (-312)), (41516, .ldx .b8 2 10 (-416)),
    (41517, .alu64Reg .mov 9 8), (41518, .ldx .b8 8 10 (-344)), (41519, .ldx .b8 1 10 (-304))]),
  (3460, [
    (41520, .jcc64Imm .ne 2 5 0), (41521, .stx .b8 10 4 (-400)), (41522, .ldx .b8 7 10 (-408)),
    (41523, .ldx .b8 1 10 (-360)), (41524, .jcc64Reg .gt 1 6 1), (41525, .ja 155),
    (41526, .ldx .b8 1 10 (-384)), (41527, .jcc64Imm .eq 1 80 0), (41528, .ldx .b8 1 10 (-368)),
    (41529, .alu64Reg .or 1 0), (41530, .jcc64Imm .eq 1 100 0), (41531, .stx .b8 10 2 (-416))]),
  (3461, [
    (41532, .alu64Reg .mov 1 10), (41533, .alu64Imm .add 1 (-136)), (41534, .alu64Imm .mov 2 0),
    (41535, .alu64Reg .mov 3 6), (41536, .ldx .b8 7 10 (-376)), (41537, .alu64Reg .mov 4 7),
    (41538, .alu64Reg .mov 5 0), (41539, .callImm 172964), (41540, .ldx .b8 3 10 (-128)),
    (41541, .ldx .b8 2 10 (-136)), (41542, .ldx .b8 1 10 (-328)), (41543, .jcc64Imm .ne 1 94 0)]),
  (3469, [
    (41638, .ldx .b8 4 10 (-304)), (41639, .alu64Reg .mov 1 4)]),
  (3470, [
    (41640, .alu64Reg .add 1 2), (41641, .alu64Imm .mov 5 1), (41642, .alu64Imm .mov 0 1),
    (41643, .jcc64Reg .lt 1 4 1), (41644, .alu64Imm .mov 0 0), (41645, .ldx .b8 6 10 (-336)),
    (41646, .alu64Reg .mov 2 6), (41647, .alu64Reg .add 2 3), (41648, .alu64Reg .add 2 0),
    (41649, .ldx .b8 4 10 (-352)), (41650, .jcc64Reg .lt 2 6 1), (41651, .alu64Imm .mov 5 0)]),
  (3471, [
    (41652, .jcc64Reg .eq 2 6 1), (41653, .alu64Reg .mov 0 5), (41654, .alu64Imm .and 0 1),
    (41655, .jcc64Imm .ne 0 1 0), (41656, .ja 11)]),
  (3472, [
    (41665, .alu64Imm .mov 2 1), (41666, .ldx .b8 9 10 (-320)), (41667, .ja (-203)),
    (41668, .stx .b8 10 1 (-16)), (41669, .stx .b8 10 2 (-8)), (41670, .alu64Imm .mov 1 0),
    (41671, .ldx .b8 2 10 (-416)), (41672, .alu64Imm .lsh 1 32), (41673, .alu64Imm .rsh 1 32),
    (41674, .jcc64Imm .eq 1 1 0)]),
  (3473, [
    (41676, .ldx .b8 7 10 (-8)), (41677, .ldx .b8 1 10 (-16)), (41678, .stx .b8 10 1 (-400)),
    (41679, .ldx .b8 5 10 (-328)), (41680, .ldx .b8 0 10 (-312))]),
  (14413, [
    (172964, .alu64Reg .mov 6 1)]),
  (14480, [
    (173766, .stx .b8 10 3 (-16))])]

def opcode (pc : Nat) : Option Insn :=
  (table.lookup (pc / 12)).bind (·.lookup pc)

def Code (p : VerifiedProgram) : Prop :=
  ∀ pc i, opcode pc = some i → Fetch p pc i

def check (p : VerifiedProgram) : Bool :=
  table.all fun block => block.2.all fun row =>
    decide (row.1 < p.numSlots ∧ p.insns[row.1]! = some row.2)

theorem code_of_check {p : VerifiedProgram} (hc : check p = true) : Code p := by
  intro pc i hi
  obtain ⟨rows, hb, hr⟩ := Option.bind_eq_some_iff.mp hi
  have mem : (pc / 12, rows) ∈ table := by
    obtain ⟨a, b, eq, _⟩ := List.lookup_eq_some_iff.mp hb
    rw [eq]; exact List.mem_append_right _ List.mem_cons_self
  unfold check at hc
  have row := List.all_eq_true.mp hc _ mem
  unfold Fetch
  exact of_decide_eq_true (List.all_eq_true.mp row _ (Multi3.lookup_mem hr))

structure Cert (elf : ByteArray) where
  image : LoadedElf
  prog : VerifiedProgram
  loaded : parseElf elf = .ok image
  version : image.version = .v0
  entry : image.entryPc = 9545
  size : image.text.size = 1391544
  verified : verifyProgramWithConfig image.version image.text image.entryPc
    (AgaveConfig.forElf image) = .ok prog
  mode : prog.version = .v0
  stride : 4096 ≤ (bump prog).toNat
  code : Code prog
  mul : Spec
  div : Spec
  mulCert : certifyAt prog 173766 = some mul
  divCert : certifyAt prog 172964 = some div
  mulABI : mul.kind = .mul ∧ mul.regs = false ∧ mul.depth < 3 ∧ mul.bound ≤ 44
  divABI : div.kind = .div ∧ div.regs = false ∧ div.depth < 3 ∧ div.bound ≤ 1189

def certify (elf : ByteArray) : Except String (Cert elf) := do
  match hl : parseElf elf with
  | .error _ => throw "Whirlpool relocation failed"
  | .ok im =>
    if hv : im.version = .v0 ∧ im.entryPc = 9545 ∧ im.text.size = 1391544 then
      match hp : verifyProgramWithConfig im.version im.text im.entryPc (AgaveConfig.forElf im) with
      | .error _ => throw "Whirlpool verification failed"
      | .ok p =>
        if hs : p.version = .v0 ∧ 4096 ≤ (bump p).toNat ∧ check p = true then
          match hm : certifyAt p 173766, hd : certifyAt p 172964 with
          | some m, some d =>
            if ha : (m.kind = .mul ∧ m.regs = false ∧ m.depth < 3 ∧ m.bound ≤ 44) ∧
                (d.kind = .div ∧ d.regs = false ∧ d.depth < 3 ∧ d.bound ≤ 1189) then
              return ⟨im, p, hl, hv.1, hv.2.1, hv.2.2, hp, hs.1, hs.2.1,
                code_of_check hs.2.2, m, d, hm, hd, ha.1, ha.2⟩
            else throw "unexpected helper ABI or bound"
          | _, _ => throw "uncertified arithmetic helper"
        else throw "Whirlpool instruction mismatch"
    else throw "unexpected Whirlpool image"

/-! ## A forward proof over the stack of the step function

Index words from the bottom of the 4096-byte frame. A missing word makes no
claim. Each call forgets volatile registers and replaces two words. -/

abbrev Slots := Nat → Option UInt64

def putWord (a : Slots) (i : Nat) (x : UInt64) : Slots :=
  fun j => if i = j then some x else a j

variable {elf : ByteArray} {e : Cert elf} {sys : SyscallHandler}

/-- The machine at the step's entry. Three additional frames suffice for the
division wrapper, its loop and its leaf helpers. -/
structure Start (e : Cert elf) (sys : SyscallHandler) where
  st : VmState
  R : Regs
  pre : Pre (vm e.prog sys) 3 0 st R.r10 0 st.mem

def Start.ctx (s : Start e sys) : Ctx (vm e.prog sys) :=
  ⟨3, 0, s.st, s.R.r10, 0, s.st.mem⟩

variable {s : Start e sys}

def AtWords (s : Start e sys) (m : GuestMem) (a : Slots) : Prop :=
  ∀ i v, i < 512 → a i = some v →
    m.loadWithCfg e.prog.cfg .b8 (s.ctx.addr (false, 8*i)) = some v

def Trail (s : Start e sys) (pc cost : Nat) (R : Regs) (a : Slots) : Prop :=
  ∃ n m, n ≤ cost ∧ (vm e.prog sys).Go s.st 41292 s.R s.st.mem n pc R m ∧
    s.ctx.Frame m ∧ AtWords s m a

namespace Trail

variable {pc cost : Nat} {R : Regs} {a : Slots}

theorem start (s : Start e sys) : Trail s 41292 0 s.R (fun _ => none) :=
  ⟨0, s.st.mem, Nat.le_refl _, (vm _ _).refl, ⟨fun _ _ _ => rfl, fun _ h => h, fun _ h => h⟩,
    fun _ _ _ h => by cases h⟩

theorem more (h : Trail s pc cost R a) {pc' n : Nat} {R' : Regs}
    (g : ∀ m : GuestMem, s.ctx.Frame m → AtWords s m a →
      (vm e.prog sys).Go s.st pc R m n pc' R' m) :
    Trail s pc' (cost + n) R' a := by
  obtain ⟨k, m, hk, hr, hf, ha⟩ := h
  exact ⟨_, m, Nat.add_le_add_right hk n, (vm _ _).trans hr (g m hf ha), hf, ha⟩

theorem ai (h : Trail s pc cost R a) (op : AluOp) (d : Reg) (v : Int32)
    (hi : opcode pc = some (.alu64Imm op d v)) {x : UInt64}
    (hx : evalAlu64 .v0 op true (R.get d.toNat) (sext32To64 v) = some x) :
    Trail s (pc+1) (cost+1) (R.set d.toNat x) a :=
  h.more fun _ _ _ => (vm _ _).aluI (e.code _ _ hi) (e.mode.symm ▸ hx)

theorem ar (h : Trail s pc cost R a) (op : AluOp) (d r : Reg)
    (hi : opcode pc = some (.alu64Reg op d r)) {x : UInt64}
    (hx : evalAlu64 .v0 op false (R.get d.toNat) (R.get r.toNat) = some x) :
    Trail s (pc+1) (cost+1) (R.set d.toNat x) a :=
  h.more fun _ _ _ => (vm _ _).aluR (e.code _ _ hi) (e.mode.symm ▸ hx)

theorem addr (i : Nat) : s.ctx.addr (false, 8*i) = s.R.r10 + (UInt64.ofNat (8*i) - 4096) := by
  change s.R.r10 - 4096 + UInt64.ofNat (8*i) = _
  grind

theorem ld (h : Trail s pc cost R a) (d : Reg) (off : Int16) (i : Nat)
    (hi : opcode pc = some (.ldx .b8 d 10 off)) (hb : i < 512)
    (he : ea R.r10 off = s.R.r10 + (UInt64.ofNat (8*i) - 4096))
    {x : UInt64} (hx : a i = some x) :
    Trail s (pc+1) (cost+1) (R.set d.toNat x) a := by
  apply h.more
  intro m _ ha
  apply (vm _ _).ldx (e.code _ _ hi)
  change m.loadWithCfg _ .b8 (ea R.r10 off) = _
  rw [he, ← addr]
  exact ha _ _ hb hx

theorem arg (h : Trail s pc cost R a) (d : Reg) (off : Int16)
    (hi : opcode pc = some (.ldx .b8 d 5 off)) (hr : R.r5 = s.R.r5)
    (hb : (ea s.R.r5 off).toNat + 8 ≤ s.R.r10.toNat - 4096)
    {v : UInt64} (hv : s.st.mem.loadWithCfg e.prog.cfg .b8 (ea s.R.r5 off) = some v) :
    Trail s (pc+1) (cost+1) (R.set d.toNat v) a := by
  apply h.more
  intro m hf _
  apply (vm _ _).ldx (e.code _ _ hi)
  change (vm e.prog sys).load m .b8 (ea R.r5 off) = _
  rw [hr, hf.loads _ _ ⟨Or.inl rfl, Or.inl hb⟩]
  exact hv

theorem st (h : Trail s pc cost R a) (r : Reg) (off : Int16) (i : Nat)
    (hi : opcode pc = some (.stx .b8 10 r off)) (hb : i < 512)
    (he : ea R.r10 off = s.R.r10 + (UInt64.ofNat (8*i) - 4096)) :
    Trail s (pc+1) (cost+1) R (putWord a i (R.get r.toNat)) := by
  obtain ⟨k, m, hk, hg, hf, ha⟩ := h
  have hp : s.ctx.Pre := s.pre
  have hc : s.ctx.legal (false, 8*i) := by change 8*i+8 ≤ 4096; omega
  have ok := hf.ok _ (addr_writable hp hc)
  obtain ⟨m', hs⟩ := (vm _ _).store_some (R.get r.toNat) ok
  have hw := (vm e.prog sys).stx (R := R) (s := s.st) (e.code _ _ hi) (by
    change (vm _ _).store m (ea R.r10 off) _ = some m'
    rw [he, ← addr]; exact hs)
  refine ⟨_, m', Nat.add_le_add_right hk 1, (vm _ _).trans hg hw, hf.store hp hc hs, ?_⟩
  intro j v hj hv
  unfold putWord at hv
  split at hv
  · rename_i heq; subst j; cases hv; exact (vm _ _).self ok hs
  · rename_i hne
    have apart := cells_apart (c := (false, 8*i)) (x := (false, 8*j)) hp (by decide : 0 < 8)
      (by change 8*i+8 ≤ 4096; omega) (by change 8*j+8 ≤ 4096; omega)
      (by simp; omega)
    exact ((vm _ _).far (w := .b8) ok hs apart).trans (ha j v hj hv)

theorem ja (h : Trail s pc cost R a) (off : Int16) (hi : opcode pc = some (.ja off)) :
    Trail s (jumpTargetPc pc off) (cost+1) R a :=
  h.more fun _ _ _ => (vm _ _).ja (e.code _ _ hi)

theorem ji (h : Trail s pc cost R a) (c : JmpCond) (d : Reg) (off : Int16) (v : Int32)
    (b : Bool) (hi : opcode pc = some (.jcc64Imm c d off v))
    (hb : evalJcc64 c (R.get d.toNat) (sext32To64 v) = b) :
    Trail s (if b then jumpTargetPc pc off else pc+1) (cost+1) R a := by
  subst b
  apply h.more
  exact fun _ _ _ _ _ hcu hk => step1 (Udiv128.branchI (e.code _ _ hi) (live hcu hk))

theorem jr (h : Trail s pc cost R a) (c : JmpCond) (d r : Reg) (off : Int16)
    (b : Bool) (hi : opcode pc = some (.jcc64Reg c d r off))
    (hb : evalJcc64 c (R.get d.toNat) (R.get r.toNat) = b) :
    Trail s (if b then jumpTargetPc pc off else pc+1) (cost+1) R a := by
  subst b
  exact h.more fun _ _ _ => (vm _ _).jccR (e.code _ _ hi)

theorem weaken (h : Trail s pc cost R a) {k : Nat} (hk : cost ≤ k) :
    Trail s pc k R a := by
  obtain ⟨n, m, hn, hr⟩ := h
  exact ⟨n, m, Nat.le_trans hn hk, hr⟩

theorem self (R : Regs) (d : Nat) : R.set d (R.get d) = R := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => rfl

theorem skip (pc : Nat) : jumpTargetPc pc 1 = pc + 2 := by
  unfold jumpTargetPc
  rw [show (1 : Int16).toInt = 1 from rfl]
  omega

/-- Both paths of a comparison followed by a conditional move. -/
theorem select (h : Trail s pc cost R a) (c : JmpCond) (d r t : Reg)
    (hi : opcode pc = some (.jcc64Reg c d r 1))
    (hm : opcode (pc+1) = some (.alu64Imm .mov t 0)) :
    Trail s (pc+2) (cost+2) (R.set t.toNat
      (if evalJcc64 c (R.get d.toNat) (R.get r.toNat) then R.get t.toNat else 0)) a := by
  cases hb : evalJcc64 c (R.get d.toNat) (R.get r.toNat) with
  | false => exact (h.jr c d r _ false hi hb).ai .mov t 0 hm rfl
  | true =>
    rw [ite_eq_left rfl, self, ← skip]
    exact (h.jr c d r _ true hi hb).weaken (Nat.le_succ _)

theorem selectR (h : Trail s pc cost R a) (c : JmpCond) (d r t u : Reg)
    (hi : opcode pc = some (.jcc64Reg c d r 1))
    (hm : opcode (pc+1) = some (.alu64Reg .mov t u)) :
    Trail s (pc+2) (cost+2) (R.set t.toNat
      (if evalJcc64 c (R.get d.toNat) (R.get r.toNat) then R.get t.toNat else R.get u.toNat)) a := by
  cases hb : evalJcc64 c (R.get d.toNat) (R.get r.toNat) with
  | false => exact (h.jr c d r _ false hi hb).ar .mov t u hm rfl
  | true =>
    rw [ite_eq_left rfl, self, ← skip]
    exact (h.jr c d r _ true hi hb).weaken (Nat.le_succ _)

theorem flag (h : Trail s pc cost R a) (d t : Reg)
    (hi : opcode pc = some (.jcc64Imm .ne d 1 0))
    (hm : opcode (pc+1) = some (.alu64Imm .mov t 0)) :
    Trail s (pc+2) (cost+2) (R.set t.toNat
      (if R.get d.toNat != 0 then R.get t.toNat else 0)) a := by
  cases hb : R.get d.toNat != 0 with
  | false => exact (h.ji .ne d 1 0 false hi hb).ai .mov t 0 hm rfl
  | true =>
    rw [ite_eq_left rfl, self, ← skip]
    exact (h.ji .ne d 1 0 true hi hb).weaken (Nat.le_succ _)

theorem helper (h : Trail s pc cost R a) (f i bound z : Nat) (spec : Spec)
    (hi : opcode pc = some (.callImm f)) (ht : f < e.prog.numSlots ∧ e.prog.insns[f]!.isSome)
    (hc : certifyAt e.prog f = some spec)
    (hab : spec.regs = false ∧ spec.depth < 3 ∧ spec.bound ≤ bound)
    (hl : spec.len = 16) (hok : spec.ok (inside e.prog R))
    (hw : spec.words (inside e.prog R) = [lowW z, highW z])
    (hb : i+2 ≤ 512) (hr : R.r10 = s.R.r10)
    (he : R.r1 = s.R.r10 + (UInt64.ofNat (8*i) - 4096)) :
    ∃ B, Trail s (pc+1) (cost+(bound+1)) (back B R)
      (putWord (putWord a i (lowW z)) (i+1) (highW z)) := by
  obtain ⟨k, m, hk, hg, hf, ha⟩ := h
  have hp : s.ctx.Pre := s.pre
  have hd : spec.depth < s.ctx.d := hab.2.1
  have hout : R.get 1 = s.ctx.addr (false, 8*i) := he.trans (addr _).symm
  have hs : R.get 10 = s.ctx.sp := hr
  have pre := call_pre (pc := pc) (len := spec.len) hp e.stride hf hs hd
    (by rw [hl]; omega : 8*i + spec.len ≤ 4096) (Or.inr hout)
  obtain ⟨j, last, B, m', _, hj, gr, hx, post⟩ :=
    certifyAt_sound (vm _ sys) hc _ _ _ pre hok
  rw [hw] at post
  have run := (vm _ _).call (e.code _ _ hi) ht.1 ht.2
    ((vm _ _).room_le hp.room (by decide : 1 ≤ 3)) hx gr
  have h10 : (inside e.prog R).get 10 = s.ctx.sp + bump e.prog := by
    rw [inside_get, ite_eq_left rfl, hs]
  have h1 : (inside e.prog R).get 1 = s.ctx.addr (false, 8*i) := hout
  have hlen : 8*i + spec.len ≤ 4096 := by rw [hl]; omega
  have bound' := hab.2.2
  refine ⟨B, k + (j+2), m', by omega, (vm _ _).trans hg run, ?_, ?_⟩
  · refine ⟨fun w b hkept => ?_, fun b hb => post.frame.ok _ (hf.ok b hb),
      fun b hb => post.frame.own _ (hf.own b hb)⟩
    exact (post.frame.loads _ _ (kept_call hp e.stride h10 hd hlen (Or.inr h1) hkept.2)).trans
      (hf.loads w b hkept)
  · intro l v hlt hv
    unfold putWord at hv
    split at hv
    · rename_i eq; subst l; cases hv
      rw [Nat.mul_add, Nat.mul_one, addr_step]
      have hh := post.inMem hab.1 1 (highW z) rfl
      rw [h1] at hh
      exact hh
    · rename_i hn
      split at hv
      · rename_i eq; subst l; cases hv
        have hh := post.inMem hab.1 0 (lowW z) rfl
        rw [h1, show UInt64.ofNat (8*0) = 0 from rfl, UInt64.add_zero] at hh
        exact hh
      · rename_i hn'
        apply Eq.trans _ (ha l v hlt hv)
        apply post.frame.loads .b8
        rw [hl, h10, h1]
        have low := hp.low
        have stride := e.stride
        have high : s.ctx.sp.toNat + 3 * (bump e.prog).toNat < 2^64 := hp.high
        unfold Kept MemFrame.Apart OffFrames
        rw [own_toNat hp (by omega), own_toNat hp (by omega), UInt64.toNat_add,
          show MemWidth.b8.bytes.toNat = 8 from rfl]
        omega

theorem mul (h : Trail s pc cost R a) (i : Nat)
    (hi : opcode pc = some (.callImm 173766)) (hb : i+2 ≤ 512)
    (hr : R.r10 = s.R.r10) (he : R.r1 = s.R.r10 + (UInt64.ofNat (8*i) - 4096)) :
    ∃ B, Trail s (pc+1) (cost+45) (back B R)
      (putWord (putWord a i (lowW (nat2 R.r2 R.r3 * nat2 R.r4 R.r5)))
        (i+1) (highW (nat2 R.r2 R.r3 * nat2 R.r4 R.r5))) := by
  have ht := e.code 173766 (.stx .b8 10 3 (-16)) rfl
  obtain ⟨hk, hreg, hd⟩ := e.mulABI
  exact h.helper _ i 44 _ e.mul hi ⟨ht.1, by rw [ht.2]; rfl⟩ e.mulCert ⟨hreg, hd⟩
    (by rw [Spec.len, hreg, hk]; rfl)
    (by intro h; rw [hk] at h; cases h)
    (by simp only [Spec.words, Spec.arg, hreg, hk]; rfl) hb hr he

theorem div (h : Trail s pc cost R a) (i : Nat)
    (hi : opcode pc = some (.callImm 172964)) (hb : i+2 ≤ 512)
    (hr : R.r10 = s.R.r10) (he : R.r1 = s.R.r10 + (UInt64.ofNat (8*i) - 4096))
    (hn : nat2 R.r4 R.r5 ≠ 0) :
    ∃ B, Trail s (pc+1) (cost+1190) (back B R)
      (putWord (putWord a i (lowW (nat2 R.r2 R.r3 / nat2 R.r4 R.r5)))
        (i+1) (highW (nat2 R.r2 R.r3 / nat2 R.r4 R.r5))) := by
  have ht := e.code 172964 (.alu64Reg .mov 6 1) rfl
  obtain ⟨hk, hreg, hd⟩ := e.divABI
  exact h.helper _ i 1189 _ e.div hi ⟨ht.1, by rw [ht.2]; rfl⟩ e.divCert ⟨hreg, hd⟩
    (by rw [Spec.len, hreg, hk]; rfl)
    (by intro _; simp only [Spec.arg, hreg]; exact hn)
    (by simp only [Spec.words, Spec.arg, hreg, hk]; rfl) hb hr he

end Trail

/-! ## Arithmetic of the register pairs -/

theorem cmpLT {x y u v : UInt64} (h : nat2 x y < nat2 u v) :
    (if y == v then bit (decide (x < u)) else bit (decide (y < v))) = 1 ∧
    (if y == v then bit (decide (u < x)) else bit (decide (v < y))) = 0 := by
  have := x.toNat_lt
  have := u.toNat_lt
  unfold nat2 at h
  simp only [beq_iff_eq, bit, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj]
  by_cases hy : y.toNat = v.toNat
  · rw [ite_eq_left hy, ite_eq_left hy, ite_eq_left (by omega), ite_eq_right (by omega)]
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_right hy, ite_eq_right hy, ite_eq_left (by omega), ite_eq_right (by omega)]
    exact ⟨rfl, rfl⟩

theorem nePair {x y u v : UInt64} (h : nat2 x y < nat2 u v) :
    evalJcc64 .eq ((u ^^^ x) ||| (v ^^^ y)) 0 = false := by
  simp only [evalJcc64, beq_eq_false_iff_ne, ne_eq, UInt64.or_eq_zero_iff, UInt64.xor_eq_zero_iff]
  rintro ⟨rfl, rfl⟩; exact Nat.lt_irrefl _ h

theorem posPair {x y : UInt64} (h : 0 < nat2 x y) :
    evalJcc64 .eq (x ||| y) 0 = false := by
  simp only [evalJcc64, beq_eq_false_iff_ne, ne_eq, UInt64.or_eq_zero_iff]
  exact fun hz => Nat.ne_of_gt h (nat2_zero.mpr hz)

theorem diff {x y u v : UInt64} (h : nat2 x y < nat2 u v) :
    nat2 (u-x) (v-y-bit (decide (u < x))) = nat2 u v - nat2 x y := by
  rw [nat2_sub]
  have := nat2_lt u v
  omega

theorem plus {x y u v : UInt64} (h : nat2 x y + nat2 u v < 2^128) :
    let k := bit (decide (x+u < x))
    let z := y+v+k
    nat2 (x+u) z = nat2 x y + nat2 u v ∧
    ((if z == y then k else bit (decide (z < y))) &&& 1) = 0 := by
  refine ⟨(nat2_add ..).trans (Nat.mod_eq_of_lt h), ?_⟩
  unfold nat2 at h
  have := x.toNat_lt
  have := u.toNat_lt
  have := y.toNat_lt
  have := v.toNat_lt
  have h1 : (1 : UInt64).toNat = 1 := rfl
  simp only [bit, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, beq_iff_eq, ← UInt64.toNat_inj,
    UInt64.toNat_add]
  split <;> simp only [h1, UInt64.toNat_zero] <;> split <;> first | rfl | omega | (split <;> first | rfl | omega)

theorem bit_or (b c : Bool) : bit b ||| bit c = bit (b || c) := by cases b <;> cases c <;> rfl
theorem bit_and (b c : Bool) : bit b &&& bit c = bit (b && c) := by cases b <;> cases c <;> rfl
theorem bit_mask (b : Bool) : bit b &&& 1 = bit b := by cases b <;> rfl

def mid (l h d k : UInt64) : UInt64 :=
  highW (l.toNat*d.toNat) + (lowW (h.toNat*d.toNat) + lowW (k.toNat*l.toNat))

def overflow (l h d k : UInt64) : UInt64 :=
  (((bit (h != 0) &&& bit (k != 0)) ||| bit (highW (h.toNat*d.toNat) != 0) |||
    bit (highW (k.toNat*l.toNat) != 0) ||| bit (decide (mid l h d k < highW (l.toNat*d.toNat)))) &&& 1)

theorem mul_lt (x y : UInt64) : x.toNat * y.toNat < 2^128 := by
  change x.toNat * y.toNat < 2^64 * 2^64
  exact Nat.mul_lt_mul_of_lt_of_lt x.toNat_lt y.toNat_lt

theorem high_zero {x y : UInt64} (h : highW (x.toNat*y.toNat) = 0) :
    x.toNat*y.toNat < 2^64 := by
  have := mul_lt x y
  have he := congrArg UInt64.toNat h
  rw [highW_toNat, UInt64.toNat_zero] at he
  omega

/-- The three products in the target-distance test. A clear overflow flag
implies one cross term vanishes, so the cross-term sum itself cannot wrap. -/
theorem packed {l h d k : UInt64} (ho : overflow l h d k = 0) :
    nat2 l h * nat2 d k = nat2 (lowW (l.toNat*d.toNat)) (mid l h d k) := by
  unfold overflow at ho
  rw [bit_and, bit_or, bit_or, bit_or, bit_mask] at ho
  have hb := bit_ne ((h != 0 && k != 0 || highW (h.toNat*d.toNat) != 0 ||
    highW (k.toNat*l.toNat) != 0 || decide (mid l h d k < highW (l.toNat*d.toNat))))
  rw [ho] at hb
  have hf := hb.symm
  simp only [show ((0 : UInt64) != 0) = false from rfl, Bool.or_eq_false_iff,
    bne_eq_false_iff_eq, decide_eq_false_iff_not, Bool.and_eq_false_imp] at hf
  obtain ⟨⟨⟨hz, ha⟩, hb'⟩, hc⟩ := hf
  have u := high_zero ha
  have v := high_zero hb'
  have w := mul_lt l d
  have eq : h = 0 ∨ k = 0 := by
    by_cases hh : h = 0
    · exact .inl hh
    · exact .inr (hz (by simp [hh]))
  unfold mid at hc ⊢
  rw [UInt64.lt_iff_toNat_lt] at hc
  unfold nat2
  simp only [UInt64.toNat_add, highW_toNat, lowW_toNat] at hc ⊢
  rcases eq with rfl | rfl
  · simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.mul_zero, Nat.add_zero] at hc ⊢
    rw [Nat.mul_add, Nat.mul_comm l.toNat (2^64 * k.toNat), Nat.mul_assoc]
    omega
  · simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.mul_zero, Nat.add_zero] at hc ⊢
    rw [Nat.add_mul, Nat.mul_assoc]
    omega

theorem roundUp (x y : UInt64) :
    ceilDiv (nat2 x y) Q = y.toNat + (if x = 0 then 0 else 1) := by
  have := x.toNat_lt
  unfold nat2 ceilDiv Q
  simp only [← UInt64.toNat_inj, UInt64.toNat_zero]
  split <;> omega

theorem pair0 (x : UInt64) : nat2 x 0 = x.toNat := by simp [nat2]

theorem rateMath (amount rate : UInt64) (hr : rate.toNat ≤ M) :
    let f := (1000000 : UInt64) - rate
    let p := amount.toNat * (M - rate.toNat)
    f.toNat = M - rate.toNat ∧ (highW p).toNat < M ∧
      nat2 (lowW p) (highW p) = p ∧ (lowW (p/M)).toNat = p/M := by
  have le := Nat.mul_le_mul_left amount.toNat (Nat.sub_le M rate.toNat)
  have := amount.toNat_lt
  unfold M at *
  refine ⟨UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hr), ?_, ?_, ?_⟩
  · rw [highW_toNat]; omega
  · rw [nat2_words, Nat.mod_eq_of_lt (by omega)]
  · rw [lowW_toNat, Nat.mod_eq_of_lt (by omega)]

/-! ## Entry ABI and the rounded distance to the target -/

/-- The additional arguments passed via r5. r1 is the return buffer, r2
the remaining gross input, r3 the rate (low 32 bits), r4 liquidity low.
The two boolean arguments select exact input and B to A. -/
structure Extra where
  lHi : UInt64
  cLo : UInt64
  cHi : UInt64
  tLo : UInt64
  tHi : UInt64

def Extra.cur (x : Extra) := nat2 x.cLo x.cHi
def Extra.goal (x : Extra) := nat2 x.tLo x.tHi
def Extra.liq (x : Extra) (s : Start e sys) := nat2 s.R.r4 x.lHi
def Extra.need (x : Extra) (s : Start e sys) := deltaB true (x.liq s) x.cur x.goal
def Extra.d (x : Extra) := x.tLo - x.cLo
def Extra.k (x : Extra) := x.tHi - x.cHi - bit (decide (x.tLo < x.cLo))

def Argument (s : Start e sys) (off : Int16) (v : UInt64) : Prop :=
  (ea s.R.r5 off).toNat + 8 ≤ s.R.r10.toNat - 4096 ∧
    s.st.mem.loadWithCfg e.prog.cfg .b8 (ea s.R.r5 off) = some v

structure Entry (s : Start e sys) (x : Extra) : Prop where
  liquidity : Argument s (-4096) x.lHi
  curLo : Argument s (-4088) x.cLo
  curHi : Argument s (-4080) x.cHi
  goalLo : Argument s (-4072) x.tLo
  goalHi : Argument s (-4064) x.tHi
  exactIn : Argument s (-4056) 1
  aToB : Argument s (-4048) 0

abbrev Save := List (Nat × UInt64)

def Known (a : Slots) : Save → Prop
  | [] => True
  | (i, v) :: rest => a i = some v ∧ Known a rest

theorem Known.sound {a : Slots} {l : Save} (h : Known a l) (i : Nat) (v : UInt64)
    (he : l.lookup i = some v) : a i = some v := by
  induction l with
  | nil => cases he
  | cons p ps ih =>
    rcases p with ⟨j,w⟩
    simp only [List.lookup] at he
    split at he
    · rename_i heq; cases he; rw [beq_iff_eq.mp heq]; exact h.1
    · exact ih h.2 he

theorem Trail.save {pc b : Nat} {R : Regs} {a : Slots} (h : Trail s pc b R a)
    (l : Save) (hk : Known a l) :
    Trail s pc b R (fun i => l.lookup i) := by
  obtain ⟨n, m, hn, hg, hf, ha⟩ := h
  exact ⟨n, m, hn, hg, hf, fun i v hi he => ha i v hi (hk.sound i v he)⟩

/-- Keep just the words used below each join. -/
def saved (s : Start e sys) (x : Extra) : Save :=
  [(463, s.R.r3), (472, s.R.r2), (466, s.R.r4), (465, s.R.r4),
   (473, x.lHi), (474, x.cLo), (470, x.cHi), (468, x.tLo), (461, x.tHi),
   (471, 1), (464, 1), (469, s.R.r1)]

def distance (s : Start e sys) (x : Extra) : Save :=
  (507, lowW (s.R.r4.toNat*x.d.toNat)) :: (467, mid s.R.r4 x.lHi x.d x.k) :: saved s x

def Tested (s : Start e sys) (x : Extra) : Prop :=
  ∃ R : Regs, Trail s 41429 267
    { R with r1 := overflow s.R.r4 x.lHi x.d x.k, r2 := 1, r5 := 1, r10 := s.R.r10 }
    (fun i => (distance s x).lookup i)

theorem Trail.tested {R : Regs} {a : Slots} {x : Extra} (h : Trail s 41429 267 R a)
    (h1 : R.r1 = overflow s.R.r4 x.lHi x.d x.k) (h2 : R.r2 = 1)
    (h5 : R.r5 = 1) (h10 : R.r10 = s.R.r10) (hk : Known a (distance s x)) :
    Tested s x := by
  refine ⟨R, ?_⟩
  have eq : { R with r1 := overflow s.R.r4 x.lHi x.d x.k, r2 := 1, r5 := 1, r10 := s.R.r10 } = R := by
    cases R; simp only [Regs.mk.injEq, true_and]
    exact ⟨h1.symm, h2.symm, h5.symm, h10.symm⟩
  rw [eq]; exact h.save _ hk

theorem Trail.writeEq {pc b : Nat} {R : Regs} {a : Slots} (h : Trail s pc b R a)
    (i : Nat) {x : UInt64} (he : R.get i = x) : Trail s pc b (R.set i x) a := by
  rw [← he, Trail.self]; exact h

variable {x : Extra}

def ordered (s : Start e sys) (x : Extra) : Regs :=
  ⟨x.lHi, (x.tLo ^^^ x.cLo) ||| (x.tHi ^^^ x.cHi), 0, x.cHi, x.tLo, 1,
   x.tHi, x.cLo, s.R.r1, x.tLo, s.R.r10⟩

def orderedWords (s : Start e sys) (x : Extra) : Save :=
  (462, x.cHi) :: saved s x

local macro "tidy" h:Lean.Parser.Tactic.location : tactic =>
  `(tactic| (try regs_norm $h
             try simp only [↓reduceIte, Bool.false_eq_true, Nat.reduceAdd] $h))

/-- The two unsigned limb comparisons sort the prices and exclude the zero-distance exit. -/
theorem order_pair (hin : Entry s x) (hp : 0 < x.liq s) (ht : x.cur < x.goal) :
    Trail s 41364 70 (ordered s x) (fun i => (orderedWords s x).lookup i) := by
  have h := Trail.start s
  have h := h.st 3 (-392) 463 rfl (by decide) rfl
  tidy at h
  have h := h.st 2 (-320) 472 rfl (by decide) rfl
  tidy at h
  have h := h.ar .mov 7 1 rfl rfl
  tidy at h
  have h := h.st 4 (-368) 466 rfl (by decide) rfl
  tidy at h
  have h := h.ar .mov 3 4 rfl rfl
  tidy at h
  have h := h.arg 9 (-4064) rfl rfl hin.goalHi.1 hin.goalHi.2
  tidy at h
  have h := h.arg 4 (-4072) rfl rfl hin.goalLo.1 hin.goalLo.2
  tidy at h
  have h := h.arg 6 (-4080) rfl rfl hin.curHi.1 hin.curHi.2
  tidy at h
  have h := h.arg 2 (-4088) rfl rfl hin.curLo.1 hin.curLo.2
  tidy at h
  have h := h.arg 8 (-4096) rfl rfl hin.liquidity.1 hin.liquidity.2
  tidy at h
  have h := h.arg 1 (-4048) rfl rfl hin.aToB.1 hin.aToB.2
  tidy at h
  have h := h.arg 5 (-4056) rfl rfl hin.exactIn.1 hin.exactIn.2
  tidy at h
  have h := h.ar .mov 0 5 rfl rfl
  tidy at h
  have h := h.ar .xor 0 1 rfl rfl
  tidy at h
  have h := h.st 4 (-352) 468 rfl (by decide) rfl
  tidy at h
  have h := h.st 5 (-328) 471 rfl (by decide) rfl
  tidy at h
  have h := h.st 8 (-312) 473 rfl (by decide) rfl
  tidy at h
  have h := h.st 3 (-376) 465 rfl (by decide) rfl
  tidy at h
  have h := h.st 2 (-304) 474 rfl (by decide) rfl
  tidy at h
  have h := h.st 0 (-384) 464 rfl (by decide) rfl
  tidy at h
  have h := h.st 7 (-344) 469 rfl (by decide) rfl
  tidy at h
  have h := h.st 6 (-336) 470 rfl (by decide) rfl
  tidy at h
  have h := h.ji .ne 0 127 1 false rfl rfl
  tidy at h
  have h := h.ai .mov 8 1 rfl rfl
  tidy at h
  have h := h.ai .mov 1 1 rfl rfl
  tidy at h
  have h := h.ar .mov 0 4 rfl rfl
  tidy at h
  have h := h.select .lt 2 4 1 rfl rfl
  tidy at h
  have h := h.ai .mov 3 1 rfl rfl
  tidy at h
  have h := h.select .lt 6 9 3 rfl rfl
  tidy at h
  have h := h.selectR .eq 6 9 1 3 rfl rfl
  tidy at h
  have h := h.writeEq 1 (cmpLT ht).1
  have h := h.ai .mov 3 1 rfl rfl
  tidy at h
  have h := h.ld 2 (-304) 474 rfl (by decide) rfl rfl
  tidy at h
  have h := h.select .gt 2 0 3 rfl rfl
  tidy at h
  have h := h.select .gt 6 9 8 rfl rfl
  tidy at h
  have h := h.selectR .eq 6 9 3 8 rfl rfl
  tidy at h
  have h := h.writeEq 3 (cmpLT ht).2
  have h := h.ji .ne 3 1 0 false rfl rfl
  tidy at h
  have h := h.ar .mov 6 9 rfl rfl
  tidy at h
  have h := h.ld 2 (-320) 472 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ld 2 (-336) 470 rfl (by decide) rfl rfl
  tidy at h
  have h := h.st 2 (-400) 462 rfl (by decide) rfl
  tidy at h
  have h := h.ai .mov 2 0 rfl rfl
  tidy at h
  have h := h.st 2 (-360) 467 rfl (by decide) rfl
  tidy at h
  have h := h.ar .mov 8 7 rfl rfl
  tidy at h
  have h := h.ji .ne 1 1 0 true rfl rfl
  tidy at h
  have h := h.st 9 (-408) 461 rfl (by decide) rfl
  tidy at h
  have h := h.ld 7 (-304) 474 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ar .mov 9 7 rfl rfl
  tidy at h
  have h := h.ar .mov 4 0 rfl rfl
  tidy at h
  have h := h.ld 5 (-328) 471 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ji .ne 3 1 0 false rfl rfl
  tidy at h
  have h := h.ar .mov 9 4 rfl rfl
  tidy at h
  have h := h.ld 0 (-312) 473 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ji .ne 1 1 0 true rfl rfl
  tidy at h
  have h := h.ld 1 (-368) 466 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ar .or 1 0 rfl rfl
  tidy at h
  have h := h.ji .eq 1 105 0 false rfl (posPair hp)
  tidy at h
  have h := h.ar .mov 1 9 rfl rfl
  tidy at h
  have h := h.ar .xor 1 7 rfl rfl
  tidy at h
  have h := h.ar .mov 2 6 rfl rfl
  tidy at h
  have h := h.ld 3 (-400) 462 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ar .xor 2 3 rfl rfl
  tidy at h
  have h := h.ar .or 1 2 rfl rfl
  tidy at h
  have h := h.ai .mov 2 0 rfl rfl
  tidy at h
  have h := h.ji .eq 1 97 0 false rfl (nePair ht)
  tidy at h
  exact h.save (orderedWords s x) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩

def firstWords (s : Start e sys) (x : Extra) : Save :=
  (503, lowW (x.lHi.toNat * x.d.toNat)) :: (504, highW (x.lHi.toNat * x.d.toNat)) :: orderedWords s x

def secondWords (s : Start e sys) (x : Extra) : Save :=
  (505, lowW (x.k.toNat * s.R.r4.toNat)) :: (506, highW (x.k.toNat * s.R.r4.toNat)) :: firstWords s x

/-- High liquidity limb times low distance limb, spilled by 41372. -/
theorem first_product (hin : Entry s x) (hp : 0 < x.liq s) (ht : x.cur < x.goal) :
    ∃ B : Regs, Trail s 41373 123
      { B with r6 := x.tHi, r7 := x.cLo, r8 := x.d, r9 := x.tLo, r10 := s.R.r10 }
      (fun i => (firstWords s x).lookup i) := by
  have h := order_pair hin hp ht
  have h := h.ar .mov 8 9 rfl rfl
  tidy at h
  have h := h.ar .sub 8 7 rfl rfl
  tidy at h
  have h := h.ar .mov 1 10 rfl rfl
  tidy at h
  have h := h.ai .add 1 (-72) rfl rfl
  tidy at h
  have h := h.ar .mov 2 0 rfl rfl
  tidy at h
  have h := h.ai .mov 3 0 rfl rfl
  tidy at h
  have h := h.ar .mov 4 8 rfl rfl
  tidy at h
  have h := h.ai .mov 5 0 rfl rfl
  tidy at h
  refine Exists.elim (h.mul 503 rfl (by decide) rfl rfl) ?_
  intro B h
  dsimp only [back] at h
  exact ⟨B, h.save (firstWords s x) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩⟩

theorem difference (hin : Entry s x) (hp : 0 < x.liq s) (ht : x.cur < x.goal) :
    ∃ B : Regs, Trail s 41379 129
      { B with r1 := bit (decide (x.tLo < x.cLo)), r2 := x.cHi, r6 := x.k, r7 := x.cLo, r8 := x.d, r9 := x.tLo, r10 := s.R.r10 } (fun i => (firstWords s x).lookup i) := by
  obtain ⟨B, h⟩ := first_product hin hp ht
  have h := h.ai .mov 1 1 rfl rfl
  tidy at h
  have h := h.select .lt 9 7 1 rfl rfl
  tidy at h
  have h := h.ld 2 (-400) 462 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ar .sub 6 2 rfl rfl
  tidy at h
  have h := h.ar .sub 6 1 rfl rfl
  tidy at h
  have h := h.writeEq 6 (x := x.k) rfl
  tidy at h
  exact ⟨B, h⟩

/-- High distance limb times low liquidity limb, spilled by 41386. -/
theorem second_product (hin : Entry s x) (hp : 0 < x.liq s) (ht : x.cur < x.goal) :
    ∃ B : Regs, Trail s 41387 181
      { B with r6 := x.k, r7 := s.R.r4, r8 := x.d, r9 := x.tLo, r10 := s.R.r10 }
      (fun i => (secondWords s x).lookup i) := by
  obtain ⟨_, h⟩ := difference hin hp ht
  have h := h.ar .mov 1 10 rfl rfl
  tidy at h
  have h := h.ai .add 1 (-56) rfl rfl
  tidy at h
  have h := h.ar .mov 2 6 rfl rfl
  tidy at h
  have h := h.ai .mov 3 0 rfl rfl
  tidy at h
  have h := h.ld 7 (-376) 465 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ar .mov 4 7 rfl rfl
  tidy at h
  have h := h.ai .mov 5 0 rfl rfl
  tidy at h
  refine Exists.elim (h.mul 505 rfl (by decide) rfl rfl) ?_
  intro B h
  dsimp only [back] at h
  exact ⟨B, h.save (secondWords s x) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩⟩

def products (s : Start e sys) (x : Extra) : Save :=
  [(503, lowW (x.lHi.toNat * x.d.toNat)), (504, highW (x.lHi.toNat * x.d.toNat)),
   (505, lowW (x.k.toNat * s.R.r4.toNat)), (506, highW (x.k.toNat * s.R.r4.toNat)),
   (507, lowW (s.R.r4.toNat * x.d.toNat)), (508, highW (s.R.r4.toNat * x.d.toNat))] ++ saved s x

/-- The low limbs multiply at 41393. The six product limbs are now in the frame. -/
theorem three_products (hin : Entry s x) (hp : 0 < x.liq s) (ht : x.cur < x.goal) :
    ∃ B : Regs, Trail s 41394 232
      { B with r6 := x.k, r7 := s.R.r4, r8 := x.d, r9 := x.tLo, r10 := s.R.r10 }
      (fun i => (products s x).lookup i) := by
  obtain ⟨_, h⟩ := second_product hin hp ht
  have h := h.ar .mov 1 10 rfl rfl
  tidy at h
  have h := h.ai .add 1 (-40) rfl rfl
  tidy at h
  have h := h.ar .mov 2 7 rfl rfl
  tidy at h
  have h := h.ai .mov 3 0 rfl rfl
  tidy at h
  have h := h.ar .mov 4 8 rfl rfl
  tidy at h
  have h := h.ai .mov 5 0 rfl rfl
  tidy at h
  refine Exists.elim (h.mul 507 rfl (by decide) rfl rfl) ?_
  intro B h
  dsimp only [back] at h
  exact ⟨B, h.save (products s x) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩⟩

theorem test_distance (hin : Entry s x) (hp : 0 < x.liq s) (ht : x.cur < x.goal) :
    Tested s x := by
  obtain ⟨_, h⟩ := three_products hin hp ht
  have h := h.ai .mov 2 1 rfl rfl
  tidy at h
  have h := h.flag 6 2 rfl rfl
  tidy at h
  have h := h.ai .mov 1 1 rfl rfl
  tidy at h
  have h := h.ld 8 (-344) 469 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ld 4 (-352) 468 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ld 5 (-328) 471 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ld 6 (-312) 473 rfl (by decide) rfl rfl
  tidy at h
  have h := h.flag 6 1 rfl rfl
  tidy at h
  have h := h.ar .and 1 2 rfl rfl
  tidy at h
  have h := h.ld 3 (-64) 504 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ai .mov 2 1 rfl rfl
  tidy at h
  have h := h.flag 3 2 rfl rfl
  tidy at h
  have h := h.ar .or 1 2 rfl rfl
  tidy at h
  have h := h.ld 3 (-48) 506 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ai .mov 2 1 rfl rfl
  tidy at h
  have h := h.flag 3 2 rfl rfl
  tidy at h
  have h := h.ar .or 1 2 rfl rfl
  tidy at h
  have h := h.ld 2 (-72) 503 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ld 3 (-56) 505 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ar .add 2 3 rfl rfl
  tidy at h
  have h := h.ld 3 (-32) 508 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ar .mov 0 3 rfl rfl
  tidy at h
  have h := h.ar .add 0 2 rfl rfl
  tidy at h
  have h := h.ai .mov 2 1 rfl rfl
  tidy at h
  have h := h.st 0 (-360) 467 rfl (by decide) rfl
  tidy at h
  have h := h.select .lt 0 3 2 rfl rfl
  tidy at h
  have h := h.ar .or 1 2 rfl rfl
  tidy at h
  have h := h.ai .and 1 1 rfl rfl
  tidy at h
  have h := h.ai .mov 2 1 rfl rfl
  tidy at h
  have h := h.ar .mov 0 6 rfl rfl
  tidy at h
  exact h.tested rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩

/-- A product below 2^128 cannot take the first overflow exit. -/
theorem overflow_clear {l h d k : UInt64} (hp : nat2 l h * nat2 d k < 2^128) :
    overflow l h d k = 0 := by
  unfold nat2 at hp
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm l.toNat (2^64 * k.toNat),
    Nat.mul_assoc (2^64) k.toNat l.toNat, Nat.mul_assoc (2^64) h.toNat d.toNat,
    Nat.mul_mul_mul_comm (2^64) h.toNat (2^64) k.toNat] at hp
  have hk : h.toNat * k.toNat = 0 := by omega
  have ha : highW (h.toNat*d.toNat) = 0 := by
    apply UInt64.toNat_inj.mp
    rw [highW_toNat, UInt64.toNat_zero]; omega
  have hb : highW (k.toNat*l.toNat) = 0 := by
    apply UInt64.toNat_inj.mp
    rw [highW_toNat, UInt64.toNat_zero]; omega
  have hc : ¬mid l h d k < highW (l.toNat*d.toNat) := by
    unfold mid
    rw [UInt64.lt_iff_toNat_lt]
    simp only [UInt64.toNat_add, highW_toNat, lowW_toNat]
    omega
  have hz : h = 0 ∨ k = 0 := by
    simpa only [← UInt64.toNat_inj, UInt64.toNat_zero, Nat.mul_eq_zero] using hk
  unfold overflow
  rw [bit_and, bit_or, bit_or, bit_or, bit_mask, ha, hb, decide_eq_false hc]
  rcases hz with rfl | rfl <;> simp [bit]

theorem small_clear (s : Start e sys) (x : Extra) (ht : x.cur < x.goal) (hn : x.need s < 2^64) :
    overflow s.R.r4 x.lHi x.d x.k = 0 := by
  have hd : nat2 x.d x.k = x.goal - x.cur := diff (x := x.cLo) (y := x.cHi) (u := x.tLo) (v := x.tHi) ht
  apply overflow_clear
  rw [hd]
  have h : x.liq s * (x.goal - x.cur) ≤ x.need s * Q := by
    apply (ceilDiv_le (by decide : 0 < Q)).mp
    simp only [Extra.need, deltaB, ↓reduceIte, Nat.le_refl]
  have hu := Nat.mul_lt_mul_of_pos_right hn (by decide : 0 < Q)
  exact Nat.lt_of_le_of_lt h hu

/-- The two overflow exits use tag 1. Only tag 0 lets the caller compare
the rounded distance against the available input. -/
def readyWords (s : Start e sys) (x : Extra) (w : UInt64) : Save := (467, w) :: saved s x

def Ready (s : Start e sys) (x : Extra) : Prop :=
  ∃ (R : Regs) (tag w : UInt64), (tag = 0 → w.toNat = x.need s) ∧ (x.need s < 2^64 → tag = 0) ∧
    Trail s 41465 285 { R with r2 := tag, r9 := s.R.r2, r10 := s.R.r10 }
      (fun i => (readyWords s x w).lookup i)

theorem Trail.ready {b : Nat} {R : Regs} {a : Slots} (h : Trail s 41465 b R a)
    (x : Extra) (w : UInt64) (hb : b ≤ 285)
    (h9 : R.r9 = s.R.r2) (h10 : R.r10 = s.R.r10) (hk : Known a (readyWords s x w))
    (hv : R.r2 = 0 → w.toNat = x.need s) (hf : x.need s < 2^64 → R.r2 = 0) : Ready s x := by
  refine ⟨R, R.r2, w, hv, hf, ?_⟩
  rw [← h9, ← h10]
  exact (h.save _ hk).weaken hb

theorem Trail.rounded {b : Nat} {R : Regs} {a : Slots} (h : Trail s 41461 b R a)
    (x : Extra) (w : UInt64) (hb : b ≤ 282)
    (h5 : R.r5 = 1) (h10 : R.r10 = s.R.r10) (hk : Known a (readyWords s x w))
    (hv : R.r2 = 0 → w.toNat = x.need s) (hf : x.need s < 2^64 → R.r2 = 0) : Ready s x := by
  have h := h.save _ hk
  have h := h.ld 9 (-320) 472 rfl (by decide) (by rw [h10]; rfl) rfl
  have h := h.ar .mov 6 9 rfl rfl
  have h := h.ji .ne 5 1 0 true rfl (by change evalJcc64 .ne R.r5 0 = true; rw [h5]; rfl)
  exact h.ready x w (by omega) rfl h10
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ hv hf

theorem round_nonzero (lo hi : UInt64) (R : Regs) (hz : lo ≠ 0)
    (eq : x.need s = hi.toNat + if lo = 0 then 0 else 1)
    (h : Trail s 41435 273 { R with r1 := lo, r2 := 0, r3 := hi, r5 := 1, r10 := s.R.r10 }
      (fun i => (readyWords s x hi).lookup i)) : Ready s x := by
  by_cases hm : hi = sext32To64 (-1)
  · have full : ¬x.need s < 2^64 := by rw [eq, ite_eq_right hz, hm]; decide
    have h := h.ji .eq 3 229 (-1) true rfl (show evalJcc64 .eq hi (sext32To64 (-1)) = true by simp [evalJcc64, hm])
    tidy at h
    have h := h.ai .mov 2 1 rfl rfl
    tidy at h
    have h := h.ld 9 (-320) 472 rfl (by decide) rfl rfl
    tidy at h
    have h := h.ja (-203) rfl
    tidy at h
    exact h.ready x hi (by decide) rfl rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
      (fun he => absurd he (by decide : (1 : UInt64) ≠ 0)) (fun hs => (full hs).elim)
  have h := h.ji .eq 3 229 (-1) false rfl (show evalJcc64 .eq hi (sext32To64 (-1)) = false by simp [evalJcc64, hm])
  tidy at h
  have h := h.ji .ne 1 1 0 true rfl (show evalJcc64 .ne lo 0 = true by simp [evalJcc64, hz])
  tidy at h
  have h := h.ld 1 (-360) 467 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ai .add 1 1 rfl rfl
  tidy at h
  have h := h.st 1 (-360) 467 rfl (by decide) rfl
  tidy at h
  have h := h.ja 19 rfl
  tidy at h
  refine h.rounded x (hi+1) (by decide) rfl rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (fun _ => ?_) (fun _ => rfl)
  rw [eq, ite_eq_right hz, UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
  have hh : hi.toNat ≠ 18446744073709551615 := fun e => hm (UInt64.toNat_inj.mp e)
  have := hi.toNat_lt
  omega

theorem round_low (lo hi : UInt64) (R : Regs)
    (eq : x.need s = hi.toNat + if lo = 0 then 0 else 1)
    (h : Trail s 41433 271 { R with r1 := lo, r2 := 0, r5 := 1, r10 := s.R.r10 }
      (fun i => (readyWords s x hi).lookup i)) : Ready s x := by
  by_cases hz : lo = 0
  · have h := h.ji .eq 1 2 0 true rfl (show evalJcc64 .eq lo 0 = true by simp [evalJcc64, hz])
    tidy at h
    have h := h.ji .ne 1 1 0 false rfl (show evalJcc64 .ne lo 0 = false by simp [evalJcc64, hz])
    tidy at h
    have h := h.ja 23 rfl
    tidy at h
    exact h.rounded x hi (by decide) rfl rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
      (fun _ => by rw [eq, ite_eq_left hz, Nat.add_zero]) (fun _ => rfl)
  have h := h.ji .eq 1 2 0 false rfl (show evalJcc64 .eq lo 0 = false by simp [evalJcc64, hz])
  tidy at h
  have h := h.ld 3 (-360) 467 rfl (by decide) rfl rfl
  tidy at h
  exact round_nonzero lo hi R hz eq h

theorem round_tag (lo hi flag : UInt64) (R : Regs)
    (hf : x.need s < 2^64 → flag = 0)
    (he : flag = 0 → x.need s = hi.toNat + if lo = 0 then 0 else 1)
    (h : Trail s 41429 267 { R with r1 := flag, r2 := 1, r5 := 1, r10 := s.R.r10 }
      (fun i => ((507,lo) :: readyWords s x hi).lookup i)) : Ready s x := by
  by_cases ho : flag = 0
  case neg =>
    have h := h.ji .ne 1 31 0 true rfl (show evalJcc64 .ne flag 0 = true by simp [evalJcc64, ho])
    tidy at h
    exact h.rounded x hi (by decide) rfl rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (fun he => absurd he (by decide : (1 : UInt64) ≠ 0))
      (fun hs => (ho (hf hs)).elim)
  have eq := he ho
  have h := h.ji .ne 1 31 0 false rfl (show evalJcc64 .ne flag 0 = false by simp [evalJcc64, ho])
  tidy at h
  have h := h.ai .mov 2 0 rfl rfl
  tidy at h
  have h := h.ji .eq 5 29 0 false rfl rfl
  tidy at h
  have h := h.ld 1 (-40) 507 rfl (by decide) rfl rfl
  tidy at h
  exact round_low lo hi R eq (h.save (readyWords s x hi)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩)

theorem need_eq (s : Start e sys) (x : Extra) (ht : x.cur < x.goal)
    (ho : overflow s.R.r4 x.lHi x.d x.k = 0) :
    x.need s = (mid s.R.r4 x.lHi x.d x.k).toNat +
      if lowW (s.R.r4.toNat*x.d.toNat) = 0 then 0 else 1 := by
  have hd : nat2 x.d x.k = x.goal - x.cur := diff (x := x.cLo) (y := x.cHi) (u := x.tLo) (v := x.tHi) ht
  simp only [Extra.need, deltaB, ↓reduceIte, Extra.liq, ← hd, packed ho, roundUp]

theorem round_distance (h : Tested s x) (ht : x.cur < x.goal) : Ready s x := by
  obtain ⟨R, h⟩ := h
  exact round_tag (s := s) (x := x) _ _ _ R (small_clear s x ht) (need_eq s x ht) h

/-! ## Exact-input fee deduction -/

def rate (s : Start e sys) : UInt64 := Multi3.lo32 s.R.r3
def scaledInput (s : Start e sys) : Nat := s.R.r2.toNat * (M - (rate s).toNat)
def net (s : Start e sys) : Nat := scaledInput s / M

def tagged (s : Start e sys) (x : Extra) (tag w : UInt64) : Save :=
  (460, tag) :: readyWords s x w

def scaleWords (s : Start e sys) (x : Extra) (tag w : UInt64) : Save :=
  (499, 0) :: (500, 0) :: (501, lowW (scaledInput s)) :: (502, highW (scaledInput s)) :: tagged s x tag w

/-- The sign-extension multiply at 41481 yields zero for a legal rate.
The second multiply at 41489 produces the full numerator for the fee adjustment. -/
theorem scale (hr : (rate s).toNat ≤ M) (R : Regs) (tag w : UInt64)
    (h : Trail s 41465 285 { R with r2 := tag, r9 := s.R.r2, r10 := s.R.r10 }
      (fun i => (readyWords s x w).lookup i)) :
    ∃ B : Regs, Trail s 41490 398
      { B with r6 := 1, r7 := rate s, r8 := s.R.r2, r9 := s.R.r2, r10 := s.R.r10 }
      (fun i => (scaleWords s x tag w).lookup i) := by
  have ht : evalJcc64 .gt (rate s) 1000000 = false := by
    simp only [evalJcc64, gt_iff_lt, decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt]
    exact Nat.not_lt.mpr hr
  have h := h.st 2 (-416) 460 rfl (by decide) rfl
  tidy at h
  have h := h.ar .mov 8 9 rfl rfl
  tidy at h
  have h := h.ld 7 (-392) 463 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ai .lsh 7 32 rfl rfl
  tidy at h
  have h := h.ai .rsh 7 32 rfl rfl
  tidy at h
  have h := h.ai .mov 6 1 rfl rfl
  tidy at h
  have h := h.ai .mov 2 1 rfl rfl
  tidy at h
  have h := h.ji .gt 7 1 1000000 false rfl ht
  tidy at h
  have h := h.ai .mov 2 0 rfl rfl
  tidy at h
  have h := h.ai .neg 2 0 rfl rfl
  tidy at h
  have h := h.ar .mov 1 10 rfl rfl
  tidy at h
  have h := h.ai .add 1 (-104) rfl rfl
  tidy at h
  have h := h.ai .mov 3 0 rfl rfl
  tidy at h
  have h := h.ar .mov 9 8 rfl rfl
  tidy at h
  have h := h.ar .mov 4 9 rfl rfl
  tidy at h
  have h := h.ai .mov 5 0 rfl rfl
  tidy at h
  refine Exists.elim (h.mul 499 rfl (by decide) rfl rfl) ?_
  intro B h
  dsimp only [back] at h
  have hz : nat2 (0 - sext32To64 0) (sext32To64 0) * nat2 s.R.r2 (sext32To64 0) = 0 :=
    Nat.zero_mul _
  rw [hz] at h
  have h := h.ai .mov 4 1000000 rfl rfl
  tidy at h
  have h := h.ar .sub 4 7 rfl rfl
  tidy at h
  have h := h.ar .mov 1 10 rfl rfl
  tidy at h
  have h := h.ai .add 1 (-88) rfl rfl
  tidy at h
  have h := h.ar .mov 2 9 rfl rfl
  tidy at h
  have h := h.ai .mov 3 0 rfl rfl
  tidy at h
  have h := h.ai .mov 5 0 rfl rfl
  tidy at h
  refine Exists.elim (h.mul 501 rfl (by decide) rfl rfl) ?_
  intro B h
  dsimp only [back] at h
  have he : nat2 s.R.r2 (sext32To64 0) * nat2 (sext32To64 1000000 - rate s) (sext32To64 0) =
      scaledInput s := by
    rw [show sext32To64 0 = 0 from rfl, pair0, pair0, show sext32To64 1000000 = 1000000 from rfl,
      (rateMath s.R.r2 (rate s) hr).1]
    rfl
  have eq : s.R.r3 <<< (sext32To64 32 &&& 63) >>> (sext32To64 32 &&& 63) = rate s := rfl
  rw [eq, he] at h
  exact ⟨B, h.save (scaleWords s x tag w)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩⟩

/-- At 41511 the divisor is one million. The low limb of the quotient suffices. -/
theorem divide_fee (hr : (rate s).toNat ≤ M) (B : Regs) (tag w : UInt64)
    (h : Trail s 41490 398
      { B with r6 := 1, r7 := rate s, r8 := s.R.r2, r9 := s.R.r2, r10 := s.R.r10 }
      (fun i => (scaleWords s x tag w).lookup i)) :
    ∃ A : Regs, Trail s 41520 1617
      { A with r0 := x.lHi, r1 := x.cLo, r2 := tag, r4 := x.tLo, r5 := 1, r6 := lowW (net s),
               r7 := rate s, r8 := s.R.r1, r9 := s.R.r2, r10 := s.R.r10 }
      (fun i => (tagged s x tag w).lookup i) := by
  have hb : evalJcc64 .gt (highW (scaledInput s)) 999999 = false := by
    simp only [evalJcc64, gt_iff_lt, decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt]
    exact Nat.not_lt.mpr (Nat.le_of_lt_succ (rateMath s.R.r2 (rate s) hr).2.1)
  have hz : evalJcc64 .lt (highW (scaledInput s) + 0) (highW (scaledInput s)) = false := by simp [evalJcc64]
  have h := h.ld 2 (-96) 500 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ai .mov 1 1 rfl rfl
  tidy at h
  have h := h.flag 2 1 rfl rfl
  tidy at h
  have h := h.ld 2 (-80) 502 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ld 4 (-104) 499 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ar .mov 3 2 rfl rfl
  tidy at h
  have h := h.ar .add 3 4 rfl rfl
  tidy at h
  have h := h.jr .lt 3 2 1 false rfl hz
  tidy at h
  have h := h.ai .mov 6 0 rfl rfl
  tidy at h
  have h := h.ar .or 1 6 rfl rfl
  tidy at h
  have h := h.ai .mov 2 31 rfl rfl
  tidy at h
  have h := h.ai .and 1 1 rfl rfl
  tidy at h
  have h := h.ji .ne 1 98 0 false rfl
    (by regs_norm; simp [evalJcc64, show sext32To64 0 = 0 from rfl])
  tidy at h
  have h := h.ai .mov 2 7 rfl rfl
  tidy at h
  have h := h.ji .gt 3 96 999999 false rfl (by regs_norm; rw [UInt64.add_zero]; exact hb)
  tidy at h
  have h := h.ld 2 (-88) 501 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ar .mov 1 10 rfl rfl
  tidy at h
  have h := h.ai .add 1 (-120) rfl rfl
  tidy at h
  have h := h.ai .mov 4 1000000 rfl rfl
  tidy at h
  have h := h.ai .mov 5 0 rfl rfl
  tidy at h
  refine Exists.elim (h.div 497 rfl (by decide) rfl rfl (by decide : (1000000 : Nat) ≠ 0)) ?_
  intro B h
  dsimp only [back] at h
  have hn : nat2 (lowW (scaledInput s)) (highW (scaledInput s) + 0) / nat2 (sext32To64 1000000) (sext32To64 0) = net s := by
    rw [UInt64.add_zero, show nat2 (lowW (scaledInput s)) (highW (scaledInput s)) = scaledInput s from
      (rateMath s.R.r2 (rate s) hr).2.2.1]
    rfl
  rw [hn] at h
  have h := h.ld 6 (-120) 497 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ld 4 (-352) 468 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ld 5 (-328) 471 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ld 0 (-312) 473 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ld 2 (-416) 460 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ar .mov 9 8 rfl rfl
  tidy at h
  have h := h.ld 8 (-344) 469 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ld 1 (-304) 474 rfl (by decide) rfl rfl
  tidy at h
  exact ⟨B, h.save (tagged s x tag w) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩⟩

/-! ## Guard, quotient, checked addition and spill -/

def Inside (s : Start e sys) (x : Extra) : Prop :=
  ∃ (R : Regs) (tag : UInt64), Trail s 41526 1622
    { R with r0 := x.lHi, r2 := tag, r6 := lowW (net s), r10 := s.R.r10 }
    (fun i => (saved s x).lookup i)

theorem Trail.inside {b : Nat} {R : Regs} {a : Slots} (h : Trail s 41526 b R a)
    (hb : b ≤ 1622) (h0 : R.r0 = x.lHi) (h6 : R.r6 = lowW (net s)) (h10 : R.r10 = s.R.r10)
    (hk : Known a (saved s x)) : Inside s x := by
  refine ⟨R, R.r2, ?_⟩
  rw [← h0, ← h6, ← h10]
  exact (h.save _ hk).weaken hb

theorem choose_price (h : Ready s x) (hr : (rate s).toNat ≤ M)
    (hn : net s < x.need s) : Inside s x := by
  obtain ⟨R, t, w, hw, _, h⟩ := h
  obtain ⟨B, h⟩ := scale (s := s) (x := x) hr R t w h
  obtain ⟨A, h⟩ := divide_fee (s := s) (x := x) hr B t w h
  by_cases hz : t = 0
  case neg =>
    have h := h.ji .ne 2 5 0 true rfl (show evalJcc64 .ne t 0 = true by simp [evalJcc64, hz])
    exact h.inside (by decide) rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  have hg : evalJcc64 .gt w (lowW (net s)) = true := by
    simp only [evalJcc64, gt_iff_lt, decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
    rw [show (lowW (net s)).toNat = net s from (rateMath s.R.r2 (rate s) hr).2.2.2, hw hz]
    exact hn
  have h := h.ji .ne 2 5 0 false rfl (show evalJcc64 .ne t 0 = false by simp [evalJcc64, hz])
  tidy at h
  have h := h.st 4 (-400) 462 rfl (by decide) rfl
  tidy at h
  have h := h.ld 7 (-408) 461 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ld 1 (-360) 467 rfl (by decide) rfl rfl
  tidy at h
  have h := h.jr .gt 1 6 1 true rfl hg
  tidy at h
  exact h.inside (by decide) rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩

def increment (s : Start e sys) (x : Extra) := net s * Q / x.liq s

def addWords (x : Extra) (t : UInt64) : Save :=
  [(474, x.cLo), (470, x.cHi), (468, x.tLo), (460, t), (471, 1), (473, x.lHi)]

def Adding (s : Start e sys) (x : Extra) : Prop :=
  ∃ (A : Regs) (t : UInt64), Trail s 41638 2829
    { A with r2 := lowW (increment s x), r3 := highW (increment s x), r10 := s.R.r10 }
    (fun i => (addWords x t).lookup i)

/-- At 41539 the low input limb is zero, implementing the Q64.64 scaling. -/
theorem divide_price (h : Inside s x) (hr : (rate s).toNat ≤ M) (hp : 0 < x.liq s) :
    Adding s x := by
  obtain ⟨R, t, h⟩ := h
  have h := h.ld 1 (-384) 464 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ji .eq 1 80 0 false rfl rfl
  tidy at h
  have h := h.ld 1 (-368) 466 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ar .or 1 0 rfl rfl
  tidy at h
  have h := h.ji .eq 1 100 0 false rfl (posPair (x := s.R.r4) (y := x.lHi) hp)
  tidy at h
  have h := h.st 2 (-416) 460 rfl (by decide) rfl
  tidy at h
  have h := h.ar .mov 1 10 rfl rfl
  tidy at h
  have h := h.ai .add 1 (-136) rfl rfl
  tidy at h
  have h := h.ai .mov 2 0 rfl rfl
  tidy at h
  have h := h.ar .mov 3 6 rfl rfl
  tidy at h
  have h := h.ld 7 (-376) 465 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ar .mov 4 7 rfl rfl
  tidy at h
  have h := h.ar .mov 5 0 rfl rfl
  tidy at h
  refine Exists.elim (h.div 495 rfl (by decide) rfl rfl (Nat.ne_of_gt hp)) ?_
  intro B h
  dsimp only [back] at h
  have hn : nat2 (sext32To64 0) (lowW (net s)) / nat2 s.R.r4 x.lHi = increment s x := by
    unfold increment Extra.liq
    rw [nat2, show (sext32To64 0).toNat = 0 from rfl, Nat.zero_add,
      show (lowW (net s)).toNat = net s from (rateMath s.R.r2 (rate s) hr).2.2.2,
      Nat.mul_comm]
    rfl
  rw [hn] at h
  have h := h.ld 3 (-128) 496 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ld 2 (-136) 495 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ld 1 (-328) 471 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ji .ne 1 94 0 true rfl rfl
  tidy at h
  exact ⟨{ B with r1 := 1, r6 := lowW (net s), r7 := s.R.r4, r8 := R.r8, r9 := R.r9 }, t, h.save (addWords x t) ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩⟩

/-- Registers at the join, and both copies of the new price in the step's frame. -/
def PriceAt (s : Start e sys) (q : Nat) : Prop :=
  ∃ (R : Regs) (a : Slots), Trail s 41681 2860 R a ∧ R.r10 = s.R.r10 ∧
    nat2 R.r1 R.r7 = q ∧ a 510 = some R.r1 ∧ a 511 = some R.r7 ∧ a 462 = some R.r1

theorem store_price (t : UInt64) (q : Nat) (R : Regs)
    (h : Trail s 41655 2846 R (fun i => (addWords x t).lookup i))
    (flag : R.r0 = 0) (sp : R.r10 = s.R.r10) (pair : nat2 R.r1 R.r2 = q) :
    PriceAt s q := by
  have h := h.writeEq 0 flag
  tidy at h
  have h := h.writeEq 10 sp
  tidy at h
  have h := h.ji .ne 0 1 0 false rfl rfl
  tidy at h
  have h := h.ja 11 rfl
  tidy at h
  have h := h.st 1 (-16) 510 rfl (by decide) rfl
  tidy at h
  have h := h.st 2 (-8) 511 rfl (by decide) rfl
  tidy at h
  have h := h.ai .mov 1 0 rfl rfl
  tidy at h
  have h := h.ld 2 (-416) 460 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ai .lsh 1 32 rfl rfl
  tidy at h
  have h := h.ai .rsh 1 32 rfl rfl
  tidy at h
  have h := h.ji .eq 1 1 0 true rfl rfl
  tidy at h
  have h := h.ld 7 (-8) 511 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ld 1 (-16) 510 rfl (by decide) rfl rfl
  tidy at h
  have h := h.st 1 (-400) 462 rfl (by decide) rfl
  tidy at h
  have h := h.ld 5 (-328) 471 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ld 0 (-312) 473 rfl (by decide) rfl rfl
  tidy at h
  exact ⟨_, _, h, rfl, pair, rfl, rfl, rfl⟩

theorem add_pair (t u v : UInt64) (B : Regs)
    (h : Trail s 41638 2829 { B with r2 := u, r3 := v, r10 := s.R.r10 }
      (fun i => (addWords x t).lookup i))
    (hu : x.cur + nat2 u v < 2^128) : PriceAt s (x.cur + nat2 u v) := by
  obtain ⟨pair, flag⟩ := plus (x := x.cLo) (y := x.cHi) (u := u) (v := v) hu
  have h := h.ld 4 (-304) 474 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ar .mov 1 4 rfl rfl
  tidy at h
  have h := h.ar .add 1 2 rfl rfl
  tidy at h
  have h := h.ai .mov 5 1 rfl rfl
  tidy at h
  have h := h.ai .mov 0 1 rfl rfl
  tidy at h
  have h := h.select .lt 1 4 0 rfl rfl
  tidy at h
  have h := h.ld 6 (-336) 470 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ar .mov 2 6 rfl rfl
  tidy at h
  have h := h.ar .add 2 3 rfl rfl
  tidy at h
  have h := h.ar .add 2 0 rfl rfl
  tidy at h
  have h := h.ld 4 (-352) 468 rfl (by decide) rfl rfl
  tidy at h
  have h := h.select .lt 2 6 5 rfl rfl
  tidy at h
  have h := h.selectR .eq 2 6 0 5 rfl rfl
  tidy at h
  have h := h.ai .and 0 1 rfl rfl
  tidy at h
  exact store_price (s := s) (x := x) t (x.cur + nat2 u v) _ h flag rfl pair

theorem add_price (h : Adding s x) (hs : x.cur + increment s x < 2^128) :
    PriceAt s (x.cur + increment s x) := by
  obtain ⟨B, t, h⟩ := h
  have hi : increment s x < 2^128 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hs
  have eq := (nat2_words (increment s x)).trans (Nat.mod_eq_of_lt hi)
  rw [← eq] at hs ⊢
  exact add_pair (s := s) (x := x) t _ _ B h hs

/-! ## Reference VM and the price used by the walk -/

/-- At the join the new price is in r1 (low) and r7 (high). Both words were
written at fp-16, and the low word was copied to fp-400. The surrounding
machine frames and all memory outside the four stack frames are preserved. -/
structure PricePost (p : VerifiedProgram) (sys : SyscallHandler) (st : VmState)
    (q n : Nat) (t : VmState) : Prop where
  pc : t.pc = 41681
  bound : n ≤ 2860
  cu : t.cu = st.cu - Int64.ofInt n
  frames : t.frames = st.frames
  fp : t.getReg 10 = st.getReg 10
  price : nat2 (t.getReg 1) (t.getReg 7) = q
  lo : t.mem.loadWithCfg p.cfg .b8 (t.getReg 10 - 16) = some (t.getReg 1)
  hi : t.mem.loadWithCfg p.cfg .b8 (t.getReg 10 - 8) = some (t.getReg 7)
  copy : t.mem.loadWithCfg p.cfg .b8 (t.getReg 10 - 400) = some (t.getReg 1)
  frame : Frame (vm p sys) 3 0 (st.getReg 10) 0 st.mem t.mem

theorem PriceAt.runs {q : Nat} (h : PriceAt s q) (hpc : s.st.pc = 41292)
    (hr : s.st.regs = s.R.arr) (hb : Budget s.st 2860) :
    Runs e.prog sys s.st (PricePost e.prog sys s.st q) := by
  obtain ⟨R, a, ⟨n, m, hn, go, frame, words⟩, sp, pair, lo, hi, cp⟩ := h
  have he : St s.st 41292 0 s.R s.st.mem = s.st := by
    unfold St
    rw [← hpc, ← hr]
    simp
  have run := go 0 2860 hb (by omega)
  rw [he, Nat.zero_add] at run
  have hfp : s.st.getReg 10 = s.R.r10 := by rw [VmState.getReg, hr]; rfl
  refine ⟨n, St s.st 41681 n R m, run, rfl, hn, rfl, rfl, sp.trans hfp.symm, pair, ?_, ?_, ?_, ?_⟩
  · change m.loadWithCfg _ .b8 (R.r10 - 16) = some R.r1
    have hv := words _ _ (by decide : 510 < 512) lo
    rw [Trail.addr] at hv
    rw [sp, UInt64.sub_eq_add_neg]
    exact hv
  · change m.loadWithCfg _ .b8 (R.r10 - 8) = some R.r7
    have hv := words _ _ (by decide : 511 < 512) hi
    rw [Trail.addr] at hv
    rw [sp, UInt64.sub_eq_add_neg]
    exact hv
  · change m.loadWithCfg _ .b8 (R.r10 - 400) = some R.r1
    have hv := words _ _ (by decide : 462 < 512) cp
    rw [Trail.addr] at hv
    rw [sp, UInt64.sub_eq_add_neg]
    exact hv
  · rw [hfp]; exact frame

/-- Directly from the step's ABI. The strict price guard implies both that the
distance exceeds net input and that the checked addition fits in 128 bits.
There is no restriction to single-word liquidity, prices or differences. -/
theorem deployed_nextB (hin : Entry s x) (hpc : s.st.pc = 41292) (hr : s.st.regs = s.R.arr)
    (hb : Budget s.st 2860) (hfee : (rate s).toNat ≤ M) (hp : 0 < x.liq s)
    (hq : nextB (x.liq s) x.cur (net s) < x.goal) :
    Runs e.prog sys s.st (PricePost e.prog sys s.st (nextB (x.liq s) x.cur (net s))) := by
  have ht : x.cur < x.goal := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hq
  have hn : net s < x.need s :=
    (boundaryB (L := x.liq s) (cur := x.cur) (amt := net s) (t := x.goal) hp).mp hq
  have hs : x.cur + increment s x < 2^128 := Nat.lt_trans hq (nat2_lt x.tLo x.tHi)
  have h := round_distance (test_distance hin hp ht) ht
  have price := add_price (divide_price (choose_price h hfee hn) hfee hp) hs
  exact price.runs hpc hr hb

/-- Pool and argument values at the step boundary. The caller supplies the
nearer of the initialized tick and the price limit, and the effective fee
rate for this step. -/
structure Matches (s : Start e sys) (x : Extra) (c : Cfg) (p : Pool) (a : Args) : Prop where
  entry : Entry s x
  direction : a.aToB = false
  liquidity : x.liq s = p.liq.toNat
  current : x.cur = p.sqrtP.toNat
  goal : x.goal = target c p false a.limit
  amount : s.R.r2.toNat = a.amount
  fee : (rate s).toNat = c.feeRate

/-- For exact input of B strictly inside the target, the deployed prefix
computes precisely the price passed to `advance` by the first step of `walk`. -/
theorem deployed_stepPrice {c : Cfg} {p : Pool} {a : Args} (hm : Matches s x c p a)
    (hpc : s.st.pc = 41292) (hr : s.st.regs = s.R.arr) (hb : Budget s.st 2860)
    (hf : c.feeRate ≤ M) (hp : 0 < p.liq.toNat)
    (hq : nextB p.liq.toNat p.sqrtP.toNat (c.net' a.amount) < target c p false a.limit) :
    Runs e.prog sys s.st
      (PricePost e.prog sys s.st (stepPrice c p a.aToB a.limit a.amount)) := by
  have hn : net s = c.net' a.amount := by unfold net scaledInput; rw [hm.amount, hm.fee]; rfl
  have hi : nextB (x.liq s) x.cur (net s) < x.goal := by
    rw [hm.liquidity, hm.current, hn, hm.goal]; exact hq
  have run := deployed_nextB hm.entry hpc hr hb (hm.fee.symm ▸ hf) (hm.liquidity.symm ▸ hp) hi
  have hneed := (boundaryB (cur := p.sqrtP.toNat) (amt := c.net' a.amount)
    (t := target c p false a.limit) hp).mp hq
  rw [hm.liquidity, hm.current, hn] at run
  simp only [stepPrice, hm.direction, Bool.false_eq_true, ↓reduceIte, Nat.not_le.mpr hneed]
  exact run

/-- The register pair the program leaves at the join is the price operand of
the model: `finish` of it is the kernel's answer, and it is the answer of the
whole walk. Both equations are about the machine `t`: they are not facts of
the model alone, and need not hold of another pair in r1 and r7. The remaining
instructions for token deltas and settlement, the caller, crossings and the
opposite direction are outside this certificate. -/
theorem kernel_price {c : Cfg} {p : Pool} {a : Args} (hm : Matches s x c p a)
    (hpc : s.st.pc = 41292) (hr : s.st.regs = s.R.arr) (hb : Budget s.st 2860)
    (hf : c.feeRate ≤ M) (hp : 0 < p.liq.toNat) (ha : a.amount ≠ 0)
    (hl : ¬(a.limit < c.minP ∨ c.maxP < a.limit ∨ a.limit = 0))
    (hq : nextB p.liq.toNat p.sqrtP.toNat (c.net' a.amount) < target c p false a.limit) :
    Runs e.prog sys s.st fun n t =>
      PricePost e.prog sys s.st (stepPrice c p a.aToB a.limit a.amount) n t ∧
      kernel c p a = Trjitt.PoolFissionClmm.finish c p a (nat2 (t.getReg 1) (t.getReg 7)) false ∧
      answer (swap c p a) = Trjitt.PoolFissionClmm.finish c p a (nat2 (t.getReg 1) (t.getReg 7)) false := by
  obtain ⟨n, t, run, post⟩ := deployed_stepPrice hm hpc hr hb hf hp hq
  have hneed := (boundaryB (cur := p.sqrtP.toNat) (amt := c.net' a.amount)
    (t := target c p false a.limit) hp).mp hq
  have pair := post.price
  simp only [stepPrice, hm.direction, Bool.false_eq_true, ↓reduceIte, Nat.not_le.mpr hneed] at pair
  have hlt : nextB p.liq.toNat p.sqrtP.toNat (c.net' a.amount) < c.boundary p false ∧
      nextB p.liq.toNat p.sqrtP.toNat (c.net' a.amount) < a.limit := by
    simp only [target, Bool.false_eq_true, ↓reduceIte] at hq
    omega
  have hcur : p.sqrtP.toNat < a.limit := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt.2
  have he : kernel c p a = Trjitt.PoolFissionClmm.finish c p a (nat2 (t.getReg 1) (t.getReg 7)) false := by
    rw [pair]
    simp only [kernel, ha, hl, behind, hm.direction, Bool.false_eq_true, ↓reduceIte,
      Nat.not_lt.mpr (Nat.le_of_lt hcur), decide_false, Nat.ne_of_lt hcur, Nat.ne_of_gt hp,
      or_self, hlt, true_and]
  exact ⟨n, t, run, post, he,
    (kernel_sound c p a (by rw [he]; exact finish_ne_fallback c p a _ false)).symm.trans he⟩

/-! ## The other arm of the price join

When the input covers the distance, 41525 jumps directly to 41681. The
downstream code consumes the low limb at fp-400 and the high limb in r7 on
both arms. r1 is still the required token amount on the direct jump. -/

structure JoinPost (p : VerifiedProgram) (sys : SyscallHandler) (st : VmState)
    (q n : Nat) (t : VmState) : Prop where
  pc : t.pc = 41681
  bound : n ≤ 2860
  cu : t.cu = st.cu - Int64.ofInt n
  frames : t.frames = st.frames
  fp : t.getReg 10 = st.getReg 10
  price : ∃ lo, t.mem.loadWithCfg p.cfg .b8 (t.getReg 10 - 400) = some lo ∧
    nat2 lo (t.getReg 7) = q
  frame : Frame (vm p sys) 3 0 (st.getReg 10) 0 st.mem t.mem

theorem PricePost.join {p : VerifiedProgram} {st t : VmState} {q n : Nat}
    (h : PricePost p sys st q n t) : JoinPost p sys st q n t :=
  ⟨h.pc, h.bound, h.cu, h.frames, h.fp, ⟨_, h.copy, h.price⟩, h.frame⟩

theorem target_path (h : Ready s x) (hr : (rate s).toNat ≤ M) (hn : x.need s ≤ net s) :
    ∃ (R : Regs) (a : Slots), Trail s 41681 1623 R a ∧ R.r10 = s.R.r10 ∧
      R.r7 = x.tHi ∧ a 462 = some x.tLo ∧ R.r1.toNat = x.need s := by
  obtain ⟨R, t, w, hw, hf, h⟩ := h
  have en : (lowW (net s)).toNat = net s := (rateMath s.R.r2 (rate s) hr).2.2.2
  have hn' := (lowW (net s)).toNat_lt
  rw [en] at hn'
  have hz := hf (Nat.lt_of_le_of_lt hn hn')
  have hg : evalJcc64 .gt w (lowW (net s)) = false := by
    simp only [evalJcc64, gt_iff_lt, decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt]
    rw [en, hw hz]; exact Nat.not_lt.mpr hn
  obtain ⟨B, h⟩ := scale (s := s) (x := x) hr R t w h
  obtain ⟨A, h⟩ := divide_fee (s := s) (x := x) hr B t w h
  have h := h.ji .ne 2 5 0 false rfl (show evalJcc64 .ne t 0 = false by simp [evalJcc64, hz])
  tidy at h
  have h := h.st 4 (-400) 462 rfl (by decide) rfl
  tidy at h
  have h := h.ld 7 (-408) 461 rfl (by decide) rfl rfl
  tidy at h
  have h := h.ld 1 (-360) 467 rfl (by decide) rfl rfl
  tidy at h
  have h := h.jr .gt 1 6 1 false rfl hg
  tidy at h
  have h := h.ja 155 rfl
  exact ⟨_, _, h, rfl, rfl, rfl, hw hz⟩

/-- On the target arm the deployed r1 also agrees with the rounded-up B input. -/
theorem deployed_target (hin : Entry s x) (hpc : s.st.pc = 41292) (hr : s.st.regs = s.R.arr)
    (hb : Budget s.st 2860) (hfee : (rate s).toNat ≤ M) (hp : 0 < x.liq s)
    (ht : x.cur < x.goal) (hn : x.need s ≤ net s) :
    Runs e.prog sys s.st fun n t =>
      JoinPost e.prog sys s.st x.goal n t ∧ (t.getReg 1).toNat = x.need s := by
  have h := round_distance (test_distance hin hp ht) ht
  obtain ⟨R, a, ⟨n, m, bn, go, frame, words⟩, sp, hi, lo, amt⟩ := target_path h hfee hn
  have he : St s.st 41292 0 s.R s.st.mem = s.st := by
    unfold St
    rw [← hpc, ← hr]
    simp
  have run := go 0 2860 hb (by omega)
  rw [he, Nat.zero_add] at run
  have hfp : s.st.getReg 10 = s.R.r10 := by rw [VmState.getReg, hr]; rfl
  refine ⟨n, St s.st 41681 n R m, run,
    ⟨rfl, by omega, rfl, rfl, sp.trans hfp.symm, ⟨x.tLo, ?_, ?_⟩, ?_⟩, amt⟩
  · change m.loadWithCfg _ .b8 (R.r10 - 400) = some x.tLo
    have hv := words _ _ (by decide : 462 < 512) lo
    rw [Trail.addr] at hv
    rw [sp, UInt64.sub_eq_add_neg]
    exact hv
  · change nat2 x.tLo R.r7 = _
    rw [hi]; rfl
  · rw [hfp]; exact frame

/-- **Both price arms** from the deployed exact-input B step's entry. The
target can be the price limit or the next tick. Reaching a tick here says
nothing about the subsequent crossing code. -/
theorem deployed_price_join {c : Cfg} {p : Pool} {a : Args} (hm : Matches s x c p a)
    (hpc : s.st.pc = 41292) (hr : s.st.regs = s.R.arr) (hb : Budget s.st 2860)
    (hf : c.feeRate ≤ M) (hp : 0 < p.liq.toNat)
    (ht : p.sqrtP.toNat < target c p false a.limit) :
    Runs e.prog sys s.st
      (JoinPost e.prog sys s.st (stepPrice c p a.aToB a.limit a.amount)) := by
  by_cases hq : nextB p.liq.toNat p.sqrtP.toNat (c.net' a.amount) < target c p false a.limit
  · obtain ⟨n, t, run, post⟩ := deployed_stepPrice hm hpc hr hb hf hp hq
    exact ⟨n, t, run, post.join⟩
  have hneed := Nat.le_of_not_lt (mt (boundaryB (cur := p.sqrtP.toNat) (amt := c.net' a.amount)
    (t := target c p false a.limit) hp).mpr hq)
  have hn : x.need s ≤ net s := by
    unfold Extra.need net scaledInput
    rw [hm.current, hm.liquidity, hm.goal, hm.amount, hm.fee]
    exact hneed
  have hu : x.cur < x.goal := by rw [hm.current, hm.goal]; exact ht
  obtain ⟨n, t, run, post, _⟩ := deployed_target hm.entry hpc hr hb (hm.fee.symm ▸ hf)
    (hm.liquidity.symm ▸ hp) hu hn
  rw [hm.goal] at post
  simp only [stepPrice, hm.direction, Bool.false_eq_true, ↓reduceIte, hneed]
  exact ⟨n, t, run, post⟩

/-- A price limit strictly before the next tick. In the partial-fill case
the step's stack word and r7 give the limit to `finish`, whose result is the
kernel's answer and the answer of the whole walk: both about the word the
program stored and its r7. The output amount and settlement still come from
the model. -/
theorem kernel_limit {c : Cfg} {p : Pool} {a : Args} (hm : Matches s x c p a)
    (hpc : s.st.pc = 41292) (hr : s.st.regs = s.R.arr) (hb : Budget s.st 2860)
    (hf : c.feeRate ≤ M) (hp : 0 < p.liq.toNat) (ha : a.amount ≠ 0)
    (hl : ¬(a.limit < c.minP ∨ c.maxP < a.limit ∨ a.limit = 0))
    (hcur : p.sqrtP.toNat < a.limit) (ht : a.limit < c.boundary p false)
    (hq : a.limit ≤ nextB p.liq.toNat p.sqrtP.toNat (c.net' a.amount)) :
    Runs e.prog sys s.st fun n t =>
      JoinPost e.prog sys s.st a.limit n t ∧
      (t.getReg 1).toNat = stepIn p false a.limit ∧
      ∃ lo, t.mem.loadWithCfg e.prog.cfg .b8 (t.getReg 10 - 400) = some lo ∧
        kernel c p a = Trjitt.PoolFissionClmm.finish c p a (nat2 lo (t.getReg 7)) true ∧
        answer (swap c p a) = Trjitt.PoolFissionClmm.finish c p a (nat2 lo (t.getReg 7)) true := by
  have hgoal : x.goal = a.limit := by
    rw [hm.goal]
    simp only [target, Bool.false_eq_true, ↓reduceIte, Nat.min_eq_right (Nat.le_of_lt ht)]
  have en : x.need s = stepIn p false a.limit := by
    simp only [Extra.need, hm.liquidity, hm.current, hgoal, stepIn, Bool.false_eq_true, ↓reduceIte]
  have hn : x.need s ≤ net s := by
    have hneed := Nat.le_of_not_lt (mt (boundaryB (cur := p.sqrtP.toNat) (amt := c.net' a.amount)
      (t := a.limit) hp).mpr (Nat.not_lt.mpr hq))
    simp only [Extra.need, hm.liquidity, hm.current, hgoal, net, scaledInput, hm.amount, hm.fee]
    exact hneed
  have hu : x.cur < x.goal := by rw [hm.current, hgoal]; exact hcur
  obtain ⟨n, t, run, post, amt⟩ := deployed_target hm.entry hpc hr hb (hm.fee.symm ▸ hf)
    (hm.liquidity.symm ▸ hp) hu hn
  rw [hgoal] at post
  obtain ⟨lo, load, eq⟩ := post.price
  have he : kernel c p a = Trjitt.PoolFissionClmm.finish c p a (nat2 lo (t.getReg 7)) true := by
    rw [eq]
    simp only [kernel, ha, hl, behind, hm.direction, Bool.false_eq_true, ↓reduceIte,
      Nat.not_lt.mpr (Nat.le_of_lt hcur), decide_false, Nat.ne_of_lt hcur, Nat.ne_of_gt hp,
      or_self, Nat.not_lt.mpr hq, and_false, ht]
  exact ⟨n, t, run, post, amt.trans en, lo, load, he,
    (kernel_sound c p a (by rw [he]; exact finish_ne_fallback c p a _ true)).symm.trans he⟩

#trjitt_verify_axioms certify
#trjitt_verify_axioms code_of_check
#trjitt_verify_axioms deployed_nextB
#trjitt_verify_axioms deployed_stepPrice
#trjitt_verify_axioms kernel_price
#trjitt_verify_axioms deployed_target
#trjitt_verify_axioms deployed_price_join
#trjitt_verify_axioms kernel_limit

end Trjitt.Decompile.ClmmBytecodeCert
