import Trjitt.Backend.X64StoreFaultKit
import Trjitt.Backend.X64LazyWidthSteps
import Trjitt.Backend.X64LazyLinkProofs

/-!
# The 32-byte compare of `pubkeyEqBranch` on x86-64

`emitSsePubkey` compares two 32-byte windows with SSE2: four unaligned 16-byte loads, two byte
compares, one `PAND`, `PMOVMSKB` and a 16-bit compare of the mask with `FFFFh`. `RAX` is saved in
`xmm4` around the mask. `ssePubkey_run` is the whole sequence: afterwards `ZF` says whether the two
windows hold the same bytes, and memory, every general register, `xmm5..xmm15` and the upper bits
are as before.
-/

namespace Trjitt.Backend.X64SsePubkey

open ZellicX86 ZellicX86.Decode
open Trjitt.Sbpf Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64StoreFault (Is St)
open Trjitt.Backend.X64HostOracle (rd64)
open Trjitt.Backend.X64Lazy (prefixes_66_opc)

/-! ## Bytes and decoding -/

/-- `MOVUPS xmm, [base + disp]` for `xmm0..xmm7` and a base below `r8`. -/
def movupsRm (x : Fin 8) (base : X64Reg) (disp : Int32) : List Byte :=
  [0x0F#8, 0x10#8] ++ encodeMemRM x.val base disp

attribute [local trjitt_x86_decode_simp] ZellicX86.Decode.sse

theorem decode_movupsRm (feat : Features) (fetch : Nat → Option Byte) (x : Fin 8) (base : X64Reg)
    (disp : Int32) (hb : base.val < 8) (hf : FetchMatches fetch (movupsRm x base disp)) :
    Decode.decode feat fetch =
      .ok ⟨.sse .movups, 32, [.xmm x.val,
        .mem ⟨none, some base.val, none, 1, Decode.sext 32 64 disp.toUInt32.toNat, false, false, 128⟩],
        (movupsRm x base disp).length, none, false, none, false, 0⟩ := by
  have hlen := encodeMemRM_len_le x.val base disp
  have hmlen : (movupsRm x base disp).length = 2 + (encodeMemRM x.val base disp).length := by
    simp [movupsRm]; omega
  have hb0 := hf 0 (by omega)
  have hb1 := hf 1 (by omega)
  simp only [movupsRm, List.cons_append, List.nil_append, List.getElem_cons_zero,
    List.getElem_cons_succ] at hb0 hb1
  have hrm_f : ∀ i (hi : i < (encodeMemRM x.val base disp).length),
      fetch (2 + i) = some (encodeMemRM x.val base disp)[i] := by
    intro i hi
    have h2 := hf (i + 2) (by omega)
    simpa [movupsRm, Nat.add_comm] using h2
  have hb2 := hrm_f 0 (by omega)
  have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
  have ⟨hrm, hreg⟩ := decodeRM_encodeMemRM fetch {} 2 x.val base disp rfl rfl (by simp [Pfx.x])
    (by simp [Pfx.b, hb]) (by omega) hrm_f
  have hx := x.isLt
  trjitt_x86_decode
  simp [hreg, hmlen, Nat.mod_eq_of_lt hx]

/-- The seven fixed instructions, by their bytes. -/
def pcmpeqb01 : List Byte := [0x66#8, 0x0F#8, 0x74#8, 0xC1#8]
def pcmpeqb23 : List Byte := [0x66#8, 0x0F#8, 0x74#8, 0xD3#8]
def pand02 : List Byte := [0x66#8, 0x0F#8, 0xDB#8, 0xC2#8]
def pmovmskb0 : List Byte := [0x66#8, 0x0F#8, 0xD7#8, 0xC0#8]
def cmpAxM1 : List Byte := [0x66#8, 0x83#8, 0xF8#8, 0xFF#8]

theorem fetch4 {fetch : Nat → Option Byte} {b0 b1 b2 b3 : Byte}
    (hf : FetchMatches fetch [b0, b1, b2, b3]) :
    fetch 0 = some b0 ∧ fetch 1 = some b1 ∧ fetch 2 = some b2 ∧ fetch 3 = some b3 :=
  ⟨hf 0 (by simp), hf 1 (by simp), hf 2 (by simp), hf 3 (by simp)⟩

theorem decode_pcmpeqb01 (feat : Features) (fetch : Nat → Option Byte)
    (hf : FetchMatches fetch pcmpeqb01) : Decode.decode feat fetch =
      .ok ⟨.sse .pcmpeqb, 16, [.xmm 0, .xmm 1], 4, none, false, none, false, 0⟩ := by
  obtain ⟨hb0, hb1, hb2, hb3⟩ := fetch4 hf
  have hp := prefixes_66_opc fetch _ hb0 hb1 (by decide)
  trjitt_x86_decode

theorem decode_pcmpeqb23 (feat : Features) (fetch : Nat → Option Byte)
    (hf : FetchMatches fetch pcmpeqb23) : Decode.decode feat fetch =
      .ok ⟨.sse .pcmpeqb, 16, [.xmm 2, .xmm 3], 4, none, false, none, false, 0⟩ := by
  obtain ⟨hb0, hb1, hb2, hb3⟩ := fetch4 hf
  have hp := prefixes_66_opc fetch _ hb0 hb1 (by decide)
  trjitt_x86_decode

theorem decode_pand02 (feat : Features) (fetch : Nat → Option Byte)
    (hf : FetchMatches fetch pand02) : Decode.decode feat fetch =
      .ok ⟨.sse .pand, 16, [.xmm 0, .xmm 2], 4, none, false, none, false, 0⟩ := by
  obtain ⟨hb0, hb1, hb2, hb3⟩ := fetch4 hf
  have hp := prefixes_66_opc fetch _ hb0 hb1 (by decide)
  trjitt_x86_decode

theorem decode_pmovmskb0 (feat : Features) (fetch : Nat → Option Byte)
    (hf : FetchMatches fetch pmovmskb0) : Decode.decode feat fetch =
      .ok ⟨.sse .pmovmskb, 16, [.reg ⟨32, 0, false⟩, .xmm 0], 4, none, false, none, false, 0⟩ := by
  obtain ⟨hb0, hb1, hb2, hb3⟩ := fetch4 hf
  have hp := prefixes_66_opc fetch _ hb0 hb1 (by decide)
  trjitt_x86_decode

theorem decode_cmpAxM1 (feat : Features) (fetch : Nat → Option Byte)
    (hf : FetchMatches fetch cmpAxM1) : Decode.decode feat fetch =
      .ok ⟨.cmp, 16, [.reg ⟨16, 0, false⟩, .imm 16 0xFFFF], 4, none, false, none, false, 0⟩ := by
  obtain ⟨hb0, hb1, hb2, hb3⟩ := fetch4 hf
  have hp := prefixes_66_opc fetch _ hb0 hb1 (by decide)
  trjitt_x86_decode

/-! ## One instruction at a time -/

/-- `XMMx` as 128 bits. -/
def getX (vec : VecRegs) (x : Nat) : BitVec 128 := (vec.zmm (xmmOf x)).setWidth 128

/-- A legacy-SSE write of `XMMx`: bits 511..128 keep their value. -/
def setX (vec : VecRegs) (x : Nat) (v : BitVec 128) : VecRegs :=
  { vec with zmm := withZmm vec.zmm (xmmOf x) ((vec.zmm (xmmOf x)).extractLsb' 128 384 ++ v) }

theorem getX_setX_self (vec : VecRegs) (x : Nat) (v : BitVec 128) : getX (setX vec x v) x = v := by
  simp only [getX, setX, withZmm, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  simp [hi]

theorem getX_setX_ne (vec : VecRegs) {x y : Nat} (h : xmmOf y ≠ xmmOf x) (v : BitVec 128) :
    getX (setX vec x v) y = getX vec y := by
  simp [getX, setX, withZmm, h]

theorem setX_zmm_ne (vec : VecRegs) {x : Nat} {n : Fin 32} (h : n ≠ xmmOf x) (v : BitVec 128) :
    (setX vec x v).zmm n = vec.zmm n := by simp [setX, withZmm, h]

attribute [local trjitt_x86_simp] ZellicX86.execSse ZellicX86.Sem.movups ZellicX86.moveBits
  ZellicX86.Sem.pcmpeqb ZellicX86.Sem.pand ZellicX86.Sem.pmovmskb ZellicX86.packedOp
  ZellicX86.packed ZellicX86.aligned16 ZellicX86.Prog.readZmm ZellicX86.Prog.writeZmm

theorem sub_beq_zero {w : Nat} (x y : BitVec w) : (x - y == 0#w) = (x == y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  refine ⟨fun h => ?_, fun h => by rw [h, BitVec.sub_self]⟩
  have h2 := congrArg (· + y) h
  simpa [BitVec.sub_add_cancel] using h2

section Steps

variable {prof : Profile} {pk : BitVec 32} {df : Bool} {s : State} {r : Addr} {g : Gprs}
  {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}

/-- The 16 bytes at `a`, little-endian. -/
def rd128 (mem : ZellicX86.Memory) (a : Addr) : BitVec 128 := ofBytesLE 128 (readBytes mem a 16)

theorem step_movups (h : Is pk df s ⟨r, g, mem, vec, cf, zf⟩) (x : Fin 8) (base : X64Reg)
    (disp : Int32) (sp : HostSpan) (off : Nat) (hb : base.val < 8)
    (hc : BytesAt prof.feat s r (movupsRm x base disp)) (hperm : X86SpanPerm prof.feat s sp .read)
    (hin : off + 16 ≤ sp.len) (hea : g.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off) :
    ExecSteps prof 1 s (fun s' => Is pk df s' ⟨r.add (movupsRm x base disp).length, g, mem,
      setX vec x.val (rd128 mem (Addr.add sp.base off)), cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_movupsRm prof.feat f x base disp hb) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, execSse, Sem.movups, moveBits, readOp, memRef, effOffset, Prog.read]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) = Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (128 / 8 : Nat) = 16 by decide,
      X64Lazy.x86_checkAccess_rip_rf_link prof.feat s sp .read _ off 16 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨by rw [← hrip], rfl, rfl, ?_, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  simp [setX, rd128]

/-- `d := f d s` on two vector registers. -/
theorem step_pcmpeqb01 (h : Is pk df s ⟨r, g, mem, vec, cf, zf⟩)
    (hc : BytesAt prof.feat s r pcmpeqb01) :
    ExecSteps prof 1 s (fun s' => Is pk df s' ⟨r.add 4, g, mem, setX vec 0 (ofBytes fun j =>
      if lane 8 (getX vec 0) j = lane 8 (getX vec 1) j then BitVec.allOnes 8 else 0), cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_pcmpeqb01 prof.feat f) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨by rw [← hrip], rfl, rfl, ?_, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  simp [setX, getX]
  try rfl

theorem step_pcmpeqb23 (h : Is pk df s ⟨r, g, mem, vec, cf, zf⟩)
    (hc : BytesAt prof.feat s r pcmpeqb23) :
    ExecSteps prof 1 s (fun s' => Is pk df s' ⟨r.add 4, g, mem, setX vec 2 (ofBytes fun j =>
      if lane 8 (getX vec 2) j = lane 8 (getX vec 3) j then BitVec.allOnes 8 else 0), cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_pcmpeqb23 prof.feat f) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨by rw [← hrip], rfl, rfl, ?_, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  simp [setX, getX]
  try rfl

theorem step_pand02 (h : Is pk df s ⟨r, g, mem, vec, cf, zf⟩)
    (hc : BytesAt prof.feat s r pand02) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨r.add 4, g, mem, setX vec 0 (getX vec 0 &&& getX vec 2), cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_pand02 prof.feat f) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨by rw [← hrip], rfl, rfl, ?_, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  simp [setX, getX]
  try rfl

/-- Bit `j` is the top bit of byte `j`. -/
def byteMask (v : BitVec 128) : BitVec 32 := (List.range 16).foldl
  (fun m j => m ||| ((BitVec.ofBool (lane 8 v j).msb).setWidth 32 <<< j)) (0 : BitVec 32)

theorem step_pmovmskb0 (h : Is pk df s ⟨r, g, mem, vec, cf, zf⟩)
    (hc : BytesAt prof.feat s r pmovmskb0) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨r.add 4, g.set rax ((byteMask (getX vec 0)).setWidth 64), mem, vec, cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_pmovmskb0 prof.feat f) ?_
  trjitt_x86_req
  exact ⟨_, rfl, ⟨by rw [← hrip], rfl, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩

theorem step_cmpAxM1 (h : Is pk df s ⟨r, g, mem, vec, cf, zf⟩)
    (hc : BytesAt prof.feat s r cmpAxM1) :
    ExecSteps prof 1 s (fun s' => ∃ cf', Is pk df s'
      ⟨r.add 4, g, mem, vec, cf', (g.get rax).setWidth 16 == 0xFFFF#16⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_cmpAxM1 prof.feat f) ?_
  trjitt_x86_req
  refine ⟨_, rfl, _, ⟨by rw [← hrip], rfl, rfl, rfl, rfl, ?_, htf, hac, rfl, rfl, hss⟩⟩
  simp [Rflags.arith]
  exact sub_beq_zero _ _

end Steps

/-! ## What the mask says -/

theorem byteMask_bit (v : BitVec 128) {i : Nat} (hi : i < 16) :
    (byteMask v).getLsbD i = v.getLsbD (8 * i + 7) := by
  have h : ∀ i : Fin 16, (byteMask v).getLsbD i.val = v.getLsbD (8 * i.val + 7) := by
    intro i
    simp only [byteMask, List.range, List.range.loop, List.foldl]
    match i with
    | ⟨n + 16, h⟩ => exact absurd h (by omega)
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩
    | ⟨10, _⟩ | ⟨11, _⟩ | ⟨12, _⟩ | ⟨13, _⟩ | ⟨14, _⟩ | ⟨15, _⟩ =>
      simp [lane, BitVec.msb_eq_getLsbD_last]
  exact h ⟨i, hi⟩

theorem ofBytes_bit (f : Nat → BitVec 8) {j : Nat} (hj : j < 16) :
    (ofBytes f).getLsbD (8 * j + 7) = (f j).getLsbD 7 := by
  have h : ∀ i : Fin 16, (ofBytes f).getLsbD (8 * i.val + 7) = (f i.val).getLsbD 7 := by
    intro i
    simp only [ofBytes]
    match i with
    | ⟨n + 16, h⟩ => exact absurd h (by omega)
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩
    | ⟨10, _⟩ | ⟨11, _⟩ | ⟨12, _⟩ | ⟨13, _⟩ | ⟨14, _⟩ | ⟨15, _⟩ =>
      simp only [BitVec.getLsbD_append]
      rfl
  exact h ⟨j, hj⟩

theorem lanes_eq {a b : BitVec 128} (h : ∀ j, j < 16 → lane 8 a j = lane 8 b j) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 := congrArg (·.getLsbD (i % 8)) (h (i / 8) (by omega))
  have h2 : i % 8 < 8 := Nat.mod_lt _ (by decide)
  simpa [lane, BitVec.getLsbD_extractLsb', h2, Nat.div_add_mod] using h1

/-- The byte compare of `PCMPEQB`. -/
def eqBytes (a b : BitVec 128) : BitVec 128 :=
  ofBytes fun j => if lane 8 a j = lane 8 b j then BitVec.allOnes 8 else 0

theorem eqBytes_bit (a b : BitVec 128) {j : Nat} (hj : j < 16) :
    (eqBytes a b).getLsbD (8 * j + 7) = decide (lane 8 a j = lane 8 b j) := by
  rw [eqBytes, ofBytes_bit _ hj]
  by_cases h : lane 8 a j = lane 8 b j <;> simp [h]

/-- The mask of two byte compares is all ones exactly when both pairs are equal. -/
theorem mask_eq (a b c d : BitVec 128) :
    ((byteMask (eqBytes a b &&& eqBytes c d)).setWidth 16 == 0xFFFF#16) = ((a == b) && (c == d)) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
  have hbit : ∀ i, i < 16 → ((byteMask (eqBytes a b &&& eqBytes c d)).setWidth 16).getLsbD i =
      (decide (lane 8 a i = lane 8 b i) && decide (lane 8 c i = lane 8 d i)) := fun i hi => by
    rw [BitVec.getLsbD_setWidth, byteMask_bit _ hi, BitVec.getLsbD_and, eqBytes_bit _ _ hi,
      eqBytes_bit _ _ hi]
    simp [hi]
  constructor
  · intro h
    have h1 : ∀ i, i < 16 → lane 8 a i = lane 8 b i ∧ lane 8 c i = lane 8 d i := fun i hi => by
      have h2 := hbit i hi
      rw [h] at h2
      have h3 : (0xFFFF#16).getLsbD i = true := by
        have : ∀ i : Fin 16, (0xFFFF#16).getLsbD i.val = true := by decide
        exact this ⟨i, hi⟩
      rw [h3] at h2
      simpa using h2.symm
    exact ⟨lanes_eq fun j hj => (h1 j hj).1, lanes_eq fun j hj => (h1 j hj).2⟩
  · rintro ⟨rfl, rfl⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [hbit i hi]
    have : ∀ i : Fin 16, (0xFFFF#16).getLsbD i.val = true := by decide
    simp [this ⟨i, hi⟩]

/-- 16 bytes are equal exactly when both 8-byte halves are. -/
theorem rd128_beq (m : ZellicX86.Memory) (a b : Addr) : (rd128 m a == rd128 m b) =
    ((rd64 m a == rd64 m b) && (rd64 m (a.add 8) == rd64 m (b.add 8))) := by
  have byte : ∀ (p : Addr) (i j : Nat), i < 16 → j < 8 →
      (rd128 m p).getLsbD (8 * i + j) = (m.readByte (p.add i)).getLsbD j := fun p i j hi hj => by
    rw [rd128, zellicX86_ofBytesLE_getLsbD 128 _ _ (by omega)]
    have h1 : (8 * i + j) / 8 = i := by omega
    have h2 : (8 * i + j) % 8 = j := by omega
    simp [readBytes, byteAddrs, h1, h2, hi]
  have half : ∀ (p : Addr) (i j : Nat), i < 8 → j < 8 →
      (rd64 m p).getLsbD (8 * i + j) = (m.readByte (p.add i)).getLsbD j := fun p i j hi hj => by
    rw [rd64, zellicX86_ofBytesLE_getLsbD 64 _ _ (by omega)]
    have h1 : (8 * i + j) / 8 = i := by omega
    have h2 : (8 * i + j) % 8 = j := by omega
    simp [readBytes, byteAddrs, h1, h2, hi]
  rw [Bool.eq_iff_iff, beq_iff_eq, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
  constructor
  · intro h
    refine ⟨?_, ?_⟩ <;>
    · apply BitVec.eq_of_getLsbD_eq
      intro n hn
      have hd : 8 * (n / 8) + n % 8 = n := by omega
      rw [← hd, half _ _ _ (by omega) (by omega), half _ _ _ (by omega) (by omega)]
      first
        | rw [← byte a _ _ (by omega) (by omega), ← byte b _ _ (by omega) (by omega), h]
        | rw [addr_add_add, addr_add_add, ← byte a _ _ (by omega) (by omega),
            ← byte b _ _ (by omega) (by omega), h]
  · rintro ⟨h1, h2⟩
    apply BitVec.eq_of_getLsbD_eq
    intro n hn
    have hd : 8 * (n / 8) + n % 8 = n := by omega
    rw [← hd, byte _ _ _ (by omega) (by omega), byte _ _ _ (by omega) (by omega)]
    by_cases h8 : n / 8 < 8
    · rw [← half _ _ _ h8 (by omega), ← half _ _ _ h8 (by omega), h1]
    · have he : n / 8 = 8 + (n / 8 - 8) := by omega
      rw [he, ← addr_add_add, ← addr_add_add, ← half _ _ _ (by omega) (by omega),
        ← half _ _ _ (by omega) (by omega), h2]

/-! ## The sequence -/

/-- The bytes of `emitSsePubkey` for window registers `A`, `B`. -/
def sseBytes (A B : X64Reg) (da db : Int32) : List Byte :=
  movupsRm 0 A da ++ (movupsRm 1 B db ++ (movupsRm 2 A (da + 16) ++ (movupsRm 3 B (db + 16) ++
    (pcmpeqb01 ++ (pcmpeqb23 ++ (pand02 ++ (movqXmmFromGprBytes 4 rax ++ (pmovmskb0 ++
      (cmpAxM1 ++ movqGprFromXmmBytes rax 4)))))))))

/-- What the sequence keeps of the vector registers: everything but `xmm0..xmm4`. -/
def VecKeep (v v' : VecRegs) : Prop :=
  (∀ n : Fin 32, 5 ≤ n.val → v'.zmm n = v.zmm n) ∧ v'.k = v.k ∧ v'.mxcsr = v.mxcsr

theorem VecKeep.set {v v' : VecRegs} (h : VecKeep v v') {x : Nat} (hx : x < 5) (w : BitVec 128) :
    VecKeep v (setX v' x w) :=
  ⟨fun n hn => by
    rw [setX_zmm_ne _ (fun e => by
      have := congrArg Fin.val e
      simp only [xmmOf, Fin.val_ofNat] at this
      omega)]
    exact h.1 n hn, h.2.1, h.2.2⟩

theorem VecKeep.refl (v : VecRegs) : VecKeep v v := ⟨fun _ _ => rfl, rfl, rfl⟩

/-- A tracked state under equal descriptions of its parts. -/
theorem _root_.Trjitt.Backend.X64StoreFault.Is.congr {pk : BitVec 32} {df : Bool} {s : State}
    {r r' : Addr} {g g' : Gprs} {mem mem' : ZellicX86.Memory} {vec vec' : VecRegs}
    {cf cf' zf zf' : Bool} (h : Is pk df s ⟨r, g, mem, vec, cf, zf⟩) (h1 : r = r') (h2 : g = g')
    (h3 : mem = mem') (h4 : vec = vec') (h5 : cf = cf') (h6 : zf = zf') :
    Is pk df s ⟨r', g', mem', vec', cf', zf'⟩ := by
  subst h1 h2 h3 h4 h5 h6
  exact h

/-- **The compare.** With `A` and `B` pointing at two readable 32-byte ranges, `ZF` ends as the
    equality of the ranges, read as four little-endian quadwords each. -/
theorem ssePubkey_run {prof : Profile} {pk : BitVec 32} {df : Bool} {s : State} {r : Addr}
    {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}
    (h : Is pk df s ⟨r, g, mem, vec, cf, zf⟩) (A B : X64Reg) (da db : Int32)
    (hA : A.val < 8) (hB : B.val < 8) (spA spB : HostSpan) (oA oB : Nat)
    (hc : BytesAt prof.feat s r (sseBytes A B da db))
    (pA : X86SpanPerm prof.feat s spA .read) (pB : X86SpanPerm prof.feat s spB .read)
    (inA : oA + 32 ≤ spA.len) (inB : oB + 32 ≤ spB.len)
    (eA : g.get A + da.toBitVec.signExtend 64 = Addr.add spA.base oA)
    (eB : g.get B + db.toBitVec.signExtend 64 = Addr.add spB.base oB)
    (eA' : g.get A + (da + 16).toBitVec.signExtend 64 = Addr.add spA.base (oA + 16))
    (eB' : g.get B + (db + 16).toBitVec.signExtend 64 = Addr.add spB.base (oB + 16)) :
    ExecSteps prof 11 s (fun s' => ∃ vec' cf', VecKeep vec vec' ∧
      Is pk df s' ⟨r.add (sseBytes A B da db).length, g, mem, vec', cf',
        (rd128 mem (Addr.add spA.base oA) == rd128 mem (Addr.add spB.base oB)) &&
        (rd128 mem (Addr.add spA.base (oA + 16)) == rd128 mem (Addr.add spB.base (oB + 16)))⟩) := by
  have hm0 := h.mem
  have hp0 := h.pkru
  -- the code and the ranges, seen from any later state
  have code : ∀ {t : State} {σ : St} {q : Addr} {bs : List Byte}, Is pk df t σ → σ.mem = mem →
      BytesAt prof.feat s q bs → BytesAt prof.feat t q bs := fun ht hm hb =>
    hb.of_same_mem_pkru (by rw [ht.mem, hm, hm0]) (by rw [ht.pkru, hp0])
  have perm : ∀ {t : State} {σ : St} {sp : HostSpan}, Is pk df t σ → σ.mem = mem →
      X86SpanPerm prof.feat s sp .read → X86SpanPerm prof.feat t sp .read := fun ht hm hp =>
    X64HostOracle.spanPerm_frame (by rw [ht.pkru, hp0]) (fun _ _ _ _ => by rw [ht.mem, hm, hm0]) hp
  unfold sseBytes at hc
  have c1 := hc.append_left; have r1 := hc.append_right
  have c2 := r1.append_left; have r2 := r1.append_right
  have c3 := r2.append_left; have r3 := r2.append_right
  have c4 := r3.append_left; have r4 := r3.append_right
  have c5 := r4.append_left; have r5 := r4.append_right
  have c6 := r5.append_left; have r6 := r5.append_right
  have c7 := r6.append_left; have r7 := r6.append_right
  have c8 := r7.append_left; have r8 := r7.append_right
  have c9 := r8.append_left; have r9 := r8.append_right
  have c10 := r9.append_left; have c11 := r9.append_right
  refine ExecSteps.trans (n1 := 1) (n2 := 10)
    (step_movups h 0 A da spA oA hA c1 pA (by omega) eA) fun s1 h1 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 9) (step_movups h1 1 B db spB oB hB (code h1 rfl c2)
    (perm h1 rfl pB) (by omega) eB) fun s2 h2 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 8) (step_movups h2 2 A (da + 16) spA (oA + 16) hA
    (code h2 rfl c3) (perm h2 rfl pA) (by omega) eA') fun s3 h3 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 7) (step_movups h3 3 B (db + 16) spB (oB + 16) hB
    (code h3 rfl c4) (perm h3 rfl pB) (by omega) eB') fun s4 h4 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 6) (step_pcmpeqb01 h4 (code h4 rfl c5)) fun s5 h5 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 5) (step_pcmpeqb23 h5 (code h5 rfl c6)) fun s6 h6 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 4) (step_pand02 h6 (code h6 rfl c7)) fun s7 h7 => ?_
  have h7' := h7
  rw [← addr_add_zero (Addr.add _ 4)] at h7'
  refine ExecSteps.trans (n1 := 1) (n2 := 3) (X64StoreFault.K.movqXmmFromGpr h7' 4 rax 5
    (by rw [addr_add_zero]; exact code h7 rfl c8)) fun s8 h8 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 2) (step_pmovmskb0 h8 (code h8 rfl c9)) fun s9 h9 => ?_
  refine ExecSteps.trans (n1 := 1) (n2 := 1) (step_cmpAxM1 h9 (code h9 rfl c10)) ?_
  rintro s10 ⟨cf', h10⟩
  have h10' := h10
  rw [← addr_add_zero (Addr.add _ 4)] at h10'
  refine (X64StoreFault.K.movqGprFromXmm h10' rax 4 5
    (by rw [addr_add_zero]; exact code h10 rfl c11)).mono fun s11 h11 => ?_
  refine ⟨_, cf', ?_, h11.congr ?_ ?_ rfl rfl rfl ?_⟩
  · exact ((((((VecKeep.refl vec).set (by decide) _).set (by decide) _).set (by decide) _).set
      (by decide) _).set (by decide) _ |>.set (by decide) _ |>.set (by decide) _).set
      (x := 4) (by decide) ((g.get rax).setWidth 128)
  · simp only [addr_add_add, sseBytes, List.length_append]
    congr 1
    simp only [pcmpeqb01, pcmpeqb23, pand02, pmovmskb0, cmpAxM1, movqXmmFromGprBytes,
      movqGprFromXmmBytes, List.length_cons, List.length_nil]
    omega
  · rw [gprs_set_set_self]
    refine Eq.trans (congrArg (g.set rax) ?_) (gprs_ext (g2 := g) fun q => ?_ :
      g.set rax (g.get rax) = g)
    rotate_left
    · by_cases hq : rax = q
      · subst hq; exact gprs_get_set_self _ _ _
      · exact gprs_get_set_ne _ hq _
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [X64StoreFault.vecSetXmmLo, withZmm, ↓reduceIte, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_append]
    simp [hi, show i < 128 by omega]
  · rw [gprs_get_set_self]
    have low : ∀ m : BitVec 32, (m.setWidth 64).setWidth 16 = m.setWidth 16 := fun m => by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [hi]
    have h4 : ∀ (v : VecRegs) (x : BitVec 64),
        getX (X64StoreFault.vecSetXmmLo v 4 x) 0 = getX v 0 := fun v x =>
      getX_setX_ne v (x := 4) (y := 0) (by decide) (x.setWidth 128)
    rw [low, h4]
    simp (disch := decide) only [getX_setX_self, getX_setX_ne, show ((0 : Fin 8) : Nat) = 0 from rfl,
      show ((1 : Fin 8) : Nat) = 1 from rfl, show ((2 : Fin 8) : Nat) = 2 from rfl,
      show ((3 : Fin 8) : Nat) = 3 from rfl]
    exact mask_eq _ _ _ _

/-! ## What `emitSsePubkey` appends -/

/-- The emitter's `MOVUPS` push. -/
def pushMovups (buf : ByteArray) (x : Nat) (base : X64Reg) (disp : Int32) : ByteArray :=
  pushMemRMFast ((buf.push 0x0f).push 0x10) x base disp

theorem pushMovups_eq (buf : ByteArray) (x : Fin 8) (base : X64Reg) (disp : Int32) :
    pushMovups buf x.val base disp =
      CodeBuf.pushBytes buf ((movupsRm x base disp).map byteToU8) := by
  rw [pushMovups, ← pushMemRM_eq_fast, pushMemRM_eq, ← pushByteList_eq_pushBytes, movupsRm,
    pushByteList_append]
  rfl

/-- The seven register-only instructions. -/
def tailBytes : List Byte := pcmpeqb01 ++ (pcmpeqb23 ++ (pand02 ++ (movqXmmFromGprBytes 4 rax ++
  (pmovmskb0 ++ (cmpAxM1 ++ movqGprFromXmmBytes rax 4)))))

/-- The emitter's push of them. -/
def pushTail (bs : ByteArray) : ByteArray :=
  bs |>.push 0x66 |>.push 0x0f |>.push 0x74 |>.push 0xc1
     |>.push 0x66 |>.push 0x0f |>.push 0x74 |>.push 0xd3
     |>.push 0x66 |>.push 0x0f |>.push 0xdb |>.push 0xc2
     |>.push 0x66 |>.push 0x48 |>.push 0x0f |>.push 0x6e |>.push 0xe0
     |>.push 0x66 |>.push 0x0f |>.push 0xd7 |>.push 0xc0
     |>.push 0x66 |>.push 0x83 |>.push 0xf8 |>.push 0xff
     |>.push 0x66 |>.push 0x48 |>.push 0x0f |>.push 0x7e |>.push 0xe0

theorem pushTail_eq (buf : ByteArray) :
    pushTail buf = CodeBuf.pushBytes buf (tailBytes.map byteToU8) := by
  have h : tailBytes.map byteToU8 = [0x66, 0x0f, 0x74, 0xc1, 0x66, 0x0f, 0x74, 0xd3, 0x66, 0x0f,
      0xdb, 0xc2, 0x66, 0x48, 0x0f, 0x6e, 0xe0, 0x66, 0x0f, 0xd7, 0xc0, 0x66, 0x83, 0xf8, 0xff,
      0x66, 0x48, 0x0f, 0x7e, 0xe0] := by decide +kernel
  rw [h]
  rfl

theorem emitSsePubkey_bytes (b : CodeBuf) (wa wb : UInt8) (da db : UInt16) :
    (X64Emit.emitSsePubkey b wa wb da db).bytes = CodeBuf.pushBytes b.bytes
      ((sseBytes (X64EmitOps.winHostReg wa) (X64EmitOps.winHostReg wb) (Int32.ofInt da.toNat)
        (Int32.ofInt db.toNat)).map byteToU8) := by
  have h : ∀ A B da db, sseBytes A B da db = movupsRm 0 A da ++ (movupsRm 1 B db ++
    (movupsRm 2 A (da + 16) ++ (movupsRm 3 B (db + 16) ++ tailBytes))) := fun _ _ _ _ => rfl
  rw [h, List.map_append, List.map_append, List.map_append, List.map_append,
    CodeBuf.pushBytes_append, CodeBuf.pushBytes_append, CodeBuf.pushBytes_append,
    CodeBuf.pushBytes_append, ← pushTail_eq, ← pushMovups_eq, ← pushMovups_eq, ← pushMovups_eq,
    ← pushMovups_eq]
  delta X64Emit.emitSsePubkey pushTail pushMovups
  rfl

theorem withBytes_fixups (b : CodeBuf) (f : ByteArray → ByteArray) :
    (b.withBytes f).fixups = b.fixups := by cases b; rfl

theorem emitSsePubkey_fixups (b : CodeBuf) (wa wb : UInt8) (da db : UInt16) :
    (X64Emit.emitSsePubkey b wa wb da db).fixups = b.fixups := by
  delta X64Emit.emitSsePubkey
  exact withBytes_fixups _ _

#trjitt_verify_axioms ssePubkey_run
#trjitt_verify_axioms rd128_beq
#trjitt_verify_axioms emitSsePubkey_bytes

end Trjitt.Backend.X64SsePubkey
