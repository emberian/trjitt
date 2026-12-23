import Trjitt.Backend.X64SsePubkey
import Trjitt.Backend.X64CallKit
import Trjitt.Backend.X64OpSimMem

/-!
# Filling a host buffer

The part of the memory system calls that writes: a run that fills the `n` bytes at `D` with the
bytes `val 0, val 1, ...`, a few at a time and in any order. `Fill` tracks such a run: which bytes
are written already (`done`), and that nothing else in memory changed. A chunk is a load and a
store (`copy16`, `copy8`, `copy1`) or a store of a pattern (`set8`, `set1`); chunks may overlap,
since every one of them writes the value the byte ends with.
-/

namespace Trjitt.Backend.X64MemFill

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64HostOracle (rd64 rd32 rd64_congr rd32_congr span_add_toNat)
open Trjitt.Backend.X64StoreFault
open Trjitt.Backend.X64Adequacy
open Trjitt.Backend.X64SsePubkey (movupsRm setX getX getX_setX_self rd128 step_movups)

/-! ## `movups [base + disp], xmm` -/

/-- `MOVUPS [base + disp], xmm` for `xmm0..xmm7` and a base below `r8`. -/
def movupsMr (base : X64Reg) (disp : Int32) (x : Fin 8) : List Byte :=
  [0x0F#8, 0x11#8] ++ encodeMemRM x.val base disp

section Decode
attribute [local trjitt_x86_decode_simp] ZellicX86.Decode.sse

theorem decode_movupsMr (feat : Features) (fetch : Nat → Option Byte) (x : Fin 8) (base : X64Reg)
    (disp : Int32) (hb : base.val < 8) (hf : FetchMatches fetch (movupsMr base disp x)) :
    Decode.decode feat fetch =
      .ok ⟨.sse .movups, 32, [
        .mem ⟨none, some base.val, none, 1, Decode.sext 32 64 disp.toUInt32.toNat, false, false, 128⟩,
        .xmm x.val],
        (movupsMr base disp x).length, none, false, none, false, 0⟩ := by
  have hlen := encodeMemRM_len_le x.val base disp
  have hmlen : (movupsMr base disp x).length = 2 + (encodeMemRM x.val base disp).length := by
    simp [movupsMr]; omega
  have hb0 := hf 0 (by omega)
  have hb1 := hf 1 (by omega)
  simp only [movupsMr, List.cons_append, List.nil_append, List.getElem_cons_zero,
    List.getElem_cons_succ] at hb0 hb1
  have hrm_f : ∀ i (hi : i < (encodeMemRM x.val base disp).length),
      fetch (2 + i) = some (encodeMemRM x.val base disp)[i] := by
    intro i hi
    have h2 := hf (i + 2) (by omega)
    simpa [movupsMr, Nat.add_comm] using h2
  have hb2 := hrm_f 0 (by omega)
  have hp := prefixes_no_rex_opc fetch _ hb0 (by decide)
  have ⟨hrm, hreg⟩ := decodeRM_encodeMemRM fetch {} 2 x.val base disp rfl rfl (by simp [Pfx.x])
    (by simp [Pfx.b, hb]) (by omega) hrm_f
  have hx := x.isLt
  trjitt_x86_decode
  simp [hreg, hmlen, Nat.mod_eq_of_lt hx]
  rfl
end Decode

section Step
attribute [local trjitt_x86_simp] ZellicX86.execSse ZellicX86.Sem.movups ZellicX86.moveBits
  ZellicX86.Prog.readZmm ZellicX86.Prog.writeZmm

variable {prof : Profile} {pk : BitVec 32} {df : Bool} {s : State} {r : Addr} {g : Gprs}
  {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}

theorem step_movupsMr (h : Is pk df s ⟨r, g, mem, vec, cf, zf⟩) (x : Fin 8) (base : X64Reg)
    (disp : Int32) (sp : HostSpan) (off : Nat) (hb : base.val < 8)
    (hc : BytesAt prof.feat s r (movupsMr base disp x)) (hperm : X86SpanPerm prof.feat s sp .write)
    (hin : off + 16 ≤ sp.len) (hea : g.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off) :
    ExecSteps prof 1 s (fun s' => Is pk df s' ⟨r.add (movupsMr base disp x).length, g,
      writeBytes mem (Addr.add sp.base off) (toBytesLE (getX vec x.val) 16), vec, cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_movupsMr prof.feat f x base disp hb) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, execSse, Sem.movups, moveBits, readOp, writeOp, memRef, effOffset, Prog.write]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) = Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (128 / 8 : Nat) = 16 by decide,
      X64Lazy.x86_checkAccess_rip_rf_w prof.feat s sp .write _ off 16 _ false hac hperm hin]
  trjitt_x86_req
  exact ⟨_, rfl, ⟨by rw [← hrip]; rfl, rfl, by simp [State.withMem, getX], rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩

end Step

/-! ## Bytes of loaded words -/

theorem toBytesLE_getElem {w : Nat} (x : BitVec w) (n k : Nat) (h : k < (toBytesLE x n).length) :
    (toBytesLE x n)[k] = (x >>> (8 * k)).setWidth 8 := by
  simp [toBytesLE]

/-- Storing a loaded word stores the bytes it was loaded from. -/
theorem toBytesLE_readBytes {w n : Nat} (hw : w = 8 * n) (mem : ZellicX86.Memory) (a : Addr) (k : Nat)
    (h : k < (toBytesLE (ofBytesLE w (readBytes mem a n)) n).length) :
    (toBytesLE (ofBytesLE w (readBytes mem a n)) n)[k] = mem.readByte (a.add k) := by
  have hk : k < n := by rwa [zellicX86_toBytesLE_length] at h
  have hlen : (readBytes mem a n).length = n := by simp [readBytes, byteAddrs]
  rw [toBytesLE_getElem]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    zellicX86_ofBytesLE_getLsbD w _ _ (by omega)]
  have h1 : (8 * k + i) / 8 = k := by omega
  have h2 : (8 * k + i) % 8 = i := by omega
  simp only [h1, h2, hlen, hk, hi, ↓reduceDIte, decide_true, Bool.true_and]
  simp [readBytes, byteAddrs]

/-! ## The run -/

/-- The bytes `[D, D + n)`. -/
def InBuf (D : Addr) (n : Nat) : Addr → Prop := fun x => ∃ j, j < n ∧ x = D.add j

/-- What a run that fills `[D, D + n)` starts from: the buffer may be written, and the code `P`
    describes is in place and outside the buffer. -/
structure FillOk (prof : Profile) (s0 : State) (e : Addr) (P : Nat → List Byte → Prop) (D : Addr)
    (n : Nat) : Prop where
  noalias : X86PrivNoAlias s0.proc.mm.mem
  canon : HostSpan.canonicalLa48 ⟨D, n⟩
  write : X86SpanPerm prof.feat s0 ⟨D, n⟩ .write
  code  : ∀ {k bs}, P k bs → BytesAt prof.feat s0 (e.add k) bs
  apart : ∀ {k bs}, P k bs → ∀ i, i < bs.length → ¬ InBuf D n ((e.add k).add i)

/-- **The tracked state of a filling run** at code offset `k`: general registers `g`, the bytes `i`
    with `done i` hold `val i`, and only the buffer was written. -/
def Fill (s0 : State) (e D : Addr) (n : Nat) (val : Nat → Byte) (k : Nat) (g : Gprs) (done : Nat → Prop)
    (s : State) : Prop :=
  ∃ mem vec cf zf, Is s0.cpu.pkru s0.cpu.rflags.df s ⟨e.add k, g, mem, vec, cf, zf⟩ ∧
    MemFrame (InBuf D n) s0.proc.mm.mem mem ∧ ∀ i, i < n → done i → mem.readByte (D.add i) = val i

section Run

variable {prof : Profile} {s0 s : State} {e D S : Addr} {P : Nat → List Byte → Prop} {n k : Nat}
  {val : Nat → Byte} {g : Gprs} {done : Nat → Prop}

theorem Fill.mono (h : Fill s0 e D n val k g done s) {k' : Nat} {g' : Gprs} {done' : Nat → Prop}
    (hk : k = k') (hg : g = g') (hd : ∀ i, i < n → done' i → done i) : Fill s0 e D n val k' g' done' s := by
  subst hk hg
  obtain ⟨mem, vec, cf, zf, is, fr, hv⟩ := h
  exact ⟨mem, vec, cf, zf, is, fr, fun i hi hi' => hv i hi (hd i hi hi')⟩

theorem Fill.bytes (z : FillOk prof s0 e P D n) (h : Fill s0 e D n val k g done s) {k' : Nat} {bs : List Byte}
    (c : P k' bs) : BytesAt prof.feat s (e.add k') bs := by
  obtain ⟨mem, vec, cf, zf, is, fr, -⟩ := h
  intro i hi
  obtain ⟨hcan, hchk, hrd⟩ := z.code c i hi
  refine ⟨hcan, ?_, ?_⟩
  · rw [is.mem, is.pkru, fr.check]; exact hchk
  · rw [is.mem, fr.read _ (z.apart c i hi)]; exact hrd

theorem Fill.perm (h : Fill s0 e D n val k g done s) {sp : HostSpan} {acc : Access}
    (hp : X86SpanPerm prof.feat s0 sp acc) : X86SpanPerm prof.feat s sp acc := by
  obtain ⟨mem, vec, cf, zf, is, fr, -⟩ := h
  intro i hi
  obtain ⟨hcan, hchk⟩ := hp i hi
  exact ⟨hcan, by rw [is.mem, is.pkru, fr.check]; exact hchk⟩

/-- An instruction that leaves memory alone. -/
theorem Fill.reg (h : Fill s0 e D n val k g done s) {k' : Nat} {g' : Gprs}
    (hst : ∀ mem vec cf zf, Is s0.cpu.pkru s0.cpu.rflags.df s ⟨e.add k, g, mem, vec, cf, zf⟩ →
      ExecSteps prof 1 s (fun s' => ∃ vec' cf' zf', Is s0.cpu.pkru s0.cpu.rflags.df s'
        ⟨e.add k', g', mem, vec', cf', zf'⟩)) :
    ExecSteps prof 1 s (Fill s0 e D n val k' g' done) := by
  obtain ⟨mem, vec, cf, zf, is, fr, hv⟩ := h
  exact (hst mem vec cf zf is).mono fun s' ⟨v, x, y, h'⟩ => ⟨mem, v, x, y, h', fr, hv⟩

/-- Writing the right bytes at `[o, o + bs.length)` adds them to the written ones. -/
theorem filled_write {mem0 mem : ZellicX86.Memory} (hc : HostSpan.canonicalLa48 ⟨D, n⟩)
    (fr : MemFrame (InBuf D n) mem0 mem) (hv : ∀ i, i < n → done i → mem.readByte (D.add i) = val i)
    {o : Nat} {bs : List Byte} (hin : o + bs.length ≤ n) (hbs : ∀ j (hj : j < bs.length), bs[j] = val (o + j))
    (hmap : ∀ j, j < bs.length → (mem.map (pageOf ((D.add o).add j))).isSome = true) :
    MemFrame (InBuf D n) mem0 (writeBytes mem (D.add o) bs) ∧
      ∀ i, i < n → done i ∨ (o ≤ i ∧ i < o + bs.length) →
        (writeBytes mem (D.add o) bs).readByte (D.add i) = val i := by
  refine ⟨fr.write _ _ fun j hj => ⟨o + j, by omega, addr_add_add _ _ _⟩, fun i hi hd => ?_⟩
  have hD : D.toNat + n ≤ 2 ^ 47 := by
    unfold HostSpan.canonicalLa48 la48UserLimit at hc; dsimp only at hc; omega
  by_cases hio : o ≤ i ∧ i < o + bs.length
  · have he : D.add i = (D.add o).add (i - o) := by rw [addr_add_add]; congr 1; omega
    rw [he, x86_readByte_writeBytes_hit mem _ bs (i - o) (by omega) fr.noalias
      (by rw [addr_add_toNat _ _ (by omega)]; omega) (hmap _ (by omega)), hbs]
    congr 1; omega
  · rw [x86_readByte_writeBytes_other mem _ _ bs fr.noalias]
    · exact hv i hi (hd.resolve_right hio)
    · intro j hj heq
      rw [addr_add_add] at heq
      have := congrArg BitVec.toNat heq
      rw [addr_add_toNat _ _ (by omega), addr_add_toNat _ _ (by omega)] at this
      omega

/-- An instruction that stores bytes of the result at `[o, o + m)`. -/
theorem Fill.store (z : FillOk prof s0 e P D n) (h : Fill s0 e D n val k g done s) {k' o m : Nat}
    (hin : o + m ≤ n)
    (hst : ∀ mem vec cf zf, Is s0.cpu.pkru s0.cpu.rflags.df s ⟨e.add k, g, mem, vec, cf, zf⟩ →
      MemFrame (InBuf D n) s0.proc.mm.mem mem →
      ∃ bs : List Byte, bs.length = m ∧ (∀ j (hj : j < bs.length), bs[j] = val (o + j)) ∧
        ExecSteps prof 1 s (fun s' => Is s0.cpu.pkru s0.cpu.rflags.df s'
          ⟨e.add k', g, writeBytes mem (D.add o) bs, vec, cf, zf⟩)) :
    ExecSteps prof 1 s (Fill s0 e D n val k' g (fun i => done i ∨ (o ≤ i ∧ i < o + m))) := by
  have hw := h.perm (prof := prof) z.write
  obtain ⟨mem, vec, cf, zf, is, fr, hv⟩ := h
  obtain ⟨bs, rfl, hbs, hs⟩ := hst mem vec cf zf is fr
  refine hs.mono fun s' h' => ⟨_, vec, cf, zf, h', filled_write z.canon fr hv hin hbs fun j hj => ?_⟩
  have := mapped_of_spanPerm hw (o := o) (n := bs.length) hin j hj
  rwa [is.mem] at this

/-- The bytes come from `[S, S + n)`, which does not meet the buffer. -/
structure SrcOk (prof : Profile) (s0 : State) (D S : Addr) (n : Nat) (val : Nat → Byte) : Prop where
  read  : X86SpanPerm prof.feat s0 ⟨S, n⟩ .read
  apart : ∀ i, i < n → ¬ InBuf D n (S.add i)
  val   : ∀ i, i < n → val i = s0.proc.mm.mem.readByte (S.add i)

theorem SrcOk.byte (hs : SrcOk prof s0 D S n val) {mem : ZellicX86.Memory}
    (fr : MemFrame (InBuf D n) s0.proc.mm.mem mem) {o j : Nat} (h : o + j < n) :
    mem.readByte ((S.add o).add j) = val (o + j) := by
  rw [addr_add_add, hs.val _ h, fr.read _ (hs.apart _ h)]

theorem ea_at {g : Gprs} {b : X64Reg} {disp : Int32} {X : Addr} {o : Nat}
    (h : g.get b + disp.toBitVec.signExtend 64 = X.add o) : g.get b + disp.toBitVec.signExtend 64 = Addr.add X o := h

/-- Sixteen bytes: `movups xmm0, [rs + d]; movups [rd + d], xmm0`. -/
theorem Fill.copy16 (z : FillOk prof s0 e P D n) (hs : SrcOk prof s0 D S n val)
    (h : Fill s0 e D n val k g done s) (rs rd : X64Reg) (d : Int32) (o : Nat)
    (hrs : rs.val < 8) (hrd : rd.val < 8) (hin : o + 16 ≤ n)
    (e1 : g.get rs + d.toBitVec.signExtend 64 = S.add o) (e2 : g.get rd + d.toBitVec.signExtend 64 = D.add o)
    (c1 : P k (movupsRm 0 rs d)) (c2 : P (k + (movupsRm 0 rs d).length) (movupsMr rd d 0)) :
    ExecSteps prof 2 s (Fill s0 e D n val (k + (movupsRm 0 rs d).length + (movupsMr rd d 0).length) g
      (fun i => done i ∨ (o ≤ i ∧ i < o + 16))) := by
  have hr := h.perm (prof := prof) hs.read
  have b1 := h.bytes z c1
  obtain ⟨mem, vec, cf, zf, is, fr, hv⟩ := h
  refine ExecSteps.step (step_movups is 0 rs d ⟨S, n⟩ o hrs b1 hr hin e1) fun s1 is1 => ?_
  rw [addr_add_add] at is1
  have h1 : Fill s0 e D n val (k + (movupsRm 0 rs d).length) g done s1 := ⟨mem, _, cf, zf, is1, fr, hv⟩
  have hw := h1.perm (prof := prof) z.write
  have b2 := h1.bytes z c2
  refine h1.store z hin fun mem' vec' cf' zf' is' fr' => ?_
  have em : mem' = mem := is'.mem.symm.trans is1.mem
  have ev : getX vec' 0 = rd128 mem (S.add o) := by
    have : vec' = _ := is'.vec.symm.trans is1.vec
    rw [this]; exact getX_setX_self _ _ _
  subst em
  refine ⟨toBytesLE (getX vec' 0) 16, zellicX86_toBytesLE_length _ _, fun j hj => ?_, ?_⟩
  · have hj' : j < 16 := by rwa [zellicX86_toBytesLE_length] at hj
    simp only [ev, rd128]
    rw [toBytesLE_readBytes (by decide)]
    exact hs.byte fr (by omega)
  · have := step_movupsMr is' 0 rd d ⟨D, n⟩ o hrd b2 hw hin e2
    rw [addr_add_add] at this
    exact this

/-- Eight bytes through `rax`. -/
theorem Fill.copy8 (z : FillOk prof s0 e P D n) (hs : SrcOk prof s0 D S n val)
    (h : Fill s0 e D n val k g done s) (rs rd : X64Reg) (d : Int32) (o : Nat) (hrd : rd ≠ rax) (hin : o + 8 ≤ n)
    (e1 : g.get rs + d.toBitVec.signExtend 64 = S.add o) (e2 : g.get rd + d.toBitVec.signExtend 64 = D.add o)
    (c1 : P k (mov64rm rax rs d)) (c2 : P (k + (mov64rm rax rs d).length) (mov64mr rd d rax)) :
    ExecSteps prof 2 s (fun s' => ∃ v, Fill s0 e D n val (k + (mov64rm rax rs d).length + (mov64mr rd d rax).length)
      (g.set rax v) (fun i => done i ∨ (o ≤ i ∧ i < o + 8)) s') := by
  have hr := h.perm (prof := prof) hs.read
  have b1 := h.bytes z c1
  obtain ⟨mem, vec, cf, zf, is, fr, hv⟩ := h
  refine ExecSteps.step (K.mov64rm is rax rs d _ ⟨S, n⟩ o b1 hr hin e1 rfl) fun s1 is1 => ?_
  have h1 : Fill s0 e D n val (k + (mov64rm rax rs d).length) _ done s1 := ⟨mem, _, cf, zf, is1, fr, hv⟩
  have hw := h1.perm (prof := prof) z.write
  have b2 := h1.bytes z c2
  refine (h1.store z hin fun mem' vec' cf' zf' is' fr' => ?_).mono fun _ h' => ⟨_, h'⟩
  have em : mem' = mem := is'.mem.symm.trans is1.mem
  subst em
  refine ⟨toBytesLE (rd64 mem' (S.add o)) 8, zellicX86_toBytesLE_length _ _, fun j hj => ?_, ?_⟩
  · have hj' : j < 8 := by rwa [zellicX86_toBytesLE_length] at hj
    simp only [rd64]
    rw [toBytesLE_readBytes (by decide)]
    exact hs.byte fr (by omega)
  · have := K.mov64mr is' rd d rax _ ⟨D, n⟩ o b2 hw hin (by rw [gprs_get_set_ne _ hrd.symm]; exact e2) rfl
    rw [gprs_get_set_self] at this
    exact this

/-- One byte through `rax`. -/
theorem Fill.copy1 (z : FillOk prof s0 e P D n) (hs : SrcOk prof s0 D S n val)
    (h : Fill s0 e D n val k g done s) (rs rd : X64Reg) (d : Int32) (o : Nat) (hrd : rd ≠ rax) (hin : o + 1 ≤ n)
    (e1 : g.get rs + d.toBitVec.signExtend 64 = S.add o) (e2 : g.get rd + d.toBitVec.signExtend 64 = D.add o)
    (c1 : P k (movzx8rm rax rs d)) (c2 : P (k + (movzx8rm rax rs d).length) (mov8mr rd d rax)) :
    ExecSteps prof 2 s (fun s' => ∃ v, Fill s0 e D n val (k + (movzx8rm rax rs d).length + (mov8mr rd d rax).length)
      (g.set rax v) (fun i => done i ∨ (o ≤ i ∧ i < o + 1)) s') := by
  have hr := h.perm (prof := prof) hs.read
  have b1 := h.bytes z c1
  obtain ⟨mem, vec, cf, zf, is, fr, hv⟩ := h
  refine ExecSteps.step (X64CallKit.KY.movzx8rm is rax rs d ⟨S, n⟩ o b1 hr hin e1) fun s1 is1 => ?_
  have h1 : Fill s0 e D n val (k + (movzx8rm rax rs d).length) _ done s1 := ⟨mem, _, cf, zf, is1, fr, hv⟩
  have hw := h1.perm (prof := prof) z.write
  have b2 := h1.bytes z c2
  refine (h1.store z hin fun mem' vec' cf' zf' is' fr' => ?_).mono fun _ h' => ⟨_, h'⟩
  have em : mem' = mem := is'.mem.symm.trans is1.mem
  subst em
  refine ⟨toBytesLE (ofBytesLE 8 (readBytes mem' (S.add o) 1)) 1, zellicX86_toBytesLE_length _ _, fun j hj => ?_, ?_⟩
  · have hj' : j < 1 := by rwa [zellicX86_toBytesLE_length] at hj
    rw [toBytesLE_readBytes (by decide)]
    exact hs.byte fr (by omega)
  · have := X64OpSimMem.step_mov8mr is' rd d rax ⟨D, n⟩ o b2 hw hin (by rw [gprs_get_set_ne _ hrd.symm]; exact e2)
    rw [gprs_get_set_self, addr_add_add] at this
    rwa [show ∀ x : BitVec 8, (x.setWidth 64).setWidth 8 = x by intro x; simp] at this

/-- `rax` holds eight copies of the byte `b`. -/
def Splat (b : Byte) (v : BitVec 64) : Prop := ∀ j, j < 8 → (v >>> (8 * j)).setWidth 8 = b

/-- Eight bytes of a pattern. -/
theorem Fill.set8 (z : FillOk prof s0 e P D n) (h : Fill s0 e D n val k g done s) (rd : X64Reg) (d : Int32) (o : Nat)
    {b : Byte} (hb : Splat b (g.get rax)) (hval : ∀ i, i < n → val i = b) (hin : o + 8 ≤ n)
    (e2 : g.get rd + d.toBitVec.signExtend 64 = D.add o) (c : P k (mov64mr rd d rax)) :
    ExecSteps prof 1 s (Fill s0 e D n val (k + (mov64mr rd d rax).length) g (fun i => done i ∨ (o ≤ i ∧ i < o + 8))) := by
  have hw := h.perm (prof := prof) z.write
  have b2 := h.bytes z c
  refine h.store z hin fun mem' vec' cf' zf' is' fr' => ?_
  refine ⟨toBytesLE (g.get rax) 8, zellicX86_toBytesLE_length _ _, fun j hj => ?_, ?_⟩
  · have hj' : j < 8 := by rwa [zellicX86_toBytesLE_length] at hj
    rw [toBytesLE_getElem, hb j hj', hval _ (by omega)]
  · exact K.mov64mr is' rd d rax _ ⟨D, n⟩ o b2 hw hin e2 rfl

/-- One byte of a pattern. -/
theorem Fill.set1 (z : FillOk prof s0 e P D n) (h : Fill s0 e D n val k g done s) (rd : X64Reg) (d : Int32) (o : Nat)
    {b : Byte} (hb : Splat b (g.get rax)) (hval : ∀ i, i < n → val i = b) (hin : o + 1 ≤ n)
    (e2 : g.get rd + d.toBitVec.signExtend 64 = D.add o) (c : P k (mov8mr rd d rax)) :
    ExecSteps prof 1 s (Fill s0 e D n val (k + (mov8mr rd d rax).length) g (fun i => done i ∨ (o ≤ i ∧ i < o + 1))) := by
  have hw := h.perm (prof := prof) z.write
  have b2 := h.bytes z c
  refine h.store z hin fun mem' vec' cf' zf' is' fr' => ?_
  refine ⟨toBytesLE ((g.get rax).setWidth 8) 1, zellicX86_toBytesLE_length _ _, fun j hj => ?_, ?_⟩
  · have hj' : j < 1 := by rwa [zellicX86_toBytesLE_length] at hj
    obtain rfl : j = 0 := by omega
    have := hb 0 (by decide)
    rw [toBytesLE_getElem, hval _ (by omega), ← this]
    simp
  · have := X64OpSimMem.step_mov8mr is' rd d rax ⟨D, n⟩ o b2 hw hin e2
    rwa [addr_add_add] at this

end Run

#trjitt_verify_axioms Fill.copy16
#trjitt_verify_axioms Fill.copy8
#trjitt_verify_axioms Fill.copy1
#trjitt_verify_axioms Fill.set8
#trjitt_verify_axioms Fill.set1

end Trjitt.Backend.X64MemFill
