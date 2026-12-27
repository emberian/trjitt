import Trjitt.Backend.X64CodeSep
import Trjitt.Backend.X64RoundTrip
import Trjitt.Backend.X64StoreFaultKit
import Trjitt.Backend.X64Rel
import Trjitt.Backend.X64IndexedWinGuard
import Trjitt.Backend.CodeSep

/-!
# The window-table helper and the prologue that calls it

`emitX64InitRegionTables` followed by `ret` is the code the prologue calls to fill the two
five-entry `(adj_base, eff_len)` tables every window guard reads. This file proves what that
code does on every placement, guest state, version and configuration (`refreshHelper_run`),
and names the table contents it leaves (`WinTables`). `prologue_ready` reaches the byte
after the tail loads and specifies the tables and write footprint (`Wrote`). With the
additional entry and jump premises, `prologue_enters` reaches the entry block.

Paths are followed with the tracked-state lemmas of `X64StoreFaultKit` (`Is`, `K.*`), wrapped
in `Trk`: a tracked state whose memory differs from the entry memory only on a write set.
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64Adequacy

open BitVec ZellicX86 ZellicX86.Decode Trjitt.Sbpf
open Trjitt.Tactics Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Emit.X64Stepper
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend Trjitt.Backend.BitVecBridges Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64HostOracle (rd64 rd32 rd64_congr rd32_congr span_add_toNat)
open Trjitt.Backend.X64StoreFault
open Trjitt.Backend.CodeSep (X64RelaxedJmpAt X64RelaxedJccAt)
open Trjitt.Backend.IndexedWinGuard (mkRegionTableEntry tagToRegion? X64IndexedTableLoaded)

/-! ## Three more tracked single steps -/

private theorem checkAccess_rip_rf' (feat : Features) (s : State) (sp : HostSpan)
    (acc : Access) (stack : Bool) (off n : Nat) (rip' : Addr) (rf' : Bool)
    (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm feat s sp acc)
    (hin : off + n ≤ sp.len) :
    checkAccess feat
      { proc := s.proc,
        cpu := { gpr := s.cpu.gpr, rip := rip',
                 rflags := { cf := s.cpu.rflags.cf, pf := s.cpu.rflags.pf, af := s.cpu.rflags.af,
                             zf := s.cpu.rflags.zf, sf := s.cpu.rflags.sf, tf := s.cpu.rflags.tf,
                             if_ := s.cpu.rflags.if_, df := s.cpu.rflags.df, of := s.cpu.rflags.of,
                             iopl := s.cpu.rflags.iopl, nt := s.cpu.rflags.nt, rf := rf',
                             vm := s.cpu.rflags.vm, ac := s.cpu.rflags.ac, vif := s.cpu.rflags.vif,
                             vip := s.cpu.rflags.vip, id := s.cpu.rflags.id },
                 seg := s.cpu.seg, x87 := s.cpu.x87, vec := s.cpu.vec, pkru := s.cpu.pkru },
        thread := s.thread }
      ⟨Addr.add sp.base off, stack⟩ acc n = Pure.pure none :=
  x86_checkAccess_of_spanPerm feat _ sp acc stack off n hac hperm hin

namespace KX

variable {prof : Profile} {pk : BitVec 32} {df : Bool} {s : State} {e : Addr} {k : Nat}
  {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}

/-- `MOVABS r64, imm64`. -/
theorem mov64ri (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst : X64Reg) (imm : UInt64)
    (k' : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (Trjitt.Emit.X64Encoder.mov64ri dst imm))
    (hk : k + (Trjitt.Emit.X64Encoder.mov64ri dst imm).length = k' := by rfl) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e k', g.set dst imm.toBitVec, mem, vec, cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_mov64ri prof.feat f dst imm) ?_
  trjitt_x86_req
  have hk' : k + 10 = k' := hk
  refine ⟨_, rfl, ⟨rip_step hrip hk', ?_, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  have himm : BitVec.ofNat 64 imm.toNat = imm.toBitVec := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt imm.toBitVec.isLt]
  simp [himm, setWidth_64_self]

/-- `MOV r32, imm32` (zero-extending). Flags are left alone. -/
theorem mov32ri (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst : X64Reg) (imm : UInt32)
    (k' : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (Trjitt.Emit.X64Encoder.mov32ri dst imm))
    (hk : k + (Trjitt.Emit.X64Encoder.mov32ri dst imm).length = k' := by rfl) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e k', g.set dst (imm.toBitVec.setWidth 64), mem, vec, cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_mov32ri prof.feat f dst imm) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip hk, ?_, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  have himm : BitVec.ofNat 32 imm.toNat = imm.toBitVec := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt imm.toBitVec.isLt]
  simp [himm]

/-- `XOR r64, [base + disp]`. -/
theorem xor64rm (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst base : X64Reg)
    (disp : Int32) (k' : Nat) (sp : HostSpan) (off : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (Trjitt.Emit.X64Encoder.xor64rm dst base disp))
    (hperm : X86SpanPerm prof.feat s sp .read) (hin : off + 8 ≤ sp.len)
    (hea : g.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hk : k + (Trjitt.Emit.X64Encoder.xor64rm dst base disp).length = k' := by rfl) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e k', g.set dst (g.get dst ^^^ rd64 mem (Addr.add sp.base off)), mem, vec,
        false, g.get dst ^^^ rd64 mem (Addr.add sp.base off) == 0⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_xor64rm prof.feat f dst base disp) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.xor, alu, readOp, memRef, effOffset, Prog.read]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) = Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (64 / 8 : Nat) = 8 by decide,
      checkAccess_rip_rf' prof.feat s sp .read _ off 8 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip hk, ?_, rfl, rfl, ?_, ?_, by simp [Rflags.arith, htf],
    by simp [Rflags.arith, hac], by simp [Rflags.arith], rfl, hss⟩⟩
  · simp [setWidth_64_self, rd64]
  · simp [Rflags.arith]
  · simp [Rflags.arith, setWidth_64_self, rd64]

end KX

#trjitt_verify_axioms KX.mov64ri
#trjitt_verify_axioms KX.mov32ri
#trjitt_verify_axioms KX.xor64rm

/-! ## Tracked paths inside one activation -/

theorem rd64_eq_load64 (m : ZellicX86.Memory) (x : Addr) : rd64 m x = load64 m x := rfl

/-- `s` is tracked by `σ` and its memory differs from the entry memory of `X` only on `X.W`. -/
structure Trk (X : Act) (s : State) (σ : St) : Prop where
  is    : Is X.s0.cpu.pkru X.s0.cpu.rflags.df s σ
  frame : MemFrame X.W X.s0.proc.mm.mem σ.mem

/-- What the window-table helper needs of a placement: code, context and stack spans that are
    canonical, the stack disjoint from the other two, and room for the entry frame. Every
    `AbiWf` placement has it; so has a call of the helper from deeper in the native stack. -/
structure RefreshWf (a : X64Abi) : Prop where
  codeCanon  : a.codeSpan.canonicalLa48
  ctxCanon   : a.ctxSpan.canonicalLa48
  stackCanon : a.stackSpan.canonicalLa48
  stack_code : a.stackSpan.disjoint a.codeSpan
  ctx_stack  : a.ctxSpan.disjoint a.stackSpan
  stackRoom  : 272 ≤ a.stackDepth

theorem AbiWf.refresh {a : X64Abi} (h : AbiWf a) : RefreshWf a :=
  ⟨h.codeCanon, h.ctxCanon, h.stackCanon, h.stack_code, h.ctx_stack, h.stackRoom⟩

instance {a : X64Abi} : Coe (AbiWf a) (RefreshWf a) := ⟨AbiWf.refresh⟩

theorem RefreshWf.ctx_lt {a : X64Abi} (h : RefreshWf a) : a.ctx.toNat + 2328 < 2 ^ 47 := h.ctxCanon
theorem RefreshWf.stack_lt {a : X64Abi} (h : RefreshWf a) :
    a.stackBase.toNat + (a.stackDepth + 8) < 2 ^ 47 := h.stackCanon
theorem RefreshWf.ctx_stack_nat {a : X64Abi} (h : RefreshWf a) :
    a.ctx.toNat + 2328 ≤ a.stackBase.toNat ∨ a.stackBase.toNat + (a.stackDepth + 8) ≤ a.ctx.toNat :=
  h.ctx_stack

theorem RefreshWf.frameBase_toNat {a : X64Abi} (hwf : RefreshWf a) :
    a.frameBase.toNat = a.stackBase.toNat + (a.stackDepth - 264) := by
  have hb := hwf.stack_lt
  exact addr_add_toNat _ _ (by omega)

theorem EntryCtx.words {a : X64Abi} {vm : VmState} {m : ZellicX86.Memory} (h : EntryCtx a vm m) :
    CtxWords a m 35 (ctxWord a vm) := h.word

instance {a : X64Abi} {vm : VmState} {m : ZellicX86.Memory} :
    Coe (EntryCtx a vm m) (CtxWords a m 35 (ctxWord a vm)) := ⟨EntryCtx.words⟩

/-- The entry state of `X` is an activation state and `X` writes host stack bytes only. -/
structure ActIn (prof : Profile) (a : X64Abi) (img : ByteArray) (X : Act) : Prop where
  env     : HostEnv prof a img X.s0
  inStack : ∀ x, X.W x →
    a.stackBase.toNat ≤ x.toNat ∧ x.toNat < a.stackBase.toNat + (a.stackDepth + 8)

/-- `s'` came from `s` by writes to addresses in `W` only, protection keys unchanged. -/
structure Wrote (W : Addr → Prop) (s s' : State) : Prop where
  pkru  : s'.cpu.pkru = s.cpu.pkru
  frame : MemFrame W s.proc.mm.mem s'.proc.mm.mem

theorem Wrote.refl {W : Addr → Prop} {s : State} (hna : X86PrivNoAlias s.proc.mm.mem) :
    Wrote W s s := ⟨rfl, MemFrame.refl hna⟩

theorem Wrote.trans {W : Addr → Prop} {s1 s2 s3 : State} (h1 : Wrote W s1 s2)
    (h2 : Wrote W s2 s3) : Wrote W s1 s3 :=
  ⟨h2.pkru.trans h1.pkru, h1.frame.trans h2.frame⟩

theorem Wrote.mono {W W' : Addr → Prop} {s s' : State} (h : Wrote W s s')
    (hW : ∀ x, W x → W' x) : Wrote W' s s' := ⟨h.pkru, h.frame.mono hW⟩

theorem Wrote.perm {W : Addr → Prop} {s s' : State} (h : Wrote W s s') {feat : Features}
    {sp : HostSpan} {acc : Access} (hp : X86SpanPerm feat s sp acc) : X86SpanPerm feat s' sp acc :=
  fun i hi => ⟨(hp i hi).1, by rw [h.pkru, h.frame.check]; exact (hp i hi).2⟩

theorem Wrote.load64 {W : Addr → Prop} {s s' : State} (h : Wrote W s s') {x : Addr}
    (hx : ∀ i, i < 8 → ¬ W (Addr.add x i)) :
    load64 s'.proc.mm.mem x = load64 s.proc.mm.mem x :=
  load64_congr fun i hi => h.frame.read _ (hx i hi)

section TrkLemmas

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {X : Act} {s : State} {σ : St}

theorem Trk.wrote (h : Trk X s σ) : Wrote X.W X.s0 s :=
  ⟨h.is.pkru, by rw [h.is.mem]; exact h.frame⟩

theorem Trk.start {W : Addr → Prop} {stack : HostSpan} {s : State} {e : Addr}
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hss : s.thread.shstk = none) (hna : X86PrivNoAlias s.proc.mm.mem) (hrip : s.cpu.rip = e) :
    Trk ⟨s, W, stack⟩ s
      ⟨e, s.cpu.gpr, s.proc.mm.mem, s.cpu.vec, s.cpu.rflags.cf, s.cpu.rflags.zf⟩ :=
  ⟨⟨hrip, rfl, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩, MemFrame.refl hna⟩

theorem Trk.code (h : Trk X s σ) {x : Addr} {bs : List Byte} (c : CodeK prof.feat X x bs) :
    BytesAt prof.feat s x bs := by
  intro i hi
  obtain ⟨hcan, hchk, hrd⟩ := c.1 i hi
  refine ⟨hcan, ?_, ?_⟩
  · rw [h.is.mem, h.is.pkru, h.frame.check]; exact hchk
  · rw [h.is.mem, h.frame.read _ (c.2 i hi)]; exact hrd

theorem Trk.perm (h : Trk X s σ) {sp : HostSpan} {acc : Access}
    (hp : X86SpanPerm prof.feat X.s0 sp acc) : X86SpanPerm prof.feat s sp acc :=
  h.wrote.perm hp

/-- A step that leaves memory alone. -/
theorem Trk.reg {σ' : St} (h : Trk X s σ)
    (hstep : ExecSteps prof 1 s (fun s' => Is X.s0.cpu.pkru X.s0.cpu.rflags.df s' σ'))
    (hmem : σ'.mem = σ.mem := by rfl) : ExecSteps prof 1 s (fun s' => Trk X s' σ') :=
  hstep.mono fun _ hs => ⟨hs, hmem ▸ h.frame⟩

/-- A step that stores a 64-bit word inside the write set. -/
theorem Trk.wr64 {σ' : St} (h : Trk X s σ)
    (hstep : ExecSteps prof 1 s (fun s' => Is X.s0.cpu.pkru X.s0.cpu.rflags.df s' σ'))
    (x : Addr) (v : BitVec 64) (hW : ∀ i, i < 8 → X.W (Addr.add x i))
    (hmem : σ'.mem = wr64 σ.mem x v := by rfl) :
    ExecSteps prof 1 s (fun s' => Trk X s' σ') :=
  hstep.mono fun _ hs => ⟨hs, hmem ▸ h.frame.wr64 x v hW⟩

/-- An instruction slice of the image is code of `X`. -/
theorem ActIn.code (hwf : RefreshWf a) (hX : ActIn prof a img X) {off : Nat} {bs : List Byte}
    (hs : CodeBuf.SliceAt img off (bs.map byteToU8)) :
    CodeK prof.feat X (a.codeBase.add off) bs := by
  refine ⟨bytesAt_of_sliceAt_x64 hX.env.loaded hs, fun i hi hw => ?_⟩
  have h1 := hs.1
  rw [List.length_map] at h1
  have h2 := hX.env.imgFits
  have hc := hwf.codeCanon
  have hd : a.stackSpan.disjoint a.codeSpan := hwf.stack_code
  have hst := hX.inStack _ hw
  rw [addr_add_add] at hst
  have hn : (a.codeBase.add (off + i)).toNat = a.codeBase.toNat + (off + i) :=
    span_add_toNat (sp := a.codeSpan) hc (show off + i ≤ a.codeLen by omega)
  rw [hn] at hst
  unfold HostSpan.disjoint at hd
  have e1 : a.stackSpan.base = a.stackBase := rfl
  have e2 : a.stackSpan.len = a.stackDepth + 8 := rfl
  have e3 : a.codeSpan.base = a.codeBase := rfl
  have e4 : a.codeSpan.len = a.codeLen := rfl
  rw [e1, e2, e3, e4] at hd
  omega

/-- The activation invariant holds along a tracked path. -/
theorem Trk.env (hwf : RefreshWf a) (hX : ActIn prof a img X) (h : Trk X s σ) :
    HostEnv prof a img s where
  imgFits := hX.env.imgFits
  loaded := by
    intro i hi
    obtain ⟨hcan, hchk, hrd⟩ := hX.env.loaded i hi
    refine ⟨hcan, ?_, ?_⟩
    · rw [h.is.mem, h.is.pkru, h.frame.check]; exact hchk
    · rw [h.is.mem, h.frame.read _ ?_]; exact hrd
      intro hw
      have hst := hX.inStack _ hw
      have h2 := hX.env.imgFits
      have hc := hwf.codeCanon
      have hd : a.stackSpan.disjoint a.codeSpan := hwf.stack_code
      have hn : (a.codeBase.add i).toNat = a.codeBase.toNat + i :=
        span_add_toNat (sp := a.codeSpan) hc (show i ≤ a.codeLen by omega)
      rw [hn] at hst
      unfold HostSpan.disjoint at hd
      have e1 : a.stackSpan.base = a.stackBase := rfl
      have e2 : a.stackSpan.len = a.stackDepth + 8 := rfl
      have e3 : a.codeSpan.base = a.codeBase := rfl
      have e4 : a.codeSpan.len = a.codeLen := rfl
      rw [e1, e2, e3, e4] at hd
      omega
  noAlias := by rw [h.is.mem]; exact h.frame.noalias
  ctxR := h.perm hX.env.ctxR
  ctxW := h.perm hX.env.ctxW
  stackR := h.perm hX.env.stackR
  stackW := h.perm hX.env.stackW
  tf := h.is.tf
  ac := h.is.ac
  shstk := h.is.shstk

/-- The context is outside the write set: its words are the entry words. -/
theorem Trk.ctxAt (hwf : RefreshWf a) (hX : ActIn prof a img X) {cw : Nat → BitVec 64}
    (hctx : CtxWords a X.s0.proc.mm.mem 35 cw) (h : Trk X s σ) (k : Nat) (hk : k < 35) :
    rd64 σ.mem (a.ctx.add (8 * k)) = cw k := by
  have hb := hwf.ctx_lt
  have hs := hwf.stack_lt
  have hd := hwf.ctx_stack_nat
  rw [h.frame.rd64 (fun i hi hw => ?_)]
  · exact hctx k hk
  · have hst := hX.inStack _ hw
    rw [addr_add_add, addr_add_toNat _ _ (by omega)] at hst
    omega

theorem Trk.stackMapped (hX : ActIn prof a img X) (h : Trk X s σ) (i : Nat)
    (hi : i < a.stackDepth + 8) : (σ.mem.map (pageOf (a.stackBase.add i))).isSome = true := by
  have := x86_mapped_of_check_none ((h.perm (prof := prof) hX.env.stackW) i hi).2
  rwa [h.is.mem] at this

end TrkLemmas

#trjitt_verify_axioms ActIn.code
#trjitt_verify_axioms Trk.env
#trjitt_verify_axioms Trk.ctxAt

/-! ## Splitting instruction lists -/

theorem slicesAt_append (img : ByteArray) (xs ys : List (List Byte)) (off : Nat)
    (h : SlicesAt img off (xs ++ ys)) :
    SlicesAt img off xs ∧ SlicesAt img (off + xs.flatten.length) ys := by
  induction xs generalizing off with
  | nil => exact ⟨trivial, by simpa using h⟩
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := h
    obtain ⟨h3, h4⟩ := ih _ h2
    refine ⟨⟨h1, h3⟩, ?_⟩
    rw [List.flatten_cons, List.length_append, ← Nat.add_assoc]
    exact h4

/-- `(if c then g.set r v else g)` as one `set`. -/
theorem gprs_ite_set (c : Bool) (g : Gprs) (r : X64Reg) (v : BitVec 64) :
    (if c then g.set r v else g) = g.set r (if c then v else g.get r) := by
  cases c
  · rcases r with ⟨r, hr⟩
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
    | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
    | n + 16, hr => omega
  · rfl

/-! ## The two window tables -/

/-- Host address of word `j` of the window tables: the read table is words `0..9`, the write
    table words `10..19`; entry `t` of a table is the two words `2t` (`adj_base`) and `2t + 1`
    (`eff_len`). -/
def tblWord (a : X64Abi) (j : Nat) : Addr := a.stackBase.add (a.stackDepth - 264 + (56 + 8 * j))

/-- The bytes of the two window tables, `[frameBase + 56, frameBase + 216)`. -/
def tblW (a : X64Abi) : Addr → Prop := fun x =>
  a.frameBase.toNat + 56 ≤ x.toNat ∧ x.toNat < a.frameBase.toNat + 216

/-- The twenty table words hold `f`. -/
def Tbl (a : X64Abi) (f : Nat → BitVec 64) (m : ZellicX86.Memory) : Prop :=
  ∀ j, j < 20 → rd64 m (tblWord a j) = f j

/-- `f` with word `j` replaced by `v`. -/
def upd (f : Nat → BitVec 64) (j : Nat) (v : BitVec 64) : Nat → BitVec 64 :=
  fun i => if i = j then v else f i

theorem tblW_word {a : X64Abi} (hwf : RefreshWf a) (j : Nat) (hj : j < 20) (i : Nat) (hi : i < 8) :
    tblW a ((tblWord a j).add i) := by
  have hD := hwf.stackRoom
  have hb := hwf.stack_lt
  unfold tblW tblWord
  rw [addr_add_add, addr_add_toNat _ _ (by omega), hwf.frameBase_toNat]
  omega

theorem tblW_inStack {a : X64Abi} (hwf : RefreshWf a) (x : Addr) (hx : tblW a x) :
    a.stackBase.toNat ≤ x.toNat ∧ x.toNat < a.stackBase.toNat + (a.stackDepth + 8) := by
  have hD := hwf.stackRoom
  unfold tblW at hx
  rw [hwf.frameBase_toNat] at hx
  omega

theorem Tbl.write {a : X64Abi} {f : Nat → BitVec 64} {m : ZellicX86.Memory} (hwf : RefreshWf a)
    (h : Tbl a f m) (hna : X86PrivNoAlias m)
    (hmap : ∀ i, i < a.stackDepth + 8 → (m.map (pageOf (a.stackBase.add i))).isSome = true)
    (j : Nat) (hj : j < 20) (v : BitVec 64) : Tbl a (upd f j v) (wr64 m (tblWord a j) v) := by
  have hD := hwf.stackRoom
  have hb := hwf.stack_lt
  intro i hi
  unfold upd
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    exact rd64_wr64_same hna (by unfold tblWord; rw [addr_add_toNat _ _ (by omega)]; omega)
      (fun k hk => by unfold tblWord; rw [addr_add_add]; exact hmap _ (by omega))
  · have hsep : Sep (tblWord a i) 8 (tblWord a j) 8 :=
      sep_span (sp := a.stackSpan) hwf.stackCanon
        (o1 := a.stackDepth - 264 + (56 + 8 * i)) (o2 := a.stackDepth - 264 + (56 + 8 * j))
        (by omega) (by show _ ≤ a.stackDepth + 8; omega) (by show _ ≤ a.stackDepth + 8; omega)
    rw [ite_eq_right hij, rd64_wr64_other hna hsep]
    exact h i hi

/-- `eff_len` of a region of length `l`: zero above `2^32`. -/
def effLenWord (l : BitVec 64) : BitVec 64 := if l.toNat ≤ 2 ^ 32 then l else 0

/-- `adj_base` of entry `tag` for host pointer `p`. -/
def slotAdj (tag : Nat) (p : BitVec 64) : BitVec 64 :=
  if tag = 0 then p else p - (canonicalTagVaddr tag).toBitVec

/-- `eff_len` of entry `tag`: when `check` is set, zero unless the region's base address `rv`
    is the tag's canonical address. -/
def slotEff (tag : Nat) (check : Bool) (l rv : BitVec 64) : BitVec 64 :=
  if check = true ∧ ¬ ((canonicalTagVaddr tag).toBitVec ^^^ rv = 0) then 0 else effLenWord l

@[simp] theorem slotEff_false (tag : Nat) (l rv : BitVec 64) :
    slotEff tag false l rv = effLenWord l := by simp [slotEff]

theorem cmova_eff (l : BitVec 64) :
    (if ccVal .a (decide (l.toNat < ((0x100000000 : UInt64).toBitVec).toNat))
        (l == (0x100000000 : UInt64).toBitVec) = true
      then ((0 : UInt32).toBitVec.setWidth 64) else l) = effLenWord l := by
  have h32 : ((0x100000000 : UInt64).toBitVec) = 4294967296#64 := rfl
  have h0 : ((0 : UInt32).toBitVec.setWidth 64) = 0#64 := rfl
  rw [h32, h0]
  unfold effLenWord ccVal
  rcases Nat.lt_trichotomy l.toNat 4294967296 with h | h | h
  · have h' : l.toNat ≤ 2 ^ 32 := by omega
    simp [h, h']
  · have hl : l = 4294967296#64 := BitVec.eq_of_toNat_eq (by simpa using h)
    subst hl
    decide
  · have h' : ¬ l.toNat ≤ 2 ^ 32 := by omega
    have h'' : ¬ l.toNat < 4294967296 := by omega
    have hne : (l == 4294967296#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      rw [e] at h
      simp at h
    simp [h', h'', hne]

/-! ## The instructions of one table slot -/

def sixInsns (ptrOff lenOff : Int32) : List (List Byte) :=
  [mov64rm rax rdi ptrOff, mov64rm rdx rdi lenOff, Trjitt.Emit.X64Encoder.mov64ri rcx 0x100000000,
   alu64rr .cmp rdx rcx, Trjitt.Emit.X64Encoder.mov32ri rcx 0, cmovcc64rr .a rdx rcx]

def chkInsns (T : UInt64) : List (List Byte) :=
  [Trjitt.Emit.X64Encoder.mov64ri rcx T,
   Trjitt.Emit.X64Encoder.xor64rm rcx rdi ctxOffRodataVaddr,
   Trjitt.Emit.X64Encoder.mov32ri rcx 0, cmovcc64rr .ne rdx rcx]

def subInsns (T : UInt64) : List (List Byte) :=
  [Trjitt.Emit.X64Encoder.mov64ri rcx T, alu64rr .sub rax rcx]

def storeInsns (d1 d2 : Int32) (r1 r2 : X64Reg) : List (List Byte) :=
  [mov64mr rsi d1 r1, mov64mr rsi d2 r2]

/-- The instructions of `emitX64InitRegionSlot b tblOff tag rdi ptrOff lenOff check rsi`, for
    the cases the table helper uses (`check` only with a nonzero tag). -/
def slotInsns (tblOff : Int32) (tag : Nat) (ptrOff lenOff : Int32) (check : Bool) :
    List (List Byte) :=
  sixInsns ptrOff lenOff ++ ((if check then chkInsns (canonicalTagVaddr tag) else []) ++
    ((if tag = 0 then [] else subInsns (canonicalTagVaddr tag)) ++
      storeInsns (tblOff + Int32.ofInt (tag * 16)) (tblOff + Int32.ofInt (tag * 16) + 8) rax rdx))

theorem emitX64InitRegionSlot_bytes (b : CodeBuf) (tblOff : Int32) (tag : Nat)
    (ptrOff lenOff : Int32) (check : Bool) (hct : check = true → tag ≠ 0) :
    (emitX64InitRegionSlot b tblOff tag rdi ptrOff lenOff check rsi).bytes =
      CodeBuf.pushBytes b.bytes ((slotInsns tblOff tag ptrOff lenOff check).flatten.map byteToU8) := by
  unfold emitX64InitRegionSlot slotInsns sixInsns chkInsns subInsns storeInsns
  by_cases ht : tag = 0
  · have hc : check = false := by
      cases check
      · rfl
      · exact absurd ht (hct rfl)
    subst ht; subst hc
    simp only [emitMov64rm_bytes, emitMov64ri_bytes, emitAlu64rr_bytes, emitMov32ri_bytes,
      emitCmovcc64rr_bytes, emitMov64mr_bytes, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.map_append, CodeBuf.pushBytes_append, List.nil_append,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, List.append_assoc, List.cons_append,
      List.flatten_append]
  · have hb : (tag == 0) = false := by simpa using ht
    cases check <;>
    simp only [emitMov64rm_bytes, emitMov64ri_bytes, emitAlu64rr_bytes, emitMov32ri_bytes,
      emitCmovcc64rr_bytes, emitMov64mr_bytes, emitXor64rm_bytes, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.map_append, CodeBuf.pushBytes_append,
      List.nil_append, Bool.false_eq_true, ↓reduceIte, hb, ht, List.append_assoc,
      List.cons_append, List.flatten_append]

#trjitt_verify_axioms Tbl.write
#trjitt_verify_axioms cmova_eff
#trjitt_verify_axioms emitX64InitRegionSlot_bytes

/-! ## Running one table slot -/

theorem ea_ctx {x : BitVec 64} {a : X64Abi} {d : Int32} {o : Nat} (hx : x = a.ctx)
    (hd : d.toBitVec.signExtend 64 = BitVec.ofNat 64 o) :
    x + d.toBitVec.signExtend 64 = Addr.add a.ctxSpan.base o := by
  rw [hx, hd]; rfl

theorem ea_frame {x : BitVec 64} {a : X64Abi} {d : Int32} {o : Nat} (hx : x = a.frameBase)
    (hd : d.toBitVec.signExtend 64 = BitVec.ofNat 64 o) :
    x + d.toBitVec.signExtend 64 = Addr.add a.stackSpan.base (a.stackDepth - 264 + o) := by
  rw [hx]; exact addr_add_sext _ _ d o hd

section Slot

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {cw : Nat → BitVec 64} {X : Act} {s : State}
  {k : Nat} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}

theorem Trk.cast {x y : Addr} {g : Gprs} (e : x = y)
    (h : Trk X s ⟨x, g, mem, vec, cf, zf⟩) : Trk X s ⟨y, g, mem, vec, cf, zf⟩ := e ▸ h

/-- Load pointer and length and clamp the length: `rax := ptr`, `rdx := eff_len`. -/
theorem six_run (hwf : RefreshWf a) (hX : ActIn prof a img X) (hctx : CtxWords a X.s0.proc.mm.mem 35 cw)
    {g : Gprs} (ptrOff lenOff : Int32) (kp kl : Nat) (hkp : kp < 35) (hkl : kl < 35)
    (hpo : ptrOff.toBitVec.signExtend 64 = BitVec.ofNat 64 (8 * kp))
    (hlo : lenOff.toBitVec.signExtend 64 = BitVec.ofNat 64 (8 * kl))
    (hsl : SlicesAt img k (sixInsns ptrOff lenOff))
    (hrdi : g.get rdi = a.ctx)
    (h : Trk X s ⟨a.codeBase.add k, g, mem, vec, cf, zf⟩) :
    ExecReach prof s (fun s' => ∃ g' cf' zf', Keep [rax, rcx, rdx] g g' ∧
      g'.get rax = cw kp ∧ g'.get rdx = effLenWord (cw kl) ∧
      Trk X s' ⟨a.codeBase.add (k + (sixInsns ptrOff lenOff).flatten.length), g', mem, vec,
        cf', zf'⟩) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, -⟩ := hsl
  obtain ⟨v_rax, v_rcx, v_rdx, v_rbx, v_rsp, v_rbp, v_rsi, v_rdi, v_r8, v_r9, v_r10, v_r11,
    v_r12, v_r13, v_r14, v_r15⟩ := g
  change v_rdi = a.ctx at hrdi
  have hp : rd64 mem (Addr.add a.ctxSpan.base (8 * kp)) = cw kp :=
    h.ctxAt hwf hX hctx kp hkp
  have hl : rd64 mem (Addr.add a.ctxSpan.base (8 * kl)) = cw kl :=
    h.ctxAt hwf hX hctx kl hkl
  have st1 := K.mov64rm h.is rax rdi ptrOff _ a.ctxSpan (8 * kp) (h.code (hX.code hwf c1))
    (h.perm hX.env.ctxR) (by show 8 * kp + 8 ≤ 2328; omega) (ea_ctx hrdi hpo) rfl
  rw [hp] at st1
  refine ExecReach.step (h.reg st1) fun s1 h1 => ?_
  kit_norm at h1
  have st2 := K.mov64rm h1.is rdx rdi lenOff _ a.ctxSpan (8 * kl) (h1.code (hX.code hwf c2))
    (h1.perm hX.env.ctxR) (by show 8 * kl + 8 ≤ 2328; omega) (ea_ctx hrdi hlo) rfl
  rw [hl] at st2
  refine ExecReach.step (h1.reg st2) fun s2 h2 => ?_
  kit_norm at h2
  refine ExecReach.step (h2.reg (KX.mov64ri h2.is rcx 0x100000000 _ (h2.code (hX.code hwf c3)) rfl))
    fun s3 h3 => ?_
  kit_norm at h3
  refine ExecReach.step (h3.reg (K.cmp64rr h3.is rdx rcx _ (h3.code (hX.code hwf c4))))
    fun s4 h4 => ?_
  kit_norm at h4
  refine ExecReach.step (h4.reg (KX.mov32ri h4.is rcx 0 _ (h4.code (hX.code hwf c5)) rfl))
    fun s5 h5 => ?_
  kit_norm at h5
  have st6 := K.cmov64 h5.is .a rdx rcx _ (h5.code (hX.code hwf c6)) rfl
  rw [gprs_ite_set] at st6
  refine ExecReach.step (h5.reg st6) fun s6 h6 => ?_
  kit_norm at h6
  refine ExecReach.refl ⟨_, _, _, ?_, ?_, ?_, h6.cast (by rw [← endOff_eq]; rfl)⟩
  · kit_keep
  · rfl
  · exact cmova_eff _

/-- The canonical-address check of the `.rodata` slot: `rdx := 0` unless
    `ctx.rodata_vaddr` is the tag's base. -/
theorem chk_run (hwf : RefreshWf a) (hX : ActIn prof a img X) (hctx : CtxWords a X.s0.proc.mm.mem 35 cw)
    {g : Gprs} (T : UInt64)
    (hsl : SlicesAt img k (chkInsns T))
    (hrdi : g.get rdi = a.ctx)
    (h : Trk X s ⟨a.codeBase.add k, g, mem, vec, cf, zf⟩) :
    ExecReach prof s (fun s' => ∃ g' cf' zf', Keep [rcx, rdx] g g' ∧
      g'.get rdx = (if T.toBitVec ^^^ cw 21 = 0 then g.get rdx
        else 0) ∧
      Trk X s' ⟨a.codeBase.add (k + (chkInsns T).flatten.length), g', mem, vec, cf', zf'⟩) := by
  obtain ⟨c1, c2, c3, c4, -⟩ := hsl
  obtain ⟨v_rax, v_rcx, v_rdx, v_rbx, v_rsp, v_rbp, v_rsi, v_rdi, v_r8, v_r9, v_r10, v_r11,
    v_r12, v_r13, v_r14, v_r15⟩ := g
  change v_rdi = a.ctx at hrdi
  have hv : rd64 mem (Addr.add a.ctxSpan.base (8 * 21)) = cw 21 :=
    h.ctxAt hwf hX hctx 21 (by decide)
  refine ExecReach.step (h.reg (KX.mov64ri h.is rcx T _
    (h.code (hX.code hwf c1)) rfl)) fun s1 h1 => ?_
  kit_norm at h1
  have st2 := KX.xor64rm h1.is rcx rdi ctxOffRodataVaddr _ a.ctxSpan (8 * 21)
    (h1.code (hX.code hwf c2)) (h1.perm hX.env.ctxR) (by show 8 * 21 + 8 ≤ 2328; decide)
    (ea_ctx hrdi (by decide)) rfl
  rw [hv] at st2
  refine ExecReach.step (h1.reg st2) fun s2 h2 => ?_
  kit_norm at h2
  refine ExecReach.step (h2.reg (KX.mov32ri h2.is rcx 0 _ (h2.code (hX.code hwf c3)) rfl))
    fun s3 h3 => ?_
  kit_norm at h3
  have st4 := K.cmov64 h3.is .ne rdx rcx _ (h3.code (hX.code hwf c4)) rfl
  rw [gprs_ite_set] at st4
  refine ExecReach.step (h3.reg st4) fun s4 h4 => ?_
  kit_norm at h4
  refine ExecReach.refl ⟨_, _, _, ?_, ?_, h4.cast (by rw [← endOff_eq]; rfl)⟩
  · kit_keep
  · show (if ccVal .ne false (T.toBitVec ^^^ cw 21 == 0) = true
        then ((0 : UInt32).toBitVec.setWidth 64) else v_rdx) = _
    by_cases hz : T.toBitVec ^^^ cw 21 = 0
    · have hb : (T.toBitVec ^^^ cw 21 == 0) = true := by simpa using hz
      rw [ite_eq_left hz, hb]
      rfl
    · have hb : (T.toBitVec ^^^ cw 21 == 0) = false := by simpa using hz
      rw [ite_eq_right hz, hb]
      rfl

/-- `rax := rax - T`. The base `T` is a variable here: the kernel must never unfold
    `canonicalTagVaddr` of a symbolic tag (a product with the literal `2^32`). -/
theorem sub_run (hwf : RefreshWf a) (hX : ActIn prof a img X) {g : Gprs} (T : UInt64)
    (hsl : SlicesAt img k (subInsns T))
    (h : Trk X s ⟨a.codeBase.add k, g, mem, vec, cf, zf⟩) :
    ExecReach prof s (fun s' => ∃ g' cf' zf', Keep [rax, rcx] g g' ∧
      g'.get rax = g.get rax - T.toBitVec ∧
      Trk X s' ⟨a.codeBase.add (k + (subInsns T).flatten.length), g', mem, vec, cf', zf'⟩) := by
  obtain ⟨c1, c2, -⟩ := hsl
  obtain ⟨v_rax, v_rcx, v_rdx, v_rbx, v_rsp, v_rbp, v_rsi, v_rdi, v_r8, v_r9, v_r10, v_r11,
    v_r12, v_r13, v_r14, v_r15⟩ := g
  refine ExecReach.step (h.reg (KX.mov64ri h.is rcx T _
    (h.code (hX.code hwf c1)) rfl)) fun s1 h1 => ?_
  kit_norm at h1
  refine ExecReach.step (h1.reg (K.sub64rr h1.is rax rcx _ (h1.code (hX.code hwf c2))))
    fun s2 h2 => ?_
  kit_norm at h2
  refine ExecReach.refl ⟨_, _, _, ?_, rfl, h2.cast (by rw [← endOff_eq]; rfl)⟩
  kit_keep

/-- Store `r1` and `r2` into table words `w` and `w + 1`. -/
theorem stores_run (hwf : RefreshWf a) (hX : ActIn prof a img X) {g : Gprs} (d1 d2 : Int32)
    (r1 r2 : X64Reg) (w : Nat)
    (hw : w + 1 < 20)
    (hd1 : d1.toBitVec.signExtend 64 = BitVec.ofNat 64 (56 + 8 * w))
    (hd2 : d2.toBitVec.signExtend 64 = BitVec.ofNat 64 (56 + 8 * (w + 1)))
    (hWt : ∀ j, j < 20 → ∀ i, i < 8 → X.W ((tblWord a j).add i))
    (hsl : SlicesAt img k (storeInsns d1 d2 r1 r2))
    (hrsi : g.get rsi = a.frameBase)
    (h : Trk X s ⟨a.codeBase.add k, g, mem, vec, cf, zf⟩) :
    ExecReach prof s (fun s' => ∃ mem',
      Trk X s' ⟨a.codeBase.add (k + (storeInsns d1 d2 r1 r2).flatten.length), g, mem', vec, cf, zf⟩ ∧
      ∀ f, Tbl a f mem → Tbl a (upd (upd f w (g.get r1)) (w + 1) (g.get r2)) mem') := by
  obtain ⟨c1, c2, -⟩ := hsl
  have hD := hwf.stackRoom
  refine ExecReach.step (h.wr64 (K.mov64mr h.is rsi d1 r1 _ a.stackSpan
    (a.stackDepth - 264 + (56 + 8 * w)) (h.code (hX.code hwf c1)) (h.perm hX.env.stackW)
    (by show _ ≤ a.stackDepth + 8; omega) (ea_frame hrsi hd1) rfl) (tblWord a w) (g.get r1)
    (hWt w (by omega))) fun s1 h1 => ?_
  refine ExecReach.step (h1.wr64 (K.mov64mr h1.is rsi d2 r2 _ a.stackSpan
    (a.stackDepth - 264 + (56 + 8 * (w + 1))) (h1.code (hX.code hwf c2)) (h1.perm hX.env.stackW)
    (by show _ ≤ a.stackDepth + 8; omega) (ea_frame hrsi hd2) rfl) (tblWord a (w + 1)) (g.get r2)
    (hWt (w + 1) hw)) fun s2 h2 => ?_
  refine ExecReach.refl ⟨_, h2.cast (by rw [← endOff_eq]; rfl), fun f ht => ?_⟩
  exact (ht.write hwf h.frame.noalias (h.stackMapped hX) w (by omega) _).write hwf
    h1.frame.noalias (h1.stackMapped hX) (w + 1) hw _

end Slot

#trjitt_verify_axioms six_run
#trjitt_verify_axioms chk_run
#trjitt_verify_axioms sub_run
#trjitt_verify_axioms stores_run

/-! ## One slot, the zeroing pass and the whole helper -/

theorem roDisp_sext : ∀ tag : Nat, tag < 5 →
    (frameOffRoWinTbl + Int32.ofInt (tag * 16)).toBitVec.signExtend 64 =
      BitVec.ofNat 64 (56 + 8 * (2 * tag)) := by decide

theorem roDisp8_sext : ∀ tag : Nat, tag < 5 →
    (frameOffRoWinTbl + Int32.ofInt (tag * 16) + 8).toBitVec.signExtend 64 =
      BitVec.ofNat 64 (56 + 8 * (2 * tag + 1)) := by decide

theorem wrDisp_sext : ∀ tag : Nat, tag < 5 →
    (frameOffWrWinTbl + Int32.ofInt (tag * 16)).toBitVec.signExtend 64 =
      BitVec.ofNat 64 (56 + 8 * (10 + 2 * tag)) := by decide

theorem wrDisp8_sext : ∀ tag : Nat, tag < 5 →
    (frameOffWrWinTbl + Int32.ofInt (tag * 16) + 8).toBitVec.signExtend 64 =
      BitVec.ofNat 64 (56 + 8 * (10 + 2 * tag + 1)) := by decide

section Helper

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {cw : Nat → BitVec 64} {X : Act} {s : State}
  {k : Nat} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}

theorem chk_opt_run (hwf : RefreshWf a) (hX : ActIn prof a img X)
    (hctx : CtxWords a X.s0.proc.mm.mem 35 cw) {g : Gprs} (check : Bool) (T : UInt64)
    (hsl : SlicesAt img k (if check then chkInsns T else []))
    (hrdi : g.get rdi = a.ctx)
    (h : Trk X s ⟨a.codeBase.add k, g, mem, vec, cf, zf⟩) :
    ExecReach prof s (fun s' => ∃ g' cf' zf', Keep [rcx, rdx] g g' ∧
      g'.get rdx = (if check = true ∧ ¬ (T.toBitVec ^^^ cw 21 = 0) then 0
        else g.get rdx) ∧
      Trk X s' ⟨a.codeBase.add (k + (if check then chkInsns T else []).flatten.length), g', mem,
        vec, cf', zf'⟩) := by
  cases check with
  | false => exact ExecReach.refl ⟨g, cf, zf, Keep.refl _ _, by simp, h.cast (by simp)⟩
  | true =>
    refine (chk_run hwf hX hctx T hsl hrdi h).mono ?_
    rintro s1 ⟨g1, cf1, zf1, hk1, hrdx1, h1⟩
    refine ⟨g1, cf1, zf1, hk1, ?_, h1⟩
    rw [hrdx1]
    by_cases hz : T.toBitVec ^^^ cw 21 = 0 <;> simp [hz]

/-- One table slot: words `w`, `w + 1` receive `adj_base` and `eff_len`. -/
theorem slot_run (hwf : RefreshWf a) (hX : ActIn prof a img X) (hctx : CtxWords a X.s0.proc.mm.mem 35 cw)
    {g : Gprs} (tblOff : Int32) (tag : Nat) (ptrOff lenOff : Int32) (check : Bool)
    (w kp kl : Nat) (hkp : kp < 35) (hkl : kl < 35)
    (hpo : ptrOff.toBitVec.signExtend 64 = BitVec.ofNat 64 (8 * kp))
    (hlo : lenOff.toBitVec.signExtend 64 = BitVec.ofNat 64 (8 * kl))
    (hd1 : (tblOff + Int32.ofInt (tag * 16)).toBitVec.signExtend 64 = BitVec.ofNat 64 (56 + 8 * w))
    (hd2 : (tblOff + Int32.ofInt (tag * 16) + 8).toBitVec.signExtend 64 =
      BitVec.ofNat 64 (56 + 8 * (w + 1)))
    (hw : w + 1 < 20)
    (hWt : ∀ j, j < 20 → ∀ i, i < 8 → X.W ((tblWord a j).add i))
    (hsl : SlicesAt img k (slotInsns tblOff tag ptrOff lenOff check))
    (hrdi : g.get rdi = a.ctx) (hrsi : g.get rsi = a.frameBase)
    (h : Trk X s ⟨a.codeBase.add k, g, mem, vec, cf, zf⟩) :
    ExecReach prof s (fun s' => ∃ g' mem' cf' zf', Keep [rax, rcx, rdx] g g' ∧
      Trk X s' ⟨a.codeBase.add (k + (slotInsns tblOff tag ptrOff lenOff check).flatten.length),
        g', mem', vec, cf', zf'⟩ ∧
      ∀ f, Tbl a f mem → Tbl a (upd (upd f w (slotAdj tag (cw kp))) (w + 1)
        (slotEff tag check (cw kl) (cw 21))) mem') := by
  unfold slotInsns at hsl ⊢
  obtain ⟨hs6, hr1⟩ := slicesAt_append _ _ _ _ hsl
  obtain ⟨hsc, hr2⟩ := slicesAt_append _ _ _ _ hr1
  obtain ⟨hss, hst⟩ := slicesAt_append _ _ _ _ hr2
  refine ExecReach.trans (six_run hwf hX hctx ptrOff lenOff kp kl hkp hkl hpo hlo hs6 hrdi h) ?_
  rintro s1 ⟨g1, cf1, zf1, hk1, hrax1, hrdx1, h1⟩
  have hrdi1 : g1.get rdi = a.ctx := (hk1 rdi (by decide)).trans hrdi
  refine ExecReach.trans (chk_opt_run hwf hX hctx check (canonicalTagVaddr tag) hsc hrdi1 h1) ?_
  rintro s2 ⟨g2, cf2, zf2, hk2, hrdx2, h2⟩
  have hk12 : Keep [rax, rcx, rdx] g g2 := hk1.trans (hk2.mono (by decide))
  have hrax2 : g2.get rax = cw kp := (hk2 rax (by decide)).trans hrax1
  have hrdx2' : g2.get rdx = slotEff tag check (cw kl) (cw 21) := by
    rw [hrdx2, hrdx1]; rfl
  have fin : ∀ (s3 : State) (g3 : Gprs) (cf3 zf3 : Bool), Keep [rax, rcx, rdx] g g3 →
      g3.get rax = slotAdj tag (cw kp) →
      g3.get rdx = slotEff tag check (cw kl) (cw 21) →
      Trk X s3 ⟨a.codeBase.add (k + (sixInsns ptrOff lenOff).flatten.length +
        (if check then chkInsns (canonicalTagVaddr tag) else []).flatten.length +
        (if tag = 0 then [] else subInsns (canonicalTagVaddr tag)).flatten.length), g3, mem, vec,
        cf3, zf3⟩ →
      ExecReach prof s3 (fun s' => ∃ g' mem' cf' zf', Keep [rax, rcx, rdx] g g' ∧
        Trk X s' ⟨a.codeBase.add (k + (sixInsns ptrOff lenOff ++
          ((if check then chkInsns (canonicalTagVaddr tag) else []) ++
            ((if tag = 0 then [] else subInsns (canonicalTagVaddr tag)) ++
              storeInsns (tblOff + Int32.ofInt (tag * 16)) (tblOff + Int32.ofInt (tag * 16) + 8)
                rax rdx))).flatten.length), g', mem', vec, cf', zf'⟩ ∧
        ∀ f, Tbl a f mem → Tbl a (upd (upd f w (slotAdj tag (cw kp))) (w + 1)
          (slotEff tag check (cw kl) (cw 21))) mem') := by
    intro s3 g3 cf3 zf3 hk3 hrax3 hrdx3 h3
    have hrsi3 : g3.get rsi = a.frameBase := (hk3 rsi (by decide)).trans hrsi
    refine (stores_run hwf hX _ _ rax rdx w hw hd1 hd2 hWt hst hrsi3 h3).mono ?_
    rintro s4 ⟨m4, h4, ht4⟩
    refine ⟨g3, m4, cf3, zf3, hk3, h4.cast ?_, fun f ht => ?_⟩
    · simp only [List.flatten_append, List.length_append, Nat.add_assoc]
    · have := ht4 f ht
      rwa [hrax3, hrdx3] at this
  by_cases ht : tag = 0
  · subst ht
    exact fin s2 g2 cf2 zf2 hk12 (by rw [hrax2]; rfl) hrdx2' (h2.cast (by simp))
  · rw [ite_eq_right ht] at hss
    refine ExecReach.trans (sub_run hwf hX (canonicalTagVaddr tag) hss h2) ?_
    rintro s3 ⟨g3, cf3, zf3, hk3, hrax3, h3⟩
    refine fin s3 g3 cf3 zf3 (hk12.trans (hk3.mono (by decide))) ?_
      ((hk3 rdx (by decide)).trans hrdx2') (h3.cast (by rw [ite_eq_right ht]))
    rw [hrax3, hrax2]
    unfold slotAdj
    rw [ite_eq_right ht]

/-- A slot that is left out when `skip` is set. -/
theorem slot_opt_run (hwf : RefreshWf a) (hX : ActIn prof a img X)
    (hctx : CtxWords a X.s0.proc.mm.mem 35 cw)
    {g : Gprs} (skip : Bool) (tblOff : Int32) (tag : Nat) (ptrOff lenOff : Int32) (check : Bool)
    (w kp kl : Nat) (hkp : kp < 35) (hkl : kl < 35)
    (hpo : ptrOff.toBitVec.signExtend 64 = BitVec.ofNat 64 (8 * kp))
    (hlo : lenOff.toBitVec.signExtend 64 = BitVec.ofNat 64 (8 * kl))
    (hd1 : (tblOff + Int32.ofInt (tag * 16)).toBitVec.signExtend 64 = BitVec.ofNat 64 (56 + 8 * w))
    (hd2 : (tblOff + Int32.ofInt (tag * 16) + 8).toBitVec.signExtend 64 =
      BitVec.ofNat 64 (56 + 8 * (w + 1)))
    (hw : w + 1 < 20)
    (hWt : ∀ j, j < 20 → ∀ i, i < 8 → X.W ((tblWord a j).add i))
    (hsl : SlicesAt img k (if skip then [] else slotInsns tblOff tag ptrOff lenOff check))
    (hrdi : g.get rdi = a.ctx) (hrsi : g.get rsi = a.frameBase)
    (h : Trk X s ⟨a.codeBase.add k, g, mem, vec, cf, zf⟩) :
    ExecReach prof s (fun s' => ∃ g' mem' cf' zf', Keep [rax, rcx, rdx] g g' ∧
      Trk X s' ⟨a.codeBase.add (k +
        (if skip then [] else slotInsns tblOff tag ptrOff lenOff check).flatten.length),
        g', mem', vec, cf', zf'⟩ ∧
      ∀ f, Tbl a f mem → Tbl a (if skip then f else
        upd (upd f w (slotAdj tag (cw kp))) (w + 1)
          (slotEff tag check (cw kl) (cw 21))) mem') := by
  cases skip with
  | true => exact ExecReach.refl ⟨g, mem, cf, zf, Keep.refl _ _, h.cast (by simp), fun f ht => ht⟩
  | false =>
    exact slot_run hwf hX hctx tblOff tag ptrOff lenOff check w kp kl hkp hkl hpo hlo hd1 hd2 hw
      hWt hsl hrdi hrsi h

/-- The stores that zero one entry of a table. -/
def zeroEntry (tblOff : Int32) (tag : Nat) : List (List Byte) :=
  storeInsns (tblOff + Int32.ofInt (tag * 16)) (tblOff + Int32.ofInt (tag * 16) + 8) rax rax

/-- The entries no region fills: the low tag without rodata, both low tags of the write table, a gapped stack. -/
def zeroInsns (ver : Version) (cfg : AgaveConfig) : List (List Byte) :=
  [alu32rr .xor rax rax] ++ (zeroEntry frameOffRoWinTbl (1 - rodataTagOf ver) ++
    (zeroEntry frameOffWrWinTbl 0 ++ (zeroEntry frameOffWrWinTbl 1 ++
    (if cfg.enableStackFrameGaps then zeroEntry frameOffRoWinTbl 2 ++ zeroEntry frameOffWrWinTbl 2 else []))))

/-- `f` with those entries zero. -/
def zeroed (ver : Version) (cfg : AgaveConfig) (f : Nat → BitVec 64) : Nat → BitVec 64 :=
  let z := fun (f : Nat → BitVec 64) (w : Nat) => upd (upd f w 0) (w + 1) 0
  let f1 := z (z (z f (2 * (1 - rodataTagOf ver))) (10 + 2 * 0)) (10 + 2 * 1)
  if cfg.enableStackFrameGaps then z (z f1 (2 * 2)) (10 + 2 * 2) else f1

/-- The zeroing pass: `rax := 0`, and the entries no region fills become zero. -/
theorem zero_run (hwf : RefreshWf a) (hX : ActIn prof a img X) {g : Gprs} (ver : Version) (cfg : AgaveConfig)
    (hWt : ∀ j, j < 20 → ∀ i, i < 8 → X.W ((tblWord a j).add i))
    (hsl : SlicesAt img k (zeroInsns ver cfg))
    (hrsi : g.get rsi = a.frameBase)
    (h : Trk X s ⟨a.codeBase.add k, g, mem, vec, cf, zf⟩) :
    ExecReach prof s (fun s' => ∃ g' mem' cf' zf', Keep [rax] g g' ∧
      Trk X s' ⟨a.codeBase.add (k + (zeroInsns ver cfg).flatten.length), g', mem', vec, cf', zf'⟩ ∧
      Tbl a (zeroed ver cfg fun j => rd64 mem (tblWord a j)) mem') := by
  unfold zeroInsns at hsl ⊢
  obtain ⟨⟨cx, -⟩, hr0⟩ := slicesAt_append _ _ _ _ hsl
  obtain ⟨hz0, hr1⟩ := slicesAt_append _ _ _ _ hr0
  obtain ⟨hz1, hr2⟩ := slicesAt_append _ _ _ _ hr1
  obtain ⟨hz2, hz3⟩ := slicesAt_append _ _ _ _ hr2
  have stx := K.xor32rr h.is rax rax _ (h.code (hX.code hwf cx)) rfl
  have hx0 : (((g.get rax).setWidth 32 ^^^ (g.get rax).setWidth 32).setWidth 64) = 0#64 := by
    simp
  rw [hx0] at stx
  refine ExecReach.step (h.reg stx) fun s0 h0 => ?_
  have hrax0 : (g.set rax 0#64).get rax = 0 := gprs_get_set_self _ _ _
  have hrsi0 : (g.set rax 0#64).get rsi = a.frameBase :=
    (gprs_get_set_ne g (by decide) _).trans hrsi
  have hk : Keep [rax] g (g.set rax 0#64) := fun r hr =>
    gprs_get_set_ne g (fun e => hr (by rw [← e]; exact List.mem_singleton.mpr rfl)) _
  have ht : 1 - rodataTagOf ver < 5 := by omega
  refine ExecReach.trans (stores_run hwf hX _ _ rax rax (2 * (1 - rodataTagOf ver)) (by omega)
    (roDisp_sext _ ht) (roDisp8_sext _ ht) hWt hz0 hrsi0
    (h0.cast (by simp only [List.flatten_cons, List.flatten_nil, List.append_nil]))) ?_
  rintro s1 ⟨m1, h1, t1⟩
  refine ExecReach.trans (stores_run hwf hX _ _ rax rax (10 + 2 * 0) (by decide)
    (wrDisp_sext 0 (by decide)) (wrDisp8_sext 0 (by decide)) hWt hz1 hrsi0 h1) ?_
  rintro s2 ⟨m2, h2, t2⟩
  refine ExecReach.trans (stores_run hwf hX _ _ rax rax (10 + 2 * 1) (by decide)
    (wrDisp_sext 1 (by decide)) (wrDisp8_sext 1 (by decide)) hWt hz2 hrsi0 h2) ?_
  rintro s3 ⟨m3, h3, t3⟩
  have hT := t3 _ (t2 _ (t1 (fun j => rd64 mem (tblWord a j)) (fun _ _ => rfl)))
  rw [hrax0] at hT
  unfold zeroed
  cases hg : cfg.enableStackFrameGaps with
  | false =>
    refine ExecReach.refl ⟨_, m3, _, _, hk, h3.cast ?_, hT⟩
    simp only [Bool.false_eq_true, ↓reduceIte, zeroEntry, List.flatten_append, List.flatten_nil, List.length_append,
      List.length_nil, Nat.add_zero, Nat.add_assoc]
  | true =>
    rw [hg] at hz3
    obtain ⟨hz3, hz4⟩ := slicesAt_append _ _ _ _ hz3
    refine ExecReach.trans (stores_run hwf hX _ _ rax rax (2 * 2) (by decide)
      (roDisp_sext 2 (by decide)) (roDisp8_sext 2 (by decide)) hWt hz3 hrsi0 h3) ?_
    rintro s4 ⟨m4, h4, t4⟩
    refine (stores_run hwf hX _ _ rax rax (10 + 2 * 2) (by decide)
      (wrDisp_sext 2 (by decide)) (wrDisp8_sext 2 (by decide)) hWt hz4 hrsi0 h4).mono ?_
    rintro s5 ⟨m5, h5, t5⟩
    have hT' := t5 _ (t4 _ hT)
    rw [hrax0] at hT'
    refine ⟨_, m5, _, _, hk, h5.cast ?_, hT'⟩
    simp only [↓reduceIte, zeroEntry, List.flatten_append, List.length_append, Nat.add_assoc]

end Helper

#trjitt_verify_axioms slot_run
#trjitt_verify_axioms zero_run

/-! ## The helper's instructions -/

/-- The instructions of `emitRet (emitX64InitRegionTables ver cfg b rdi 56 136 rsi)`. -/
def tableInsns (ver : Version) (cfg : AgaveConfig) : List (List Byte) :=
  zeroInsns ver cfg ++
  (slotInsns frameOffRoWinTbl (rodataTagOf ver) ctxOffRodataPtr ctxOffRodataLen
      (!ver.lowerRodataVaddr) ++
  ((if cfg.enableStackFrameGaps then []
    else slotInsns frameOffRoWinTbl 2 ctxOffStackPtr ctxOffStackLen false) ++
  (slotInsns frameOffRoWinTbl 3 ctxOffHeapPtr ctxOffHeapLen false ++
  (slotInsns frameOffRoWinTbl 4 ctxOffInputPtr ctxOffInputLen false ++
  ((if cfg.enableStackFrameGaps then []
    else slotInsns frameOffWrWinTbl 2 ctxOffStackWptr ctxOffStackWlen false) ++
  (slotInsns frameOffWrWinTbl 3 ctxOffHeapWptr ctxOffHeapWlen false ++
  (slotInsns frameOffWrWinTbl 4 ctxOffInputWptr ctxOffInputWlen false ++
  [Trjitt.Emit.X64Encoder.ret])))))))

theorem rodataTag_check (ver : Version) : (!ver.lowerRodataVaddr) = true → rodataTagOf ver ≠ 0 := by
  unfold rodataTagOf
  cases ver.lowerRodataVaddr <;> simp

theorem rodataTag_lt (ver : Version) : rodataTagOf ver < 5 := by
  unfold rodataTagOf
  cases ver.lowerRodataVaddr <;> simp

/-- The production window-table helper appends exactly `tableInsns`. -/
theorem refreshHelper_bytes (ver : Version) (cfg : AgaveConfig) (b : CodeBuf) :
    (emitRet (emitX64InitRegionTables ver cfg b rdi frameOffRoWinTbl frameOffWrWinTbl rsi)).bytes =
      CodeBuf.pushBytes b.bytes ((tableInsns ver cfg).flatten.map byteToU8) := by
  unfold emitX64InitRegionTables tableInsns
  have hro := rodataTag_check ver
  cases hg : cfg.enableStackFrameGaps <;>
  simp only [List.foldl, Bool.false_eq_true, ↓reduceIte] <;>
  rw [emitRet_bytes,
    emitX64InitRegionSlot_bytes _ frameOffWrWinTbl 4 ctxOffInputWptr ctxOffInputWlen false (by simp),
    emitX64InitRegionSlot_bytes _ frameOffWrWinTbl 3 ctxOffHeapWptr ctxOffHeapWlen false (by simp)]
  · rw [emitX64InitRegionSlot_bytes _ frameOffWrWinTbl 2 ctxOffStackWptr ctxOffStackWlen false
        (by simp),
      emitX64InitRegionSlot_bytes _ frameOffRoWinTbl 4 ctxOffInputPtr ctxOffInputLen false (by simp),
      emitX64InitRegionSlot_bytes _ frameOffRoWinTbl 3 ctxOffHeapPtr ctxOffHeapLen false (by simp),
      emitX64InitRegionSlot_bytes _ frameOffRoWinTbl 2 ctxOffStackPtr ctxOffStackLen false (by simp),
      emitX64InitRegionSlot_bytes _ frameOffRoWinTbl (rodataTagOf ver) ctxOffRodataPtr
        ctxOffRodataLen (!ver.lowerRodataVaddr) hro]
    simp only [emitMov64mr_bytes, emitAlu32rr_bytes, zeroInsns, zeroEntry, storeInsns, hg, Bool.false_eq_true, ↓reduceIte,
      List.flatten_cons, List.flatten_nil, List.flatten_append, List.map_append,
      CodeBuf.pushBytes_append, List.append_assoc, List.nil_append, List.append_nil,
      List.cons_append]
  · rw [emitX64InitRegionSlot_bytes _ frameOffRoWinTbl 4 ctxOffInputPtr ctxOffInputLen false
        (by simp),
      emitX64InitRegionSlot_bytes _ frameOffRoWinTbl 3 ctxOffHeapPtr ctxOffHeapLen false (by simp),
      emitX64InitRegionSlot_bytes _ frameOffRoWinTbl (rodataTagOf ver) ctxOffRodataPtr
        ctxOffRodataLen (!ver.lowerRodataVaddr) hro]
    simp only [emitMov64mr_bytes, emitAlu32rr_bytes, zeroInsns, zeroEntry, storeInsns, hg, Bool.false_eq_true, ↓reduceIte,
      List.flatten_cons, List.flatten_nil, List.flatten_append, List.map_append,
      CodeBuf.pushBytes_append, List.append_assoc, List.nil_append, List.append_nil,
      List.cons_append]

#trjitt_verify_axioms refreshHelper_bytes

/-! ## What the tables hold -/

/-- Entry `tag` of the read table for guest state `vm`, as `(adj_base, eff_len)`: `.rodata` at
    `rodataTagOf ver` (its length zeroed on `v0..v2` unless `rodata.vaddr` is the tag's base),
    the stack at 2 unless the configuration has stack frame gaps, the heap at 3, the input at 4,
    and zero elsewhere. Lengths above `2^32` are zeroed. -/
def roEntry (a : X64Abi) (ver : Version) (cfg : AgaveConfig) (vm : VmState) (tag : Nat) :
    BitVec 64 × BitVec 64 :=
  if tag = rodataTagOf ver then
    (slotAdj tag a.rodataPtr,
     slotEff tag (!ver.lowerRodataVaddr) (BitVec.ofNat 64 vm.mem.rodata.data.size)
       vm.mem.rodata.vaddr.toBitVec)
  else if tag = 2 then
    (if cfg.enableStackFrameGaps then (0, 0)
     else (slotAdj 2 a.stackPtr, effLenWord (BitVec.ofNat 64 vm.mem.stack.data.size)))
  else if tag = 3 then (slotAdj 3 a.heapPtr, effLenWord (BitVec.ofNat 64 vm.mem.heap.data.size))
  else if tag = 4 then (slotAdj 4 a.inputPtr, effLenWord (BitVec.ofNat 64 vm.mem.input.data.size))
  else (0, 0)

/-- Entry `tag` of the write table when the image is entered: the open parts of stack, heap and input, whose length is zero
    for a region that is not writable; zero for tags 0 and 1. -/
def wrEntry (a : X64Abi) (cfg : AgaveConfig) (vm : VmState) (tag : Nat) : BitVec 64 × BitVec 64 :=
  if tag = 2 then
    (if cfg.enableStackFrameGaps then (0, 0)
     else (slotAdj 2 a.stackPtr, effLenWord (BitVec.ofNat 64
       (openLen vm.mem.stack (a.opened .stack)))))
  else if tag = 3 then
    (slotAdj 3 a.heapPtr, effLenWord (BitVec.ofNat 64
      (openLen vm.mem.heap (a.opened .heap))))
  else if tag = 4 then
    (slotAdj 4 a.inputPtr, effLenWord (BitVec.ofNat 64
      (openLen vm.mem.input (a.opened .input))))
  else (0, 0)

/-- The two five-entry window tables in the entry frame hold the region metadata of `vm`, as the image is entered with it:
    the read table at `[frameBase + 56, +136)`, the write table at `[frameBase + 136, +216)`,
    16 bytes per tag. -/
structure TableRows (a : X64Abi) (ver : Version) (cfg : AgaveConfig) (vm : VmState)
    (m : ZellicX86.Memory) : Prop where
  ro : ∀ tag, tag < 5 →
    load64 m (a.frameBase.add (56 + 16 * tag)) = (roEntry a ver cfg vm tag).1 ∧
    load64 m (a.frameBase.add (56 + 16 * tag + 8)) = (roEntry a ver cfg vm tag).2
  wr : ∀ tag, tag < 5 →
    load64 m (a.frameBase.add (136 + 16 * tag)) = (wrEntry a cfg vm tag).1 ∧
    load64 m (a.frameBase.add (136 + 16 * tag + 8)) = (wrEntry a cfg vm tag).2

/-- The table words the helper leaves when the context words are `cw` and the tables held `f0`, in store order. -/
def tblOver (f0 : Nat → BitVec 64) (ver : Version) (cfg : AgaveConfig) (cw : Nat → BitVec 64) : Nat → BitVec 64 :=
  let f1 := upd (upd f0 (2 * rodataTagOf ver) (slotAdj (rodataTagOf ver) (cw 13)))
    (2 * rodataTagOf ver + 1)
    (slotEff (rodataTagOf ver) (!ver.lowerRodataVaddr) (cw 14) (cw 21))
  let f2 := if cfg.enableStackFrameGaps then f1 else
    upd (upd f1 (2 * 2) (slotAdj 2 (cw 15))) (2 * 2 + 1)
      (slotEff 2 false (cw 16) (cw 21))
  let f3 := upd (upd f2 (2 * 3) (slotAdj 3 (cw 17))) (2 * 3 + 1)
    (slotEff 3 false (cw 18) (cw 21))
  let f4 := upd (upd f3 (2 * 4) (slotAdj 4 (cw 19))) (2 * 4 + 1)
    (slotEff 4 false (cw 20) (cw 21))
  let f5 := if cfg.enableStackFrameGaps then f4 else
    upd (upd f4 (10 + 2 * 2) (slotAdj 2 (cw 25))) (10 + 2 * 2 + 1)
      (slotEff 2 false (cw 26) (cw 21))
  let f6 := upd (upd f5 (10 + 2 * 3) (slotAdj 3 (cw 27))) (10 + 2 * 3 + 1)
    (slotEff 3 false (cw 28) (cw 21))
  upd (upd f6 (10 + 2 * 4) (slotAdj 4 (cw 29))) (10 + 2 * 4 + 1)
    (slotEff 4 false (cw 30) (cw 21))

/-- The table words the helper leaves when the context words are `cw`. -/
def tblWords (ver : Version) (cfg : AgaveConfig) (cw : Nat → BitVec 64) : Nat → BitVec 64 := tblOver (fun _ => 0) ver cfg cw

/-- The words in the tables before do not matter: every entry is filled or zeroed. -/
theorem tblWords_zeroed (ver : Version) (cfg : AgaveConfig) (cw f : Nat → BitVec 64) (j : Nat) (hj : j < 20) :
    tblOver (zeroed ver cfg f) ver cfg cw j = tblWords ver cfg cw j := by
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
      j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨
      j = 19 := by omega
  unfold tblWords tblOver zeroed
  cases hl : ver.lowerRodataVaddr <;> cases hg : cfg.enableStackFrameGaps <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [upd, rodataTagOf, hl]

/-- The table words the helper leaves for guest state `vm`. -/
def tblFinal (a : X64Abi) (ver : Version) (cfg : AgaveConfig) (vm : VmState) : Nat → BitVec 64 :=
  tblWords ver cfg (ctxWord a vm)

theorem tableRows_of_tbl {a : X64Abi} {ver : Version} {cfg : AgaveConfig} {vm : VmState}
    {m : ZellicX86.Memory} (hwf : AbiWf a) (h : Tbl a (tblFinal a ver cfg vm) m) :
    TableRows a ver cfg vm m := by
  have hD := hwf.stackRoom
  refine ⟨fun tag ht => ?_, fun tag ht => ?_⟩
  · have e1 : a.frameBase.add (56 + 16 * tag) = tblWord a (2 * tag) := by
      unfold X64Abi.frameBase tblWord
      rw [addr_add_add]
      exact congrArg _ (by omega)
    have e2 : a.frameBase.add (56 + 16 * tag + 8) = tblWord a (2 * tag + 1) := by
      unfold X64Abi.frameBase tblWord
      rw [addr_add_add]
      exact congrArg _ (by omega)
    rw [e1, e2, ← rd64_eq_load64, ← rd64_eq_load64, h _ (by omega), h _ (by omega)]
    have hc : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 := by omega
    unfold tblFinal tblWords tblOver roEntry
    cases hl : ver.lowerRodataVaddr <;> cases hg : cfg.enableStackFrameGaps <;>
      rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      simp [upd, rodataTagOf, hl, hg, ctxWord]
  · have e1 : a.frameBase.add (136 + 16 * tag) = tblWord a (10 + 2 * tag) := by
      unfold X64Abi.frameBase tblWord
      rw [addr_add_add]
      exact congrArg _ (by omega)
    have e2 : a.frameBase.add (136 + 16 * tag + 8) = tblWord a (10 + 2 * tag + 1) := by
      unfold X64Abi.frameBase tblWord
      rw [addr_add_add]
      exact congrArg _ (by omega)
    rw [e1, e2, ← rd64_eq_load64, ← rd64_eq_load64, h _ (by omega), h _ (by omega)]
    have hc : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 := by omega
    unfold tblFinal tblWords tblOver wrEntry
    cases hl : ver.lowerRodataVaddr <;> cases hg : cfg.enableStackFrameGaps <;>
      rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      simp [upd, rodataTagOf, hl, hg, ctxWord]

#trjitt_verify_axioms tableRows_of_tbl

/-- **The two window tables in the entry frame are those of the context**: word `j` is what the helper makes of the region
    fields that the context holds now. -/
def WinTables (a : X64Abi) (ver : Version) (cfg : AgaveConfig) (m : ZellicX86.Memory) : Prop :=
  Tbl a (tblWords ver cfg fun k => load64 m (a.ctx.add (8 * k))) m

/-- The context words the window tables are made of: region pointers and lengths, the rodata
    address and the store views. -/
abbrev RegionWord (k : Nat) : Prop := (13 ≤ k ∧ k ≤ 21) ∨ (25 ≤ k ∧ k ≤ 30)

theorem tblWords_congr {ver : Version} {cfg : AgaveConfig} {cw cw' : Nat → BitVec 64}
    (h : ∀ k, RegionWord k → cw k = cw' k) : tblWords ver cfg cw = tblWords ver cfg cw' := by
  unfold tblWords tblOver
  rw [h 13 (by decide), h 14 (by decide), h 15 (by decide), h 16 (by decide), h 17 (by decide),
    h 18 (by decide), h 19 (by decide), h 20 (by decide), h 21 (by decide), h 25 (by decide),
    h 26 (by decide), h 27 (by decide), h 28 (by decide), h 29 (by decide), h 30 (by decide)]

/-- Tables stay those of the context while neither changes. -/
theorem WinTables.congr {a : X64Abi} {ver : Version} {cfg : AgaveConfig} {m m' : ZellicX86.Memory} (h : WinTables a ver cfg m)
    (ht : ∀ o, 56 ≤ o → o + 8 ≤ 216 → load64 m' (a.frameBase.add o) = load64 m (a.frameBase.add o))
    (hc : ∀ k, RegionWord k → load64 m' (a.ctx.add (8 * k)) = load64 m (a.ctx.add (8 * k))) : WinTables a ver cfg m' := by
  intro j hj
  have e : tblWord a j = a.frameBase.add (56 + 8 * j) := (addr_add_add _ _ _).symm
  have h1 : rd64 m' (tblWord a j) = rd64 m (tblWord a j) := by
    rw [e]; exact ht _ (by omega) (by omega)
  exact h1.trans ((h j hj).trans (congrFun (tblWords_congr fun k hk => (hc k hk).symm) j))

/-! ## The helper -/

/-- The window-table helper called from any depth of the native stack: with `rdi = ctx`,
    `rsi = frameBase` and the return address `retIp` at `rsp = stackBase + o` below the tables,
    it returns having changed only `rax`, `rcx`, `rdx`, `rsp` and the 160 table bytes, and the
    tables hold `tblWords` of the 35 context words `cw`. -/
theorem refreshHelper_words (prof : Profile) (a : X64Abi) (img : ByteArray)
    (cw : Nat → BitVec 64) (b : CodeBuf) (ver : Version) (cfg : AgaveConfig) (off o : Nat)
    (hwf : RefreshWf a)
    (hem : EmittedAt b (emitRet (emitX64InitRegionTables ver cfg b rdi
      frameOffRoWinTbl frameOffWrWinTbl rsi)) img off)
    (retIp : Addr) (s : State) (hrip : s.cpu.rip = a.codeBase.add off)
    (henv : HostEnv prof a img s) (hctx : CtxWords a s.proc.mm.mem 35 cw)
    (hrdi : s.cpu.gpr.get rdi = a.ctx) (hrsi : s.cpu.gpr.get rsi = a.frameBase)
    (ho : o + 8 ≤ a.stackDepth - 264 + 56)
    (hrsp : s.cpu.gpr.get rsp = a.stackBase.add o)
    (hretw : rd64 s.proc.mm.mem (a.stackBase.add o) = retIp)
    (hcan : Addr.canonical prof.feat.la57 retIp = true) :
    ExecReach prof s (fun s' => ∃ g' m' cf' zf',
      Trk ⟨s, tblW a, a.stackSpan⟩ s' ⟨retIp, g', m', s.cpu.vec, cf', zf'⟩ ∧
      Keep [rax, rcx, rdx, rsp] s.cpu.gpr g' ∧ g'.get rsp = a.stackBase.add (o + 8) ∧
      Tbl a (tblWords ver cfg cw) m') := by
  have hD := hwf.stackRoom
  have hb := hwf.stack_lt
  have hF := hwf.frameBase_toNat
  have hsl := slicesAt_of_flatten img (tableInsns ver cfg) off
    (hem.to_sliceAt (refreshHelper_bytes ver cfg b)).1
  unfold tableInsns at hsl
  obtain ⟨hz, r1⟩ := slicesAt_append _ _ _ _ hsl
  obtain ⟨q1, r2⟩ := slicesAt_append _ _ _ _ r1
  obtain ⟨q2, r3⟩ := slicesAt_append _ _ _ _ r2
  obtain ⟨q3, r4⟩ := slicesAt_append _ _ _ _ r3
  obtain ⟨q4, r5⟩ := slicesAt_append _ _ _ _ r4
  obtain ⟨q5, r6⟩ := slicesAt_append _ _ _ _ r5
  obtain ⟨q6, r7⟩ := slicesAt_append _ _ _ _ r6
  obtain ⟨q7, ⟨cret, -⟩⟩ := slicesAt_append _ _ _ _ r7
  have hX : ActIn prof a img ⟨s, tblW a, a.stackSpan⟩ := ⟨henv, tblW_inStack hwf⟩
  have hWt : ∀ j, j < 20 → ∀ i, i < 8 → (Act.W ⟨s, tblW a, a.stackSpan⟩) ((tblWord a j).add i) :=
    tblW_word hwf
  have h0 : Trk ⟨s, tblW a, a.stackSpan⟩ s
      ⟨a.codeBase.add off, s.cpu.gpr, s.proc.mm.mem, s.cpu.vec, s.cpu.rflags.cf,
        s.cpu.rflags.zf⟩ :=
    Trk.start henv.tf henv.ac henv.shstk henv.noAlias hrip
  refine ExecReach.trans (zero_run hwf hX ver cfg hWt hz hrsi h0) ?_
  rintro s1 ⟨g1, m1, cf1, zf1, k1, h1, t1⟩
  have k1' : Keep [rax, rcx, rdx] s.cpu.gpr g1 := k1.mono (by decide)
  refine ExecReach.trans (slot_run hwf hX hctx frameOffRoWinTbl (rodataTagOf ver) ctxOffRodataPtr
    ctxOffRodataLen (!ver.lowerRodataVaddr) (2 * rodataTagOf ver) 13 14 (by decide) (by decide)
    (by decide) (by decide) (roDisp_sext _ (rodataTag_lt ver)) (roDisp8_sext _ (rodataTag_lt ver))
    (by have := rodataTag_lt ver; omega) hWt q1 ((k1' rdi (by decide)).trans hrdi)
    ((k1' rsi (by decide)).trans hrsi) h1) ?_
  rintro s2 ⟨g2, m2, cf2, zf2, k2, h2, t2⟩
  have k2' := k1'.trans k2
  refine ExecReach.trans (slot_opt_run hwf hX hctx cfg.enableStackFrameGaps frameOffRoWinTbl 2
    ctxOffStackPtr ctxOffStackLen false (2 * 2) 15 16 (by decide) (by decide) (by decide)
    (by decide) (roDisp_sext 2 (by decide)) (roDisp8_sext 2 (by decide)) (by decide) hWt q2
    ((k2' rdi (by decide)).trans hrdi) ((k2' rsi (by decide)).trans hrsi) h2) ?_
  rintro s3 ⟨g3, m3, cf3, zf3, k3, h3, t3⟩
  have k3' := k2'.trans k3
  refine ExecReach.trans (slot_run hwf hX hctx frameOffRoWinTbl 3 ctxOffHeapPtr ctxOffHeapLen
    false (2 * 3) 17 18 (by decide) (by decide) (by decide) (by decide)
    (roDisp_sext 3 (by decide)) (roDisp8_sext 3 (by decide)) (by decide) hWt q3
    ((k3' rdi (by decide)).trans hrdi) ((k3' rsi (by decide)).trans hrsi) h3) ?_
  rintro s4 ⟨g4, m4, cf4, zf4, k4, h4, t4⟩
  have k4' := k3'.trans k4
  refine ExecReach.trans (slot_run hwf hX hctx frameOffRoWinTbl 4 ctxOffInputPtr ctxOffInputLen
    false (2 * 4) 19 20 (by decide) (by decide) (by decide) (by decide)
    (roDisp_sext 4 (by decide)) (roDisp8_sext 4 (by decide)) (by decide) hWt q4
    ((k4' rdi (by decide)).trans hrdi) ((k4' rsi (by decide)).trans hrsi) h4) ?_
  rintro s5 ⟨g5, m5, cf5, zf5, k5, h5, t5⟩
  have k5' := k4'.trans k5
  refine ExecReach.trans (slot_opt_run hwf hX hctx cfg.enableStackFrameGaps frameOffWrWinTbl 2
    ctxOffStackWptr ctxOffStackWlen false (10 + 2 * 2) 25 26 (by decide) (by decide) (by decide)
    (by decide) (wrDisp_sext 2 (by decide)) (wrDisp8_sext 2 (by decide)) (by decide) hWt q5
    ((k5' rdi (by decide)).trans hrdi) ((k5' rsi (by decide)).trans hrsi) h5) ?_
  rintro s6 ⟨g6, m6, cf6, zf6, k6, h6, t6⟩
  have k6' := k5'.trans k6
  refine ExecReach.trans (slot_run hwf hX hctx frameOffWrWinTbl 3 ctxOffHeapWptr ctxOffHeapWlen
    false (10 + 2 * 3) 27 28 (by decide) (by decide) (by decide) (by decide)
    (wrDisp_sext 3 (by decide)) (wrDisp8_sext 3 (by decide)) (by decide) hWt q6
    ((k6' rdi (by decide)).trans hrdi) ((k6' rsi (by decide)).trans hrsi) h6) ?_
  rintro s7 ⟨g7, m7, cf7, zf7, k7, h7, t7⟩
  have k7' := k6'.trans k7
  refine ExecReach.trans (slot_run hwf hX hctx frameOffWrWinTbl 4 ctxOffInputWptr ctxOffInputWlen
    false (10 + 2 * 4) 29 30 (by decide) (by decide) (by decide) (by decide)
    (wrDisp_sext 4 (by decide)) (wrDisp8_sext 4 (by decide)) (by decide) hWt q7
    ((k7' rdi (by decide)).trans hrdi) ((k7' rsi (by decide)).trans hrsi) h7) ?_
  rintro s8 ⟨g8, m8, cf8, zf8, k8, h8, t8⟩
  have k8' := k7'.trans k8
  have hT : Tbl a (tblWords ver cfg cw) m8 := fun j hj =>
    ((t8 _ (t7 _ (t6 _ (t5 _ (t4 _ (t3 _ (t2 _ t1))))))) j hj).trans (tblWords_zeroed ver cfg cw _ j hj)
  have hsp : g8.get rsp = Addr.add a.stackSpan.base o := (k8' rsp (by decide)).trans hrsp
  have hret : rd64 m8 (Addr.add a.stackSpan.base o) = retIp := by
    refine (h8.frame.rd64 (fun i hi hw => ?_)).trans hretw
    have hw' : a.frameBase.toNat + 56 ≤ ((a.stackBase.add o).add i).toNat ∧
        ((a.stackBase.add o).add i).toNat < a.frameBase.toNat + 216 := hw
    rw [addr_add_add, addr_add_toNat _ _ (by omega), hF] at hw'
    omega
  have st := K.ret h8.is a.stackSpan o (h8.code (hX.code hwf cret))
    (h8.perm hX.env.stackR) (by show _ ≤ a.stackDepth + 8; omega) hsp (by rw [hret]; exact hcan)
  rw [hret] at st
  refine ExecReach.of_steps (st.mono fun s9 h9 => ?_)
  refine ⟨_, _, _, _, ⟨h9, h8.frame⟩, ?_, gprs_get_set_self _ _ _, hT⟩
  intro r hr
  rw [gprs_get_set_ne _ (fun e => hr (by rw [← e]; decide))]
  exact k8' r (fun h => hr (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    rcases h with h | h | h <;> simp [h]))

/-- The 272 host stack bytes below the return address: saved registers, entry frame and one
    helper return address. -/
def stkW (a : X64Abi) : Addr → Prop := fun x =>
  a.stackBase.toNat + (a.stackDepth - 272) ≤ x.toNat ∧ x.toNat < a.stackBase.toNat + a.stackDepth

theorem tblW_stkW {a : X64Abi} (hwf : AbiWf a) (x : Addr) (hx : tblW a x) : stkW a x := by
  have hD := hwf.stackRoom
  unfold tblW at hx
  rw [X64Abi.frameBase_toNat hwf] at hx
  unfold stkW; omega

/-- The context is outside of what the prologue and its helper write. -/
theorem ctx_of_stkW {a : X64Abi} {W : Addr → Prop} {s s' : State} (hwf : AbiWf a) (hw : Wrote W s s') (hW : ∀ x, W x → stkW a x) {k : Nat} (hk : k < 35) :
    load64 s'.proc.mm.mem (a.ctx.add (8 * k)) = load64 s.proc.mm.mem (a.ctx.add (8 * k)) := by
  have hb := hwf.ctx_lt
  have hs := hwf.stack_lt
  have hd := hwf.ctx_stack_nat
  refine hw.load64 fun i hi hx => ?_
  have hst := hW _ hx
  unfold stkW at hst
  rw [addr_add_add, addr_add_toNat _ _ (by omega)] at hst
  omega

/-- What the helper leaves are the tables of the context. -/
theorem WinTables.of_tbl {a : X64Abi} {ver : Version} {cfg : AgaveConfig} {s s' : State} (hwf : AbiWf a) (hw : Wrote (tblW a) s s')
    (h : Tbl a (tblWords ver cfg fun k => load64 s.proc.mm.mem (a.ctx.add (8 * k))) s'.proc.mm.mem) : WinTables a ver cfg s'.proc.mm.mem := fun j hj =>
  (h j hj).trans (congrFun (tblWords_congr fun k hk => (ctx_of_stkW hwf hw (tblW_stkW hwf) (by unfold RegionWord at hk; omega)).symm) j)

/-- **The helper as a call from any stack depth.** -/
theorem refreshHelper_call (prof : Profile) (a : X64Abi) (img : ByteArray)
    (b : CodeBuf) (ver : Version) (cfg : AgaveConfig) (off ro : Nat) (hwf : AbiWf a)
    (hem : EmittedAt b (emitRet (emitX64InitRegionTables ver cfg b rdi
      frameOffRoWinTbl frameOffWrWinTbl rsi)) img off)
    (retIp : Addr) (s : State) (hrip : s.cpu.rip = a.codeBase.add off)
    (henv : HostEnv prof a img s) (hctxReg : s.cpu.gpr.get rdi = a.ctx)
    (hframeReg : s.cpu.gpr.get rsi = a.frameBase)
    (hsp0 : s.cpu.gpr.get rsp = a.stackBase.add ro) (hro : ro + 208 + 8 ≤ a.stackDepth)
    (hret0 : load64 s.proc.mm.mem (a.stackBase.add ro) = retIp)
    (hcan : Addr.canonical prof.feat.la57 retIp = true) :
    ExecReach prof s (fun s' => HostEnv prof a img s' ∧ s'.cpu.rip = retIp ∧
      s'.cpu.gpr.get rsp = a.stackBase.add (ro + 8) ∧
      (∀ r : X64Reg, r ≠ rax → r ≠ rcx → r ≠ rdx → r ≠ rsp →
        s'.cpu.gpr.get r = s.cpu.gpr.get r) ∧
      Wrote (tblW a) s s' ∧ WinTables a ver cfg s'.proc.mm.mem ∧
      s'.cpu.rflags.df = s.cpu.rflags.df) := by
  refine (refreshHelper_words prof a img (fun k => load64 s.proc.mm.mem (a.ctx.add (8 * k))) b ver
    cfg off ro hwf.refresh hem retIp s hrip henv (fun _ _ => rfl) hctxReg hframeReg (by omega) hsp0
    hret0 hcan).mono ?_
  rintro s9 ⟨g9, m9, cf9, zf9, t9, k9, hsp9, hT⟩
  have hX : ActIn prof a img ⟨s, tblW a, a.stackSpan⟩ := ⟨henv, tblW_inStack hwf.refresh⟩
  have eg : s9.cpu.gpr = g9 := t9.is.gpr
  have em : s9.proc.mm.mem = m9 := t9.is.mem
  refine ⟨t9.env hwf.refresh hX, t9.is.rip, by rw [eg]; exact hsp9, fun r h1 h2 h3 h4 => ?_, t9.wrote,
    ?_, t9.is.df⟩
  · rw [eg]; exact k9 r (by simp [h1, h2, h3, h4])
  · refine .of_tbl hwf t9.wrote ?_
    rw [em]; exact hT

/-- **The production window-table helper.** Wherever `emitRet (emitX64InitRegionTables ...)`
    sits in a loaded image, calling it with `rdi = ctx` and `rsi = frameBase` returns to the
    caller having changed only `rax`, `rcx`, `rdx`, `rsp` and the 160 table bytes, and leaves
    the two tables of the context: for every placement, guest state,
    version and configuration. -/
theorem refreshHelper_run (prof : Profile) (a : X64Abi) (img : ByteArray) (vm : VmState)
    (b : CodeBuf) (ver : Version) (cfg : AgaveConfig) (off : Nat) (hwf : AbiWf a)
    (hem : EmittedAt b (emitRet (emitX64InitRegionTables ver cfg b rdi
      frameOffRoWinTbl frameOffWrWinTbl rsi)) img off)
    (retIp : Addr) (s : State) (hrip : s.cpu.rip = a.codeBase.add off)
    (hpre : RefreshPre prof a img vm retIp s) :
    ExecReach prof s (fun s' => RefreshPost prof a img retIp s s' ∧ Wrote (tblW a) s s' ∧
      WinTables a ver cfg s'.proc.mm.mem ∧ s'.cpu.rflags.df = s.cpu.rflags.df) := by
  have hD := hwf.stackRoom
  refine (refreshHelper_words prof a img (fun k => load64 s.proc.mm.mem (a.ctx.add (8 * k))) b ver cfg off (a.stackDepth - 272)
    hwf.refresh hem retIp s hrip hpre.env (fun _ _ => rfl) hpre.ctxReg hpre.frameReg (by omega)
    hpre.sp hpre.ret hpre.retCanon).mono ?_
  rintro s9 ⟨g9, m9, cf9, zf9, t9, k9, hsp9, hT⟩
  have hX : ActIn prof a img ⟨s, tblW a, a.stackSpan⟩ := ⟨hpre.env, tblW_inStack hwf.refresh⟩
  have eg : s9.cpu.gpr = g9 := t9.is.gpr
  have em : s9.proc.mm.mem = m9 := t9.is.mem
  refine ⟨⟨t9.env hwf.refresh hX, t9.is.rip, ?_, ?_, ?_⟩, t9.wrote, ?_, t9.is.df⟩
  · rw [eg, hsp9]
    show Addr.add a.stackBase (a.stackDepth - 272 + 8) = Addr.add a.stackBase (a.stackDepth - 264)
    rw [show a.stackDepth - 272 + 8 = a.stackDepth - 264 by omega]
  · intro r hr1 hr2 hr3 hr4
    rw [eg]
    exact k9 r (by simp [hr1, hr2, hr3, hr4])
  · intro x hx
    rw [em]
    exact t9.frame.read x hx
  · refine .of_tbl hwf t9.wrote ?_
    rw [em]; exact hT

/-- `RefreshSpec` holds of the production helper. -/
theorem refreshHelper_spec (prof : Profile) (a : X64Abi) (img : ByteArray) (vm : VmState)
    (b : CodeBuf) (ver : Version) (cfg : AgaveConfig) (off : Nat) (hwf : AbiWf a)
    (hem : EmittedAt b (emitRet (emitX64InitRegionTables ver cfg b rdi
      frameOffRoWinTbl frameOffWrWinTbl rsi)) img off) :
    RefreshSpec prof a img vm (a.codeBase.add off) := fun retIp s hrip hpre =>
  (refreshHelper_run prof a img vm b ver cfg off hwf hem retIp s hrip hpre).mono fun _ h => h.1

#trjitt_verify_axioms refreshHelper_words
#trjitt_verify_axioms refreshHelper_call
#trjitt_verify_axioms refreshHelper_run
#trjitt_verify_axioms refreshHelper_spec

/-! ## Steps of the prologue -/

namespace KX

variable {prof : Profile} {pk : BitVec 32} {df : Bool} {s : State} {e : Addr} {k : Nat}
  {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}

/-- `JMP rel8`. -/
theorem jmp8 (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (off : Int8) (k' kt : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (jmpRel8 off))
    (hkt : Addr.add e k' + off.toBitVec.signExtend 64 = Addr.add e kt)
    (hcan : Addr.canonical prof.feat.la57 (Addr.add e kt) = true)
    (hk : k + 2 = k' := by rfl) :
    ExecSteps prof 1 s (fun s' => Is pk df s' ⟨Addr.add e kt, g, mem, vec, cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_jmpRel8 prof.feat f off) ?_
  have hsext : BitVec.ofNat 64 (Decode.sext 8 64 off.toUInt8.toNat) = off.toBitVec.signExtend 64 :=
    decode_sext8_64_toNat off.toBitVec
  have hnext : Addr.add s.cpu.rip 2 = Addr.add e k' := rip_step hrip hk
  have hcan' : Addr.canonical prof.feat.la57
      (Addr.add s.cpu.rip 2 + off.toBitVec.signExtend 64) = true := by
    rw [hnext, hkt]; exact hcan
  trjitt_x86_req
  simp only [hsext, hcan', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨?_, rfl, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  simp only [hsext]
  rw [← hkt, ← hnext]

/-- `LEA r64, [base + idx * 2^scale + disp]`. -/
theorem lea64Sib (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst base idx : X64Reg)
    (scaleLog2 : Fin 4) (disp : Int32) (hidx_ne : idx ≠ rsp) (k' : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k)
      (Trjitt.Emit.X64Encoder.lea64Sib dst base idx scaleLog2 disp))
    (hk : k + (Trjitt.Emit.X64Encoder.lea64Sib dst base idx scaleLog2 disp).length = k') :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e k', g.set dst (g.get base + g.get idx * BitVec.ofNat 64 (2 ^ scaleLog2.val) +
        disp.toBitVec.signExtend 64), mem, vec, cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc
    (fun f => decode_lea64Sib prof.feat f dst base idx scaleLog2 disp hidx_ne) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.lea, effOffset]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip hk, ?_, rfl, rfl, rfl, rfl, by simp [htf], by simp [hac], rfl,
    rfl, hss⟩⟩
  simp [hsext]

end KX

#trjitt_verify_axioms KX.jmp8
#trjitt_verify_axioms KX.lea64Sib

/-- The frame word caching guest `r10` (`[frameBase + 32]`). -/
def r10W (a : X64Abi) : Addr → Prop := fun x =>
  a.stackBase.toNat + (a.stackDepth - 232) ≤ x.toNat ∧
  x.toNat < a.stackBase.toNat + (a.stackDepth - 224)

theorem stkW_inStack {a : X64Abi} (x : Addr) (hx : stkW a x) :
    a.stackBase.toNat ≤ x.toNat ∧ x.toNat < a.stackBase.toNat + (a.stackDepth + 8) := by
  unfold stkW at hx; omega

theorem r10W_stkW {a : X64Abi} (hwf : AbiWf a) (x : Addr) (hx : r10W a x) : stkW a x := by
  have hD := hwf.stackRoom
  unfold r10W at hx
  unfold stkW; omega

theorem slot_toNat {a : X64Abi} (hwf : AbiWf a) (j i : Nat) (hi : i < 8) :
    ((a.slot j).add i).toNat = a.stackBase.toNat + (a.stackDepth - 8 * j + i) := by
  have hb := hwf.stack_lt
  unfold X64Abi.slot
  rw [addr_add_add, addr_add_toNat _ _ (by omega)]

theorem stkW_slot {a : X64Abi} (hwf : AbiWf a) (j : Nat) (h1 : 1 ≤ j) (h34 : j ≤ 34) (i : Nat)
    (hi : i < 8) : stkW a ((a.slot j).add i) := by
  have hD := hwf.stackRoom
  unfold stkW
  rw [slot_toNat hwf j i hi]
  omega

theorem r10W_slot {a : X64Abi} (hwf : AbiWf a) (i : Nat) (hi : i < 8) :
    r10W a ((a.slot 29).add i) := by
  have hD := hwf.stackRoom
  unfold r10W
  rw [slot_toNat hwf 29 i hi]
  omega

theorem slot_succ {a : X64Abi} (hwf : AbiWf a) (j : Nat) (hj : j < 34) :
    a.slot j = a.stackBase.add (a.stackDepth - 8 * (j + 1) + 8) := by
  have hD := hwf.stackRoom
  unfold X64Abi.slot
  exact congrArg _ (by omega)

theorem Slots.wr {a : X64Abi} {vm : VmState} {m : ZellicX86.Memory} {S : List Nat}
    (hwf : AbiWf a) (h : Slots a vm m S) (hna : X86PrivNoAlias m)
    (hmap : ∀ i, i < a.stackDepth + 8 → (m.map (pageOf (a.stackBase.add i))).isSome = true)
    (j : Nat) (hj : j ≤ 34) (hS : ∀ i ∈ S, i ≤ 34 ∧ i ≠ j) (v : BitVec 64)
    (hv : v = frameWord a vm j) : Slots a vm (wr64 m (a.slot j) v) (j :: S) := by
  obtain ⟨hw, hr⟩ := h.write hwf hna hmap j hj hS v
  intro i hi
  rcases List.mem_cons.mp hi with rfl | hi'
  · exact hr.trans hv
  · exact hw i hi'

theorem EntryCtx.of_wrote {a : X64Abi} {vm : VmState} {W : Addr → Prop} {s s' : State}
    (hwf : AbiWf a) (h : EntryCtx a vm s.proc.mm.mem) (hw : Wrote W s s')
    (hW : ∀ x, W x → stkW a x) : EntryCtx a vm s'.proc.mm.mem :=
  ⟨fun k hk => (ctx_of_stkW hwf hw hW hk).trans (h.word k hk)⟩

theorem WinTables.of_wrote {a : X64Abi} {ver : Version} {cfg : AgaveConfig}
    {s s' : State} (hwf : AbiWf a) (h : WinTables a ver cfg s.proc.mm.mem)
    (hw : Wrote (r10W a) s s') : WinTables a ver cfg s'.proc.mm.mem := by
  have hD := hwf.stackRoom
  have hb := hwf.stack_lt
  have hF := X64Abi.frameBase_toNat hwf
  have key : ∀ o, 56 ≤ o → o + 8 ≤ 216 →
      load64 s'.proc.mm.mem (a.frameBase.add o) = load64 s.proc.mm.mem (a.frameBase.add o) := by
    intro o h1 h2
    refine hw.load64 (fun i hi hx => ?_)
    unfold r10W at hx
    rw [addr_add_add, addr_add_toNat _ _ (by omega), hF] at hx
    omega
  exact h.congr key fun k hk => ctx_of_stkW hwf hw (r10W_stkW hwf) (by unfold RegionWord at hk; omega)

section Pro

variable {prof : Profile} {a : X64Abi} {img : ByteArray} {vm : VmState} {X : Act} {s : State}
  {k : Nat} {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool} {S : List Nat}

/-- `push r` into stack word `j`. -/
theorem Trk.pushSlot (hwf : AbiWf a) (hX : ActIn prof a img X)
    (h : Trk X s ⟨a.codeBase.add k, g, mem, vec, cf, zf⟩) (hs : Slots a vm mem S)
    (r : X64Reg) (j : Nat)
    (h1 : 1 ≤ j) (hj : j ≤ 34) (hS : ∀ i ∈ S, i ≤ 34 ∧ i ≠ j) (hv : g.get r = frameWord a vm j)
    (hW : ∀ i, i < 8 → X.W ((a.slot j).add i))
    (hc : CodeBuf.SliceAt img k ((Trjitt.Emit.X64Encoder.push64 r).map byteToU8))
    (hsp : g.get rsp = a.stackBase.add (a.stackDepth - 8 * j + 8)) :
    ExecSteps prof 1 s (fun s' => ∃ mem',
      Trk X s' ⟨a.codeBase.add (k + (Trjitt.Emit.X64Encoder.push64 r).length),
        g.set rsp (a.slot j), mem', vec, cf, zf⟩ ∧ Slots a vm mem' (j :: S)) := by
  have hD := hwf.stackRoom
  have st := K.push64 h.is r _ a.stackSpan (a.stackDepth - 8 * j) (h.code (hX.code hwf hc))
    (h.perm hX.env.stackW) (by show _ ≤ a.stackDepth + 8; omega) hsp rfl
  refine (h.wr64 st (a.slot j) (g.get r) hW).mono fun s' h' => ⟨_, h', ?_⟩
  exact hs.wr hwf h.frame.noalias (h.stackMapped hX) j hj hS _ hv

/-- `mov [rsp + disp], src` into stack word `j` of the entry frame. -/
theorem Trk.storeSlot (hwf : AbiWf a) (hX : ActIn prof a img X)
    (h : Trk X s ⟨a.codeBase.add k, g, mem, vec, cf, zf⟩) (hs : Slots a vm mem S)
    (disp : Int32) (src : X64Reg)
    (j : Nat) (hj : j ≤ 33)
    (hd : disp.toBitVec.signExtend 64 = BitVec.ofNat 64 (8 * (33 - j)))
    (hS : ∀ i ∈ S, i ≤ 34 ∧ i ≠ j) (hv : g.get src = frameWord a vm j)
    (hW : ∀ i, i < 8 → X.W ((a.slot j).add i))
    (hc : CodeBuf.SliceAt img k ((mov64mr rsp disp src).map byteToU8))
    (hsp : g.get rsp = a.slot 33) :
    ExecSteps prof 1 s (fun s' => ∃ mem',
      Trk X s' ⟨a.codeBase.add (k + (mov64mr rsp disp src).length), g, mem', vec, cf, zf⟩ ∧
      Slots a vm mem' (j :: S)) := by
  have hD := hwf.stackRoom
  have hea : g.get rsp + disp.toBitVec.signExtend 64 =
      Addr.add a.stackSpan.base (a.stackDepth - 8 * j) := by
    rw [hsp, hd]
    exact (addr_add_add a.stackBase (a.stackDepth - 8 * 33) (8 * (33 - j))).trans
      (congrArg (Addr.add a.stackBase) (by omega))
  have st := K.mov64mr h.is rsp disp src _ a.stackSpan (a.stackDepth - 8 * j)
    (h.code (hX.code hwf hc)) (h.perm hX.env.stackW) (by show _ ≤ a.stackDepth + 8; omega) hea rfl
  refine (h.wr64 st (a.slot j) (g.get src) hW).mono fun s' h' => ⟨_, h', ?_⟩
  exact hs.wr hwf h.frame.noalias (h.stackMapped hX) j (by omega) hS _ hv

/-- `mov dst, [base + disp]` of context word `kk`. -/
theorem Trk.loadCtxWord (hwf : AbiWf a) (hX : ActIn prof a img X)
    (h : Trk X s ⟨a.codeBase.add k, g, mem, vec, cf, zf⟩)
    (hctx : EntryCtx a vm X.s0.proc.mm.mem) (dst base : X64Reg) (disp : Int32) (kk : Nat)
    (hkk : kk < 35) (hd : disp.toBitVec.signExtend 64 = BitVec.ofNat 64 (8 * kk))
    (hc : CodeBuf.SliceAt img k ((mov64rm dst base disp).map byteToU8))
    (hb : g.get base = a.ctx) :
    ExecSteps prof 1 s (fun s' =>
      Trk X s' ⟨a.codeBase.add (k + (mov64rm dst base disp).length),
        g.set dst (X64Adequacy.ctxWord a vm kk), mem, vec, cf, zf⟩) := by
  have hp : rd64 mem (Addr.add a.ctxSpan.base (8 * kk)) = X64Adequacy.ctxWord a vm kk :=
    h.ctxAt hwf hX hctx kk hkk
  have st := K.mov64rm h.is dst base disp _ a.ctxSpan (8 * kk) (h.code (hX.code hwf hc))
    (h.perm hX.env.ctxR) (by show 8 * kk + 8 ≤ 2328; omega) (ea_ctx hb hd) rfl
  rw [hp] at st
  exact h.reg st

/-- The instruction of `emitX64PinFrame b rcx bias`: `rbp := rbp + rcx - bias`. -/
theorem Trk.pinFrame (hwf : AbiWf a) (hX : ActIn prof a img X) (bias : Nat)
    (hbias : bias < 2 ^ 31)
    (hc : CodeBuf.SliceAt img k ((pinFrameInsn bias).map byteToU8))
    (h : Trk X s ⟨a.codeBase.add k, g, mem, vec, cf, zf⟩) :
    ExecSteps prof 1 s (fun s' => ∃ cf' zf',
      Trk X s' ⟨a.codeBase.add (k + (pinFrameInsn bias).length),
        g.set rbp (g.get rbp + g.get rcx - BitVec.ofNat 64 bias), mem, vec, cf', zf'⟩) := by
  by_cases hb : bias = 0
  · have hi : pinFrameInsn bias = alu64rr .add rbp rcx := by simp [pinFrameInsn, hb]
    rw [hi] at hc ⊢
    have st := K.add64rr h.is rbp rcx _ (h.code (hX.code hwf hc)) rfl
    have e : g.set rbp (g.get rbp + g.get rcx) =
        g.set rbp (g.get rbp + g.get rcx - BitVec.ofNat 64 bias) := by rw [hb]; simp
    rw [e] at st
    exact (h.reg st).mono fun s' h' => ⟨_, _, h'⟩
  · have hi : pinFrameInsn bias =
        Trjitt.Emit.X64Encoder.lea64Sib rbp rbp rcx 0 (Int32.ofInt (-(bias : Int))) := by
      simp [pinFrameInsn, hb]
    rw [hi] at hc ⊢
    have st := KX.lea64Sib h.is rbp rbp rcx 0 (Int32.ofInt (-(bias : Int))) (by decide) _
      (h.code (hX.code hwf hc)) rfl
    have e : g.get rbp + g.get rcx * BitVec.ofNat 64 (2 ^ (0 : Fin 4).val) +
        (Int32.ofInt (-(bias : Int))).toBitVec.signExtend 64 =
        g.get rbp + g.get rcx - BitVec.ofNat 64 bias := by
      rw [sext_neg_bias bias hbias]; simp [BitVec.sub_eq_add_neg]
    rw [e] at st
    exact (h.reg st).mono fun s' h' => ⟨_, _, h'⟩

/-- A relaxed `jmp` (either width) to image offset `tgt`. -/
theorem Trk.jmpRelaxed (hwf : AbiWf a) (hX : ActIn prof a img X) {src fall tgt : Nat}
    (site : X64RelaxedJmpAt img src fall tgt) (htgt : tgt < img.size)
    (h : Trk X s ⟨a.codeBase.add src, g, mem, vec, cf, zf⟩) :
    ExecSteps prof 1 s (fun s' => Trk X s' ⟨a.codeBase.add tgt, g, mem, vec, cf, zf⟩) := by
  have hfit := hX.env.imgFits
  have hreach := hwf.codeReach
  have hcan : Addr.canonical prof.feat.la57 (a.codeBase.add tgt) = true :=
    HostSpan.canonicalLa48_implies_x86_canonical hwf.codeCanon prof.feat.la57
      (show tgt < a.codeLen by omega)
  rcases site with ⟨h2, hlo, hhi, hb⟩ | ⟨h5, hb⟩
  · have hs : CodeBuf.SliceAt img src
        ((jmpRel8 (Int8.ofInt ((tgt : Int) - (fall : Int)))).map byteToU8) := hb
    exact h.reg (KX.jmp8 h.is _ fall tgt (h.code (hX.code hwf hs))
      (rel8_target_exact a.codeBase fall tgt hlo hhi) hcan h2.symm)
  · have hs : CodeBuf.SliceAt img src
        ((jmpRel32 (Int32.ofInt ((tgt : Int) - (fall : Int)))).map byteToU8) := hb
    have hfall : fall < 2 ^ 31 := by
      have := hs.1
      rw [List.length_map] at this
      have hl : (jmpRel32 (Int32.ofInt ((tgt : Int) - (fall : Int)))).length = 5 := rfl
      omega
    exact h.reg (K.jmp32 h.is _ fall tgt (h.code (hX.code hwf hs))
      (rel32_target_exact a.codeBase fall tgt hfall (by omega)) hcan h5.symm)

end Pro

#trjitt_verify_axioms Trk.pushSlot
#trjitt_verify_axioms Trk.storeSlot
#trjitt_verify_axioms Trk.loadCtxWord
#trjitt_verify_axioms Trk.pinFrame
#trjitt_verify_axioms Trk.jmpRelaxed
#trjitt_verify_axioms WinTables.of_wrote

/-! ## The prologue, with the tables and the write footprint -/

/-- **Universal prologue, strengthened.** From any state satisfying the SysV entry contract, the
    emitted prologue (head at `off`, its call resolved to the production window-table helper at
    `refreshOff`, tail at `off + 46`) reaches `FrameReady` at the byte after its last load.
    Besides `FrameReady` the final state has the two window tables filled for `vm`, and differs
    from the entry state only in protection-key-neutral writes to the 272 stack bytes below the
    return address: every access right and every byte outside them is as at entry. -/
theorem prologue_ready (prof : Profile) (a : X64Abi) (img : ByteArray) (b bRef : CodeBuf)
    (ver : Version) (cfg : AgaveConfig) (refreshTgt : UInt32) (bias off refreshOff : Nat)
    (rel : Int32) (vm : VmState) (s : State)
    (hwf : AbiWf a) (hbias : bias < 2 ^ 31)
    (hemHead : EmittedAt b (prologueHead b) img off)
    (hcall : CodeBuf.SliceAt img (off + 41) ((callRel32 rel).map byteToU8))
    (hemTail : EmittedAt (emitCallFixup (prologueHead b) refreshTgt)
      (prologueTail (emitCallFixup (prologueHead b) refreshTgt) bias) img (off + 46))
    (hrel : a.codeBase.add (off + 46) + rel.toBitVec.signExtend 64 = a.codeBase.add refreshOff)
    (hroff : refreshOff < a.codeLen)
    (hemRef : EmittedAt bRef (emitRet (emitX64InitRegionTables ver cfg bRef rdi
      frameOffRoWinTbl frameOffWrWinTbl rsi)) img refreshOff)
    (hpre : AbiEntryPre prof a img off vm s) :
    ExecReach prof s (fun s' =>
      FrameReady prof a img vm bias (off + 46 + (prologueTailInsns bias).flatten.length) s' ∧
      Wrote (stkW a) s s' ∧ WinTables a ver cfg s'.proc.mm.mem ∧
      s'.cpu.rflags.df = s.cpu.rflags.df) := by
  have hslH := slicesAt_of_flatten img prologueHeadInsns off
    (hemHead.to_sliceAt (prologueHead_bytes b)).1
  simp only [prologueHeadInsns, SlicesAt] at hslH
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, -⟩ := hslH
  have hslT := slicesAt_of_flatten img (prologueTailInsns bias) (off + 46)
    (hemTail.to_sliceAt (prologueTail_bytes _ bias)).1
  simp only [prologueTailInsns, SlicesAt] at hslT
  obtain ⟨d1, d2, d3, d3', d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, -⟩ := hslT
  have hD := hwf.stackRoom
  have hb := hwf.stack_lt
  have e_rdi := hpre.rdi
  have e_rsp := hpre.rsp
  have e_rbx := hpre.rbx
  have e_rbp := hpre.rbp
  have e_r12 := hpre.r12
  have e_r13 := hpre.r13
  have e_r14 := hpre.r14
  have e_r15 := hpre.r15
  obtain ⟨g0, hg0⟩ : ∃ g : Gprs, s.cpu.gpr = g := ⟨_, rfl⟩
  rw [hg0] at e_rdi e_rsp e_rbx e_rbp e_r12 e_r13 e_r14 e_r15
  obtain ⟨v_rax, v_rcx, v_rdx, v_rbx, v_rsp, v_rbp, v_rsi, v_rdi, v_r8, v_r9, v_r10, v_r11,
    v_r12, v_r13, v_r14, v_r15⟩ := g0
  change v_rdi = a.ctx at e_rdi
  change v_rsp = a.stackBase.add a.stackDepth at e_rsp
  change v_rbx = a.saved.rbx at e_rbx
  change v_rbp = a.saved.rbp at e_rbp
  change v_r12 = a.saved.r12 at e_r12
  change v_r13 = a.saved.r13 at e_r13
  change v_r14 = a.saved.r14 at e_r14
  change v_r15 = a.saved.r15 at e_r15
  have hX : ActIn prof a img ⟨s, stkW a, a.stackSpan⟩ := ⟨hpre.env, stkW_inStack⟩
  have hWs : ∀ j, 1 ≤ j → j ≤ 34 → ∀ i, i < 8 →
      (Act.W ⟨s, stkW a, a.stackSpan⟩) ((a.slot j).add i) := stkW_slot hwf
  have h0 : Trk ⟨s, stkW a, a.stackSpan⟩ s
      ⟨a.codeBase.add off,
       ⟨v_rax, v_rcx, v_rdx, v_rbx, v_rsp, v_rbp, v_rsi, v_rdi, v_r8, v_r9, v_r10, v_r11,
       v_r12, v_r13, v_r14, v_r15⟩,
       s.proc.mm.mem, s.cpu.vec, s.cpu.rflags.cf, s.cpu.rflags.zf⟩ := by
    have := Trk.start (W := stkW a) (stack := a.stackSpan) hpre.env.tf hpre.env.ac
      hpre.env.shstk hpre.env.noAlias hpre.rip
    rwa [hg0] at this
  have S0 : Slots a vm s.proc.mm.mem [0] :=
    fun j hj => by rw [List.mem_singleton.mp hj]; exact hpre.ret
  refine ExecReach.step (h0.pushSlot hwf hX S0 rbx 1 (by decide) (by decide) (by decide) e_rbx
    (hWs 1 (by decide) (by decide)) c1 (e_rsp.trans (congrArg (Addr.add a.stackBase) (by omega)))) ?_
  rintro s1 ⟨m1, h1, S1⟩
  kit_norm at h1
  refine ExecReach.step (h1.pushSlot hwf hX S1 rbp 2 (by decide) (by decide) (by decide) e_rbp
    (hWs 2 (by decide) (by decide)) c2 (slot_succ hwf 1 (by decide))) ?_
  rintro s2 ⟨m2, h2, S2⟩
  kit_norm at h2
  refine ExecReach.step (h2.pushSlot hwf hX S2 r12 3 (by decide) (by decide) (by decide) e_r12
    (hWs 3 (by decide) (by decide)) c3 (slot_succ hwf 2 (by decide))) ?_
  rintro s3 ⟨m3, h3, S3⟩
  kit_norm at h3
  refine ExecReach.step (h3.pushSlot hwf hX S3 r13 4 (by decide) (by decide) (by decide) e_r13
    (hWs 4 (by decide) (by decide)) c4 (slot_succ hwf 3 (by decide))) ?_
  rintro s4 ⟨m4, h4, S4⟩
  kit_norm at h4
  refine ExecReach.step (h4.pushSlot hwf hX S4 r14 5 (by decide) (by decide) (by decide) e_r14
    (hWs 5 (by decide) (by decide)) c5 (slot_succ hwf 4 (by decide))) ?_
  rintro s5 ⟨m5, h5, S5⟩
  kit_norm at h5
  refine ExecReach.step (h5.pushSlot hwf hX S5 r15 6 (by decide) (by decide) (by decide) e_r15
    (hWs 6 (by decide) (by decide)) c6 (slot_succ hwf 5 (by decide))) ?_
  rintro s6 ⟨m6, h6, S6⟩
  kit_norm at h6
  have e7 : a.slot 6 - entryFrameBytes.toBitVec.signExtend 64 = a.slot 33 := by
    rw [show entryFrameBytes.toBitVec.signExtend 64 = BitVec.ofNat 64 216 by decide]
    unfold X64Abi.slot
    exact (addr_add_sub _ _ _ (by omega)).trans (congrArg (Addr.add a.stackBase) (by omega))
  refine ExecReach.step (h6.reg (K.sub64ri h6.is rsp entryFrameBytes _
    (h6.code (hX.code hwf c7)) rfl)) fun s7 h7 => ?_
  kit_norm at h7
  rw [e7] at h7
  refine ExecReach.step (h7.storeSlot hwf hX S6 frameOffCtx rdi 32 (by decide) (by decide)
    (by decide) e_rdi (hWs 32 (by decide) (by decide)) c8 rfl) ?_
  rintro s8 ⟨m8, h8, S8⟩
  refine ExecReach.step (h8.reg (K.xor32rr h8.is rax rax _ (h8.code (hX.code hwf c9)) rfl))
    fun s9 h9 => ?_
  kit_norm at h9
  have hx0 : ((v_rax.setWidth 32 ^^^ v_rax.setWidth 32).setWidth 64) = 0#64 := by simp
  rw [hx0] at h9
  refine ExecReach.step (h9.storeSlot hwf hX S8 frameOffRetAddr rax 33 (by decide) (by decide)
    (by decide) rfl (hWs 33 (by decide) (by decide)) c10 rfl) ?_
  rintro s10 ⟨m10, h10, S10⟩
  refine ExecReach.step (h10.storeSlot hwf hX S10 frameOffCallDepth rax 28 (by decide) (by decide)
    (by decide) rfl (hWs 28 (by decide) (by decide)) c11 rfl) ?_
  rintro s11 ⟨m11, h11, S11⟩
  refine ExecReach.step (h11.storeSlot hwf hX S11 frameOffEntryRsp rsp 27 (by decide) (by decide)
    (by decide) rfl (hWs 27 (by decide) (by decide)) c12 rfl) ?_
  rintro s12 ⟨m12, h12, S12⟩
  refine ExecReach.step (h12.reg (K.mov64rr h12.is rsi rsp _ (h12.code (hX.code hwf c13))))
    fun s13 h13 => ?_
  kit_norm at h13
  have h13' := h13.cast (y := a.codeBase.add (off + 41)) (by rfl)
  have stc := K.callRel32 h13'.is rel _ refreshOff a.stackSpan (a.stackDepth - 8 * 34)
    (h13'.code (hX.code hwf hcall)) (h13'.perm hX.env.stackW)
    (by show _ ≤ a.stackDepth + 8; omega) (slot_succ hwf 33 (by decide)) hrel
    (HostSpan.canonicalLa48_implies_x86_canonical hwf.codeCanon prof.feat.la57 hroff)
  have W14 := S12.write hwf h13'.frame.noalias (h13'.stackMapped hX) 34 (Nat.le_refl _)
    (by decide) (a.codeBase.add (off + 46))
  refine ExecReach.step (h13'.wr64 stc (a.slot 34) (a.codeBase.add (off + 46))
    (hWs 34 (by decide) (by decide))) fun s14 h14 => ?_
  kit_norm at h14
  have hg14 := h14.is.gpr
  have hm14 := h14.is.mem
  have hr14 := h14.is.rip
  dsimp only at hg14 hm14 hr14
  have hc46 : off + 46 < a.codeLen := by
    have h1 := d1.1
    have h2 := hpre.env.imgFits
    have h3 : 0 < ((mov64rm rax rdi 80).map byteToU8).length := by decide
    omega
  have pre14 : RefreshPre prof a img vm (a.codeBase.add (off + 46)) s14 := {
    env := h14.env hwf hX
    ctxReg := by rw [hg14]; exact e_rdi
    frameReg := by rw [hg14]; rfl
    sp := by rw [hg14]; rfl
    ret := by rw [hm14]; exact W14.2
    retCanon := HostSpan.canonicalLa48_implies_x86_canonical hwf.codeCanon prof.feat.la57 hc46
    ctx := EntryCtx.of_wrote hwf hpre.ctx h14.wrote (fun x hx => hx) }
  refine ExecReach.trans
    (refreshHelper_run prof a img vm bRef ver cfg refreshOff hwf hemRef _ s14 hr14 pre14) ?_
  rintro s15 ⟨hpost, hwr15, hwin15, hdf15⟩
  have hrdi15 : s15.cpu.gpr.get rdi = a.ctx :=
    (hpost.regs rdi (by decide) (by decide) (by decide) (by decide)).trans pre14.ctxReg
  have hrsp15 : s15.cpu.gpr.get rsp = a.slot 33 := hpost.sp
  obtain ⟨g15, hg15⟩ : ∃ g : Gprs, s15.cpu.gpr = g := ⟨_, rfl⟩
  rw [hg15] at hrdi15 hrsp15
  obtain ⟨w_rax, w_rcx, w_rdx, w_rbx, w_rsp, w_rbp, w_rsi, w_rdi, w_r8, w_r9, w_r10, w_r11,
    w_r12, w_r13, w_r14, w_r15⟩ := g15
  change w_rdi = a.ctx at hrdi15
  change w_rsp = a.slot 33 at hrsp15
  have hX2 : ActIn prof a img ⟨s15, r10W a, a.stackSpan⟩ :=
    ⟨hpost.env, fun x hx => stkW_inStack x (r10W_stkW hwf x hx)⟩
  have hw15 : Wrote (stkW a) s s15 := h14.wrote.trans (hwr15.mono (tblW_stkW hwf))
  have hctx15 : EntryCtx a vm (Act.s0 ⟨s15, r10W a, a.stackSpan⟩).proc.mm.mem :=
    EntryCtx.of_wrote hwf hpre.ctx hw15 (fun x hx => hx)
  have S15 : Slots a vm s15.proc.mm.mem [27, 28, 33, 32, 6, 5, 4, 3, 2, 1, 0] := by
    have h : Slots a vm s14.proc.mm.mem [27, 28, 33, 32, 6, 5, 4, 3, 2, 1, 0] := by
      rw [hm14]; exact W14.1
    exact h.of_frame hwf (by decide) hpost.mem
  have t15 : Trk ⟨s15, r10W a, a.stackSpan⟩ s15
      ⟨a.codeBase.add (off + 46),
       ⟨w_rax, w_rcx, w_rdx, w_rbx, w_rsp, w_rbp, w_rsi, w_rdi, w_r8, w_r9, w_r10, w_r11,
       w_r12, w_r13, w_r14, w_r15⟩,
       s15.proc.mm.mem, s15.cpu.vec, s15.cpu.rflags.cf, s15.cpu.rflags.zf⟩ := by
    have := Trk.start (W := r10W a) (stack := a.stackSpan) hpost.env.tf hpost.env.ac
      hpost.env.shstk hpost.env.noAlias hpost.rip
    rwa [hg15] at this
  refine ExecReach.step (t15.loadCtxWord hwf hX2 hctx15 rax rdi 80 10 (by decide) (by decide) d1
    hrdi15) fun s16 t16 => ?_
  kit_norm at t16
  refine ExecReach.step (t16.storeSlot hwf hX2 S15 frameOffGuestR10 rax 29 (by decide) (by decide)
    (by decide) rfl (r10W_slot hwf) d2 hrsp15) ?_
  rintro s17 ⟨m17, t17, S17⟩
  refine ExecReach.step (t17.reg (KX.mov64ri t17.is rbp _ _ (t17.code (hX2.code hwf d3)) rfl))
    fun s18' t18' => ?_
  kit_norm at t18'
  refine ExecReach.step (t18'.reg (K.add64rr t18'.is rbp rax _ (t18'.code (hX2.code hwf d3')) rfl))
    fun s18 t18 => ?_
  kit_norm at t18
  refine ExecReach.step (t18.loadCtxWord hwf hX2 hctx15 rcx rdi ctxOffStackPtr 15 (by decide)
    (by decide) d4 hrdi15) fun s19 t19 => ?_
  kit_norm at t19
  refine ExecReach.step (t19.pinFrame hwf hX2 bias hbias d5) ?_
  rintro s20 ⟨cf20, zf20, t20⟩
  kit_norm at t20
  refine ExecReach.step (t20.loadCtxWord hwf hX2 hctx15 r15 rdi ctxOffCu 11 (by decide) (by decide) d6
    hrdi15) fun s21 t21 => ?_
  kit_norm at t21
  refine ExecReach.step (t21.loadCtxWord hwf hX2 hctx15 rbx rdi 0 0 (by decide) (by decide) d7
    hrdi15) fun s22 t22 => ?_
  kit_norm at t22
  refine ExecReach.step (t22.loadCtxWord hwf hX2 hctx15 rsi rdi 16 2 (by decide) (by decide) d8
    hrdi15) fun s23 t23 => ?_
  kit_norm at t23
  refine ExecReach.step (t23.loadCtxWord hwf hX2 hctx15 r8 rdi 24 3 (by decide) (by decide) d9
    hrdi15) fun s24 t24 => ?_
  kit_norm at t24
  refine ExecReach.step (t24.loadCtxWord hwf hX2 hctx15 r9 rdi 32 4 (by decide) (by decide) d10
    hrdi15) fun s25 t25 => ?_
  kit_norm at t25
  refine ExecReach.step (t25.loadCtxWord hwf hX2 hctx15 r10 rdi 40 5 (by decide) (by decide) d11
    hrdi15) fun s26 t26 => ?_
  kit_norm at t26
  refine ExecReach.step (t26.loadCtxWord hwf hX2 hctx15 r11 rdi 48 6 (by decide) (by decide) d12
    hrdi15) fun s27 t27 => ?_
  kit_norm at t27
  refine ExecReach.step (t27.loadCtxWord hwf hX2 hctx15 r12 rdi 56 7 (by decide) (by decide) d13
    hrdi15) fun s28 t28 => ?_
  kit_norm at t28
  refine ExecReach.step (t28.loadCtxWord hwf hX2 hctx15 r13 rdi 64 8 (by decide) (by decide) d14
    hrdi15) fun s29 t29 => ?_
  kit_norm at t29
  refine ExecReach.step (t29.loadCtxWord hwf hX2 hctx15 r14 rdi 72 9 (by decide) (by decide) d15
    hrdi15) fun s30 t30 => ?_
  kit_norm at t30
  refine ExecReach.step (t30.loadCtxWord hwf hX2 hctx15 rdi rdi 8 1 (by decide) (by decide) d16
    hrdi15) fun s31 t31 => ?_
  kit_norm at t31
  have tE := t31.cast (y := a.codeBase.add (off + 46 + (prologueTailInsns bias).flatten.length))
    (by rw [← endOff_eq]; rfl)
  have hgE := tE.is.gpr
  have hmE := tE.is.mem
  have hrE := tE.is.rip
  dsimp only at hgE hmE hrE
  have hsl : Slots a vm s31.proc.mm.mem [29, 27, 28, 33, 32, 6, 5, 4, 3, 2, 1, 0] := by
    rw [hmE]; exact S17
  refine ExecReach.refl ⟨{
    env := tE.env hwf hX2
    rip := hrE
    regs := by
      intro i
      rw [hgE]
      rcases i with ⟨i, hi⟩
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
          i = 9 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    cu := by rw [hgE]; rfl
    sp := by rw [hgE]; exact hrsp15
    frameTop := by rw [hgE]; rfl
    slotRet := by
      rw [show a.stackDepth - 264 = a.stackDepth - 8 * 33 by omega]
      exact hsl 33 (by decide)
    slotCtx := by
      rw [show a.stackDepth - 264 + 8 = a.stackDepth - 8 * 32 by omega]
      exact hsl 32 (by decide)
    slotR10 := by
      rw [show a.stackDepth - 264 + 32 = a.stackDepth - 8 * 29 by omega]
      exact hsl 29 (by decide)
    slotDepth := by
      rw [show a.stackDepth - 264 + 40 = a.stackDepth - 8 * 28 by omega]
      exact hsl 28 (by decide)
    slotEntry := by
      rw [show a.stackDepth - 264 + 48 = a.stackDepth - 8 * 27 by omega]
      exact hsl 27 (by decide)
    saved := ⟨hsl 6 (by decide), hsl 5 (by decide), hsl 4 (by decide), hsl 3 (by decide),
              hsl 2 (by decide), hsl 1 (by decide), hsl 0 (by decide)⟩
    ctx := EntryCtx.of_wrote hwf hctx15 tE.wrote (r10W_stkW hwf) },
    hw15.trans (tE.wrote.mono (r10W_stkW hwf)), WinTables.of_wrote hwf hwin15 tE.wrote,
    tE.is.df.trans (hdf15.trans h14.is.df)⟩

#trjitt_verify_axioms prologue_ready

/-! ## From the prologue to the block-boundary relation -/

/-- What the prologue saved above its frame, from the lowest word up. -/
def X64Abi.callerWord (a : X64Abi) : Nat → BitVec 64
  | 0 => a.saved.r15
  | 1 => a.saved.r14
  | 2 => a.saved.r13
  | 3 => a.saved.r12
  | 4 => a.saved.rbp
  | 5 => a.saved.rbx
  | _ => a.retAddr

/-- The activation site of placement `a` for the guest memory of `vm`: the arena view of the
    placement, with the post-prologue `rsp` as entry `rsp`. -/
def X64Abi.site (a : X64Abi) (vm : VmState) (bias : Nat) (ret : Nat → Addr → Prop)
    (thunk : X64Rel.CallKind → Addr → Prop) :
    X64Rel.X64Site :=
  { arena := a.arena vm.mem, bias := bias, entryRsp := a.frameBase, caller := a.callerWord, ret := ret,
    thunk := thunk }

/-- What `AbiEntryPre` leaves unsaid about the guest regions at entry: they are readable, the
    writable ones are writable, and their bytes are the guest's. -/
structure EntryRegions (prof : Profile) (a : X64Abi) (vm : VmState) (s : State) : Prop where
  regionR : ∀ rid, X86SpanPerm prof.feat s ((a.arena vm.mem).regionSpan rid) .read
  regionW : ∀ rid, (a.arena vm.mem).regionWritable rid = true →
    X86SpanPerm prof.feat s ((a.arena vm.mem).regionSpan rid) .write
  gmem    : X86GuestMemMapped (a.arena vm.mem) vm.mem s.proc.mm.mem

/-- The entry state `abiEntry` has the region facts, for every guest state that fits the
    placement. -/
theorem abiEntry_regions (prof : Profile) (a : X64Abi) (img : ByteArray) (off : Nat)
    (vm : VmState) (hwf : AbiWf a) (hpl : Placed a (.ofMem vm.mem))
    (hro : vm.mem.rodata.writable = false) :
    EntryRegions prof a vm (abiEntry a img off vm) where
  regionR := fun rid i hi => by
    cases rid
    · exact entry_data_perm prof.feat a img vm hwf hpl 4 (by decide) (by decide) i hi .read
        (by decide)
    · exact entry_data_perm prof.feat a img vm hwf hpl 6 (by decide) (by decide) i hi .read
        (by decide)
    · exact entry_data_perm prof.feat a img vm hwf hpl 5 (by decide) (by decide) i hi .read
        (by decide)
    · exact entry_data_perm prof.feat a img vm hwf hpl 3 (by decide) (by decide) i hi .read
        (by decide)
  regionW := fun rid _ i hi => by
    cases rid
    · exact entry_data_perm prof.feat a img vm hwf hpl 4 (by decide) (by decide) i hi .write
        (by decide)
    · exact entry_data_perm prof.feat a img vm hwf hpl 6 (by decide) (by decide) i hi .write
        (by decide)
    · exact entry_data_perm prof.feat a img vm hwf hpl 5 (by decide) (by decide) i hi .write
        (by decide)
    · exact entry_data_perm prof.feat a img vm hwf hpl 3 (by decide) (by decide) i hi .write
        (by decide)
  gmem := abiEntry_guestMem a img off vm hwf hpl hro

/-- No byte of a guest region is one of the prologue's stack bytes. -/
theorem region_outside_stack {a : X64Abi} {vm : VmState} (hpl : Placed a (.ofMem vm.mem))
    (rid : MemRegionId) (i : Nat) (hi : i < ((a.arena vm.mem).regionSpan rid).len) :
    ¬ stkW a (Addr.add ((a.arena vm.mem).regionSpan rid).base i) := by
  intro hx
  unfold stkW at hx
  cases rid
  · have hd : a.stackSpan.disjoint ⟨a.stackPtr, vm.mem.stack.data.size⟩ := hpl.disj 2 4 (by decide)
    have hc : HostSpan.canonicalLa48 ⟨a.stackPtr, vm.mem.stack.data.size⟩ := hpl.canon 4
    have hi' : i < vm.mem.stack.data.size := hi
    have hx' : a.stackBase.toNat + (a.stackDepth - 272) ≤ (a.stackPtr.add i).toNat ∧
        (a.stackPtr.add i).toNat < a.stackBase.toNat + a.stackDepth := hx
    dsimp only [X64Abi.stackSpan, HostSpan.disjoint, HostSpan.canonicalLa48, la48UserLimit] at hd hc
    rw [addr_add_toNat _ _ (by omega)] at hx'
    omega
  · have hd : a.stackSpan.disjoint ⟨a.inputPtr, vm.mem.input.data.size⟩ := hpl.disj 2 6 (by decide)
    have hc : HostSpan.canonicalLa48 ⟨a.inputPtr, vm.mem.input.data.size⟩ := hpl.canon 6
    have hi' : i < vm.mem.input.data.size := hi
    have hx' : a.stackBase.toNat + (a.stackDepth - 272) ≤ (a.inputPtr.add i).toNat ∧
        (a.inputPtr.add i).toNat < a.stackBase.toNat + a.stackDepth := hx
    dsimp only [X64Abi.stackSpan, HostSpan.disjoint, HostSpan.canonicalLa48, la48UserLimit] at hd hc
    rw [addr_add_toNat _ _ (by omega)] at hx'
    omega
  · have hd : a.stackSpan.disjoint ⟨a.heapPtr, vm.mem.heap.data.size⟩ := hpl.disj 2 5 (by decide)
    have hc : HostSpan.canonicalLa48 ⟨a.heapPtr, vm.mem.heap.data.size⟩ := hpl.canon 5
    have hi' : i < vm.mem.heap.data.size := hi
    have hx' : a.stackBase.toNat + (a.stackDepth - 272) ≤ (a.heapPtr.add i).toNat ∧
        (a.heapPtr.add i).toNat < a.stackBase.toNat + a.stackDepth := hx
    dsimp only [X64Abi.stackSpan, HostSpan.disjoint, HostSpan.canonicalLa48, la48UserLimit] at hd hc
    rw [addr_add_toNat _ _ (by omega)] at hx'
    omega
  · have hd : a.stackSpan.disjoint ⟨a.rodataPtr, vm.mem.rodata.data.size⟩ :=
      hpl.disj 2 3 (by decide)
    have hc : HostSpan.canonicalLa48 ⟨a.rodataPtr, vm.mem.rodata.data.size⟩ := hpl.canon 3
    have hi' : i < vm.mem.rodata.data.size := hi
    have hx' : a.stackBase.toNat + (a.stackDepth - 272) ≤ (a.rodataPtr.add i).toNat ∧
        (a.rodataPtr.add i).toNat < a.stackBase.toNat + a.stackDepth := hx
    dsimp only [X64Abi.stackSpan, HostSpan.disjoint, HostSpan.canonicalLa48, la48UserLimit] at hd hc
    rw [addr_add_toNat _ _ (by omega)] at hx'
    omega

theorem guestMem_of_wrote {a : X64Abi} {vm : VmState} {s0 s : State}
    (hpl : Placed a (.ofMem vm.mem)) (hw : Wrote (stkW a) s0 s)
    (h : X86GuestMemMapped (a.arena vm.mem) vm.mem s0.proc.mm.mem) :
    X86GuestMemMapped (a.arena vm.mem) vm.mem s.proc.mm.mem := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := h
  refine ⟨g1, g2, fun i hi => ?_, g4, g5, fun i hi => ?_, g7, g8, fun i hi => ?_, g10, g11,
    fun i hi => ?_⟩
  · exact (hw.frame.read _ (region_outside_stack hpl .rodata i hi)).trans (g3 i hi)
  · exact (hw.frame.read _ (region_outside_stack hpl .stack i hi)).trans (g6 i hi)
  · exact (hw.frame.read _ (region_outside_stack hpl .heap i hi)).trans (g9 i hi)
  · exact (hw.frame.read _ (region_outside_stack hpl .input i hi)).trans (g12 i hi)

/-- What the prologue adds to guest `r10` is the distance from the stack's guest address. -/
theorem stackOff_eq (x : BitVec 64) : 0xFFFFFFFE00000000#64 + x = x - 0x200000000#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]

/-- A relaxed `jmp` out of a `FrameReady` state moves only `rip`. -/
theorem FrameReady.jmp {prof : Profile} {a : X64Abi} {img : ByteArray} {vm : VmState}
    {bias src fall tgt : Nat} {s : State} (hwf : AbiWf a)
    (h : FrameReady prof a img vm bias src s) (site : X64RelaxedJmpAt img src fall tgt)
    (htgt : tgt < img.size) :
    ExecSteps prof 1 s (fun s' => FrameReady prof a img vm bias tgt s' ∧
      Wrote (stkW a) s s' ∧ s'.proc.mm.mem = s.proc.mm.mem ∧
      s'.cpu.rflags.df = s.cpu.rflags.df) := by
  have hX : ActIn prof a img ⟨s, fun _ => False, a.stackSpan⟩ := ⟨h.env, fun _ hx => hx.elim⟩
  have h0 := Trk.start (W := fun _ => False) (stack := a.stackSpan) h.env.tf h.env.ac
    h.env.shstk h.env.noAlias h.rip
  refine (h0.jmpRelaxed hwf hX site htgt).mono fun s' h' => ?_
  have hg : s'.cpu.gpr = s.cpu.gpr := h'.is.gpr
  have hm : s'.proc.mm.mem = s.proc.mm.mem := h'.is.mem
  exact ⟨{
    env := h'.env hwf hX
    rip := h'.is.rip
    regs := fun i => by rw [hg]; exact h.regs i
    cu := by rw [hg]; exact h.cu
    sp := by rw [hg]; exact h.sp
    frameTop := by rw [hg]; exact h.frameTop
    slotRet := by rw [hm]; exact h.slotRet
    slotCtx := by rw [hm]; exact h.slotCtx
    slotR10 := by rw [hm]; exact h.slotR10
    slotDepth := by rw [hm]; exact h.slotDepth
    slotEntry := by rw [hm]; exact h.slotEntry
    saved := by rw [hm]; exact h.saved
    ctx := by rw [hm]; exact h.ctx }, h'.wrote.mono (fun _ hx => hx.elim), hm, h'.is.df⟩

/-- **The bridge.** A `FrameReady` state reached from an entry state with the region facts, by
    writes to the prologue's stack bytes only, satisfies the block-boundary relation `X64Rel` at
    call depth 0 with nothing of a block debit outstanding, for the site built from the
    placement; it also satisfies `X64ProcInv` and is at image offset `entry` of the loaded
    image. Needs of the guest state: eleven registers and an empty call stack. -/
theorem entry_rel (prof : Profile) (a : X64Abi) (img : ByteArray) (vm : VmState)
    (bias entry : Nat) (ret : Nat → Addr → Prop) (thunk : X64Rel.CallKind → Addr → Prop)
    (s0 s : State)
    (hpl : Placed a (.ofMem vm.mem)) (hregs : 11 ≤ vm.regs.size) (hfr : vm.frames = #[])
    (hreg : EntryRegions prof a vm s0) (hw : Wrote (stkW a) s0 s)
    (hready : FrameReady prof a img vm bias entry s) :
    X64Rel.X64Rel prof.feat (a.site vm bias ret thunk) s { vm := vm } 0 ∧ X64Rel.X64ProcInv s ∧
      (s.cpu.rip = a.codeBase.add entry ∧ CodeBuf.LoadedX64 prof.feat s a.codeBase img) := by
  have hslot : ∀ o, a.frameBase.add o = a.stackBase.add (a.stackDepth - 264 + o) :=
    fun o => addr_add_add _ _ _
  have hsp : s.cpu.gpr.get rsp = (a.site vm bias ret thunk).entryRsp := hready.sp
  refine ⟨⟨⟨⟨hready.env.tf, hregs, hready.regs⟩, ?_⟩, ?_⟩,
    ⟨hready.env.ac, hready.env.shstk, hready.env.noAlias⟩, hready.rip, hready.env.loaded⟩
  · show s.cpu.gpr.get r15 = vm.cu.toBitVec - BitVec.ofNat 64 0
    rw [hready.cu]; simp
  · show X64Rel.X64HostInv prof.feat (a.site vm bias ret thunk) vm.mem vm.frames (vm.getReg 10) s
    rw [hfr]
    refine ⟨?_, hsp ▸ .entry ⟨?_, ?_, ?_, ?_⟩,
      guestMem_of_wrote hpl hw hreg.gmem,
      ⟨hready.ctx.word 13 (by decide), hready.ctx.word 14 (by decide),
       hready.ctx.word 15 (by decide), hready.ctx.word 16 (by decide),
       hready.ctx.word 17 (by decide), hready.ctx.word 18 (by decide),
       hready.ctx.word 19 (by decide), hready.ctx.word 20 (by decide),
       hready.ctx.word 25 (by decide), hready.ctx.word 27 (by decide),
       hready.ctx.word 29 (by decide)⟩,
      ⟨fun rid => hw.perm (hreg.regionR rid), fun rid h => hw.perm (hreg.regionW rid h),
       hready.env.stackR, hready.env.stackW, hready.env.ctxR, hready.env.ctxW⟩,
      ⟨hready.env.ac, hready.env.shstk, hready.env.noAlias⟩⟩
    · show s.cpu.gpr.get rbp = X64Rel.x64HostFrameTop (a.arena vm.mem) bias (vm.getReg 10)
      rw [hready.frameTop]
      unfold pinnedFrame X64Rel.x64HostFrameTop
      rw [stackOff_eq]
      show _ + a.stackPtr - _ = a.stackPtr + _ - _
      rw [BitVec.add_comm]
    · exact (congrArg (load64 _) (hslot _)).trans hready.slotCtx
    · exact (congrArg (load64 _) (hslot _)).trans hready.slotR10
    · exact (congrArg (load64 _) (hslot _)).trans hready.slotDepth
    · exact (congrArg (load64 _) (hslot _)).trans hready.slotEntry

#trjitt_verify_axioms abiEntry_regions
#trjitt_verify_axioms guestMem_of_wrote
#trjitt_verify_axioms FrameReady.jmp
#trjitt_verify_axioms entry_rel

/-- **Entry, end to end.** From the SysV entry contract plus the region facts, the prologue
    (and its jump to the entry block when that block does not follow it) reaches a state in
    `X64Rel` at call depth 0 for guest state `vm`, positioned at image offset `entry`, with the
    window tables filled and `FrameReady` (which keeps the saved registers the epilogue pops).
    `hentry` is the layout fact: the entry block follows the prologue, or the relaxed jump at
    the prologue's end lands on it. -/
theorem prologue_enters (prof : Profile) (a : X64Abi) (img : ByteArray) (b bRef : CodeBuf)
    (ver : Version) (cfg : AgaveConfig) (refreshTgt : UInt32) (bias off refreshOff : Nat)
    (rel : Int32) (vm : VmState) (s : State) (ret : Nat → Addr → Prop)
    (thunk : X64Rel.CallKind → Addr → Prop) (entry fall : Nat)
    (hwf : AbiWf a) (hbias : bias < 2 ^ 31)
    (hemHead : EmittedAt b (prologueHead b) img off)
    (hcall : CodeBuf.SliceAt img (off + 41) ((callRel32 rel).map byteToU8))
    (hemTail : EmittedAt (emitCallFixup (prologueHead b) refreshTgt)
      (prologueTail (emitCallFixup (prologueHead b) refreshTgt) bias) img (off + 46))
    (hrel : a.codeBase.add (off + 46) + rel.toBitVec.signExtend 64 = a.codeBase.add refreshOff)
    (hroff : refreshOff < a.codeLen)
    (hemRef : EmittedAt bRef (emitRet (emitX64InitRegionTables ver cfg bRef rdi
      frameOffRoWinTbl frameOffWrWinTbl rsi)) img refreshOff)
    (hpre : AbiEntryPre prof a img off vm s)
    (hpl : Placed a (.ofMem vm.mem)) (hregs : 11 ≤ vm.regs.size) (hfr : vm.frames = #[])
    (hreg : EntryRegions prof a vm s)
    (hentry : entry = off + 46 + (prologueTailInsns bias).flatten.length ∨
      (X64RelaxedJmpAt img (off + 46 + (prologueTailInsns bias).flatten.length) fall entry ∧
        entry < img.size)) :
    ExecReach prof s (fun s' =>
      X64Rel.X64Rel prof.feat (a.site vm bias ret thunk) s' { vm := vm } 0 ∧
      X64Rel.X64ProcInv s' ∧
      (s'.cpu.rip = a.codeBase.add entry ∧ CodeBuf.LoadedX64 prof.feat s' a.codeBase img) ∧
      FrameReady prof a img vm bias entry s' ∧ WinTables a ver cfg s'.proc.mm.mem ∧
      Wrote (stkW a) s s' ∧ s'.cpu.rflags.df = s.cpu.rflags.df) := by
  refine ExecReach.trans (prologue_ready prof a img b bRef ver cfg refreshTgt bias off refreshOff
    rel vm s hwf hbias hemHead hcall hemTail hrel hroff hemRef hpre) ?_
  rintro s1 ⟨hfr1, hw1, hwin1, hdf1⟩
  rcases hentry with rfl | ⟨site, htgt⟩
  · obtain ⟨h1, h2, h3⟩ := entry_rel prof a img vm bias _ ret thunk s s1 hpl hregs hfr hreg
      hw1 hfr1
    exact ExecReach.refl ⟨h1, h2, h3, hfr1, hwin1, hw1, hdf1⟩
  · refine ExecReach.of_steps ((hfr1.jmp hwf site htgt).mono ?_)
    rintro s2 ⟨hfr2, hw2, hm2, hdf2⟩
    have hw12 := hw1.trans hw2
    obtain ⟨h1, h2, h3⟩ := entry_rel prof a img vm bias entry ret thunk s s2 hpl hregs hfr
      hreg hw12 hfr2
    exact ⟨h1, h2, h3, hfr2, by rw [hm2]; exact hwin1, hw12, hdf2.trans hdf1⟩

#trjitt_verify_axioms prologue_enters

/-! ## The tables against the window guards' table predicate

`IndexedWinGuard.X64IndexedTableLoaded` states each entry as `mkRegionTableEntry`, which puts
`adj_base = 0` in every disabled entry. The helper stores `host_ptr - tag * 2^32` whenever it
populates a slot, also when it zeroes the length, so the two agree exactly when every populated
slot is enabled. -/

theorem effLenWord_ofNat (n : Nat) (h : n ≤ 2 ^ 32) :
    effLenWord (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  unfold effLenWord
  rw [ite_eq_left]
  rw [BitVec.toNat_ofNat]
  omega

theorem slotEff_canon (tag : Nat) (check : Bool) (l : BitVec 64) :
    slotEff tag check l (canonicalTagVaddr tag).toBitVec = effLenWord l := by
  simp [slotEff]

theorem slotAdj_eq (tag : Nat) (p : BitVec 64) :
    slotAdj tag p = p - (canonicalTagVaddr tag).toBitVec := by
  unfold slotAdj
  by_cases h : tag = 0
  · subst h
    have : (canonicalTagVaddr 0).toBitVec = 0#64 := rfl
    rw [ite_eq_left rfl, this]
    simp
  · rw [ite_eq_right h]

/-- Every region a table slot is populated from sits at its tag's base address and is at most
    `2^32` bytes long. -/
structure CanonRegions (ver : Version) (cfg : AgaveConfig) (m : GuestMem) : Prop where
  rodataV : m.rodata.vaddr = canonicalTagVaddr (rodataTagOf ver)
  rodataS : m.rodata.data.size ≤ 2 ^ 32
  stackV  : cfg.enableStackFrameGaps = false → m.stack.vaddr = canonicalTagVaddr 2
  stackS  : cfg.enableStackFrameGaps = false → m.stack.data.size ≤ 2 ^ 32
  heapV   : m.heap.vaddr = canonicalTagVaddr 3
  heapS   : m.heap.data.size ≤ 2 ^ 32
  inputV  : m.input.vaddr = canonicalTagVaddr 4
  inputS  : m.input.data.size ≤ 2 ^ 32

/-- Every region the write table is populated from is writable. -/
structure WritableRegions (cfg : AgaveConfig) (m : GuestMem) : Prop where
  stack : cfg.enableStackFrameGaps = false → m.stack.writable = true
  heap  : m.heap.writable = true
  input : m.input.writable = true

theorem regionId_bne :
    (MemRegionId.rodata != MemRegionId.stack) = true ∧
    (MemRegionId.heap != MemRegionId.stack) = true ∧
    (MemRegionId.input != MemRegionId.stack) = true ∧
    (MemRegionId.stack != MemRegionId.stack) = false ∧
    (MemRegionId.stack != MemRegionId.rodata) = true ∧
    (MemRegionId.heap != MemRegionId.rodata) = true ∧
    (MemRegionId.input != MemRegionId.rodata) = true ∧
    (MemRegionId.rodata != MemRegionId.rodata) = false := by decide

theorem u64_ofNat_toBitVec (n : Nat) : (UInt64.ofNat n).toBitVec = BitVec.ofNat 64 n := rfl

theorem tbl_addr (a : X64Abi) (m : GuestMem) (o : Nat) :
    Addr.add (a.arena m).hostSpSpan.base (a.stackDepth - 264 + o) = a.frameBase.add o :=
  (addr_add_add a.stackBase (a.stackDepth - 264) o).symm

/-- The read table the helper leaves is the one the window guards are proved against. -/
theorem TableRows.indexedRo {a : X64Abi} {ver : Version} {cfg : AgaveConfig} {vm : VmState}
    {m : ZellicX86.Memory} (h : TableRows a ver cfg vm m) (hc : CanonRegions ver cfg vm.mem) :
    X64IndexedTableLoaded ver cfg (a.arena vm.mem) vm.mem false (a.stackDepth - 264) 56 m := by
  intro tag ht
  show load64 m (Addr.add (a.arena vm.mem).hostSpSpan.base (a.stackDepth - 264 + 56 + tag * 16)) =
      (mkRegionTableEntry ver cfg (a.arena vm.mem) vm.mem false tag).adjBase ∧
    load64 m (Addr.add (a.arena vm.mem).hostSpSpan.base (a.stackDepth - 264 + 56 + tag * 16 + 8)) =
      (mkRegionTableEntry ver cfg (a.arena vm.mem) vm.mem false tag).effLen.toBitVec
  rw [show a.stackDepth - 264 + 56 + tag * 16 = a.stackDepth - 264 + (56 + 16 * tag) by omega,
    show a.stackDepth - 264 + (56 + 16 * tag) + 8 = a.stackDepth - 264 + (56 + 16 * tag + 8) by
      omega, tbl_addr, tbl_addr, (h.ro tag (by omega)).1, (h.ro tag (by omega)).2]
  have hrs := effLenWord_ofNat _ hc.rodataS
  have hhs := effLenWord_ofNat _ hc.heapS
  have his := effLenWord_ofNat _ hc.inputS
  have hrv := hc.rodataV
  have hsv := hc.stackV
  have hss := hc.stackS
  have hhv := hc.heapV
  have hiv := hc.inputV
  have hrS := hc.rodataS
  have hhS := hc.heapS
  have hiS := hc.inputS
  have hcases : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 := by omega
  cases hl : ver.lowerRodataVaddr <;> cases hg : cfg.enableStackFrameGaps <;>
    simp only [rodataTagOf, hl, Bool.false_eq_true, ↓reduceIte] at hrv <;>
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
    simp [roEntry, mkRegionTableEntry, tagToRegion?, rodataTagOf, hl, hg, getRegion,
      NativeArena.regionPtr, X64Abi.arena, slotAdj_eq, slotEff_canon, hrs, hhs, his, hrv, hhv,
      hiv, hrS, hhS, hiS, hsv, hss, effLenWord_ofNat, regionId_bne, u64_ofNat_toBitVec]

/-- The write rows agree with the indexed guard table when each writable region is
    open up to its own size. With frame gaps the stack row is disabled. The write
    table never uses the opening limit for rodata. -/
theorem TableRows.indexedWr_open {a : X64Abi} {ver : Version} {cfg : AgaveConfig} {vm : VmState}
    {m : ZellicX86.Memory} (h : TableRows a ver cfg vm m) (hc : CanonRegions ver cfg vm.mem)
    (hw : WritableRegions cfg vm.mem) (stack : cfg.enableStackFrameGaps = false → vm.mem.stack.data.size ≤ a.opened .stack)
    (heap : vm.mem.heap.data.size ≤ a.opened .heap) (input : vm.mem.input.data.size ≤ a.opened .input) :
    X64IndexedTableLoaded ver cfg (a.arena vm.mem) vm.mem true (a.stackDepth - 264) 136 m := by
  intro tag ht
  show load64 m (Addr.add (a.arena vm.mem).hostSpSpan.base (a.stackDepth - 264 + 136 + tag * 16)) =
      (mkRegionTableEntry ver cfg (a.arena vm.mem) vm.mem true tag).adjBase ∧
    load64 m (Addr.add (a.arena vm.mem).hostSpSpan.base (a.stackDepth - 264 + 136 + tag * 16 + 8)) =
      (mkRegionTableEntry ver cfg (a.arena vm.mem) vm.mem true tag).effLen.toBitVec
  rw [show a.stackDepth - 264 + 136 + tag * 16 = a.stackDepth - 264 + (136 + 16 * tag) by omega,
    show a.stackDepth - 264 + (136 + 16 * tag) + 8 = a.stackDepth - 264 + (136 + 16 * tag + 8) by
      omega, tbl_addr, tbl_addr, (h.wr tag (by omega)).1, (h.wr tag (by omega)).2]
  have hhs := effLenWord_ofNat _ hc.heapS
  have his := effLenWord_ofNat _ hc.inputS
  have hsv := hc.stackV
  have hss := hc.stackS
  have hhv := hc.heapV
  have hiv := hc.inputV
  have hhS := hc.heapS
  have hiS := hc.inputS
  have hsw := hw.stack
  have hhw := hw.heap
  have hiw := hw.input
  have os : cfg.enableStackFrameGaps = false → openLen vm.mem.stack (a.opened .stack) = if vm.mem.stack.writable then vm.mem.stack.data.size else 0 := fun hg => openLen_all (stack hg)
  have oh : openLen vm.mem.heap (a.opened .heap) = if vm.mem.heap.writable then vm.mem.heap.data.size else 0 := openLen_all heap
  have oi : openLen vm.mem.input (a.opened .input) = if vm.mem.input.writable then vm.mem.input.data.size else 0 := openLen_all input
  have hcases : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 := by omega
  cases hl : ver.lowerRodataVaddr <;> cases hg : cfg.enableStackFrameGaps <;>
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
    simp [wrEntry, mkRegionTableEntry, tagToRegion?, hl, hg, getRegion, os, oh, oi,
      NativeArena.regionPtr, X64Abi.arena, slotAdj_eq, hhs, his, hhv,
      hiv, hhS, hiS, hsv, hss, hsw, hhw, hiw, effLenWord_ofNat, regionId_bne, u64_ofNat_toBitVec]

/-- Uniform-limit specialization of `TableRows.indexedWr_open`. This version assumes
    at least 2^32 bytes of opening for every region ID, including rodata. -/
theorem TableRows.indexedWr {a : X64Abi} {ver : Version} {cfg : AgaveConfig} {vm : VmState}
    {m : ZellicX86.Memory} (h : TableRows a ver cfg vm m) (hc : CanonRegions ver cfg vm.mem)
    (hw : WritableRegions cfg vm.mem) (ho : ∀ rid, 2 ^ 32 ≤ a.opened rid) :
    X64IndexedTableLoaded ver cfg (a.arena vm.mem) vm.mem true (a.stackDepth - 264) 136 m := by
  exact h.indexedWr_open hc hw (fun hg => Nat.le_trans (hc.stackS hg) (ho .stack))
    (Nat.le_trans hc.heapS (ho .heap)) (Nat.le_trans hc.inputS (ho .input))

/-- Where the two differ: for a heap that is not writable the helper's write-table entry keeps
    `adj_base = heap_ptr - 3 * 2^32` with `eff_len = 0`, while `mkRegionTableEntry` is `(0, 0)`. -/
theorem wrEntry_heap_readonly (a : X64Abi) (ver : Version) (cfg : AgaveConfig) (vm : VmState)
    (h : vm.mem.heap.writable = false) :
    wrEntry a cfg vm 3 = (a.heapPtr - (canonicalTagVaddr 3).toBitVec, 0) ∧
    mkRegionTableEntry ver cfg (a.arena vm.mem) vm.mem true 3 = ⟨0, 0⟩ := by
  constructor
  · simp [wrEntry, openLen, h, slotAdj_eq, effLenWord]
  · simp [mkRegionTableEntry, tagToRegion?, getRegion, h, regionId_bne]

#trjitt_verify_axioms TableRows.indexedRo
#trjitt_verify_axioms TableRows.indexedWr_open
#trjitt_verify_axioms TableRows.indexedWr
#trjitt_verify_axioms wrEntry_heap_readonly

/-- The empty guest memory of `abi_entry_nonvacuous` has canonical, writable regions. -/
theorem canonRegions_empty (ver : Version) (cfg : AgaveConfig) :
    CanonRegions ver cfg (canonicalEmptyGuestMem ver) ∧
    WritableRegions cfg (canonicalEmptyGuestMem ver) := by
  have hz : ∀ n : Nat, ByteArray.empty.size ≤ n := fun n => Nat.zero_le n
  refine ⟨⟨?_, hz _, fun _ => rfl, fun _ => hz _, rfl, hz _, rfl, hz _⟩,
    ⟨fun _ => rfl, rfl, rfl⟩⟩
  show (if ver.lowerRodataVaddr then (0 : UInt64) else 0x100000000) =
    canonicalTagVaddr (rodataTagOf ver)
  unfold rodataTagOf
  cases ver.lowerRodataVaddr <;> rfl

#trjitt_verify_axioms canonRegions_empty

end Trjitt.Backend.X64Adequacy
