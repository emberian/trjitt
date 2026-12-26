import Trjitt.Backend.X64HostOracle
import Trjitt.Backend.X64XmmProofs

/-!
# Symbolic execution kit for the x86-64 store translation helper

`emitX64TranslateHelper` is straight-line code with pushes, pops, loads from the native context
and one host call. Its proofs need, at every instruction, the instruction pointer, all general
registers, memory, `TF = AC = 0`, `DF`, the vector registers and, after compares, `CF`/`ZF`.

* `St` is that tracked part of a machine state and `Is pk df s σ` says `s` has it.
* Section 2 is the host-memory algebra over `rd64`/`rd32` and `writeBytes`.
* Section 3 has one `ZellicX86.step` lemma per instruction form, each from `Is` to `Is`.
* Section 4 (`Run`) adds what a path through the helper keeps invariant: memory differs from the
  entry memory only on a set `W`, and the native stack holds a known list of pushed words.
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64StoreFault

open ZellicX86 ZellicX86.Decode
open Trjitt.Sbpf Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step
open Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64HostOracle Trjitt.Backend.X64XmmProofs

/-! ## 1. Tracked state -/

/-- The part of a machine state the helper's proofs follow. `cf` and `zf` mean something only
    right after an instruction that defines them. -/
structure St where
  rip : Addr
  g   : Gprs
  mem : ZellicX86.Memory
  vec : VecRegs
  cf  : Bool
  zf  : Bool

/-- `s` has the tracked components `σ`, `TF = AC = 0`, direction flag `df`, protection keys `pk`
    and no user shadow stack. -/
structure Is (pk : BitVec 32) (df : Bool) (s : State) (σ : St) : Prop where
  rip   : s.cpu.rip = σ.rip
  gpr   : s.cpu.gpr = σ.g
  mem   : s.proc.mm.mem = σ.mem
  vec   : s.cpu.vec = σ.vec
  cf    : s.cpu.rflags.cf = σ.cf
  zf    : s.cpu.rflags.zf = σ.zf
  tf    : s.cpu.rflags.tf = false
  ac    : s.cpu.rflags.ac = false
  df    : s.cpu.rflags.df = df
  pkru  : s.cpu.pkru = pk
  shstk : s.thread.shstk = none

/-- Every state with `TF = AC = 0` and no shadow stack is tracked by its own components. -/
theorem Is.of_state {s : State} (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hss : s.thread.shstk = none) :
    Is s.cpu.pkru s.cpu.rflags.df s
      ⟨s.cpu.rip, s.cpu.gpr, s.proc.mm.mem, s.cpu.vec, s.cpu.rflags.cf, s.cpu.rflags.zf⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩

/-- The value of condition code `cc` from `CF` and `ZF`, for the six codes that read only those. -/
def ccVal : X64Cond → Bool → Bool → Bool
  | .b, cf, _ => cf
  | .ae, cf, _ => !cf
  | .e, _, zf => zf
  | .ne, _, zf => !zf
  | .be, cf, zf => cf || zf
  | .a, cf, zf => !(cf || zf)
  | _, _, _ => false

/-- The condition codes `ccVal` covers. -/
def ccTracked : X64Cond → Bool
  | .b | .ae | .e | .ne | .be | .a => true
  | _ => false

theorem cond_eq_ccVal (f : Rflags) (cc : X64Cond) (h : ccTracked cc = true) :
    f.cond cc.code = ccVal cc f.cf f.zf := by
  cases cc <;> simp [ccTracked] at h <;> rfl

theorem cc_e_t {cf zf : Bool} (h : zf = true) : ccVal .e cf zf = true := h
theorem cc_e_f {cf zf : Bool} (h : zf = false) : ccVal .e cf zf = false := h
theorem cc_ne_t {cf zf : Bool} (h : zf = false) : ccVal .ne cf zf = true := by subst h; rfl
theorem cc_ne_f {cf zf : Bool} (h : zf = true) : ccVal .ne cf zf = false := by subst h; rfl
theorem cc_b_t {cf zf : Bool} (h : cf = true) : ccVal .b cf zf = true := h
theorem cc_b_f {cf zf : Bool} (h : cf = false) : ccVal .b cf zf = false := h
theorem cc_ae_t {cf zf : Bool} (h : cf = false) : ccVal .ae cf zf = true := by subst h; rfl
theorem cc_ae_f {cf zf : Bool} (h : cf = true) : ccVal .ae cf zf = false := by subst h; rfl
theorem cc_a_t {cf zf : Bool} (hc : cf = false) (hz : zf = false) : ccVal .a cf zf = true := by
  subst hc hz; rfl
theorem cc_a_f {cf zf : Bool} (h : cf = true ∨ zf = true) : ccVal .a cf zf = false := by
  rcases h with h | h <;> subst h <;> simp [ccVal]

/-! ## 2. Host-memory algebra -/

/-- Store a little-endian 64-bit word. -/
def wr64 (mem : ZellicX86.Memory) (a : Addr) (v : BitVec 64) : ZellicX86.Memory :=
  writeBytes mem a (toBytesLE v 8)

/-- Store a little-endian 32-bit word. -/
def wr32 (mem : ZellicX86.Memory) (a : Addr) (v : BitVec 32) : ZellicX86.Memory :=
  writeBytes mem a (toBytesLE v 4)

theorem ofBytesLE_toBytesLE_32 (x : BitVec 32) : ofBytesLE 32 (toBytesLE x 4) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [zellicX86_ofBytesLE_getLsbD 32 _ i hi]
  have hlen : (toBytesLE x 4).length = 4 := by simp [toBytesLE]
  have hlt : i / 8 < (toBytesLE x 4).length := by omega
  simp only [hlt, ↓reduceDIte]
  have hget : (toBytesLE x 4)[i / 8] = (x >>> (8 * (i / 8))).setWidth 8 := by
    simp [toBytesLE]
  rw [hget, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  have hmod8 : i % 8 < 8 := Nat.mod_lt i (by decide)
  have hrec : 8 * (i / 8) + i % 8 = i := by omega
  simp [hmod8, hrec]

/-- The `n` bytes at `a` and the `m` bytes at `b` do not overlap. -/
def Sep (a : Addr) (n : Nat) (b : Addr) (m : Nat) : Prop :=
  ∀ i, i < n → ∀ j, j < m → Addr.add a i ≠ Addr.add b j

theorem Sep.symm {a b : Addr} {n m : Nat} (h : Sep a n b m) : Sep b m a n :=
  fun j hj i hi heq => h i hi j hj heq.symm

/-- Two ranges of one canonical span at non-overlapping offsets are separate. -/
theorem sep_span {sp : HostSpan} (hcan : sp.canonicalLa48) {o1 n1 o2 n2 : Nat}
    (h : o1 + n1 ≤ o2 ∨ o2 + n2 ≤ o1) (h1 : o1 + n1 ≤ sp.len) (h2 : o2 + n2 ≤ sp.len) :
    Sep (Addr.add sp.base o1) n1 (Addr.add sp.base o2) n2 := by
  intro i hi j hj heq
  rw [addr_add_add, addr_add_add] at heq
  have e1 := span_add_toNat hcan (i := o1 + i) (by omega)
  have e2 := span_add_toNat hcan (i := o2 + j) (by omega)
  have := congrArg BitVec.toNat heq
  rw [e1, e2] at this
  omega

/-- Ranges of two disjoint canonical spans are separate. -/
theorem sep_spans {sp1 sp2 : HostSpan} (hc1 : sp1.canonicalLa48) (hc2 : sp2.canonicalLa48)
    (hd : sp1.disjoint sp2) {o1 n1 o2 n2 : Nat}
    (h1 : o1 + n1 ≤ sp1.len) (h2 : o2 + n2 ≤ sp2.len) :
    Sep (Addr.add sp1.base o1) n1 (Addr.add sp2.base o2) n2 := by
  intro i hi j hj heq
  rw [addr_add_add, addr_add_add] at heq
  have e1 := span_add_toNat hc1 (i := o1 + i) (by omega)
  have e2 := span_add_toNat hc2 (i := o2 + j) (by omega)
  have := congrArg BitVec.toNat heq
  rw [e1, e2] at this
  unfold HostSpan.disjoint at hd
  omega

theorem readBytes_writeBytes_sep (mem : ZellicX86.Memory) (a b : Addr) (bs : List Byte) (n : Nat)
    (hna : X86PrivNoAlias mem) (hsep : Sep b n a bs.length) :
    readBytes (writeBytes mem a bs) b n = readBytes mem b n :=
  readBytes_congr fun i hi =>
    x86_readByte_writeBytes_other mem a _ bs hna (fun j hj => hsep i hi j hj)

theorem rd64_wr64_other {mem : ZellicX86.Memory} {a b : Addr} {v : BitVec 64}
    (hna : X86PrivNoAlias mem) (hsep : Sep b 8 a 8) : rd64 (wr64 mem a v) b = rd64 mem b := by
  unfold rd64 wr64
  rw [readBytes_writeBytes_sep mem a b _ 8 hna (by rwa [zellicX86_toBytesLE_length])]

theorem rd64_wr32_other {mem : ZellicX86.Memory} {a b : Addr} {v : BitVec 32}
    (hna : X86PrivNoAlias mem) (hsep : Sep b 8 a 4) : rd64 (wr32 mem a v) b = rd64 mem b := by
  unfold rd64 wr32
  rw [readBytes_writeBytes_sep mem a b _ 8 hna (by rwa [zellicX86_toBytesLE_length])]

theorem rd32_wr64_other {mem : ZellicX86.Memory} {a b : Addr} {v : BitVec 64}
    (hna : X86PrivNoAlias mem) (hsep : Sep b 4 a 8) : rd32 (wr64 mem a v) b = rd32 mem b := by
  unfold rd32 wr64
  rw [readBytes_writeBytes_sep mem a b _ 4 hna (by rwa [zellicX86_toBytesLE_length])]

theorem rd32_wr32_other {mem : ZellicX86.Memory} {a b : Addr} {v : BitVec 32}
    (hna : X86PrivNoAlias mem) (hsep : Sep b 4 a 4) : rd32 (wr32 mem a v) b = rd32 mem b := by
  unfold rd32 wr32
  rw [readBytes_writeBytes_sep mem a b _ 4 hna (by rwa [zellicX86_toBytesLE_length])]

theorem rd64_wr64_same {mem : ZellicX86.Memory} {a : Addr} {v : BitVec 64}
    (hna : X86PrivNoAlias mem) (hnowrap : a.toNat + 8 ≤ 2 ^ 64)
    (hmapped : ∀ k, k < 8 → (mem.map (pageOf (Addr.add a k))).isSome = true) :
    rd64 (wr64 mem a v) a = v := by
  unfold rd64 wr64
  rw [readBytes_writeBytes_self mem a _ (zellicX86_toBytesLE_length _ _) hna hnowrap hmapped]
  exact zellicX86_ofBytesLE_toBytesLE_64 v

theorem rd32_wr32_same {mem : ZellicX86.Memory} {a : Addr} {v : BitVec 32}
    (hna : X86PrivNoAlias mem) (hnowrap : a.toNat + 4 ≤ 2 ^ 64)
    (hmapped : ∀ k, k < 4 → (mem.map (pageOf (Addr.add a k))).isSome = true) :
    rd32 (wr32 mem a v) a = v := by
  unfold rd32 wr32
  rw [readBytes_writeBytes_self mem a _ (zellicX86_toBytesLE_length _ _) hna hnowrap hmapped]
  exact ofBytesLE_toBytesLE_32 v

theorem noalias_wr64 {mem : ZellicX86.Memory} (h : X86PrivNoAlias mem) (a : Addr) (v : BitVec 64) :
    X86PrivNoAlias (wr64 mem a v) :=
  x86_writeBytes_preserves_noAlias _ _ _ h

theorem noalias_wr32 {mem : ZellicX86.Memory} (h : X86PrivNoAlias mem) (a : Addr) (v : BitVec 32) :
    X86PrivNoAlias (wr32 mem a v) :=
  x86_writeBytes_preserves_noAlias _ _ _ h

/-- `mem` comes from `mem0` by writes to addresses in `W` only: no two pages share a frame, the
    access rights are those of `mem0`, and every byte outside `W` is unchanged. -/
structure MemFrame (W : Addr → Prop) (mem0 mem : ZellicX86.Memory) : Prop where
  noalias : X86PrivNoAlias mem
  check   : ∀ (feat : Features) (pk : BitVec 32) (acc : Access) (a : Addr),
              mem.check feat pk acc a = mem0.check feat pk acc a
  read    : ∀ a : Addr, ¬ W a → mem.readByte a = mem0.readByte a

theorem MemFrame.refl {W : Addr → Prop} {mem : ZellicX86.Memory} (h : X86PrivNoAlias mem) :
    MemFrame W mem mem :=
  ⟨h, fun _ _ _ _ => rfl, fun _ _ => rfl⟩

theorem MemFrame.write {W : Addr → Prop} {mem0 mem : ZellicX86.Memory} (h : MemFrame W mem0 mem)
    (a : Addr) (bs : List Byte) (hW : ∀ i, i < bs.length → W (Addr.add a i)) :
    MemFrame W mem0 (writeBytes mem a bs) where
  noalias := x86_writeBytes_preserves_noAlias _ _ _ h.noalias
  check := fun feat pk acc b =>
    (x86_writeBytes_preserves_check mem feat pk acc a b bs h.noalias).trans (h.check feat pk acc b)
  read := fun b hb =>
    (x86_readByte_writeBytes_other mem a b bs h.noalias
      (fun i hi heq => hb (heq ▸ hW i hi))).trans (h.read b hb)

theorem MemFrame.wr64 {W : Addr → Prop} {mem0 mem : ZellicX86.Memory} (h : MemFrame W mem0 mem)
    (a : Addr) (v : BitVec 64) (hW : ∀ i, i < 8 → W (Addr.add a i)) :
    MemFrame W mem0 (wr64 mem a v) :=
  h.write a _ (by rwa [zellicX86_toBytesLE_length])

theorem MemFrame.wr32 {W : Addr → Prop} {mem0 mem : ZellicX86.Memory} (h : MemFrame W mem0 mem)
    (a : Addr) (v : BitVec 32) (hW : ∀ i, i < 4 → W (Addr.add a i)) :
    MemFrame W mem0 (wr32 mem a v) :=
  h.write a _ (by rwa [zellicX86_toBytesLE_length])

theorem MemFrame.mono {W W' : Addr → Prop} {mem0 mem : ZellicX86.Memory}
    (h : MemFrame W mem0 mem) (hW : ∀ a, W a → W' a) : MemFrame W' mem0 mem :=
  ⟨h.noalias, h.check, fun a ha => h.read a (fun hw => ha (hW a hw))⟩

theorem MemFrame.trans {W : Addr → Prop} {m0 m1 m2 : ZellicX86.Memory}
    (h1 : MemFrame W m0 m1) (h2 : MemFrame W m1 m2) : MemFrame W m0 m2 :=
  ⟨h2.noalias, fun feat pk acc a => (h2.check feat pk acc a).trans (h1.check feat pk acc a),
    fun a ha => (h2.read a ha).trans (h1.read a ha)⟩

theorem MemFrame.rd64 {W : Addr → Prop} {mem0 mem : ZellicX86.Memory} (h : MemFrame W mem0 mem)
    {a : Addr} (hW : ∀ i, i < 8 → ¬ W (Addr.add a i)) : rd64 mem a = rd64 mem0 a :=
  rd64_congr fun i hi => h.read _ (hW i hi)

theorem MemFrame.rd32 {W : Addr → Prop} {mem0 mem : ZellicX86.Memory} (h : MemFrame W mem0 mem)
    {a : Addr} (hW : ∀ i, i < 4 → ¬ W (Addr.add a i)) : rd32 mem a = rd32 mem0 a :=
  rd32_congr fun i hi => h.read _ (hW i hi)

theorem mapped_of_spanPerm {feat : Features} {s : State} {sp : HostSpan} {acc : Access}
    (hp : X86SpanPerm feat s sp acc) {o n : Nat} (hin : o + n ≤ sp.len) :
    ∀ k, k < n → (s.proc.mm.mem.map (pageOf (Addr.add (Addr.add sp.base o) k))).isSome = true := by
  intro k hk
  rw [addr_add_add]
  exact x86_mapped_of_check_none (hp (o + k) (by omega)).2

#trjitt_verify_axioms rd64_wr64_same
#trjitt_verify_axioms rd32_wr32_same
#trjitt_verify_axioms rd64_wr64_other
#trjitt_verify_axioms MemFrame.write

/-! ## 3. One-step lemmas -/

open Lean Elab Tactic Meta in
/-- Replace every closed `List.length bs` in the goal by its numeral, found and checked by the
    kernel. -/
elab "kit_len" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let isLen : Expr → Bool := fun e =>
      e.isAppOfArity ``List.length 2 && !e.hasFVar && !e.hasMVar
    let some sub := ty.find? isLen | throwError "kit_len: no closed length in the goal"
    let env ← getEnv
    let mut found : Option Nat := none
    for n in [0:16] do
      if found.isNone then
        match Kernel.isDefEq env {} sub (mkNatLit n) with
        | .ok true => found := some n
        | _ => pure ()
    let some n := found | throwError "kit_len: length is not below 16"
    let eqTy ← mkEq sub (mkNatLit n)
    let pf ← mkExpectedTypeHint (← mkEqRefl (mkNatLit n)) eqTy
    let r ← g.rewrite ty pf
    let g' ← g.replaceTargetEq r.eNew r.eqProof
    replaceMainGoal (g' :: r.mvarIds)

/-- Discharge `k + (enc args).length = k'` for a literal or an offset `k`. -/
macro "kit_k" : tactic => `(tactic| first | decide +kernel | (kit_len; omega) | (kit_len; rfl))

/-- `k + len = k + n` from the instruction length `len = n`. -/
theorem kadd {k len n : Nat} (h : len = n) : k + len = k + n := by rw [h]

theorem rip_step {r e : Addr} {k n k' : Nat} (hrip : r = Addr.add e k) (hk : k + n = k') :
    Addr.add r n = Addr.add e k' := by
  rw [hrip, addr_add_add, hk]

/-- `e + k' + sext(off) = e + kt` for a forward displacement `d`. -/
theorem tgt_fwd (e : Addr) (k' d : Nat) (x : BitVec 64) (hd : x = BitVec.ofNat 64 d) :
    Addr.add e k' + x = Addr.add e (k' + d) := by
  rw [hd, ← addr_add_add]; rfl

/-- `e + k' + sext(off) = e + kt` from the closed bit-vector fact about the offsets. -/
theorem tgt_abs (e : Addr) (k' kt : Nat) (x : BitVec 64)
    (h : BitVec.ofNat 64 k' + x = BitVec.ofNat 64 kt) :
    Addr.add e k' + x = Addr.add e kt := by
  simp only [Addr.add]
  rw [BitVec.add_assoc, h]

/-- Effective address `base + sext(disp)` when the base register holds `sp.base + o`. -/
theorem ea_off {g : Gprs} {base : X64Reg} {sp : HostSpan} {o d : Nat} {disp : Int32}
    (hb : g.get base = Addr.add sp.base o)
    (hd : disp.toBitVec.signExtend 64 = BitVec.ofNat 64 d) :
    g.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base (o + d) := by
  rw [hb, hd, ← addr_add_add]; rfl

/-- Effective address `base + sext(disp)` when the base register holds `a`. -/
theorem ea_base {g : Gprs} {base : X64Reg} {a : Addr} {d : Nat} {disp : Int32}
    (hb : g.get base = a)
    (hd : disp.toBitVec.signExtend 64 = BitVec.ofNat 64 d) :
    g.get base + disp.toBitVec.signExtend 64 = Addr.add a d := by
  rw [hb, hd]; rfl

private theorem checkAccess_rip_rf (feat : Features) (s : State) (sp : HostSpan)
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

set_option hygiene false in
/-- Open an `Is` hypothesis on a literal `St`: name its fields and substitute the tracked
    components by the state's own. -/
macro "kit_open " h:ident : tactic => `(tactic| (
  obtain ⟨hrip, hg, hmem, hvec, hcf, hzf, htf, hac, hdf, hpk, hss⟩ := $h
  dsimp only at hrip hg hmem hvec hcf hzf
  subst hg hmem hvec hcf hzf hdf hpk))

/-- The vector registers after `MOVQ xmm, r64`: the low quadword of `XMMx` is `v`, bits 127..64
    are zero, bits 511..128 keep their value. -/
def vecSetXmmLo (vec : VecRegs) (x : Fin 16) (v : BitVec 64) : VecRegs :=
  { vec with zmm := withZmm vec.zmm (xmmOf x.val) ((vec.zmm (xmmOf x.val)).extractLsb' 128 384 ++ v.setWidth 128) }

namespace K

variable {prof : Profile} {pk : BitVec 32} {df : Bool} {s : State} {e : Addr} {k : Nat}
  {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}

/-- `MOV r64, r64`. -/
theorem mov64rr (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst src : X64Reg) (k' : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (Trjitt.Emit.X64Encoder.mov64rr dst src))
    (hk : k + 3 = k' := by rfl) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e k', g.set dst (g.get src), mem, vec, cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_mov64rr prof.feat f dst src) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip hk, ?_, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  simp [setWidth_64_self]

/-- `MOV r32, r32` (zero-extending). -/
theorem mov32rr (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst src : X64Reg) (k' : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (Trjitt.Emit.X64Encoder.mov32rr dst src))
    (hk : k + (Trjitt.Emit.X64Encoder.mov32rr dst src).length = k' := by kit_k) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e k', g.set dst (((g.get src).setWidth 32).setWidth 64), mem, vec, cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_mov32rr prof.feat f dst src) ?_
  trjitt_x86_req
  exact ⟨_, rfl, ⟨rip_step hrip hk, rfl, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩

/-- `CMP r64, r64`. -/
theorem cmp64rr (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (a b : X64Reg) (k' : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (alu64rr .cmp a b))
    (hk : k + 3 = k' := by rfl) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e k', g, mem, vec, decide ((g.get a).toNat < (g.get b).toNat),
        g.get a == g.get b⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_alu64rr prof.feat f .cmp a b) ?_
  simp only [X64AluOp.toMn]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip hk, rfl, rfl, rfl, ?_, ?_, by simp [Rflags.arith, htf],
    by simp [Rflags.arith, hac], by simp [Rflags.arith], rfl, hss⟩⟩
  · simp [Rflags.arith, borrowSub, Bool.toNat]
  · simp only [Rflags.arith, setWidth_64_self, bitvec_sub_zero_bool]
    exact bitvec_sub_eq_zero_iff _ _

/-- `TEST r64, r64`. -/
theorem test64rr (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (a b : X64Reg) (k' : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (Trjitt.Emit.X64Encoder.test64rr a b))
    (hk : k + 3 = k' := by rfl) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e k', g, mem, vec, false, g.get a &&& g.get b == 0⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_test64rr prof.feat f a b) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip hk, rfl, rfl, rfl, ?_, ?_, by simp [Rflags.arith, htf],
    by simp [Rflags.arith, hac], by simp [Rflags.arith], rfl, hss⟩⟩
  · simp [Rflags.arith]
  · simp [Rflags.arith, setWidth_64_self]

/-- `MOV r64, [base + disp]`. -/
theorem mov64rm (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst base : X64Reg)
    (disp : Int32) (k' : Nat) (sp : HostSpan) (off : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (Trjitt.Emit.X64Encoder.mov64rm dst base disp))
    (hperm : X86SpanPerm prof.feat s sp .read) (hin : off + 8 ≤ sp.len)
    (hea : g.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hk : k + (Trjitt.Emit.X64Encoder.mov64rm dst base disp).length = k' := by kit_k) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e k', g.set dst (rd64 mem (Addr.add sp.base off)), mem, vec, cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_mov64rm prof.feat f dst base disp) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.mov, readOp, memRef, effOffset, Prog.read]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) = Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (64 / 8 : Nat) = 8 by decide,
      checkAccess_rip_rf prof.feat s sp .read _ off 8 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip hk, ?_, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  simp [setWidth_64_self, rd64]

/-- `MOV [base + disp], r64`. -/
theorem mov64mr (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (base : X64Reg)
    (disp : Int32) (src : X64Reg) (k' : Nat) (sp : HostSpan) (off : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (Trjitt.Emit.X64Encoder.mov64mr base disp src))
    (hperm : X86SpanPerm prof.feat s sp .write) (hin : off + 8 ≤ sp.len)
    (hea : g.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hk : k + (Trjitt.Emit.X64Encoder.mov64mr base disp src).length = k' := by kit_k) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e k', g, wr64 mem (Addr.add sp.base off) (g.get src), vec, cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_mov64mr prof.feat f base disp src) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.mov, readOp, writeOp, memRef, effOffset, Prog.write]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) = Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (64 / 8 : Nat) = 8 by decide,
      checkAccess_rip_rf prof.feat s sp .write _ off 8 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip hk, rfl, ?_, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  simp [setWidth_64_self, State.withMem, wr64]

/-- `PUSH r64`. -/
theorem push64 (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (r : X64Reg) (k' : Nat)
    (sp : HostSpan) (o : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (Trjitt.Emit.X64Encoder.push64 r))
    (hperm : X86SpanPerm prof.feat s sp .write) (ho : o + 8 ≤ sp.len)
    (hsp : g.get rsp = Addr.add sp.base (o + 8))
    (hk : k + (Trjitt.Emit.X64Encoder.push64 r).length = k' := by kit_k) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e k', g.set rsp (Addr.add sp.base o), wr64 mem (Addr.add sp.base o) (g.get r),
        vec, cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_push64 prof.feat f r) ?_
  have hsp_sub : Addr.add sp.base (o + 8) - 8 = Addr.add sp.base o := by
    simp only [Addr.add]
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    simp [BitVec.add_sub_cancel]
  have h4 : (4 : ZellicX86.Reg) = rsp := rfl
  dsimp only [exec, Sem.push]
  simp only [Bool.false_eq_true, show ¬ ((64 : Nat) ≠ 64) by decide, ↓reduceIte, readOp,
             ZellicX86.push64, Prog.readReg, Prog.writeReg, Prog.write, done, Prog.bind,
             Bind.bind, Pure.pure, Prog.run, State.modCpu, regOf_val, setWidth_64_self,
             h4, hsp, hsp_sub, show (64 / 8 : Nat) = 8 by decide]
  rw [checkAccess_rip_rf prof.feat s sp .write true o 8 _ false hac hperm ho]
  simp only [Pure.pure, Req.bind, State.withMem]
  exact ReqAll.pure ⟨_, rfl, ⟨rip_step hrip hk, rfl, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩

/-- `POP r64`. -/
theorem pop64 (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (r : X64Reg) (k' : Nat)
    (sp : HostSpan) (o : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (Trjitt.Emit.X64Encoder.pop64 r))
    (hperm : X86SpanPerm prof.feat s sp .read) (ho : o + 8 ≤ sp.len)
    (hsp : g.get rsp = Addr.add sp.base o)
    (hk : k + (Trjitt.Emit.X64Encoder.pop64 r).length = k' := by kit_k) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e k', (g.set rsp (Addr.add sp.base (o + 8))).set r (rd64 mem (Addr.add sp.base o)),
        mem, vec, cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_pop64 prof.feat f r) ?_
  have hsp_add : Addr.add sp.base o + 8 = Addr.add sp.base (o + 8) := by
    simp only [Addr.add, BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add o 8).symm
  have h4 : (4 : ZellicX86.Reg) = rsp := rfl
  dsimp only [exec, Sem.pop]
  simp only [Bool.false_eq_true, show ¬ ((64 : Nat) ≠ 64) by decide, ↓reduceIte, writeOp,
             ZellicX86.pop64, Prog.readReg, Prog.writeReg, Prog.read, done, Prog.bind,
             Bind.bind, Pure.pure, Prog.run, State.modCpu,
             h4, hsp, show (64 / 8 : Nat) = 8 by decide]
  rw [checkAccess_rip_rf prof.feat s sp .read true o 8 _ false hac hperm ho]
  simp only [Pure.pure, Req.bind, hsp_add]
  refine ReqAll.pure ⟨_, rfl, ⟨rip_step hrip hk, ?_, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  simp only [State.modCpu, regOf_val, setWidth_64_self, h4, hsp, rd64,
    show (64 / 8 : Nat) = 8 by decide]

/-- `RET`. -/
theorem ret (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (sp : HostSpan) (o : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) Trjitt.Emit.X64Encoder.ret)
    (hperm : X86SpanPerm prof.feat s sp .read) (ho : o + 8 ≤ sp.len)
    (hsp : g.get rsp = Addr.add sp.base o)
    (hcan : Addr.canonical prof.feat.la57 (rd64 mem (Addr.add sp.base o)) = true) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨rd64 mem (Addr.add sp.base o), g.set rsp (Addr.add sp.base (o + 8)), mem, vec, cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (decode_ret prof.feat) ?_
  have hsp_add : Addr.add sp.base o + 8 = Addr.add sp.base (o + 8) := by
    simp only [Addr.add, BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add o 8).symm
  have h4 : (4 : ZellicX86.Reg) = rsp := rfl
  unfold rd64 at hcan
  dsimp only [exec, Sem.ret]
  simp only [Bool.false_eq_true, ↓reduceIte, Prog.readThread, Prog.readReg, Prog.read,
             Prog.writeReg, Prog.writeRip, done, Prog.bind, Bind.bind, Pure.pure, Prog.run,
             State.modCpu, hss, h4, hsp, show (64 / 8 : Nat) = 8 by decide]
  rw [checkAccess_rip_rf prof.feat s sp .read true o 8 _ false hac hperm ho]
  simp only [Pure.pure, Req.bind, Prog.run, State.modCpu, h4, hsp, show (64 / 8 : Nat) = 8 by decide,
             hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsp_add]
  exact ReqAll.pure ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩

/-- `Jcc rel8`, not taken. -/
theorem jcc8_fall (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (cc : X64Cond) (off : Int8)
    (k' : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (jccRel8 cc off))
    (hcc : ccTracked cc = true) (hnt : ccVal cc cf zf = false)
    (hk : k + 2 = k' := by rfl) :
    ExecSteps prof 1 s (fun s' => Is pk df s' ⟨Addr.add e k', g, mem, vec, cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_jccRel8 prof.feat f cc off) ?_
  have hcond : ({ s.cpu.rflags with rf := false } : Rflags).cond cc.code = false := by
    rw [cond_eq_ccVal _ _ hcc]; exact hnt
  trjitt_x86_req
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  trjitt_x86_req
  exact ⟨_, rfl, ⟨rip_step hrip hk, rfl, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩

/-- `Jcc rel8`, taken. -/
theorem jcc8_taken (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (cc : X64Cond) (off : Int8)
    (k' kt : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (jccRel8 cc off))
    (hcc : ccTracked cc = true) (ht : ccVal cc cf zf = true)
    (hkt : Addr.add e k' + off.toBitVec.signExtend 64 = Addr.add e kt)
    (hcan : Addr.canonical prof.feat.la57 (Addr.add e kt) = true)
    (hk : k + 2 = k' := by rfl) :
    ExecSteps prof 1 s (fun s' => Is pk df s' ⟨Addr.add e kt, g, mem, vec, cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_jccRel8 prof.feat f cc off) ?_
  have hsext : BitVec.ofNat 64 (Decode.sext 8 64 off.toUInt8.toNat) = off.toBitVec.signExtend 64 :=
    decode_sext8_64_toNat off.toBitVec
  have hcond : ({ s.cpu.rflags with rf := false } : Rflags).cond cc.code = true := by
    rw [cond_eq_ccVal _ _ hcc]; exact ht
  have hnext : Addr.add s.cpu.rip 2 = Addr.add e k' := rip_step hrip hk
  have hcan' : Addr.canonical prof.feat.la57
      (Addr.add s.cpu.rip 2 + off.toBitVec.signExtend 64) = true := by
    rw [hnext, hkt]; exact hcan
  trjitt_x86_req
  simp only [hcond, hsext, hcan', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨?_, rfl, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  simp only [hsext]
  rw [← hkt, ← hnext]

/-- `TEST r, r; JGE rel8`: taken unless the register is below 0. -/
theorem test_jge8 (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (r : X64Reg) (off : Int8)
    (k1 k' kt : Nat)
    (hc : ∀ s1 : State, s1.proc.mm.mem = s.proc.mm.mem → s1.cpu.pkru = s.cpu.pkru →
      BytesAt prof.feat s1 (Addr.add e k) (Trjitt.Emit.X64Encoder.test64rr r r) ∧
      BytesAt prof.feat s1 (Addr.add e k1) (jccRel8 .ge off))
    (hkt : Addr.add e k' + off.toBitVec.signExtend 64 = Addr.add e kt)
    (hcan : Addr.canonical prof.feat.la57 (Addr.add e kt) = true)
    (hk1 : k + 3 = k1 := by rfl) (hk : k1 + 2 = k' := by rfl) :
    ExecSteps prof 2 s (fun s' => Is pk df s'
      ⟨Addr.add e (if (g.get r).toInt < 0 then k' else kt), g, mem, vec, false,
        g.get r &&& g.get r == 0⟩) := by
  kit_open h
  have hc1 := (hc s rfl rfl).1
  rw [← hrip] at hc1
  refine ExecSteps.trans (n2 := 1) (step_test64rr prof s r r htf hc1) fun s1 h1 => ?_
  obtain ⟨af, hf⟩ := h1.flags
  have hb := h1.base
  have hrip1 : s1.cpu.rip = Addr.add e k1 := hb.rip_eq.trans (rip_step hrip hk1)
  have hc2 := (hc s1 (by rw [hb.proc_eq]) hb.pkru_eq).2
  rw [← hrip1] at hc2
  refine ExecSteps.one_of_bytesAt hb.tf_false hc2 (fun f => decode_jccRel8 prof.feat f .ge off) ?_
  have hsext : BitVec.ofNat 64 (Decode.sext 8 64 off.toUInt8.toNat) = off.toBitVec.signExtend 64 :=
    decode_sext8_64_toNat off.toBitVec
  have hcond : ({ s1.cpu.rflags with rf := false } : Rflags).cond X64Cond.ge.code =
      !decide ((s.cpu.gpr.get r).toInt < 0) := by
    rw [hf]
    show ((s.cpu.gpr.get r &&& s.cpu.gpr.get r).msb == false) = _
    rw [BitVec.and_self, BitVec.msb_eq_toInt]
    cases decide ((s.cpu.gpr.get r).toInt < 0) <;> rfl
  have hnext : Addr.add s1.cpu.rip 2 = Addr.add e k' := rip_step hrip1 hk
  have hcan' : Addr.canonical prof.feat.la57
      (Addr.add s1.cpu.rip 2 + off.toBitVec.signExtend 64) = true := by
    rw [hnext, hkt]; exact hcan
  have hrest : ∀ rip s', s' = { s1 with cpu := { s1.cpu with rip := rip, rflags := { s1.cpu.rflags with rf := false } } } →
      rip = Addr.add e (if (s.cpu.gpr.get r).toInt < 0 then k' else kt) →
      Is s.cpu.pkru s.cpu.rflags.df s' ⟨Addr.add e (if (s.cpu.gpr.get r).toInt < 0 then k' else kt), s.cpu.gpr,
        s.proc.mm.mem, s.cpu.vec, false, s.cpu.gpr.get r &&& s.cpu.gpr.get r == 0⟩ := by
    rintro rip s' rfl hr
    exact ⟨hr, hb.gprs_eq, by rw [hb.proc_eq], hb.vec_eq, by rw [hf]; rfl, by rw [hf]; rfl, hb.tf_false,
      by rw [hf]; exact hac, by rw [hf]; rfl, hb.pkru_eq, by rw [hb.thread_eq]; exact hss⟩
  trjitt_x86_req
  by_cases hneg : (s.cpu.gpr.get r).toInt < 0
  · have hcond' := hcond.trans (by rw [decide_eq_true hneg]; rfl : _ = false)
    simp only [hcond', Bool.false_eq_true, ↓reduceIte]
    trjitt_x86_req
    exact ⟨_, rfl, hrest _ _ rfl (by rw [if_pos hneg]; exact hnext)⟩
  · have hcond' := hcond.trans (by rw [decide_eq_false hneg]; rfl : _ = true)
    simp only [hcond', hsext, hcan', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    trjitt_x86_req
    refine ⟨_, rfl, hrest _ _ rfl ?_⟩
    rw [if_neg hneg]
    simp only [hsext]
    rw [← hkt, ← hnext]

/-- `Jcc rel32`, not taken. -/
theorem jcc32_fall (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (cc : X64Cond) (off : Int32)
    (k' : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (jccRel32 cc off))
    (hcc : ccTracked cc = true) (hnt : ccVal cc cf zf = false)
    (hk : k + 6 = k' := by rfl) :
    ExecSteps prof 1 s (fun s' => Is pk df s' ⟨Addr.add e k', g, mem, vec, cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_jccRel32 prof.feat f cc off) ?_
  have hcond : ({ s.cpu.rflags with rf := false } : Rflags).cond cc.code = false := by
    rw [cond_eq_ccVal _ _ hcc]; exact hnt
  trjitt_x86_req
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  trjitt_x86_req
  exact ⟨_, rfl, ⟨rip_step hrip hk, rfl, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩

/-- `Jcc rel32`, taken. -/
theorem jcc32_taken (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (cc : X64Cond)
    (off : Int32) (k' kt : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (jccRel32 cc off))
    (hcc : ccTracked cc = true) (ht : ccVal cc cf zf = true)
    (hkt : Addr.add e k' + off.toBitVec.signExtend 64 = Addr.add e kt)
    (hcan : Addr.canonical prof.feat.la57 (Addr.add e kt) = true)
    (hk : k + 6 = k' := by rfl) :
    ExecSteps prof 1 s (fun s' => Is pk df s' ⟨Addr.add e kt, g, mem, vec, cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_jccRel32 prof.feat f cc off) ?_
  have hsext : BitVec.ofNat 64 (Decode.sext 32 64 off.toUInt32.toNat) =
      off.toBitVec.signExtend 64 := by
    have := decode_sext32_64_toNat off.toUInt32
    simpa using this
  have hcond : ({ s.cpu.rflags with rf := false } : Rflags).cond cc.code = true := by
    rw [cond_eq_ccVal _ _ hcc]; exact ht
  have hnext : Addr.add s.cpu.rip 6 = Addr.add e k' := rip_step hrip hk
  have hcan' : Addr.canonical prof.feat.la57
      (Addr.add s.cpu.rip 6 + off.toBitVec.signExtend 64) = true := by
    rw [hnext, hkt]; exact hcan
  trjitt_x86_req
  simp only [hcond, hsext, hcan', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨?_, rfl, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  simp only [hsext]
  rw [← hkt, ← hnext]

/-- `JMP rel32`. -/
theorem jmp32 (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (off : Int32) (k' kt : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (jmpRel32 off))
    (hkt : Addr.add e k' + off.toBitVec.signExtend 64 = Addr.add e kt)
    (hcan : Addr.canonical prof.feat.la57 (Addr.add e kt) = true)
    (hk : k + 5 = k' := by rfl) :
    ExecSteps prof 1 s (fun s' => Is pk df s' ⟨Addr.add e kt, g, mem, vec, cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_jmpRel32 prof.feat f off) ?_
  have hsext : BitVec.ofNat 64 (Decode.sext 32 64 off.toUInt32.toNat) =
      off.toBitVec.signExtend 64 := by
    have := decode_sext32_64_toNat off.toUInt32
    simpa using this
  have hnext : Addr.add s.cpu.rip 5 = Addr.add e k' := rip_step hrip hk
  have hcan' : Addr.canonical prof.feat.la57
      (Addr.add s.cpu.rip 5 + off.toBitVec.signExtend 64) = true := by
    rw [hnext, hkt]; exact hcan
  trjitt_x86_req
  simp only [hsext, hcan', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨?_, rfl, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  simp only [hsext]
  rw [← hkt, ← hnext]

/-- `ADD r64, r64`. -/
theorem add64rr (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst src : X64Reg) (k' : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (alu64rr .add dst src))
    (hk : k + 3 = k' := by rfl) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e k', g.set dst (g.get dst + g.get src), mem, vec,
        decide (2 ^ 64 ≤ (g.get dst).toNat + (g.get src).toNat), g.get dst + g.get src == 0⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_alu64rr prof.feat f .add dst src) ?_
  simp only [X64AluOp.toMn]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip hk, ?_, rfl, rfl, ?_, ?_, by simp [Rflags.arith, htf],
    by simp [Rflags.arith, hac], by simp [Rflags.arith], rfl, hss⟩⟩
  · simp
  · simp [Rflags.arith, carryAdd, Bool.toNat]
  · simp [Rflags.arith]

/-- `SUB r64, r64`. -/
theorem sub64rr (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst src : X64Reg) (k' : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (alu64rr .sub dst src))
    (hk : k + 3 = k' := by rfl) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e k', g.set dst (g.get dst - g.get src), mem, vec,
        decide ((g.get dst).toNat < (g.get src).toNat), g.get dst == g.get src⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_alu64rr prof.feat f .sub dst src) ?_
  simp only [X64AluOp.toMn]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip hk, ?_, rfl, rfl, ?_, ?_, by simp [Rflags.arith, htf],
    by simp [Rflags.arith, hac], by simp [Rflags.arith], rfl, hss⟩⟩
  · simp
  · simp [Rflags.arith, borrowSub, Bool.toNat]
  · simp only [Rflags.arith, setWidth_64_self, bitvec_sub_zero_bool]
    exact bitvec_sub_eq_zero_iff _ _

/-- `XOR r32, r32` (zero-extending). -/
theorem xor32rr (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst src : X64Reg) (k' : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (alu32rr .xor dst src))
    (hk : k + (alu32rr .xor dst src).length = k' := by kit_k) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e k',
        g.set dst (((g.get dst).setWidth 32 ^^^ (g.get src).setWidth 32).setWidth 64), mem, vec,
        false, (g.get dst).setWidth 32 ^^^ (g.get src).setWidth 32 == 0⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_alu32rr prof.feat f .xor dst src) ?_
  simp only [X64AluOp.toMn]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip hk, ?_, rfl, rfl, ?_, ?_, by simp [Rflags.arith, htf],
    by simp [Rflags.arith, hac], by simp [Rflags.arith], rfl, hss⟩⟩
  · simp
  · simp [Rflags.arith]
  · simp [Rflags.arith]

/-- `CMP r64, imm32` (sign-extended). -/
theorem cmp64ri (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (a : X64Reg) (imm : Int32)
    (k' : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (alu64ri32 .cmp a imm))
    (hk : k + (alu64ri32 .cmp a imm).length = k' := by kit_k) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e k', g, mem, vec,
        decide ((g.get a).toNat < (imm.toBitVec.signExtend 64).toNat),
        g.get a == imm.toBitVec.signExtend 64⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_alu64ri32 prof.feat f .cmp a imm) ?_
  have hsext := decode_sext32_64_toNat imm.toUInt32
  have heq : imm.toUInt32.toBitVec = imm.toBitVec := rfl
  simp only [X64AluOp.toMn]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip hk, rfl, rfl, rfl, ?_, ?_, by simp [Rflags.arith, htf],
    by simp [Rflags.arith, hac], by simp [Rflags.arith], rfl, hss⟩⟩
  · simp [Rflags.arith, borrowSub, Bool.toNat, hsext, heq, setWidth_64_self]
  · simp only [Rflags.arith, setWidth_64_self, bitvec_sub_zero_bool, hsext, heq]
    exact bitvec_sub_eq_zero_iff _ _

/-- `ADD r64, imm32` (sign-extended). -/
theorem add64ri (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst : X64Reg) (imm : Int32)
    (k' : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (alu64ri32 .add dst imm))
    (hk : k + (alu64ri32 .add dst imm).length = k' := by kit_k) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e k', g.set dst (g.get dst + imm.toBitVec.signExtend 64), mem, vec,
        decide (2 ^ 64 ≤ (g.get dst).toNat + (imm.toBitVec.signExtend 64).toNat),
        g.get dst + imm.toBitVec.signExtend 64 == 0⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_alu64ri32 prof.feat f .add dst imm) ?_
  have hsext := decode_sext32_64_toNat imm.toUInt32
  have heq : imm.toUInt32.toBitVec = imm.toBitVec := rfl
  simp only [X64AluOp.toMn]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip hk, ?_, rfl, rfl, ?_, ?_, by simp [Rflags.arith, htf],
    by simp [Rflags.arith, hac], by simp [Rflags.arith], rfl, hss⟩⟩
  · simp [hsext, heq, setWidth_64_self, bitvec_add_zero_bool]
  · simp [Rflags.arith, carryAdd, Bool.toNat, hsext, heq, setWidth_64_self]
  · simp [Rflags.arith, hsext, heq, setWidth_64_self, bitvec_add_zero_bool]

/-- `SUB r64, imm32` (sign-extended). -/
theorem sub64ri (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst : X64Reg) (imm : Int32)
    (k' : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (alu64ri32 .sub dst imm))
    (hk : k + (alu64ri32 .sub dst imm).length = k' := by kit_k) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e k', g.set dst (g.get dst - imm.toBitVec.signExtend 64), mem, vec,
        decide ((g.get dst).toNat < (imm.toBitVec.signExtend 64).toNat),
        g.get dst == imm.toBitVec.signExtend 64⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_alu64ri32 prof.feat f .sub dst imm) ?_
  have hsext := decode_sext32_64_toNat imm.toUInt32
  have heq : imm.toUInt32.toBitVec = imm.toBitVec := rfl
  simp only [X64AluOp.toMn]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip hk, ?_, rfl, rfl, ?_, ?_, by simp [Rflags.arith, htf],
    by simp [Rflags.arith, hac], by simp [Rflags.arith], rfl, hss⟩⟩
  · simp [hsext, heq, setWidth_64_self, bitvec_sub_zero_bool]
  · simp [Rflags.arith, borrowSub, Bool.toNat, hsext, heq, setWidth_64_self]
  · simp only [Rflags.arith, setWidth_64_self, bitvec_sub_zero_bool, hsext, heq]
    exact bitvec_sub_eq_zero_iff _ _

/-- `AND r32, imm32` (zero-extending). -/
theorem and32ri (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst : X64Reg) (imm : Int32)
    (k' : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (alu32ri32 .and dst imm))
    (hk : k + (alu32ri32 .and dst imm).length = k' := by kit_k) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e k', g.set dst (((g.get dst).setWidth 32 &&& imm.toBitVec).setWidth 64), mem, vec,
        false, (g.get dst).setWidth 32 &&& imm.toBitVec == 0⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_alu32ri32 prof.feat f .and dst imm) ?_
  have himm : BitVec.ofNat 32 imm.toUInt32.toNat = imm.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    have : imm.toUInt32.toNat = imm.toBitVec.toNat := rfl
    simp [BitVec.toNat_ofNat, this, Nat.mod_eq_of_lt imm.toBitVec.isLt]
  simp only [X64AluOp.toMn]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip hk, ?_, rfl, rfl, ?_, ?_, by simp [Rflags.arith, htf],
    by simp [Rflags.arith, hac], by simp [Rflags.arith], rfl, hss⟩⟩
  · simp [himm]
  · simp [Rflags.arith]
  · simp [Rflags.arith, himm]

/-- `CMP r32, imm32`. -/
theorem cmp32ri (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (a : X64Reg) (imm : Int32)
    (k' : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (alu32ri32 .cmp a imm))
    (hk : k + (alu32ri32 .cmp a imm).length = k' := by kit_k) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e k', g, mem, vec,
        decide (((g.get a).setWidth 32).toNat < imm.toBitVec.toNat),
        (g.get a).setWidth 32 == imm.toBitVec⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_alu32ri32 prof.feat f .cmp a imm) ?_
  have himm : BitVec.ofNat 32 imm.toUInt32.toNat = imm.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    have : imm.toUInt32.toNat = imm.toBitVec.toNat := rfl
    simp [BitVec.toNat_ofNat, this, Nat.mod_eq_of_lt imm.toBitVec.isLt]
  simp only [X64AluOp.toMn]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip hk, rfl, rfl, rfl, ?_, ?_, by simp [Rflags.arith, htf],
    by simp [Rflags.arith, hac], by simp [Rflags.arith], rfl, hss⟩⟩
  · simp only [Rflags.arith, borrowSub, Bool.toNat, himm, Nat.add_zero, Bool.cond_false]
  · simp only [Rflags.arith, bitvec_sub_zero_bool, himm]
    exact bitvec_sub_eq_zero_iff _ _

/-- `TEST r32, r32`. -/
theorem test32rr (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (a b : X64Reg) (k' : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (Trjitt.Emit.X64Encoder.test32rr a b))
    (hk : k + (Trjitt.Emit.X64Encoder.test32rr a b).length = k' := by kit_k) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e k', g, mem, vec, false,
        (g.get a).setWidth 32 &&& (g.get b).setWidth 32 == 0⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_test32rr prof.feat f a b) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip hk, rfl, rfl, rfl, ?_, ?_, by simp [Rflags.arith, htf],
    by simp [Rflags.arith, hac], by simp [Rflags.arith], rfl, hss⟩⟩
  · simp [Rflags.arith]
  · simp [Rflags.arith]

/-- `TEST r64, imm32` (sign-extended). -/
theorem test64ri (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (a : X64Reg) (imm : Int32)
    (k' : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (test64ri32 a imm))
    (hk : k + 7 = k' := by rfl) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e k', g, mem, vec, false, g.get a &&& imm.toBitVec.signExtend 64 == 0⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_test64ri32 prof.feat f a imm) ?_
  have hsext := decode_sext32_64_toNat imm.toUInt32
  have heq : imm.toUInt32.toBitVec = imm.toBitVec := rfl
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip hk, rfl, rfl, rfl, ?_, ?_, by simp [Rflags.arith, htf],
    by simp [Rflags.arith, hac], by simp [Rflags.arith], rfl, hss⟩⟩
  · simp [Rflags.arith]
  · simp [Rflags.arith, hsext, heq, setWidth_64_self]

/-- `SHL`/`SHR`/`SAR r64, imm8`. The flags after it are not tracked. -/
theorem shift64imm (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (op : X64ShiftOp)
    (dst : X64Reg) (imm : UInt8) (k' : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (Trjitt.Emit.X64Encoder.shift64imm op dst imm))
    (hk : k + 4 = k' := by rfl) :
    ExecSteps prof 1 s (fun s' => ∃ cf' zf', Is pk df s'
      ⟨Addr.add e k', g.set dst (evalX64Shift op (g.get dst) (imm.toNat % 64)), mem, vec,
        cf', zf'⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_shift64imm prof.feat f op dst imm) ?_
  have himm : (BitVec.ofNat 8 imm.toNat).toNat = imm.toNat := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt imm.toBitVec.isLt]
  cases op <;> (
    simp only [X64ShiftOp.toMn, evalX64Shift]
    trjitt_x86_req
    by_cases hc0 : imm.toNat % 64 = 0
    · simp only [himm, hc0, ↓reduceIte, setWidth_64_self]
      trjitt_x86_req
      refine ⟨_, rfl, _, _, ⟨rip_step hrip hk, ?_, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
      simp [setWidth_64_self, hc0]
    · have hlt64 : imm.toNat % 64 < 64 := Nat.mod_lt _ (by omega)
      by_cases hc1 : imm.toNat % 64 = 1
      · simp only [himm, hc0, hc1, hlt64, ↓reduceIte, setWidth_64_self]
        trjitt_x86_req
        refine ⟨_, rfl, _, _, ⟨rip_step hrip hk, ?_, rfl, rfl, rfl, rfl,
          by simp [Rflags.arith, htf], by simp [Rflags.arith, hac], by simp [Rflags.arith],
          rfl, hss⟩⟩
        simp [setWidth_64_self, hc1]
      · simp only [himm, hc0, hc1, hlt64, ↓reduceIte, setWidth_64_self]
        trjitt_x86_req
        refine ⟨_, rfl, _, _, ⟨rip_step hrip hk, ?_, rfl, rfl, rfl, rfl,
          by simp [Rflags.arith, htf], by simp [Rflags.arith, hac], by simp [Rflags.arith],
          rfl, hss⟩⟩
        simp [setWidth_64_self])

/-- `LEA r64, [base + disp]`. -/
theorem lea64 (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst base : X64Reg)
    (disp : Int32) (k' : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (lea64Disp dst base disp))
    (hk : k + (lea64Disp dst base disp).length = k' := by kit_k) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e k', g.set dst (g.get base + disp.toBitVec.signExtend 64), mem, vec, cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_lea64Disp prof.feat f dst base disp) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.lea, effOffset]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip hk, ?_, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  simp [hsext, heq, setWidth_64_self]

/-- `CMOVcc r64, r64`. -/
theorem cmov64 (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (cc : X64Cond)
    (dst src : X64Reg) (k' : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (cmovcc64rr cc dst src))
    (hcc : ccTracked cc = true)
    (hk : k + 4 = k' := by rfl) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e k', if ccVal cc cf zf then g.set dst (g.get src) else g, mem, vec, cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_cmovcc64rr prof.feat f cc dst src) ?_
  have hcv : ({ s.cpu.rflags with rf := false } : Rflags).cond cc.code =
      ccVal cc s.cpu.rflags.cf s.cpu.rflags.zf := cond_eq_ccVal _ _ hcc
  have hcv' : s.cpu.rflags.cond cc.code = ccVal cc s.cpu.rflags.cf s.cpu.rflags.zf :=
    cond_eq_ccVal _ _ hcc
  simp only [ZellicX86.exec, ZellicX86.Sem.cmovcc]
  trjitt_x86_req
  cases hv : ccVal cc s.cpu.rflags.cf s.cpu.rflags.zf with
  | true =>
    rw [hv] at hcv hcv'
    simp only [hcv, hcv', ↓reduceIte]
    trjitt_x86_req
    refine ⟨_, rfl, ⟨rip_step hrip hk, ?_, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
    simp [setWidth_64_self]
  | false =>
    rw [hv] at hcv hcv'
    simp only [hcv, hcv', Bool.false_eq_true, ↓reduceIte]
    trjitt_x86_req
    exact ⟨_, rfl, ⟨rip_step hrip hk, rfl, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩

/-- `CMOVcc r64, r64`, condition true. -/
theorem cmov64_t (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (cc : X64Cond)
    (dst src : X64Reg) (k' : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (cmovcc64rr cc dst src))
    (hcc : ccTracked cc = true) (ht : ccVal cc cf zf = true)
    (hk : k + 4 = k' := by rfl) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e k', g.set dst (g.get src), mem, vec, cf, zf⟩) := by
  have := cmov64 h cc dst src k' hc hcc hk
  rwa [ht] at this

/-- `CMOVcc r64, r64`, condition false. -/
theorem cmov64_f (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (cc : X64Cond)
    (dst src : X64Reg) (k' : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (cmovcc64rr cc dst src))
    (hcc : ccTracked cc = true) (hf : ccVal cc cf zf = false)
    (hk : k + 4 = k' := by rfl) :
    ExecSteps prof 1 s (fun s' => Is pk df s' ⟨Addr.add e k', g, mem, vec, cf, zf⟩) := by
  have := cmov64 h cc dst src k' hc hcc hk
  rwa [hf] at this

/-- `MOV r32, [base + disp]` (zero-extending). -/
theorem mov32rm (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst base : X64Reg)
    (disp : Int32) (k' : Nat) (sp : HostSpan) (off : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (Trjitt.Emit.X64Encoder.mov32rm dst base disp))
    (hperm : X86SpanPerm prof.feat s sp .read) (hin : off + 4 ≤ sp.len)
    (hea : g.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hk : k + (Trjitt.Emit.X64Encoder.mov32rm dst base disp).length = k' := by kit_k) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e k', g.set dst ((rd32 mem (Addr.add sp.base off)).setWidth 64), mem, vec,
        cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_mov32rm prof.feat f dst base disp) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.mov, readOp, memRef, effOffset, Prog.read]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) = Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (32 / 8 : Nat) = 4 by decide,
      checkAccess_rip_rf prof.feat s sp .read _ off 4 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip hk, ?_, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  simp [rd32]

/-- `MOV [base + disp], r32`. -/
theorem mov32mr (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (base : X64Reg)
    (disp : Int32) (src : X64Reg) (k' : Nat) (sp : HostSpan) (off : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (Trjitt.Emit.X64Encoder.mov32mr base disp src))
    (hperm : X86SpanPerm prof.feat s sp .write) (hin : off + 4 ≤ sp.len)
    (hea : g.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hk : k + (Trjitt.Emit.X64Encoder.mov32mr base disp src).length = k' := by kit_k) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e k', g, wr32 mem (Addr.add sp.base off) ((g.get src).setWidth 32), vec,
        cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_mov32mr prof.feat f base disp src) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.mov, readOp, writeOp, memRef, effOffset, Prog.write]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) = Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (32 / 8 : Nat) = 4 by decide,
      checkAccess_rip_rf prof.feat s sp .write _ off 4 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip hk, rfl, ?_, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  simp [State.withMem, wr32]

/-- `CALL r64`. -/
theorem callReg (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (tgt : X64Reg) (k' : Nat)
    (sp : HostSpan) (o : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (Trjitt.Emit.X64Encoder.callReg tgt))
    (hperm : X86SpanPerm prof.feat s sp .write) (ho : o + 8 ≤ sp.len)
    (hsp : g.get rsp = Addr.add sp.base (o + 8))
    (hcan : Addr.canonical prof.feat.la57 (g.get tgt) = true)
    (hk : k + (Trjitt.Emit.X64Encoder.callReg tgt).length = k' := by kit_k) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨g.get tgt, g.set rsp (Addr.add sp.base o),
        wr64 mem (Addr.add sp.base o) (Addr.add e k'), vec, cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_callReg prof.feat f tgt) ?_
  have hsp_sub : Addr.add sp.base (o + 8) - 8 = Addr.add sp.base o := by
    simp only [Addr.add]
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    simp [BitVec.add_sub_cancel]
  have h4 : (4 : ZellicX86.Reg) = rsp := rfl
  have hnext : Addr.add s.cpu.rip (Trjitt.Emit.X64Encoder.callReg tgt).length = Addr.add e k' :=
    rip_step hrip hk
  simp only [exec, Sem.call, Prog.readThread, Prog.readRip, ZellicX86.push64, Prog.readReg,
             Prog.writeReg, Prog.writeRip, Prog.write, done, Prog.bind, Bind.bind, Pure.pure,
             Prog.run, State.modCpu, hss, readOp, regOf_val, setWidth_64_self, hcan,
             Bool.not_true, Bool.false_eq_true, ↓reduceIte, h4, hsp, hsp_sub,
             show (64 / 8 : Nat) = 8 by decide]
  rw [checkAccess_rip_rf prof.feat s sp .write true o 8 _ false hac hperm ho]
  simp only [Pure.pure, Req.bind, State.withMem]
  refine ReqAll.pure ⟨_, rfl, ⟨rfl, rfl, ?_, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  simp only [wr64, hnext]

/-- `CALL rel32`. -/
theorem callRel32 (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (off : Int32) (k' kt : Nat)
    (sp : HostSpan) (o : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (Trjitt.Emit.X64Encoder.callRel32 off))
    (hperm : X86SpanPerm prof.feat s sp .write) (ho : o + 8 ≤ sp.len)
    (hsp : g.get rsp = Addr.add sp.base (o + 8))
    (hkt : Addr.add e k' + off.toBitVec.signExtend 64 = Addr.add e kt)
    (hcan : Addr.canonical prof.feat.la57 (Addr.add e kt) = true)
    (hk : k + 5 = k' := by rfl) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e kt, g.set rsp (Addr.add sp.base o),
        wr64 mem (Addr.add sp.base o) (Addr.add e k'), vec, cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_callRel32 prof.feat f off) ?_
  have hsext : BitVec.ofNat 64 (Decode.sext 32 64 off.toUInt32.toNat) =
      off.toBitVec.signExtend 64 := by
    simpa using decode_sext32_64_toNat off.toUInt32
  have hsp_sub : Addr.add sp.base (o + 8) - 8 = Addr.add sp.base o := by
    simp only [Addr.add]
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    simp [BitVec.add_sub_cancel]
  have h4 : (4 : ZellicX86.Reg) = rsp := rfl
  have hnext : Addr.add s.cpu.rip 5 = Addr.add e k' := rip_step hrip hk
  have hcan' : Addr.canonical prof.feat.la57
      (Addr.add s.cpu.rip 5 + off.toBitVec.signExtend 64) = true := by
    rw [hnext, hkt]; exact hcan
  simp only [exec, Sem.call, Prog.readThread, Prog.readRip, ZellicX86.push64, Prog.readReg,
             Prog.writeReg, Prog.writeRip, Prog.write, done, Prog.bind, Bind.bind, Pure.pure,
             Prog.run, State.modCpu, hss, hsext, hcan', Bool.not_true, Bool.false_eq_true,
             ↓reduceIte, h4, hsp, hsp_sub, show (64 / 8 : Nat) = 8 by decide]
  rw [checkAccess_rip_rf prof.feat s sp .write true o 8 _ false hac hperm ho]
  simp only [Pure.pure, Req.bind, State.withMem]
  refine ReqAll.pure ⟨_, rfl, ⟨?_, rfl, ?_, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  · show Addr.add s.cpu.rip 5 + off.toBitVec.signExtend 64 = Addr.add e kt
    rw [hnext, hkt]
  · simp only [wr64, hnext]

/-- `MOVQ r64, xmm`. -/
theorem movqGprFromXmm (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (gpr : X64Reg)
    (x : Fin 16) (k' : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (movqGprFromXmmBytes gpr x))
    (hk : k + 5 = k' := by rfl) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e k', g.set gpr ((vec.zmm (xmmOf x.val)).setWidth 64), mem, vec, cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine (step_movqGprFromXmm prof s gpr x htf hc).mono ?_
  rintro s' rfl
  exact ⟨rip_step hrip hk, rfl, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩

/-- `MOVQ xmm, r64`: the low quadword is the register, bits 127..64 are cleared. -/
theorem movqXmmFromGpr (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (x : Fin 16)
    (gpr : X64Reg) (k' : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (movqXmmFromGprBytes x gpr))
    (hk : k + 5 = k' := by rfl) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e k', g, mem, vecSetXmmLo vec x (g.get gpr), cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine (step_movqXmmFromGpr prof s x gpr htf hc).mono ?_
  rintro s' rfl
  exact ⟨rip_step hrip hk, rfl, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩

end K

#trjitt_verify_axioms K.mov64rr
#trjitt_verify_axioms K.mov32rr
#trjitt_verify_axioms K.cmp64rr
#trjitt_verify_axioms K.test64rr
#trjitt_verify_axioms K.mov64rm
#trjitt_verify_axioms K.mov64mr
#trjitt_verify_axioms K.push64
#trjitt_verify_axioms K.pop64
#trjitt_verify_axioms K.ret
#trjitt_verify_axioms K.jcc8_fall
#trjitt_verify_axioms K.jcc8_taken
#trjitt_verify_axioms K.test_jge8
#trjitt_verify_axioms K.jcc32_fall
#trjitt_verify_axioms K.jcc32_taken
#trjitt_verify_axioms K.jmp32
#trjitt_verify_axioms K.add64rr
#trjitt_verify_axioms K.sub64rr
#trjitt_verify_axioms K.xor32rr
#trjitt_verify_axioms K.cmp64ri
#trjitt_verify_axioms K.add64ri
#trjitt_verify_axioms K.sub64ri
#trjitt_verify_axioms K.and32ri
#trjitt_verify_axioms K.cmp32ri
#trjitt_verify_axioms K.test32rr
#trjitt_verify_axioms K.test64ri
#trjitt_verify_axioms K.shift64imm
#trjitt_verify_axioms K.lea64
#trjitt_verify_axioms K.cmov64
#trjitt_verify_axioms K.cmov64_t
#trjitt_verify_axioms K.cmov64_f
#trjitt_verify_axioms K.mov32rm
#trjitt_verify_axioms K.mov32mr
#trjitt_verify_axioms K.callReg
#trjitt_verify_axioms K.callRel32
#trjitt_verify_axioms K.movqGprFromXmm
#trjitt_verify_axioms K.movqXmmFromGpr

/-! ## 4. Paths: memory frame and pushed words -/

/-- Static data of one activation of straight-line code: the state at its first instruction, the
    set of addresses it may write, and the native stack it pushes on. -/
structure Act where
  s0    : State
  W     : Addr → Prop
  stack : HostSpan

/-- The native stack of `X` is canonical and mapped read-write at entry. -/
structure ActOk (feat : Features) (X : Act) : Prop where
  canon : X.stack.canonicalLa48
  read  : X86SpanPerm feat X.s0 X.stack .read
  write : X86SpanPerm feat X.s0 X.stack .write

/-- `s` is tracked by `σ`, its memory differs from the entry memory only on `X.W`, `rsp` is
    `X.stack.base + o`, and the words at `rsp, rsp + 8, ...` are `vs` (the values pushed since
    entry, most recent first). -/
structure Run (X : Act) (s : State) (σ : St) (o : Nat) (vs : List (BitVec 64)) : Prop where
  is    : Is X.s0.cpu.pkru X.s0.cpu.rflags.df s σ
  frame : MemFrame X.W X.s0.proc.mm.mem σ.mem
  sp    : σ.g.get rsp = Addr.add X.stack.base o
  fit   : o + 8 * vs.length ≤ X.stack.len
  words : ∀ i (hi : i < vs.length), rd64 σ.mem (Addr.add X.stack.base (o + 8 * i)) = vs[i]

/-- An instruction of `X`: its bytes are in place at entry and lie outside `X.W`. -/
def CodeK (feat : Features) (X : Act) (a : Addr) (bs : List Byte) : Prop :=
  BytesAt feat X.s0 a bs ∧ ∀ i, i < bs.length → ¬ X.W (Addr.add a i)

theorem CodeK.canon {feat : Features} {X : Act} {a : Addr} {bs : List Byte}
    (c : CodeK feat X a bs) (hne : 0 < bs.length) : Addr.canonical feat.la57 a = true := by
  have := (c.1 0 hne).1
  rwa [addr_add_zero] at this

section RunLemmas

variable {prof : Profile} {X : Act} {s : State}

theorem Run.code {σ : St} {o : Nat} {vs : List (BitVec 64)} (h : Run X s σ o vs)
    {a : Addr} {bs : List Byte} (c : CodeK prof.feat X a bs) : BytesAt prof.feat s a bs := by
  intro i hi
  obtain ⟨hcan, hchk, hrd⟩ := c.1 i hi
  refine ⟨hcan, ?_, ?_⟩
  · rw [h.is.mem, h.is.pkru, h.frame.check]; exact hchk
  · rw [h.is.mem, h.frame.read _ (c.2 i hi)]; exact hrd

theorem Run.perm {σ : St} {o : Nat} {vs : List (BitVec 64)} (h : Run X s σ o vs)
    {sp : HostSpan} {acc : Access} (hp : X86SpanPerm prof.feat X.s0 sp acc) :
    X86SpanPerm prof.feat s sp acc := by
  intro i hi
  obtain ⟨hcan, hchk⟩ := hp i hi
  exact ⟨hcan, by rw [h.is.mem, h.is.pkru, h.frame.check]; exact hchk⟩

theorem Run.kept64 {σ : St} {o : Nat} {vs : List (BitVec 64)} (h : Run X s σ o vs) {a : Addr}
    (hW : ∀ i, i < 8 → ¬ X.W (Addr.add a i)) : rd64 σ.mem a = rd64 X.s0.proc.mm.mem a :=
  h.frame.rd64 hW

theorem Run.kept32 {σ : St} {o : Nat} {vs : List (BitVec 64)} (h : Run X s σ o vs) {a : Addr}
    (hW : ∀ i, i < 4 → ¬ X.W (Addr.add a i)) : rd32 σ.mem a = rd32 X.s0.proc.mm.mem a :=
  h.frame.rd32 hW

/-- The entry state starts a run with no pushed words. -/
theorem Run.start {W : Addr → Prop} {stack : HostSpan} {s : State} {o : Nat} {e : Addr}
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hss : s.thread.shstk = none) (hna : X86PrivNoAlias s.proc.mm.mem)
    (hrip : s.cpu.rip = e)
    (hrsp : s.cpu.gpr.get rsp = Addr.add stack.base o) (ho : o ≤ stack.len) :
    Run ⟨s, W, stack⟩ s
      ⟨Addr.add e 0, s.cpu.gpr, s.proc.mm.mem, s.cpu.vec, s.cpu.rflags.cf, s.cpu.rflags.zf⟩
      o [] :=
  ⟨⟨by rw [addr_add_zero]; exact hrip, rfl, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩,
    MemFrame.refl hna, hrsp, by simpa using ho, fun i hi => absurd hi (by simp)⟩

/-- A step that leaves memory and `rsp` alone. -/
theorem Run.reg {rip rip' : Addr} {g g' : Gprs} {mem : ZellicX86.Memory} {vec vec' : VecRegs}
    {cf zf cf' zf' : Bool} {o : Nat} {vs : List (BitVec 64)}
    (h : Run X s ⟨rip, g, mem, vec, cf, zf⟩ o vs)
    (hstep : ExecSteps prof 1 s (fun s' =>
      Is X.s0.cpu.pkru X.s0.cpu.rflags.df s' ⟨rip', g', mem, vec', cf', zf'⟩))
    (hrsp : g'.get rsp = g.get rsp) :
    ExecSteps prof 1 s (fun s' => Run X s' ⟨rip', g', mem, vec', cf', zf'⟩ o vs) :=
  hstep.mono fun _ hs => ⟨hs, h.frame, hrsp.trans h.sp, h.fit, h.words⟩

/-- A step that leaves memory and `rsp` alone and whose flags are not tracked. -/
theorem Run.regFl {rip rip' : Addr} {g g' : Gprs} {mem : ZellicX86.Memory} {vec vec' : VecRegs}
    {cf zf : Bool} {o : Nat} {vs : List (BitVec 64)}
    (h : Run X s ⟨rip, g, mem, vec, cf, zf⟩ o vs)
    (hstep : ExecSteps prof 1 s (fun s' => ∃ cf' zf',
      Is X.s0.cpu.pkru X.s0.cpu.rflags.df s' ⟨rip', g', mem, vec', cf', zf'⟩))
    (hrsp : g'.get rsp = g.get rsp) :
    ExecSteps prof 1 s (fun s' => ∃ cf' zf', Run X s' ⟨rip', g', mem, vec', cf', zf'⟩ o vs) :=
  hstep.mono fun _ ⟨cf', zf', hs⟩ =>
    ⟨cf', zf', hs, h.frame, hrsp.trans h.sp, h.fit, h.words⟩

variable {e : Addr} {k : Nat} {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}
  {o : Nat} {vs : List (BitVec 64)}

/-- `MOV r64, [base + disp]` with the loaded word named `v`. -/
theorem Run.load64 (h : Run X s ⟨Addr.add e k, g, mem, vec, cf, zf⟩ o vs) (dst base : X64Reg)
    (disp : Int32) (k' : Nat) (sp : HostSpan) (off : Nat) (v : BitVec 64)
    (c : CodeK prof.feat X (Addr.add e k) (Trjitt.Emit.X64Encoder.mov64rm dst base disp))
    (hperm : X86SpanPerm prof.feat X.s0 sp .read) (hin : off + 8 ≤ sp.len)
    (hea : g.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hv : rd64 mem (Addr.add sp.base off) = v)
    (hk : k + (Trjitt.Emit.X64Encoder.mov64rm dst base disp).length = k' := by kit_k)
    (hrsp : (g.set dst v).get rsp = g.get rsp := by exact gprs_get_set_ne _ (by decide) _) :
    ExecSteps prof 1 s (fun s' => Run X s' ⟨Addr.add e k', g.set dst v, mem, vec, cf, zf⟩ o vs) :=
  h.reg (hv ▸ K.mov64rm h.is dst base disp k' sp off (h.code c) (h.perm hperm) hin hea hk) hrsp

/-- `MOV r32, [base + disp]` with the loaded word named `v`. -/
theorem Run.load32 (h : Run X s ⟨Addr.add e k, g, mem, vec, cf, zf⟩ o vs) (dst base : X64Reg)
    (disp : Int32) (k' : Nat) (sp : HostSpan) (off : Nat) (v : BitVec 32)
    (c : CodeK prof.feat X (Addr.add e k) (Trjitt.Emit.X64Encoder.mov32rm dst base disp))
    (hperm : X86SpanPerm prof.feat X.s0 sp .read) (hin : off + 4 ≤ sp.len)
    (hea : g.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hv : rd32 mem (Addr.add sp.base off) = v)
    (hk : k + (Trjitt.Emit.X64Encoder.mov32rm dst base disp).length = k' := by kit_k)
    (hrsp : (g.set dst (v.setWidth 64)).get rsp = g.get rsp :=
      by exact gprs_get_set_ne _ (by decide) _) :
    ExecSteps prof 1 s (fun s' =>
      Run X s' ⟨Addr.add e k', g.set dst (v.setWidth 64), mem, vec, cf, zf⟩ o vs) :=
  h.reg (hv ▸ K.mov32rm h.is dst base disp k' sp off (h.code c) (h.perm hperm) hin hea hk) hrsp

theorem Is.congr_g {pk : BitVec 32} {df : Bool} {s : State} {rip : Addr} {g g' : Gprs}
    {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}
    (h : Is pk df s ⟨rip, g, mem, vec, cf, zf⟩) (hg : g = g') :
    Is pk df s ⟨rip, g', mem, vec, cf, zf⟩ := hg ▸ h

theorem Run.congr_g {rip : Addr} {g g' : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs}
    {cf zf : Bool} {o : Nat} {vs : List (BitVec 64)}
    (h : Run X s ⟨rip, g, mem, vec, cf, zf⟩ o vs) (hg : g = g') :
    Run X s ⟨rip, g', mem, vec, cf, zf⟩ o vs := hg ▸ h

/-- `PUSH r64`. -/
theorem Run.push (hX : ActOk prof.feat X)
    (h : Run X s ⟨Addr.add e k, g, mem, vec, cf, zf⟩ (o + 8) vs) (r : X64Reg) (k' : Nat)
    (c : CodeK prof.feat X (Addr.add e k) (Trjitt.Emit.X64Encoder.push64 r))
    (hW : ∀ i, i < 8 → X.W (Addr.add (Addr.add X.stack.base o) i))
    (hk : k + (Trjitt.Emit.X64Encoder.push64 r).length = k' := by kit_k) :
    ExecSteps prof 1 s (fun s' => Run X s'
      ⟨Addr.add e k', g.set rsp (Addr.add X.stack.base o),
        wr64 mem (Addr.add X.stack.base o) (g.get r), vec, cf, zf⟩ o (g.get r :: vs)) := by
  have hfit := h.fit
  have hperm := h.perm (prof := prof) hX.write
  refine (K.push64 h.is r k' X.stack o (h.code c) hperm (by omega) h.sp hk).mono fun s' hs => ?_
  refine ⟨hs, h.frame.wr64 _ _ hW,
    (gprs_get_set_self g rsp (Addr.add X.stack.base o) : (g.set rsp _).get rsp = _),
    by simp only [List.length_cons]; omega, ?_⟩
  intro i hi
  have hna := h.frame.noalias
  show rd64 (wr64 mem (Addr.add X.stack.base o) (g.get r)) (Addr.add X.stack.base (o + 8 * i)) =
    (g.get r :: vs)[i]
  cases i with
  | zero =>
    have hnat := span_add_toNat hX.canon (i := o) (by omega)
    have hcan := hX.canon
    unfold HostSpan.canonicalLa48 la48UserLimit at hcan
    rw [show o + 8 * 0 = o by omega,
      rd64_wr64_same hna (by rw [hnat]; omega) (fun j hj => by
        have := mapped_of_spanPerm hperm (o := o) (n := 8) (by omega) j hj
        rwa [h.is.mem] at this)]
    rfl
  | succ j =>
    simp only [List.length_cons] at hi
    rw [rd64_wr64_other hna (sep_span hX.canon (by omega) (by omega) (by omega)),
      show o + 8 * (j + 1) = o + 8 + 8 * j by omega]
    exact h.words j (by omega)

/-- `POP r64` of the most recently pushed word. -/
theorem Run.pop (hX : ActOk prof.feat X) {v : BitVec 64}
    (h : Run X s ⟨Addr.add e k, g, mem, vec, cf, zf⟩ o (v :: vs)) (r : X64Reg) (k' : Nat)
    (c : CodeK prof.feat X (Addr.add e k) (Trjitt.Emit.X64Encoder.pop64 r))
    (hr : r ≠ rsp := by decide)
    (hk : k + (Trjitt.Emit.X64Encoder.pop64 r).length = k' := by kit_k) :
    ExecSteps prof 1 s (fun s' => Run X s'
      ⟨Addr.add e k', (g.set rsp (Addr.add X.stack.base (o + 8))).set r v, mem, vec, cf, zf⟩
      (o + 8) vs) := by
  have hfit := h.fit
  simp only [List.length_cons] at hfit
  have hv : rd64 mem (Addr.add X.stack.base o) = v := by
    have := h.words 0 (by simp)
    simpa using this
  refine (hv ▸ K.pop64 h.is r k' X.stack o (h.code c) (h.perm hX.read) (by omega) h.sp hk).mono
    fun s' hs => ?_
  refine ⟨hs, h.frame, ?_, by omega, ?_⟩
  · show ((g.set rsp (Addr.add X.stack.base (o + 8))).set r v).get rsp = _
    rw [gprs_get_set_ne _ hr, gprs_get_set_self]
  · intro i hi
    have := h.words (i + 1) (by simp only [List.length_cons]; omega)
    rw [show o + 8 * (i + 1) = o + 8 + 8 * i by omega] at this
    simpa using this

/-- `ADD rsp, 8`: discard the most recently pushed word. -/
theorem Run.drop {v : BitVec 64}
    (h : Run X s ⟨Addr.add e k, g, mem, vec, cf, zf⟩ o (v :: vs)) (k' : Nat)
    (c : CodeK prof.feat X (Addr.add e k) (alu64ri32 .add rsp 8))
    (hk : k + (alu64ri32 .add rsp 8).length = k' := by kit_k) :
    ExecSteps prof 1 s (fun s' => ∃ cf' zf', Run X s'
      ⟨Addr.add e k', g.set rsp (Addr.add X.stack.base (o + 8)), mem, vec, cf', zf'⟩
      (o + 8) vs) := by
  have hfit := h.fit
  simp only [List.length_cons] at hfit
  have hval : g.get rsp + (8 : Int32).toBitVec.signExtend 64 = Addr.add X.stack.base (o + 8) := by
    have h8 : (8 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 8 := by decide
    have hr := h.sp
    dsimp only at hr
    rw [hr, h8, ← addr_add_add]; rfl
  refine (K.add64ri h.is rsp 8 k' (h.code c) hk).mono fun s' hs => ?_
  rw [hval] at hs
  refine ⟨_, _, hs, h.frame,
    (gprs_get_set_self g rsp (Addr.add X.stack.base (o + 8)) : (g.set rsp _).get rsp = _),
    by omega, ?_⟩
  intro i hi
  have := h.words (i + 1) (by simp only [List.length_cons]; omega)
  rw [show o + 8 * (i + 1) = o + 8 + 8 * i by omega] at this
  simpa using this

/-- `RET` once every pushed word is popped: control goes to the word at `rsp`, which is the
    entry memory's when that slot is outside `X.W`. -/
theorem Run.ret (hX : ActOk prof.feat X) (h : Run X s ⟨Addr.add e k, g, mem, vec, cf, zf⟩ o [])
    (c : CodeK prof.feat X (Addr.add e k) Trjitt.Emit.X64Encoder.ret)
    (ho : o + 8 ≤ X.stack.len)
    (hW : ∀ i, i < 8 → ¬ X.W (Addr.add (Addr.add X.stack.base o) i))
    (hcan : Addr.canonical prof.feat.la57
      (rd64 X.s0.proc.mm.mem (Addr.add X.stack.base o)) = true) :
    ExecSteps prof 1 s (fun s' =>
      Is X.s0.cpu.pkru X.s0.cpu.rflags.df s'
        ⟨rd64 X.s0.proc.mm.mem (Addr.add X.stack.base o),
          g.set rsp (Addr.add X.stack.base (o + 8)), mem, vec, cf, zf⟩ ∧
      MemFrame X.W X.s0.proc.mm.mem mem) := by
  have hv : rd64 mem (Addr.add X.stack.base o) = rd64 X.s0.proc.mm.mem (Addr.add X.stack.base o) :=
    h.kept64 hW
  refine (hv ▸ K.ret h.is X.stack o (h.code c) (h.perm hX.read) ho h.sp (by rw [hv]; exact hcan)).mono
    fun s' hs => ⟨hs, h.frame⟩

end RunLemmas

#trjitt_verify_axioms Run.reg
#trjitt_verify_axioms Run.load64
#trjitt_verify_axioms Run.load32
#trjitt_verify_axioms Run.push
#trjitt_verify_axioms Run.pop
#trjitt_verify_axioms Run.drop
#trjitt_verify_axioms Run.ret

/-- One more instruction: `n + 1` steps from one step and `n` steps. -/
theorem ExecSteps.step {prof : Profile} {n : Nat} {s : State} {P Q : State → Prop}
    (h1 : ExecSteps prof 1 s P) (h2 : ∀ s', P s' → ExecSteps prof n s' Q) :
    ExecSteps prof (n + 1) s Q := by
  rw [Nat.add_comm]; exact h1.trans h2

/-- Every general register outside `rs` has the same value in `g'` as in `g`. -/
def Keep (rs : List X64Reg) (g g' : Gprs) : Prop := ∀ r, r ∉ rs → g'.get r = g.get r

theorem Keep.refl (rs : List X64Reg) (g : Gprs) : Keep rs g g := fun _ _ => rfl

theorem Keep.trans {rs : List X64Reg} {g1 g2 g3 : Gprs} (h1 : Keep rs g1 g2) (h2 : Keep rs g2 g3) :
    Keep rs g1 g3 := fun r hr => (h2 r hr).trans (h1 r hr)

theorem Keep.mono {rs rs' : List X64Reg} {g g' : Gprs} (h : Keep rs g g')
    (hsub : ∀ r, r ∈ rs → r ∈ rs') : Keep rs' g g' := fun r hr => h r (fun hm => hr (hsub r hm))

/-- Prove `Keep rs g g'` for an explicit chain of `Gprs.set` on `g`: each register is either in
    `rs` or reads back by reduction. -/
macro "kit_keep" : tactic => `(tactic| (
  intro r hr
  rcases r with ⟨r, hlt⟩
  match r, hlt, hr with
  | 0, _, hr | 1, _, hr | 2, _, hr | 3, _, hr | 4, _, hr | 5, _, hr | 6, _, hr | 7, _, hr
  | 8, _, hr | 9, _, hr | 10, _, hr | 11, _, hr | 12, _, hr | 13, _, hr | 14, _, hr | 15, _, hr =>
    first
      | (refine absurd ?_ hr
         simp [rax, rcx, rdx, rbx, rsp, rbp, rsi, rdi, r8, r9, r10, r11, r12, r13, r14, r15]
         done)
      | rfl
  | n + 16, hlt, _ => omega))

/-! Field form of `Gprs.get`/`Gprs.set` on each named register. -/

theorem get_rax (g : Gprs) : g.get rax = g.rax := rfl
theorem get_rcx (g : Gprs) : g.get rcx = g.rcx := rfl
theorem get_rdx (g : Gprs) : g.get rdx = g.rdx := rfl
theorem get_rbx (g : Gprs) : g.get rbx = g.rbx := rfl
theorem get_rsp (g : Gprs) : g.get rsp = g.rsp := rfl
theorem get_rbp (g : Gprs) : g.get rbp = g.rbp := rfl
theorem get_rsi (g : Gprs) : g.get rsi = g.rsi := rfl
theorem get_rdi (g : Gprs) : g.get rdi = g.rdi := rfl
theorem get_r8 (g : Gprs) : g.get r8 = g.r8 := rfl
theorem get_r9 (g : Gprs) : g.get r9 = g.r9 := rfl
theorem get_r10 (g : Gprs) : g.get r10 = g.r10 := rfl
theorem get_r11 (g : Gprs) : g.get r11 = g.r11 := rfl
theorem get_r12 (g : Gprs) : g.get r12 = g.r12 := rfl
theorem get_r13 (g : Gprs) : g.get r13 = g.r13 := rfl
theorem get_r14 (g : Gprs) : g.get r14 = g.r14 := rfl
theorem get_r15 (g : Gprs) : g.get r15 = g.r15 := rfl
theorem set_rax (g : Gprs) (v : BitVec 64) : g.set rax v = { g with rax := v } := rfl
theorem set_rcx (g : Gprs) (v : BitVec 64) : g.set rcx v = { g with rcx := v } := rfl
theorem set_rdx (g : Gprs) (v : BitVec 64) : g.set rdx v = { g with rdx := v } := rfl
theorem set_rbx (g : Gprs) (v : BitVec 64) : g.set rbx v = { g with rbx := v } := rfl
theorem set_rsp (g : Gprs) (v : BitVec 64) : g.set rsp v = { g with rsp := v } := rfl
theorem set_rbp (g : Gprs) (v : BitVec 64) : g.set rbp v = { g with rbp := v } := rfl
theorem set_rsi (g : Gprs) (v : BitVec 64) : g.set rsi v = { g with rsi := v } := rfl
theorem set_rdi (g : Gprs) (v : BitVec 64) : g.set rdi v = { g with rdi := v } := rfl
theorem set_r8 (g : Gprs) (v : BitVec 64) : g.set r8 v = { g with r8 := v } := rfl
theorem set_r9 (g : Gprs) (v : BitVec 64) : g.set r9 v = { g with r9 := v } := rfl
theorem set_r10 (g : Gprs) (v : BitVec 64) : g.set r10 v = { g with r10 := v } := rfl
theorem set_r11 (g : Gprs) (v : BitVec 64) : g.set r11 v = { g with r11 := v } := rfl
theorem set_r12 (g : Gprs) (v : BitVec 64) : g.set r12 v = { g with r12 := v } := rfl
theorem set_r13 (g : Gprs) (v : BitVec 64) : g.set r13 v = { g with r13 := v } := rfl
theorem set_r14 (g : Gprs) (v : BitVec 64) : g.set r14 v = { g with r14 := v } := rfl
theorem set_r15 (g : Gprs) (v : BitVec 64) : g.set r15 v = { g with r15 := v } := rfl

/-- Prove `g' = g''` for register files in field or `Gprs.set` form over the same `g`, where
    `rsp` needs the fact `hsp`. -/
macro "kit_gext " hsp:term : tactic => `(tactic| (
  apply gprs_ext
  intro r
  rcases r with ⟨r, hlt⟩
  match r, hlt with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
    first | rfl | exact ($hsp).symm | exact $hsp
  | n + 16, hlt => omega))

theorem evalShr32 (x : BitVec 64) : evalX64Shift .shr x ((32 : UInt8).toNat % 64) = x >>> 32 :=
  rfl

theorem evalShr1 (x : BitVec 64) : evalX64Shift .shr x ((1 : UInt8).toNat % 64) = x >>> 1 := rfl

theorem evalShl5 (x : BitVec 64) : evalX64Shift .shl x ((5 : UInt8).toNat % 64) = x <<< 5 := rfl

theorem xor_self_zext (x : BitVec 64) :
    ((x.setWidth 32 ^^^ x.setWidth 32).setWidth 64) = 0 := by simp

theorem ofNat_sub_ofNat {a b : Nat} (h : a ≤ b) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 b - BitVec.ofNat 64 a = BitVec.ofNat 64 (b - a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem ofNat_shr1 {x : Nat} (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x >>> 1 = BitVec.ofNat 64 (x / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem ofNat_shl5 (x : Nat) : BitVec.ofNat 64 x <<< 5 = BitVec.ofNat 64 (32 * x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem sext_i32_0 : (0 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 0 := by decide +kernel
theorem sext_i32_1 : (1 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 1 := by decide +kernel
theorem sext_i32_8 : (8 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 8 := by decide +kernel
theorem sext_i32_16 : (16 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 16 := by decide +kernel
theorem sext_i32_24 : (24 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 24 := by decide +kernel
theorem sext_i32_0x108 : (0x108 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 0x108 := by
  decide +kernel
theorem sext_i32_0x110 : (0x110 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 0x110 := by
  decide +kernel
theorem sext_i32_32 : (32 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 32 := by decide +kernel
theorem sext_i32_40 : (40 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 40 := by decide +kernel
theorem sext_i32_64 : (64 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 64 := by decide +kernel
theorem sext_i32_160 : (160 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 160 := by
  decide +kernel

/-- Put the register file of a tracked state in field form: every `Gprs.get`/`Gprs.set` on a
    named register is evaluated. -/
macro "kit_norm" " at " h:ident : tactic => `(tactic|
  try dsimp only [get_rax, get_rcx, get_rdx, get_rbx, get_rsp, get_rbp, get_rsi, get_rdi, get_r8, get_r9, get_r10, get_r11, get_r12, get_r13, get_r14, get_r15, set_rax, set_rcx, set_rdx, set_rbx, set_rsp, set_rbp, set_rsi, set_rdi, set_r8, set_r9, set_r10, set_r11, set_r12, set_r13, set_r14, set_r15] at $h:ident)

/-- Put the register files in the goal in field form. -/
macro "kit_norm_goal" : tactic => `(tactic|
  try dsimp only [get_rax, get_rcx, get_rdx, get_rbx, get_rsp, get_rbp, get_rsi, get_rdi, get_r8, get_r9, get_r10, get_r11, get_r12, get_r13, get_r14, get_r15, set_rax, set_rcx, set_rdx, set_rbx, set_rsp, set_rbp, set_rsi, set_rdi, set_r8, set_r9, set_r10, set_r11, set_r12, set_r13, set_r14, set_r15])

/-- Run one instruction of a path. -/
macro "kstep " t:term " => " s:ident h:ident : tactic =>
  `(tactic| (have kstep_aux := $t; refine ExecSteps.step kstep_aux ?_
             clear kstep_aux; intro $s $h; kit_norm at $h))

/-- `rsp` is untouched by a step whose register file is the old one, the old one with another
    register set, or a choice between the two. -/
macro "kit_rsp" : tactic => `(tactic|
  first
    | exact gprs_get_set_ne _ (by decide) _
    | (split <;> first | exact gprs_get_set_ne _ (by decide) _ | exact rfl)
    | exact rfl)

/-- Run one instruction of a path that leaves memory and `rsp` alone. -/
macro "kreg " h0:ident t:term " => " s:ident h:ident : tactic =>
  `(tactic| (have kstep_aux := $t
             refine ExecSteps.step (Run.reg $h0 kstep_aux (by kit_rsp)) ?_
             clear kstep_aux; intro $s $h; kit_norm at $h))

/-- Run one instruction of a path that leaves memory and `rsp` alone and whose flags are not
    tracked. -/
macro "kregx " h0:ident t:term " => " s:ident h:ident : tactic =>
  `(tactic| (have kstep_aux := $t
             refine ExecSteps.step (Run.regFl $h0 kstep_aux (by kit_rsp)) ?_
             clear kstep_aux; rintro $s ⟨_, _, $h⟩; kit_norm at $h))

/-- Run one instruction of a path whose flags are not tracked. -/
macro "kstepx " t:term " => " s:ident h:ident : tactic =>
  `(tactic| (have kstep_aux := $t; refine ExecSteps.step kstep_aux ?_
             clear kstep_aux; rintro $s ⟨_, _, $h⟩; kit_norm at $h))

end Trjitt.Backend.X64StoreFault
