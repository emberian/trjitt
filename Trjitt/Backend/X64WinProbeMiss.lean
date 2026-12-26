import Trjitt.Backend.X64GuessTry

/-!
# The code of the shared window probe, and its miss path

`emitProbe` is one stub per window slot, access mode and span. It is called with the window's guest
address in the window register, looks it up in the region table of the entry frame, asks the window
resolver when the table does not hold it, and returns with `ZF` set exactly when it found nothing.

`probe_miss` is the path through the resolver: a nonzero result is the host pointer of the window (`WinPtr`). The stub changes only
`rax`, the window register, the native stack below its return address and the remembered ext index;
the sibling window is saved and restored on both paths.
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64StoreFault

open ZellicX86 ZellicX86.Decode
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.MemAndCallSim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step
open Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64HostOracle Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64StoreFaultLayout

open Trjitt.Backend.X64OpSimMem

open Trjitt.Backend.X64OpSimWinGuard (is_of_stateAt table_hit entryWord entryLen_le bv_beq tagOff)
open Trjitt.Backend.X64Adequacy (tblWords)

/-- The span subtraction from `C` to `D`: `sub rax, c; jb M` for each chunk. -/
def ChunkCode (P : Nat → List Byte → Prop) (D M : Nat) : List Int32 → Nat → Prop
  | [], C => C = D
  | c :: cs, C => P C (alu64ri32 .sub rax c) ∧
      ∃ E, JccP P (C + (alu64ri32 .sub rax c).length) .b E M ∧ ChunkCode P D M cs E

/-- Branchless span addition from `C` to `D`: `add rax, c` for each chunk. -/
def AddChunkCode (P : Nat → List Byte → Prop) (D : Nat) : List Int32 → Nat → Prop
  | [], C => C = D
  | c :: cs, C => P C (alu64ri32 .add rax c) ∧ AddChunkCode P D cs (C + (alu64ri32 .add rax c).length)

/-- The miss path at `M`: the arguments, the call of the resolver at `T`, the sibling back, the test. -/
structure MissCode (P : Nat → List Byte → Prop) (w o : X64Reg) (span : UInt32) (T M : Nat) : Prop where
  marg  : P M (Trjitt.Emit.X64Encoder.mov64rr rax w)
  mspan : P (M + 3) (Trjitt.Emit.X64Encoder.mov32ri rcx span)
  mcall : ∃ off : Int32, P (M + 3 + (Trjitt.Emit.X64Encoder.mov32ri rcx span).length)
              (Trjitt.Emit.X64Encoder.callRel32 off) ∧
            ∀ e : Addr, Addr.add e (M + 3 + (Trjitt.Emit.X64Encoder.mov32ri rcx span).length + 5) +
              off.toBitVec.signExtend 64 = Addr.add e T
  mpop  : P (M + 3 + (Trjitt.Emit.X64Encoder.mov32ri rcx span).length + 5)
            (Trjitt.Emit.X64Encoder.pop64 o)
  mres  : P (M + 3 + (Trjitt.Emit.X64Encoder.mov32ri rcx span).length + 5 +
            (Trjitt.Emit.X64Encoder.pop64 o).length) (Trjitt.Emit.X64Encoder.mov64rr w rax)
  mtest : P (M + 3 + (Trjitt.Emit.X64Encoder.mov32ri rcx span).length + 5 +
            (Trjitt.Emit.X64Encoder.pop64 o).length + 3) (Trjitt.Emit.X64Encoder.test64rr rax rax)
  mret  : P (M + 3 + (Trjitt.Emit.X64Encoder.mov32ri rcx span).length + 5 +
            (Trjitt.Emit.X64Encoder.pop64 o).length + 3 + 3) Trjitt.Emit.X64Encoder.ret

/-- The table lookup of a stub: entry at `A`, table row at `B`, span test from the row to `D`, hit at
    `F` up to the restored sibling, and every miss at `M`. -/
structure LookCode (P : Nat → List Byte → Prop) (w o : X64Reg) (d : Int32) (span : UInt32)
    (A B D F M : Nat) : Prop where
  push  : P A (Trjitt.Emit.X64Encoder.push64 o)
  mov   : P (A + (Trjitt.Emit.X64Encoder.push64 o).length) (Trjitt.Emit.X64Encoder.mov64rr o w)
  shr   : P (A + (Trjitt.Emit.X64Encoder.push64 o).length + 3) (Trjitt.Emit.X64Encoder.shift64imm .shr o 32)
  cmpT  : P (A + (Trjitt.Emit.X64Encoder.push64 o).length + 3 + 4) (alu32ri32 .cmp o 4)
  ja1   : JccP P (A + (Trjitt.Emit.X64Encoder.push64 o).length + 3 + 4 + (alu32ri32 .cmp o 4).length)
            .a B M
  shl   : P B (Trjitt.Emit.X64Encoder.shift32imm .shl o 4)
  ent   : P (B + (Trjitt.Emit.X64Encoder.shift32imm .shl o 4).length) (add64rm o rsp 64)
  len   : P (B + (Trjitt.Emit.X64Encoder.shift32imm .shl o 4).length + (add64rm o rsp 64).length)
            (Trjitt.Emit.X64Encoder.mov64rm rax o (d + 8))
  chunk : ChunkCode P D M (x64SpanSubChunks span) (B +
            (Trjitt.Emit.X64Encoder.shift32imm .shl o 4).length + (add64rm o rsp 64).length +
              (Trjitt.Emit.X64Encoder.mov64rm rax o (d + 8)).length)
  cmpL  : P D (alu32rr .cmp w rax)
  ja2   : JccP P (D + (alu32rr .cmp w rax).length) .a F M
  adj   : P F (add64rm w o d)
  hpop  : P (F + (add64rm w o d).length) (Trjitt.Emit.X64Encoder.pop64 o)

/-- The 1-branch `lo32 + span` table lookup of `emitProbe`: entry at `A`, parallel `lo32 + span` &
    table row at `B..D`, macro-fused `cmp rax, [o + d + 8]; ja M` at `D`, and `add w, [o + d]; pop o`
    (setting `ZF = (w == 0)`) at `F`. -/
structure ProbeLookCode (P : Nat → List Byte → Prop) (w o : X64Reg) (d : Int32) (span : UInt32)
    (A B D F M : Nat) : Prop where
  push  : P A (Trjitt.Emit.X64Encoder.push64 o)
  mov   : P (A + (Trjitt.Emit.X64Encoder.push64 o).length) (Trjitt.Emit.X64Encoder.mov64rr o w)
  shr   : P (A + (Trjitt.Emit.X64Encoder.push64 o).length + 3) (Trjitt.Emit.X64Encoder.shift64imm .shr o 32)
  cmpT  : P (A + (Trjitt.Emit.X64Encoder.push64 o).length + 3 + 4) (alu32ri32 .cmp o 4)
  ja1   : JccP P (A + (Trjitt.Emit.X64Encoder.push64 o).length + 3 + 4 + (alu32ri32 .cmp o 4).length)
            .a B M
  lo32  : P B (Trjitt.Emit.X64Encoder.mov32rr rax w)
  shl   : P (B + (Trjitt.Emit.X64Encoder.mov32rr rax w).length) (Trjitt.Emit.X64Encoder.shift32imm .shl o 4)
  chunk : AddChunkCode P D (x64SpanSubChunks span)
            (B + (Trjitt.Emit.X64Encoder.mov32rr rax w).length +
              (Trjitt.Emit.X64Encoder.shift32imm .shl o 4).length)
  ent   : P D (add64rm o rsp 64)
  cmpL  : P (D + (add64rm o rsp 64).length) (cmp64rm rax o (d + 8))
  ja2   : JccP P (D + (add64rm o rsp 64).length + (cmp64rm rax o (d + 8)).length) .a F M
  adj   : P F (add64rm w o d)
  hpop  : P (F + (add64rm w o d).length) (Trjitt.Emit.X64Encoder.pop64 o)

/-- Every instruction of the window probe: the 1-branch lookup, direct `ret` on hit (`add64rm` already
    set `ZF = (w == 0)` and `pop` preserved it), and at `M` the 2-way guessed region entries and
    behind them the call of the resolver at `T`. -/
structure ProbeCode (P : Nat → List Byte → Prop) (w o : X64Reg) (d : Int32) (wr : Bool) (span : UInt32)
    (T A B D F M : Nat) : Prop where
  look  : ProbeLookCode P w o d span A B D F M
  hret  : P (F + (add64rm w o d).length + (Trjitt.Emit.X64Encoder.pop64 o).length)
            Trjitt.Emit.X64Encoder.ret
  tries : TryCode (fun k bs => P (M + k) bs) wr span w o
  miss  : MissCode P w o span T (M + tryEnd wr)

/-- The surroundings of the stub at its first instruction: the return address at `hp`, the block's
    frame header above it, and the window tables of the entry frame at `top`. -/
structure ProbeEntry (ver : Version) (cfg : AgaveConfig) (feat : Features) (env : HostEnv)
    (HL : HostLayout) (m : GuestMem) (s : State) (hp top : Nat)
    (policy : HostLayout → GuestMem → Prop := X64HostOracle.TableOk) : Prop where
  tf     : s.cpu.rflags.tf = false
  ac     : s.cpu.rflags.ac = false
  df     : s.cpu.rflags.df = false
  shstk  : s.thread.shstk = none
  rsp    : s.cpu.gpr.get rsp = Addr.add env.stack.base hp
  room   : 136 ≤ hp
  below  : hp + 8 ≤ top
  topIn  : top + 272 ≤ env.stack.len
  ctx    : rd64 s.proc.mm.mem (Addr.add env.stack.base (hp + 16)) = env.ctx
  entry  : rd64 s.proc.mm.mem (Addr.add env.stack.base (hp + 56)) = Addr.add env.stack.base top
  ret    : Addr.canonical feat.la57 (rd64 s.proc.mm.mem (Addr.add env.stack.base hp)) = true
  env_ok : EnvOk feat env s
  mapped : GuestMapped ver feat env HL m s policy
  tables : TablesHold ver cfg env top s.proc.mm.mem

/-- The stub has returned `res` in the window register, with `ZF` its test. -/
def ProbeRet (env : HostEnv) (hp : Nat) (w : X64Reg) (s : State) (res : BitVec 64) (s' : State) :
    Prop :=
  ∃ g' mem' cf',
    Is s.cpu.pkru s.cpu.rflags.df s'
      ⟨rd64 s.proc.mm.mem (Addr.add env.stack.base hp), g', mem', s.cpu.vec, cf', res == 0⟩ ∧
    g'.get w = res ∧ g'.get rsp = Addr.add env.stack.base (hp + 8) ∧
    Keep [rax, w, rsp] s.cpu.gpr g' ∧ MemFrame (FastW env hp) s.proc.mm.mem mem'

section Chunks

variable {prof : Profile} {X : Act} {e : Addr} {w o : X64Reg} {g : Gprs} {sp ov wv : BitVec 64}
  {mem : ZellicX86.Memory} {vec : VecRegs} {lo D M : Nat} {vs : List (BitVec 64)}

theorem nonneg_sext {c : Int32} (h : 0 ≤ c.toInt) :
    c.toBitVec.signExtend 64 = BitVec.ofNat 64 c.toInt.toNat := by
  have hlt := c.toInt_lt
  have hc : Int32.ofInt (c.toInt.toNat : Int) = c := by
    rw [Int.toNat_of_nonneg h, Int32.ofInt_toInt]
  have := int32_ofNat_lt31_sext64 c.toInt.toNat (by omega)
  rwa [hc] at this

theorem chunk_run (hp : Pair w o)
    (hM : Addr.canonical prof.feat.la57 (Addr.add e M) = true) :
    ∀ (cs : List Int32) (C v : Nat) (s : State) (cf zf : Bool), v < 2 ^ 64 →
      (∀ c ∈ cs, 0 ≤ c.toInt) →
      ChunkCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) D M cs C →
      Run X s ⟨Addr.add e C, pr w o g sp ov (BitVec.ofNat 64 v) wv, mem, vec, cf, zf⟩ lo vs →
      ExecReach prof s (fun s' =>
        ((cs.map fun c => c.toInt.toNat).sum ≤ v ∧ ∃ cf' zf', Run X s' ⟨Addr.add e D,
          pr w o g sp ov (BitVec.ofNat 64 (v - (cs.map fun c => c.toInt.toNat).sum)) wv, mem, vec,
          cf', zf'⟩ lo vs) ∨
        ∃ av cf' zf', Run X s' ⟨Addr.add e M, pr w o g sp ov av wv, mem, vec, cf', zf'⟩ lo vs) := by
  intro cs
  induction cs with
  | nil =>
    intro C v s cf zf _ _ hC h
    have hC' : C = D := hC
    subst hC'
    exact ExecReach.refl (Or.inl ⟨Nat.zero_le _, _, _, h⟩)
  | cons c cs ih =>
    rintro C v s cf zf hv hn ⟨hc, E, hj, hrest⟩ h
    have h0 := hn c (List.mem_cons_self ..)
    have hlt := c.toInt_lt
    have hs := nonneg_sext h0
    have hvn : (BitVec.ofNat 64 v).toNat = v := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hv
    have hcn : (BitVec.ofNat 64 c.toInt.toNat).toNat = c.toInt.toNat := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have step := K.sub64ri h.is rax c _ (h.code hc) rfl
    rw [pr_a hp, pr_set_a hp, hs, hvn, hcn] at step
    refine ExecReach.trans (ExecReach.of_steps (Run.reg h step (by rw [pr_sp hp, pr_sp hp]))) ?_
    intro s1 h1
    by_cases hb : v < c.toInt.toNat
    · exact (ExecReach.of_steps (Run.jcc_taken h1 hj rfl (cc_b_t (decide_eq_true hb)) hM)).mono
        fun s2 h2 => Or.inr ⟨_, _, _, h2⟩
    · refine ExecReach.trans (ExecReach.of_steps
        (Run.jcc_fall h1 hj rfl (cc_b_f (decide_eq_false hb)))) fun s2 h2 => ?_
      rw [ofNat_sub_ofNat (by omega) hv] at h2
      refine (ih E (v - c.toInt.toNat) s2 _ _ (by omega)
        (fun x hx => hn x (List.mem_cons_of_mem _ hx)) hrest h2).mono ?_
      rintro s3 (⟨hle, cf', zf', h3⟩ | h3)
      · refine Or.inl ⟨by simp only [List.map_cons, List.sum_cons]; omega, cf', zf', ?_⟩
        rw [show v - (List.map (fun c => c.toInt.toNat) (c :: cs)).sum =
          v - c.toInt.toNat - (List.map (fun c => c.toInt.toNat) cs).sum by
            simp only [List.map_cons, List.sum_cons]; omega]
        exact h3
      · exact Or.inr h3

theorem chunks_sum (span : UInt32) :
    ((x64SpanSubChunks span).map fun c => c.toInt.toNat).sum = span.toNat := by
  rw [← Trjitt.Backend.IndexedWinGuard.x64SpanSubChunks_sum span]
  have : ∀ (l : List Int32) (a : Nat),
      l.foldl (fun acc c => acc + c.toInt.toNat) a = a + (l.map fun c => c.toInt.toNat).sum := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons c l ih => intro a; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, Nat.add_assoc]
  rw [this, Nat.zero_add]

theorem addChunk_run (hp : Pair w o) :
    ∀ (cs : List Int32) (C v : Nat) (s : State) (cf zf : Bool),
      v + (cs.map fun c => c.toInt.toNat).sum < 2 ^ 64 →
      (∀ c ∈ cs, 0 ≤ c.toInt) →
      AddChunkCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) D cs C →
      Run X s ⟨Addr.add e C, pr w o g sp ov (BitVec.ofNat 64 v) wv, mem, vec, cf, zf⟩ lo vs →
      ExecReach prof s (fun s' => ∃ cf' zf', Run X s' ⟨Addr.add e D,
        pr w o g sp ov (BitVec.ofNat 64 (v + (cs.map fun c => c.toInt.toNat).sum)) wv, mem, vec,
        cf', zf'⟩ lo vs) := by
  intro cs
  induction cs with
  | nil =>
    intro C v s cf zf _ _ hC h
    have hC' : C = D := hC
    subst hC'
    simp only [List.map_nil, List.sum_nil, Nat.add_zero]
    exact ExecReach.refl ⟨cf, zf, h⟩
  | cons c cs ih =>
    rintro C v s cf zf hv hn ⟨hc, hrest⟩ h
    simp only [List.map_cons, List.sum_cons] at hv ⊢
    have h0 := hn c (List.mem_cons_self ..)
    have hs := nonneg_sext h0
    have step := K.add64ri h.is rax c _ (h.code hc) rfl
    rw [pr_a hp, pr_set_a hp, hs, ← BitVec.ofNat_add] at step
    refine ExecReach.trans (ExecReach.of_steps (Run.reg h step (by rw [pr_sp hp, pr_sp hp]))) ?_
    intro s1 h1
    refine (ih (C + (alu64ri32 .add rax c).length) (v + c.toInt.toNat) s1 _ _ (by omega)
      (fun x hx => hn x (List.mem_cons_of_mem _ hx)) hrest h1).mono ?_
    rintro s2 ⟨cf', zf', h2⟩
    rw [Nat.add_assoc] at h2
    exact ⟨cf', zf', h2⟩

end Chunks

section Probe

variable {prof : Profile} {ver : Version} {cfg : AgaveConfig} {env : HostEnv} {HL : HostLayout}
  {m : GuestMem} {s : State} {hp top : Nat}

/-- An image loaded at entry stays loaded across writes to `FastW`. -/
theorem loaded_of_frame {feat : Features} {img : ByteArray} {s' : State} {hi : Nat}
    (henv : EnvOk feat env s) (hhi : hi ≤ env.stack.len) (hlen : img.size ≤ env.code.len)
    (hpk : s'.cpu.pkru = s.cpu.pkru) (hf : MemFrame (FastW env hi) s.proc.mm.mem s'.proc.mm.mem)
    (hload : CodeBuf.LoadedX64 feat s env.code.base img) :
    CodeBuf.LoadedX64 feat s' env.code.base img := by
  intro i hi'
  obtain ⟨h1, h2, h3⟩ := hload i hi'
  refine ⟨h1, by rw [hpk, hf.check]; exact h2, ?_⟩
  have := fastW_other (hi := hi) henv.code_canon (HostSpan.disjoint_symm henv.stack_code)
    (HostSpan.disjoint_symm henv.ctx_code) (o := i) (n := 1) hhi (by omega) 0 (by omega)
  rw [addr_add_zero] at this
  rw [hf.read _ this]
  exact h3

theorem fastW_mono {hi hi' : Nat} (h : hi ≤ hi') : ∀ a, FastW env hi a → FastW env hi' a := by
  intro a
  unfold FastW StackBelow
  rintro (h' | h')
  · exact Or.inl (by omega)
  · exact Or.inr h'

/-- **The miss path**: ask the resolver, restore the sibling, return its answer. -/
theorem probe_miss {w o : X64Reg} {span : UInt32} {T M : Nat} {img : ByteArray}
    {va : UInt64} {wr : Bool} {av : BitVec 64} {ov : BitVec 64} {mem : ZellicX86.Memory} {cf zf : Bool}
    {s1 : State} (hwo : Pair w o) (hE : ProbeEntry ver cfg prof.feat env HL m s hp top)
    (hs0 : 0 < span.toNat) (hlen : img.size ≤ env.code.len)
    (hload : CodeBuf.LoadedX64 prof.feat s env.code.base img)
    (C : MissCode (fun k bs => CodeK prof.feat ⟨s, FastW env hp, env.stack⟩
      (Addr.add env.code.base k) bs) w o span T M)
    (hR : ResolvesAt prof ver env img T wr)
    (hT : Addr.canonical prof.feat.la57 (Addr.add env.code.base T) = true)
    (h : Run ⟨s, FastW env hp, env.stack⟩ s1 ⟨Addr.add env.code.base M,
      pr w o s.cpu.gpr (Addr.add env.stack.base (hp - 8)) ov av va.toBitVec, mem, s.cpu.vec, cf, zf⟩
      (hp - 8) [s.cpu.gpr.get o]) :
    ExecReach prof s1 (fun s' => ∃ res, ProbeRet env hp w s res s' ∧
      (res ≠ 0 → WinPtr HL m va.toNat span.toNat wr res)) := by
  have henv := hE.env_ok
  have hroom := hE.room
  have hbel := hE.below
  have htop := hE.topIn
  have hX : ActOk prof.feat ⟨s, FastW env hp, env.stack⟩ :=
    ⟨henv.stack_canon, henv.stack_read, henv.stack_write⟩
  obtain ⟨wa, wsp, -, -, oa, osp, -, -, wo, -, -⟩ := hwo.ne
  obtain ⟨off, hcall, hdisp⟩ := C.mcall
  have hW : ∀ q, q + 8 ≤ hp → ∀ i, i < 8 →
      FastW env hp (Addr.add (Addr.add env.stack.base q) i) :=
    fun q hq i hi => Or.inl (stackBelow_push henv (by omega) (by omega) i hi)
  -- arguments
  have step1 := K.mov64rr h.is rax w _ (h.code C.marg) rfl
  rw [pr_w hwo, pr_set_a hwo] at step1
  refine ExecReach.trans (ExecReach.of_steps (Run.reg h step1 (by rw [pr_sp hwo, pr_sp hwo])))
    fun s2 h2 => ?_
  have hrsp2 : ∀ x : BitVec 64, ((pr w o s.cpu.gpr (Addr.add env.stack.base (hp - 8)) ov va.toBitVec
      va.toBitVec).set rcx x).get rsp = Addr.add env.stack.base (hp - 8) := fun x => by
    rw [gprs_get_set_ne _ (by decide), pr_sp hwo]
  have hspan : span.toBitVec.setWidth 64 = BitVec.ofNat 64 span.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rfl
  refine ExecReach.trans (ExecReach.of_steps (Run.reg h2 (Trjitt.Backend.X64Adequacy.KX.mov32ri h2.is rcx span _ (h2.code C.mspan)
    rfl) (by rw [hrsp2, pr_sp hwo]))) fun s3 h3 => ?_
  rw [hspan] at h3
  -- the call
  have h3' : Run ⟨s, FastW env hp, env.stack⟩ s3 ⟨Addr.add env.code.base (M + 3 +
      (Trjitt.Emit.X64Encoder.mov32ri rcx span).length), (pr w o s.cpu.gpr
        (Addr.add env.stack.base (hp - 8)) ov va.toBitVec va.toBitVec).set rcx
          (BitVec.ofNat 64 span.toNat), mem, s.cpu.vec, cf, zf⟩ (hp - 16 + 8) [s.cpu.gpr.get o] := by
    rw [show hp - 16 + 8 = hp - 8 by omega]; exact h3
  refine ExecReach.trans (ExecReach.of_steps (Run.call hX h3' off T hcall (hW _ (by omega))
    (hdisp _) hT)) fun s4 h4 => ?_
  have hf4 : MemFrame (FastW env hp) s.proc.mm.mem s4.proc.mm.mem := by rw [h4.is.mem]; exact h4.frame
  have hk4 : ∀ q, hp ≤ q → q + 8 ≤ env.stack.len →
      rd64 s4.proc.mm.mem (Addr.add env.stack.base q) = rd64 s.proc.mm.mem (Addr.add env.stack.base q) :=
    fun q h1 h2 => hf4.rd64 (fastW_above henv h1 h2)
  have hw0 : rd64 s4.proc.mm.mem (Addr.add env.stack.base (hp - 16)) =
      Addr.add env.code.base (M + 3 + (Trjitt.Emit.X64Encoder.mov32ri rcx span).length + 5) := by
    rw [h4.is.mem]; exact h4.words 0 (by simp)
  have hw1 : rd64 s4.proc.mm.mem (Addr.add env.stack.base (hp - 16 + 8)) = s.cpu.gpr.get o := by
    rw [h4.is.mem]; exact h4.words 1 (by simp)
  have hE4 : FastEntry prof.feat env s4 (hp - 16) span.toNat true :=
    { tf := h4.is.tf
      ac := h4.is.ac
      df := h4.is.df.trans hE.df
      shstk := h4.is.shstk
      rsp := by rw [h4.is.gpr]; exact h4.sp
      room := by omega
      top := by omega
      ctx := by
        rw [show hp - 16 + (if true = true then 32 else 24) = hp + 16 by simp; omega,
          hk4 _ (by omega) (by omega)]
        exact hE.ctx
      rcx := by
        rw [h4.is.gpr]
        exact (gprs_get_set_ne _ (show rsp ≠ rcx by decide) _).trans (gprs_get_set_self _ _ _)
      wpos := hs0
      wlt := span.toNat_lt
      ret := by rw [hw0]; exact C.mpop.canon (by cases hwo with | inl h => (obtain ⟨-, rfl⟩ := h; decide) | inr h => (obtain ⟨-, rfl⟩ := h; decide))
      env := envOk_of_frame henv h4.is.pkru hf4 }
  refine ExecReach.trans (hR HL m s4 (hp - 16) span.toNat va hE4 h4.is.rip (by
      rw [h4.is.gpr]
      exact (gprs_get_set_ne _ (show rsp ≠ rax by decide) _).trans
        ((gprs_get_set_ne _ (show rcx ≠ rax by decide) _).trans (pr_a hwo)))
    (loaded_of_frame henv (by omega) hlen h4.is.pkru hf4 hload)
    (mapped_of_frame hE.mapped henv (by omega) h4.is.pkru hf4)) ?_
  rintro s5 ⟨res, ⟨g5, mem5, cf5, zf5, his, hr5, hsp5, hk5, hf5⟩, hwin⟩
  -- back in the stub
  have hf5' : MemFrame (FastW env hp) s.proc.mm.mem mem5 := by
    have := hf4.trans (hf5.mono (fastW_mono (env := env) (show hp - 16 ≤ hp by omega)))
    exact this
  have h5 : Run ⟨s, FastW env hp, env.stack⟩ s5 ⟨Addr.add env.code.base (M + 3 +
      (Trjitt.Emit.X64Encoder.mov32ri rcx span).length + 5), g5, mem5, s.cpu.vec, cf5, zf5⟩
      (hp - 16 + 8) [s.cpu.gpr.get o] := by
    refine ⟨?_, hf5', hsp5, by show hp - 16 + 8 + 8 * 1 ≤ env.stack.len; omega, ?_⟩
    · have := his
      rw [hw0, h4.is.vec, h4.is.pkru, h4.is.df] at this
      exact this
    · intro i hi
      have hi0 : i = 0 := by simpa using hi
      subst hi0
      show rd64 mem5 (Addr.add env.stack.base (hp - 16 + 8 + 8 * 0)) = s.cpu.gpr.get o
      rw [show hp - 16 + 8 + 8 * 0 = hp - 16 + 8 by omega, ← hw1]
      exact hf5.rd64 (fastW_above hE4.env (by omega) (by omega))
  refine ExecReach.trans (ExecReach.of_steps (Run.pop hX h5 o _ C.mpop osp rfl)) fun s6 h6 => ?_
  have hsp6 := h6.sp
  dsimp only at hsp6
  refine ExecReach.trans (ExecReach.of_steps (Run.reg h6 (K.mov64rr h6.is w rax _ (h6.code C.mres) rfl)
    (gprs_get_set_ne _ wsp _))) fun s7 h7 => ?_
  refine ExecReach.trans (ExecReach.of_steps (Run.reg h7 (K.test64rr h7.is rax rax _
    (h7.code C.mtest) rfl) rfl)) fun s8 h8 => ?_
  rw [show hp - 16 + 8 + 8 = hp by omega] at h8
  refine (ExecReach.of_steps (Run.ret hX h8 C.mret (show hp + 8 ≤ env.stack.len by omega) (fastW_above henv (Nat.le_refl _)
    (by omega)) hE.ret)).mono ?_
  rintro s9 ⟨h9, hf9⟩
  have hax : ((g5.set rsp (Addr.add env.stack.base hp)).set o (s.cpu.gpr.get o)).get rax = res := by
    rw [gprs_get_set_ne _ oa, gprs_get_set_ne _ (by decide)]; exact hr5
  dsimp only at h9
  rw [gprs_get_set_ne _ wa, hax, BitVec.and_self] at h9
  refine ⟨res, ⟨_, _, _, h9, ?_, gprs_get_set_self _ _ _, ?_, hf9⟩, hwin⟩
  · rw [gprs_get_set_ne _ (Ne.symm wsp), gprs_get_set_self]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨n1, n2, n3⟩ := hr
    rw [gprs_get_set_ne _ (Ne.symm n3), gprs_get_set_ne _ (Ne.symm n2)]
    by_cases h4o : o = r
    · subst h4o; exact gprs_get_set_self _ _ _
    · rw [gprs_get_set_ne _ h4o, gprs_get_set_ne _ (Ne.symm n3), hk5 r (by simp [n1, n3]), h4.is.gpr]
      have hrc : rcx ≠ r := by
        rcases hwo with ⟨-, rfl⟩ | ⟨rfl, -⟩
        · exact h4o
        · exact Ne.symm n2
      show (((pr w o _ _ _ _ _).set rcx _).set rsp _).get r = _
      rw [gprs_get_set_ne _ (Ne.symm n3), gprs_get_set_ne _ hrc]
      unfold pr
      rw [gprs_get_set_ne _ (Ne.symm n2), gprs_get_set_ne _ (Ne.symm n1), gprs_get_set_ne _ h4o,
        gprs_get_set_ne _ (Ne.symm n3)]

end Probe

#trjitt_verify_axioms chunk_run
#trjitt_verify_axioms probe_miss

end Trjitt.Backend.X64StoreFault
