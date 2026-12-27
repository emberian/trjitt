import Trjitt.Backend.X64WinProbeKit
import Trjitt.Backend.X64RefreshProofs
import Trjitt.Backend.X64CallEmit

/-!
# A shared check tries the packed 2-way guessed region entries on x86-64

`emitGuessTry` stands at the miss label of the shared check of a window (`emitProbe`) and of a lone
access (`emitSingleton`). It tries both packed 16-bit `(row0, row1)` `ext_regions` entries that the
guess table names for the page of the address. The proof permits writes to the guess table
and leaves its final contents unspecified. `try_run`: the stub returns the host pointer of the window (`WinPtr`), or control is behind
the block with the address in `w` and the stack as they were. Nothing is assumed of the guess table.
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
open Trjitt.Backend.X64Adequacy (KX.mov32ri)
open Trjitt.Backend.X64CallKit (Item ItemsAt)

/-! ## 1. The code -/

/-- `emitGuessTry` as a run of instructions (way 0 at `+0x118`, way 1 at `+0x11A` with MRU swap). -/
def tryItems (wr : Bool) (span : UInt32) (w o : X64Reg) : List Item :=
  [.ins (Trjitt.Emit.X64Encoder.mov64rm o rsp (frameOffCtx + 16)), .ins (Trjitt.Emit.X64Encoder.mov64rr rax w),
   .ins (Trjitt.Emit.X64Encoder.shift64imm .shr rax guessShift), .ins (alu32ri32 .and rax guessMask),
   .ins (alu64rr .add rax o), .ins (Trjitt.Emit.X64Encoder.movzx16rm rax rax ctxOffRegionGuess),
   .ins (cmp64rm rax o ctxOffExtRegionsCount), .ins (jccRel8 .ae (if wr then 55 else 44)),
   .ins (Trjitt.Emit.X64Encoder.shift64imm .shl rax 5), .ins (add64rm rax o ctxOffExtRegionsPtr),
   .ins (cmp64rm w rax 0), .ins (jccRel8 .b (if wr then 39 else 28)),
   .ins (Trjitt.Emit.X64Encoder.mov32ri o span), .ins (alu64rr .add o w),
   .ins (jccRel8 .b (if wr then 29 else 18)), .ins (sub64rm o rax 0), .ins (cmp64rm o rax 8),
   .ins (jccRel8 .a (if wr then 20 else 9))] ++
  (if wr then [.ins (Trjitt.Emit.X64Encoder.mov32rm o rax 24), .ins (alu32ri32 .and o 3),
      .ins (alu32ri32 .cmp o 1), .ins (jccRel8 .ne 9)] else []) ++
  [.ins (sub64rm w rax 0), .ins (add64rm w rax 16), .ins (Trjitt.Emit.X64Encoder.pop64 o),
   .ins Trjitt.Emit.X64Encoder.ret,
   .ins (Trjitt.Emit.X64Encoder.mov64rm o rsp (frameOffCtx + 16)), .ins (Trjitt.Emit.X64Encoder.mov64rr rax w),
   .ins (Trjitt.Emit.X64Encoder.shift64imm .shr rax guessShift), .ins (alu32ri32 .and rax guessMask),
   .ins (alu64rr .add rax o), .ins (Trjitt.Emit.X64Encoder.movzx16rm rax rax ctxOffRegionGuessHi),
   .ins (cmp64rm rax o ctxOffExtRegionsCount), .ins (jccRel8 .ae (if wr then 91 else 80)),
   .ins (Trjitt.Emit.X64Encoder.shift64imm .shl rax 5), .ins (add64rm rax o ctxOffExtRegionsPtr),
   .ins (cmp64rm w rax 0), .ins (jccRel8 .b (if wr then 75 else 64)),
   .ins (Trjitt.Emit.X64Encoder.mov32ri o span), .ins (alu64rr .add o w),
   .ins (jccRel8 .b (if wr then 65 else 54)), .ins (sub64rm o rax 0), .ins (cmp64rm o rax 8),
   .ins (jccRel8 .a (if wr then 56 else 45))] ++
  (if wr then [.ins (Trjitt.Emit.X64Encoder.mov32rm o rax 24), .ins (alu32ri32 .and o 3),
      .ins (alu32ri32 .cmp o 1), .ins (jccRel8 .ne 45)] else []) ++
  [.ins (Trjitt.Emit.X64Encoder.mov64rr o w), .ins (sub64rm w rax 0), .ins (add64rm w rax 16),
   .ins (Trjitt.Emit.X64Encoder.shift64imm .shr o guessShift), .ins (alu32ri32 .and o guessMask),
   .ins (add64rm o rsp (frameOffCtx + 16)), .ins (Trjitt.Emit.X64Encoder.mov32rm rax o ctxOffRegionGuess),
   .ins (ror32ri8 rax 16), .ins (Trjitt.Emit.X64Encoder.mov32mr o ctxOffRegionGuess rax),
   .ins (Trjitt.Emit.X64Encoder.test64rr w w), .ins (Trjitt.Emit.X64Encoder.pop64 o),
   .ins Trjitt.Emit.X64Encoder.ret]

/-- Offsets of the primary return, secondary check, secondary swap-return, and block end. -/
def tryTail (wr : Bool) : Nat := if wr then 83 else 72
def tryWay1 (wr : Bool) : Nat := if wr then 92 else 81
def tryTail1 (wr : Bool) : Nat := if wr then 175 else 153
def tryEnd (wr : Bool) : Nat := if wr then 220 else 198

/-- One 16-bit guess-way probe starting at `k0`, reading `disp`, jumping to `kt` on miss. -/
structure TryWayCode (P : Nat → List Byte → Prop) (wr : Bool) (span : UInt32) (w o : X64Reg)
    (k0 : Nat) (disp : Int32) (kt : Nat) : Prop where
  ctx0   : P k0 (Trjitt.Emit.X64Encoder.mov64rm o rsp 24)
  mov_a  : P (k0 + 5) (Trjitt.Emit.X64Encoder.mov64rr rax w)
  shr_a  : P (k0 + 8) (Trjitt.Emit.X64Encoder.shift64imm .shr rax 11)
  and_a  : P (k0 + 12) (alu32ri32 .and rax 0x7FC)
  add_a  : P (k0 + 18) (alu64rr .add rax o)
  guess  : P (k0 + 21) (Trjitt.Emit.X64Encoder.movzx16rm rax rax disp)
  cmp_g  : P (k0 + 28) (cmp64rm rax o 0x110)
  jae_g  : JccP P (k0 + 35) .ae (k0 + 37) kt
  shl_g  : P (k0 + 37) (Trjitt.Emit.X64Encoder.shift64imm .shl rax 5)
  add_g  : P (k0 + 41) (add64rm rax o 0x108)
  low_g  : P (k0 + 48) (cmp64rm w rax 0)
  jb_g   : JccP P (k0 + 51) .b (k0 + 53) kt
  span_g : P (k0 + 53) (Trjitt.Emit.X64Encoder.mov32ri o span)
  end_g  : P (k0 + 58) (alu64rr .add o w)
  jc_g   : JccP P (k0 + 61) .b (k0 + 63) kt
  sub_g  : P (k0 + 63) (sub64rm o rax 0)
  len_g  : P (k0 + 66) (cmp64rm o rax 8)
  ja_g   : JccP P (k0 + 70) .a (k0 + 72) kt
  fl_g   : wr = true → P (k0 + 72) (Trjitt.Emit.X64Encoder.mov32rm o rax 24)
  and_g  : wr = true → P (k0 + 75) (alu32ri32 .and o 3)
  one_g  : wr = true → P (k0 + 78) (alu32ri32 .cmp o 1)
  jne_g  : wr = true → JccP P (k0 + 81) .ne (k0 + 83) kt

theorem TryWayCode.imp {P Q : Nat → List Byte → Prop} {wr : Bool} {span : UInt32} {w o : X64Reg}
    {k0 : Nat} {disp : Int32} {kt : Nat} (hi : ∀ k bs, P k bs → Q k bs)
    (c : TryWayCode P wr span w o k0 disp kt) : TryWayCode Q wr span w o k0 disp kt := by
  cases c
  constructor <;> first
    | (apply hi; assumption)
    | (apply JccP.imp hi; assumption)
    | (intro hw; apply hi; solve_by_elim)
    | (intro hw; apply JccP.imp hi; solve_by_elim)

/-- Every instruction of the 2-way block, at its offset. -/
structure TryCode (P : Nat → List Byte → Prop) (wr : Bool) (span : UInt32) (w o : X64Reg) : Prop where
  way0   : TryWayCode P wr span w o 0 0x118 (tryWay1 wr)
  rsub0  : P (tryTail wr) (sub64rm w rax 0)
  radd0  : P (tryTail wr + 3) (add64rm w rax 16)
  rpop0  : P (tryTail wr + 7) (Trjitt.Emit.X64Encoder.pop64 o)
  rret0  : P (tryTail wr + 8) Trjitt.Emit.X64Encoder.ret
  way1   : TryWayCode P wr span w o (tryWay1 wr) 0x11A (tryEnd wr)
  sv_va1 : P (tryTail1 wr) (Trjitt.Emit.X64Encoder.mov64rr o w)
  rsub1  : P (tryTail1 wr + 3) (sub64rm w rax 0)
  radd1  : P (tryTail1 wr + 6) (add64rm w rax 16)
  shr_s1 : P (tryTail1 wr + 10) (Trjitt.Emit.X64Encoder.shift64imm .shr o 11)
  and_s1 : P (tryTail1 wr + 14) (alu32ri32 .and o 0x7FC)
  ctx_s1 : P (tryTail1 wr + 20) (add64rm o rsp 24)
  ld_w1  : P (tryTail1 wr + 25) (Trjitt.Emit.X64Encoder.mov32rm rax o 0x118)
  ror_w1 : P (tryTail1 wr + 31) (ror32ri8 rax 16)
  st_w1  : P (tryTail1 wr + 34) (Trjitt.Emit.X64Encoder.mov32mr o 0x118 rax)
  tst_w1 : P (tryTail1 wr + 40) (Trjitt.Emit.X64Encoder.test64rr w w)
  rpop1  : P (tryTail1 wr + 43) (Trjitt.Emit.X64Encoder.pop64 o)
  rret1  : P (tryTail1 wr + 44) Trjitt.Emit.X64Encoder.ret

theorem TryCode.ctx0 {P : Nat → List Byte → Prop} {wr : Bool} {span : UInt32} {w o : X64Reg}
    (c : TryCode P wr span w o) : P 0 (Trjitt.Emit.X64Encoder.mov64rm o rsp 24) :=
  c.way0.ctx0

private theorem mov32ri_len_rcx (span : UInt32) : (Trjitt.Emit.X64Encoder.mov32ri rcx span).length = 5 := rfl
private theorem mov32ri_len_rdx (span : UInt32) : (Trjitt.Emit.X64Encoder.mov32ri rdx span).length = 5 := rfl

theorem tryItems_len (wr : Bool) (span : UInt32) {w o : X64Reg} (hwo : Pair w o) :
    X64CallKit.itemsLen (tryItems wr span w o) = tryEnd wr := by
  rcases hwo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases wr <;>
    simp only [tryItems, tryEnd, X64CallKit.itemsLen, X64CallKit.Item.len,
      Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      mov32ri_len_rcx, mov32ri_len_rdx] <;>
    decide +kernel

set_option maxHeartbeats 2400000 in
theorem tryCode_of_items {img : ByteArray} {off : UInt32 → Nat} {M : Nat} {wr : Bool} {span : UInt32}
    {w o : X64Reg} (hwo : Pair w o) (h : ItemsAt img off M (tryItems wr span w o)) :
    TryCode (fun k bs => CodeBuf.SliceAt img (M + k) (bs.map byteToU8)) wr span w o := by
  rcases hwo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases wr
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
            h19, h20, h21, h22,
            g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18,
            t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, -⟩ := h
    exact
      { way0 :=
          { ctx0 := h1, mov_a := h2, shr_a := h3, and_a := h4, add_a := h5, guess := h6, cmp_g := h7
            jae_g := jcc8P 44 h8 rfl (by decide +kernel), shl_g := h9, add_g := h10, low_g := h11
            jb_g := jcc8P 28 h12 rfl (by decide +kernel), span_g := h13, end_g := h14
            jc_g := jcc8P 18 h15 rfl (by decide +kernel), sub_g := h16, len_g := h17
            ja_g := jcc8P 9 h18 rfl (by decide +kernel)
            fl_g := fun h => Bool.noConfusion h, and_g := fun h => Bool.noConfusion h
            one_g := fun h => Bool.noConfusion h, jne_g := fun h => Bool.noConfusion h }
        rsub0 := h19, radd0 := h20, rpop0 := h21, rret0 := h22
        way1 :=
          { ctx0 := g1, mov_a := g2, shr_a := g3, and_a := g4, add_a := g5, guess := g6, cmp_g := g7
            jae_g := jcc8P 80 g8 rfl (by decide +kernel), shl_g := g9, add_g := g10, low_g := g11
            jb_g := jcc8P 64 g12 rfl (by decide +kernel), span_g := g13, end_g := g14
            jc_g := jcc8P 54 g15 rfl (by decide +kernel), sub_g := g16, len_g := g17
            ja_g := jcc8P 45 g18 rfl (by decide +kernel)
            fl_g := fun h => Bool.noConfusion h, and_g := fun h => Bool.noConfusion h
            one_g := fun h => Bool.noConfusion h, jne_g := fun h => Bool.noConfusion h }
        sv_va1 := t1, rsub1 := t2, radd1 := t3, shr_s1 := t4, and_s1 := t5, ctx_s1 := t6
        ld_w1 := t7, ror_w1 := t8, st_w1 := t9, tst_w1 := t10, rpop1 := t11, rret1 := t12 }
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
            f1, f2, f3, f4, h19, h20, h21, h22,
            g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18,
            e1, e2, e3, e4,
            t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, -⟩ := h
    exact
      { way0 :=
          { ctx0 := h1, mov_a := h2, shr_a := h3, and_a := h4, add_a := h5, guess := h6, cmp_g := h7
            jae_g := jcc8P 55 h8 rfl (by decide +kernel), shl_g := h9, add_g := h10, low_g := h11
            jb_g := jcc8P 39 h12 rfl (by decide +kernel), span_g := h13, end_g := h14
            jc_g := jcc8P 29 h15 rfl (by decide +kernel), sub_g := h16, len_g := h17
            ja_g := jcc8P 20 h18 rfl (by decide +kernel)
            fl_g := fun _ => f1, and_g := fun _ => f2
            one_g := fun _ => f3, jne_g := fun _ => jcc8P 9 f4 rfl (by decide +kernel) }
        rsub0 := h19, radd0 := h20, rpop0 := h21, rret0 := h22
        way1 :=
          { ctx0 := g1, mov_a := g2, shr_a := g3, and_a := g4, add_a := g5, guess := g6, cmp_g := g7
            jae_g := jcc8P 91 g8 rfl (by decide +kernel), shl_g := g9, add_g := g10, low_g := g11
            jb_g := jcc8P 75 g12 rfl (by decide +kernel), span_g := g13, end_g := g14
            jc_g := jcc8P 65 g15 rfl (by decide +kernel), sub_g := g16, len_g := g17
            ja_g := jcc8P 56 g18 rfl (by decide +kernel)
            fl_g := fun _ => e1, and_g := fun _ => e2
            one_g := fun _ => e3, jne_g := fun _ => jcc8P 45 e4 rfl (by decide +kernel) }
        sv_va1 := t1, rsub1 := t2, radd1 := t3, shr_s1 := t4, and_s1 := t5, ctx_s1 := t6
        ld_w1 := t7, ror_w1 := t8, st_w1 := t9, tst_w1 := t10, rpop1 := t11, rret1 := t12 }
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
            h19, h20, h21, h22,
            g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18,
            t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, -⟩ := h
    exact
      { way0 :=
          { ctx0 := h1, mov_a := h2, shr_a := h3, and_a := h4, add_a := h5, guess := h6, cmp_g := h7
            jae_g := jcc8P 44 h8 rfl (by decide +kernel), shl_g := h9, add_g := h10, low_g := h11
            jb_g := jcc8P 28 h12 rfl (by decide +kernel), span_g := h13, end_g := h14
            jc_g := jcc8P 18 h15 rfl (by decide +kernel), sub_g := h16, len_g := h17
            ja_g := jcc8P 9 h18 rfl (by decide +kernel)
            fl_g := fun h => Bool.noConfusion h, and_g := fun h => Bool.noConfusion h
            one_g := fun h => Bool.noConfusion h, jne_g := fun h => Bool.noConfusion h }
        rsub0 := h19, radd0 := h20, rpop0 := h21, rret0 := h22
        way1 :=
          { ctx0 := g1, mov_a := g2, shr_a := g3, and_a := g4, add_a := g5, guess := g6, cmp_g := g7
            jae_g := jcc8P 80 g8 rfl (by decide +kernel), shl_g := g9, add_g := g10, low_g := g11
            jb_g := jcc8P 64 g12 rfl (by decide +kernel), span_g := g13, end_g := g14
            jc_g := jcc8P 54 g15 rfl (by decide +kernel), sub_g := g16, len_g := g17
            ja_g := jcc8P 45 g18 rfl (by decide +kernel)
            fl_g := fun h => Bool.noConfusion h, and_g := fun h => Bool.noConfusion h
            one_g := fun h => Bool.noConfusion h, jne_g := fun h => Bool.noConfusion h }
        sv_va1 := t1, rsub1 := t2, radd1 := t3, shr_s1 := t4, and_s1 := t5, ctx_s1 := t6
        ld_w1 := t7, ror_w1 := t8, st_w1 := t9, tst_w1 := t10, rpop1 := t11, rret1 := t12 }
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
            f1, f2, f3, f4, h19, h20, h21, h22,
            g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18,
            e1, e2, e3, e4,
            t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, -⟩ := h
    exact
      { way0 :=
          { ctx0 := h1, mov_a := h2, shr_a := h3, and_a := h4, add_a := h5, guess := h6, cmp_g := h7
            jae_g := jcc8P 55 h8 rfl (by decide +kernel), shl_g := h9, add_g := h10, low_g := h11
            jb_g := jcc8P 39 h12 rfl (by decide +kernel), span_g := h13, end_g := h14
            jc_g := jcc8P 29 h15 rfl (by decide +kernel), sub_g := h16, len_g := h17
            ja_g := jcc8P 20 h18 rfl (by decide +kernel)
            fl_g := fun _ => f1, and_g := fun _ => f2
            one_g := fun _ => f3, jne_g := fun _ => jcc8P 9 f4 rfl (by decide +kernel) }
        rsub0 := h19, radd0 := h20, rpop0 := h21, rret0 := h22
        way1 :=
          { ctx0 := g1, mov_a := g2, shr_a := g3, and_a := g4, add_a := g5, guess := g6, cmp_g := g7
            jae_g := jcc8P 91 g8 rfl (by decide +kernel), shl_g := g9, add_g := g10, low_g := g11
            jb_g := jcc8P 75 g12 rfl (by decide +kernel), span_g := g13, end_g := g14
            jc_g := jcc8P 65 g15 rfl (by decide +kernel), sub_g := g16, len_g := g17
            ja_g := jcc8P 56 g18 rfl (by decide +kernel)
            fl_g := fun _ => e1, and_g := fun _ => e2
            one_g := fun _ => e3, jne_g := fun _ => jcc8P 45 e4 rfl (by decide +kernel) }
        sv_va1 := t1, rsub1 := t2, radd1 := t3, shr_s1 := t4, and_s1 := t5, ctx_s1 := t6
        ld_w1 := t7, ror_w1 := t8, st_w1 := t9, tst_w1 := t10, rpop1 := t11, rret1 := t12 }

theorem TryCode.imp {P Q : Nat → List Byte → Prop} {wr : Bool} {span : UInt32} {w o : X64Reg} (hi : ∀ k bs, P k bs → Q k bs)
    (c : TryCode P wr span w o) : TryCode Q wr span w o := by
  cases c
  constructor <;> first
    | (apply hi; assumption)
    | (apply TryWayCode.imp hi; assumption)

/-! ## 2. The run -/

section Run

variable {prof : Profile} {ver : Version} {env : HostEnv} {HL : HostLayout} {m : GuestMem} {s s1 : State}
  {e : Addr} {q : Nat} {wr : Bool} {span : UInt32} {va : UInt64} {mem : ZellicX86.Memory} {cf zf : Bool} {w o : X64Reg}

/-- The block's register file: `w`, `o` and `rax` are its own. -/
abbrev tryRegs (env : HostEnv) (s : State) (w o : X64Reg) (q : Nat) (cx ax dx : BitVec 64) : Gprs :=
  pr w o s.cpu.gpr (Addr.add env.stack.base q) cx ax dx

/-- Not served: the address and the stack are as they were. -/
def TryMiss (env : HostEnv) (s : State) (w o : X64Reg) (e : Addr) (q : Nat) (wr : Bool) (va : UInt64)
    (mem : ZellicX86.Memory) (t : State) : Prop :=
  ∃ cx ax cf' zf', Run ⟨s, FastW env (q + 8), env.stack⟩ t ⟨Addr.add e (tryEnd wr), tryRegs env s w o q cx ax va.toBitVec,
    mem, s.cpu.vec, cf', zf'⟩ q [s.cpu.gpr.get o]

/-- Served: back at the caller with the window's pointer, with memory differing from `s` only on
    `FastW env (q + 8)` (covering any `row1` rotate-swap in `region_guess`). -/
def TryHit (env : HostEnv) (HL : HostLayout) (m : GuestMem) (s : State) (w o : X64Reg) (q : Nat) (wr : Bool) (span : UInt32)
    (va : UInt64) (_mem : ZellicX86.Memory) (t : State) : Prop :=
  ∃ ax res cf', Is s.cpu.pkru s.cpu.rflags.df t
      ⟨rd64 s.proc.mm.mem (Addr.add env.stack.base (q + 8)), tryRegs env s w o (q + 16) (s.cpu.gpr.get o) ax res,
        t.proc.mm.mem, s.cpu.vec, cf', res == 0⟩ ∧
    MemFrame (FastW env (q + 8)) s.proc.mm.mem t.proc.mm.mem ∧ WinPtr HL m va.toNat span.toNat wr res

/-- A step that leaves memory and `rsp` alone and whose carry is not tracked. -/
theorem Run.regZ {X : Act} {t : State} {rip rip' : Addr} {g g' : Gprs} {mem : ZellicX86.Memory} {vec vec' : VecRegs}
    {cf zf z' : Bool} {o : Nat} {vs : List (BitVec 64)} (h : Run X t ⟨rip, g, mem, vec, cf, zf⟩ o vs)
    (hstep : ExecSteps prof 1 t (fun s' => ∃ cf', Is X.s0.cpu.pkru X.s0.cpu.rflags.df s' ⟨rip', g', mem, vec', cf', z'⟩))
    (hrsp : g'.get rsp = g.get rsp) :
    ExecSteps prof 1 t (fun s' => ∃ cf', Run X s' ⟨rip', g', mem, vec', cf', z'⟩ o vs) :=
  hstep.mono fun _ ⟨cf', hs⟩ => ⟨cf', hs, h.frame, hrsp.trans h.sp, h.fit, h.words⟩

set_option hygiene false in
/-- The steps of `try_ret0`, for the address in `w` and the scratch register `o`. -/
local macro "try_ret0_steps " w:term:max o:term:max : tactic => `(tactic| (
    have hX : ActOk prof.feat ⟨s, FastW env (q + 8), env.stack⟩ := ⟨henv.stack_canon, henv.stack_read, henv.stack_write⟩
    have F := tabFrame_of_mapped (hi := q + 8) (by omega) hm
    unfold tryRegs pr at h
    kit_norm at h
    refine ExecReach.of_steps (n := 4) ?_
    have k1 := K.sub64rm h.is $w rax 0 (tryTail wr + 3) ⟨HL.extPtr, 32 * HL.count⟩ (32 * i) (h.code C.rsub0)
      (h.perm F.read) (show 32 * i + 8 ≤ 32 * HL.count by omega) (ea_tab' HL.extPtr _)
    have v1 := F.load_vm h hi
    dsimp only at v1 k1
    rw [v1] at k1
    kreg h k1 => s2 h2
    have k2 := K.add64rm_zf h2.is $w rax 16 (tryTail wr + 7) ⟨HL.extPtr, 32 * HL.count⟩ (32 * i + 16)
      (h2.code C.radd0) (h2.perm F.read) (show 32 * i + 16 + 8 ≤ 32 * HL.count by omega)
      (ea_off (sp := ⟨HL.extPtr, 32 * HL.count⟩) rfl sext_i32_16)
    have v2 := F.load_ptr h2 hi
    dsimp only at v2 k2
    rw [v2] at k2
    refine ExecSteps.step (Run.regZ h2 k2 (by kit_rsp)) ?_
    clear k2; rintro s3 ⟨_, h3⟩; kit_norm at h3
    rw [BitVec.add_comm (_ - _) _] at h3
    kstep (Run.pop hX h3 $o (tryTail wr + 8) C.rpop0) => s4 h4
    refine (Run.ret hX h4 C.rret0 (show q + 8 + 8 ≤ env.stack.len by omega) (fastW_above henv (Nat.le_refl _) (by omega)) hret).mono ?_
    rintro s5 ⟨h5, hf⟩
    kit_norm at h5
    have hmem5 : s5.proc.mm.mem = mem := h5.mem
    rw [← hmem5] at h5 hf
    exact ⟨_, _, _, by unfold tryRegs pr; kit_norm_goal; exact h5, hf, winPtr_ext hi hle hb hfl⟩))

/-- The primary (`row0`) return for an entry that serves the access. -/
theorem try_ret0 {policy : HostLayout → GuestMem → Prop} (hwo : Pair w o) (henv : EnvOk prof.feat env s) (hq : q + 40 ≤ env.stack.len)
    (hret : Addr.canonical prof.feat.la57 (rd64 s.proc.mm.mem (Addr.add env.stack.base (q + 8))) = true)
    (hm : GuestMapped ver prof.feat env HL m s policy)
    (C : TryCode (fun k bs => CodeK prof.feat ⟨s, FastW env (q + 8), env.stack⟩ (Addr.add e k) bs) wr span w o)
    {i : Nat} (hi : i < HL.count) (hle : (HL.ext i).vmAddr.toNat ≤ va.toNat)
    (hb : va.toNat - (HL.ext i).vmAddr.toNat + span.toNat ≤ (HL.ext i).len.toNat)
    (hfl : wr = true → (HL.ext i).flags &&& 3 = 1) {cx : BitVec 64}
    (h : Run ⟨s, FastW env (q + 8), env.stack⟩ s1 ⟨Addr.add e (tryTail wr),
      tryRegs env s w o q cx (Addr.add HL.extPtr (32 * i)) va.toBitVec, mem, s.cpu.vec, cf, zf⟩ q [s.cpu.gpr.get o]) :
    ExecReach prof s1 (TryHit env HL m s w o q wr span va mem) := by
  rcases hwo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · try_ret0_steps rdx rcx
  · try_ret0_steps rcx rdx

set_option hygiene false in
/-- The steps of `try_ret1`, swapping `(row0, row1)` via 16-bit rotate and returning. -/
local macro "try_ret1_steps " w:term:max o:term:max : tactic => `(tactic| (
    have hX : ActOk prof.feat ⟨s, FastW env (q + 8), env.stack⟩ := ⟨henv.stack_canon, henv.stack_read, henv.stack_write⟩
    have F := tabFrame_of_mapped (hi := q + 8) (by omega) hm
    obtain ⟨j, hj, hslot⟩ := guess_slot va.toBitVec
    have hguessW : ∀ idx, idx < 4 → FastW env (q + 8) (Addr.add (Addr.add env.ctx (4 * j + 0x118)) idx) := by
      intro idx hidx
      rw [addr_add_add]
      have e' : (Addr.add env.ctx (4 * j + 0x118 + idx)).toNat = env.ctx.toNat + (4 * j + 0x118 + idx) :=
        span_add_toNat (sp := env.ctxSpan) henv.ctx_canon (by show 4 * j + 0x118 + idx ≤ 0x918; omega)
      exact Or.inr (by omega)
    have hguessSep : ∀ idx, idx < ([s.cpu.gpr.get $o] : List (BitVec 64)).length →
        Sep (Addr.add env.stack.base (q + 8 * idx)) 8 (Addr.add env.ctx (4 * j + 0x118)) 4 := by
      intro idx hidx
      simp only [List.length_cons, List.length_nil] at hidx
      exact sep_spans (sp2 := env.ctxSpan) henv.stack_canon henv.ctx_canon
        (HostSpan.disjoint_symm henv.ctx_stack) (by omega) (show 4 * j + 0x118 + 4 ≤ 0x918 by omega)
    unfold tryRegs pr at h
    kit_norm at h
    refine ExecReach.of_steps (n := 12) ?_
    kreg h (K.mov64rr h.is $o $w (tryTail1 wr + 3) (h.code C.sv_va1) rfl) => s2 h2
    have k3 := K.sub64rm h2.is $w rax 0 (tryTail1 wr + 6) ⟨HL.extPtr, 32 * HL.count⟩ (32 * i) (h2.code C.rsub1)
      (h2.perm F.read) (show 32 * i + 8 ≤ 32 * HL.count by omega) (ea_tab' HL.extPtr _) (by cases wr <;> decide +kernel)
    have v3 := F.load_vm h2 hi
    dsimp only at v3 k3
    rw [v3] at k3
    kreg h2 k3 => s3 h3
    have k4 := K.add64rm_at h3.is $w rax 16 (tryTail1 wr + 10) ⟨HL.extPtr, 32 * HL.count⟩ (32 * i + 16)
      (h3.code C.radd1) (h3.perm F.read) (show 32 * i + 16 + 8 ≤ 32 * HL.count by omega)
      (ea_off (sp := ⟨HL.extPtr, 32 * HL.count⟩) rfl sext_i32_16) (by cases wr <;> decide +kernel)
    have v4 := F.load_ptr h3 hi
    dsimp only at v4 k4
    rw [v4] at k4
    kregx h3 k4 => s4 h4
    rw [BitVec.add_comm (_ - _) _] at h4
    kregx h4 (K.shift64imm h4.is .shr $o 11 (tryTail1 wr + 14) (h4.code C.shr_s1) (by cases wr <;> decide +kernel)) => s5 h5
    rw [evalShr11] at h5
    kreg h5 (K.and32ri h5.is $o 0x7FC (tryTail1 wr + 20) (h5.code C.and_s1) (by cases wr <;> decide +kernel)) => s6 h6
    rw [hslot] at h6
    have k7 := K.add64rm_at h6.is $o rsp 24 (tryTail1 wr + 25) env.stack (q + 24) (h6.code C.ctx_s1)
      (h6.perm hX.read) (by omega) (ea_off (sp := env.stack) rfl sext_i32_24)
      (by cases wr <;> decide +kernel)
    have v7 := (h6.kept64 (fastW_above henv (by omega) (by omega))).trans hctx
    dsimp only at v7 k7
    rw [v7] at k7
    kregx h6 k7 => s7 h7
    rw [ofNat_add_tab] at h7
    kstep (Run.load32 h7 rax $o 0x118 (tryTail1 wr + 31) env.ctxSpan (4 * j + 0x118) _ C.ld_w1 henv.ctx_read
      (show 4 * j + 0x118 + 4 ≤ 0x918 by omega) (ea_off (sp := env.ctxSpan) rfl sext_i32_0x118)
      rfl (by cases wr <;> decide +kernel)) => s8 h8
    kregx h8 (K.ror32ri8_at h8.is rax 16 (tryTail1 wr + 34) (h8.code C.ror_w1) (by cases wr <;> decide +kernel)) => s9 h9
    kstep (Run.store32 h9 $o 0x118 rax (tryTail1 wr + 40) env.ctxSpan (4 * j + 0x118) C.st_w1 henv.ctx_write
      (show 4 * j + 0x118 + 4 ≤ 0x918 by omega) (ea_off (sp := env.ctxSpan) rfl sext_i32_0x118)
      hguessW hguessSep (by cases wr <;> decide +kernel)) => s10 h10
    kreg h10 (K.test64rr h10.is $w $w (tryTail1 wr + 43) (h10.code C.tst_w1) (by cases wr <;> decide +kernel)) => s11 h11
    rw [BitVec.and_self] at h11
    kstep (Run.pop hX h11 $o (tryTail1 wr + 44) C.rpop1 (by decide) (by cases wr <;> decide +kernel)) => s12 h12
    refine (Run.ret hX h12 C.rret1 (show q + 8 + 8 ≤ env.stack.len by omega) (fastW_above henv (Nat.le_refl _) (by omega)) hret).mono ?_
    rintro s13 ⟨h13, hf⟩
    kit_norm at h13
    have hmem13 := h13.mem
    dsimp only at hmem13
    rw [← hmem13] at h13 hf
    exact ⟨_, _, _, by unfold tryRegs pr; kit_norm_goal; exact h13, hf, winPtr_ext hi hle hb hfl⟩))

/-- A serving secondary guess reaches `TryHit` with a window pointer and
    a frame outside `FastW`. This gives no equality for the updated packed entry. -/
theorem try_ret1 {policy : HostLayout → GuestMem → Prop} (hwo : Pair w o) (henv : EnvOk prof.feat env s) (hq : q + 40 ≤ env.stack.len)
    (hctx : rd64 s.proc.mm.mem (Addr.add env.stack.base (q + 24)) = env.ctx)
    (hret : Addr.canonical prof.feat.la57 (rd64 s.proc.mm.mem (Addr.add env.stack.base (q + 8))) = true)
    (hm : GuestMapped ver prof.feat env HL m s policy)
    (C : TryCode (fun k bs => CodeK prof.feat ⟨s, FastW env (q + 8), env.stack⟩ (Addr.add e k) bs) wr span w o)
    {i : Nat} (hi : i < HL.count) (hle : (HL.ext i).vmAddr.toNat ≤ va.toNat)
    (hb : va.toNat - (HL.ext i).vmAddr.toNat + span.toNat ≤ (HL.ext i).len.toNat)
    (hfl : wr = true → (HL.ext i).flags &&& 3 = 1) {cx : BitVec 64}
    (h : Run ⟨s, FastW env (q + 8), env.stack⟩ s1 ⟨Addr.add e (tryTail1 wr),
      tryRegs env s w o q cx (Addr.add HL.extPtr (32 * i)) va.toBitVec, mem, s.cpu.vec, cf, zf⟩ q [s.cpu.gpr.get o]) :
    ExecReach prof s1 (TryHit env HL m s w o q wr span va mem) := by
  rcases hwo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · try_ret1_steps rdx rcx
  · try_ret1_steps rcx rdx

set_option hygiene false in
/-- The steps of one 16-bit guess-way probe starting at `k0`. -/
local macro "try_way_steps " w:term:max o:term:max : tactic => `(tactic| (
    have hX : ActOk prof.feat ⟨s, FastW env (q + 8), env.stack⟩ := ⟨henv.stack_canon, henv.stack_read, henv.stack_write⟩
    have F := tabFrame_of_mapped (hi := q + 8) (by omega) hm
    have hn := table_bound F.canon
    have hspan : (span.toBitVec.setWidth 64).toNat = span.toNat := by
      rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans span.toNat_lt (by decide))
    obtain ⟨j, hj, hslot⟩ := guess_slot va.toBitVec
    have hpre : ExecSteps prof 7 s1 (fun t => ∃ i zf', i < 2 ^ 32 ∧ Run ⟨s, FastW env (q + 8), env.stack⟩ t
        ⟨Addr.add e (k0 + 35), tryRegs env s $w $o q env.ctx (BitVec.ofNat 64 i) va.toBitVec, mem, s.cpu.vec,
          decide ((BitVec.ofNat 64 i).toNat < (BitVec.ofNat 64 HL.count).toNat), zf'⟩ q
        [s.cpu.gpr.get $o]) := by
      unfold tryRegs pr at h ⊢
      kit_norm at h
      kstep (Run.load64 h $o rsp 24 (k0 + 5) env.stack (q + 24) env.ctx W.ctx0 hX.read (by omega)
        (ea_off (sp := env.stack) rfl sext_i32_24) ((h.kept64 (fastW_above henv (by omega) (by omega))).trans hctx)
        (by show k0 + 5 = k0 + 5; rfl)) => s2 h2
      kreg h2 (K.mov64rr h2.is rax $w (k0 + 8) (h2.code W.mov_a) (by show (k0 + 5) + 3 = k0 + 8; omega)) => s3 h3
      kregx h3 (K.shift64imm h3.is .shr rax 11 (k0 + 12) (h3.code W.shr_a) (by show (k0 + 8) + 4 = k0 + 12; omega)) => s4 h4
      rw [evalShr11] at h4
      kreg h4 (K.and32ri h4.is rax 0x7FC (k0 + 18) (h4.code W.and_a) (by show (k0 + 12) + 6 = k0 + 18; omega)) => s5 h5
      rw [hslot] at h5
      kreg h5 (K.add64rr h5.is rax $o (k0 + 21) (h5.code W.add_a) (by show (k0 + 18) + 3 = k0 + 21; omega)) => s6 h6
      rw [ofNat_add_tab] at h6
      kstep (Run.load16 h6 rax rax disp (k0 + 28) env.ctxSpan (4 * j + dOff) _ W.guess henv.ctx_read
        (show 4 * j + dOff + 2 ≤ 0x918 by rcases hd_in with rfl | rfl <;> omega)
        (ea_off (sp := env.ctxSpan) rfl hd_sext) rfl (by decide) hg_len) => s7 h7
      rw [zext16_ofNat] at h7
      have k8 := K.cmp64rm h7.is rax $o 0x110 (k0 + 35) env.ctxSpan 0x110 (h7.code W.cmp_g)
        (h7.perm henv.ctx_read) (show 0x110 + 8 ≤ 0x918 by decide) (ea_base rfl sext_i32_0x110)
        (by show (k0 + 28) + 7 = k0 + 35; omega)
      have v8 := (h7.kept64 (ctx_kept (hi := q + 8) (by omega) henv 0x110 8 (by decide))).trans hm.ext_count
      dsimp only at v8 k8
      rw [show rd64 mem (Addr.add env.ctxSpan.base 0x110) = _ from v8] at k8
      refine (Run.reg h7 k8 rfl).mono ?_
      intro s8 h8
      exact ⟨_, _, Nat.lt_trans (show _ < 2 ^ 16 from BitVec.isLt _) (by decide), by kit_norm_goal; exact h8⟩
    refine ExecReach.trans (ExecReach.of_steps hpre) ?_
    rintro s2 ⟨i, zf2, hi32, h2⟩
    by_cases hlt : i < HL.count
    case neg =>
      have hcf : decide ((BitVec.ofNat 64 i).toNat < (BitVec.ofNat 64 HL.count).toNat) = false := by
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        exact decide_eq_false (by omega)
      exact (ExecReach.of_steps (Run.jcc_taken h2 W.jae_g rfl (cc_ae_t hcf) hkt)).mono fun t ht => Or.inr ⟨_, _, _, _, ht⟩
    have hcf : decide ((BitVec.ofNat 64 i).toNat < (BitVec.ofNat 64 HL.count).toNat) = true := by
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      exact decide_eq_true (by omega)
    have hpre2 : ExecSteps prof 4 s2 (fun t => ∃ zf', Run ⟨s, FastW env (q + 8), env.stack⟩ t
        ⟨Addr.add e (k0 + 51), tryRegs env s $w $o q env.ctx (Addr.add HL.extPtr (32 * i)) va.toBitVec, mem, s.cpu.vec,
          decide (va.toBitVec.toNat < (HL.ext i).vmAddr.toNat), zf'⟩ q [s.cpu.gpr.get $o]) := by
      unfold tryRegs pr at h2 ⊢
      kit_norm at h2
      kstep (Run.jcc_fall h2 W.jae_g rfl (cc_ae_f hcf)) => s3 h3
      kregx h3 (K.shift64imm h3.is .shl rax 5 (k0 + 41) (h3.code W.shl_g) (by show (k0 + 37) + 4 = k0 + 41; omega)) => s4 h4
      rw [evalShl5, ofNat_shl5] at h4
      have k5 := K.add64rm_at h4.is rax $o 0x108 (k0 + 48) env.ctxSpan 0x108 (h4.code W.add_g)
        (h4.perm henv.ctx_read) (show 0x108 + 8 ≤ 0x918 by decide) (ea_base rfl sext_i32_0x108)
        (by show (k0 + 41) + 7 = k0 + 48; omega)
      have v5 := (h4.kept64 (ctx_kept (hi := q + 8) (by omega) henv 0x108 8 (by decide))).trans hm.ext_ptr
      dsimp only at v5 k5
      rw [show rd64 mem (Addr.add env.ctxSpan.base 0x108) = _ from v5] at k5
      kregx h4 k5 => s5 h5
      rw [ofNat_add_tab] at h5
      have k6 := K.cmp64rm h5.is $w rax 0 (k0 + 51) ⟨HL.extPtr, 32 * HL.count⟩ (32 * i) (h5.code W.low_g)
        (h5.perm F.read) (show 32 * i + 8 ≤ 32 * HL.count by omega) (ea_tab' HL.extPtr _)
        (by show (k0 + 48) + 3 = k0 + 51; omega)
      have v6 := F.load_vm h5 hlt
      dsimp only at v6 k6
      rw [v6] at k6
      refine (Run.reg h5 k6 rfl).mono ?_
      intro s6 h6
      exact ⟨_, by kit_norm_goal; exact h6⟩
    refine ExecReach.trans (ExecReach.of_steps hpre2) ?_
    rintro s6 ⟨zf6, h6⟩
    by_cases c1 : va.toBitVec.toNat < (HL.ext i).vmAddr.toNat
    · exact (ExecReach.of_steps (Run.jcc_taken h6 W.jb_g rfl (cc_b_t (decide_eq_true c1)) hkt)).mono
        fun t ht => Or.inr ⟨_, _, _, _, ht⟩
    have hpre3 : ExecSteps prof 3 s6 (fun t => ∃ zf', Run ⟨s, FastW env (q + 8), env.stack⟩ t
        ⟨Addr.add e (k0 + 61), tryRegs env s $w $o q (span.toBitVec.setWidth 64 + va.toBitVec) (Addr.add HL.extPtr (32 * i))
          va.toBitVec, mem, s.cpu.vec,
          decide (2 ^ 64 ≤ (span.toBitVec.setWidth 64).toNat + va.toBitVec.toNat), zf'⟩ q [s.cpu.gpr.get $o]) := by
      unfold tryRegs pr at h6 ⊢
      kit_norm at h6
      kstep (Run.jcc_fall h6 W.jb_g rfl (cc_b_f (decide_eq_false c1))) => s7 h7
      kreg h7 (KX.mov32ri h7.is $o span (k0 + 58) (h7.code W.span_g) (by show (k0 + 53) + 5 = k0 + 58; omega)) => s8 h8
      refine (Run.reg h8 (K.add64rr h8.is $o $w (k0 + 61) (h8.code W.end_g) (by show (k0 + 58) + 3 = k0 + 61; omega)) (by kit_rsp)).mono ?_
      intro s9 h9
      kit_norm at h9
      exact ⟨_, by kit_norm_goal; exact h9⟩
    refine ExecReach.trans (ExecReach.of_steps hpre3) ?_
    rintro s9 ⟨zf9, h9⟩
    by_cases c2 : 2 ^ 64 ≤ (span.toBitVec.setWidth 64).toNat + va.toBitVec.toNat
    · exact (ExecReach.of_steps (Run.jcc_taken h9 W.jc_g rfl (cc_b_t (decide_eq_true c2)) hkt)).mono
        fun t ht => Or.inr ⟨_, _, _, _, ht⟩
    have hva : va.toBitVec.toNat = va.toNat := rfl
    have hsum : (span.toBitVec.setWidth 64 + va.toBitVec - (HL.ext i).vmAddr).toNat =
        va.toNat - (HL.ext i).vmAddr.toNat + span.toNat := by
      have h1 : (span.toBitVec.setWidth 64 + va.toBitVec).toNat = span.toNat + va.toNat := by
        rw [BitVec.toNat_add, hspan, hva]; exact Nat.mod_eq_of_lt (by omega)
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), h1]
      omega
    have hpre4 : ExecSteps prof 3 s9 (fun t => ∃ cx, Run ⟨s, FastW env (q + 8), env.stack⟩ t
        ⟨Addr.add e (k0 + 70), tryRegs env s $w $o q cx (Addr.add HL.extPtr (32 * i)) va.toBitVec, mem, s.cpu.vec,
          decide ((span.toBitVec.setWidth 64 + va.toBitVec - (HL.ext i).vmAddr).toNat < (HL.ext i).len.toNat),
          span.toBitVec.setWidth 64 + va.toBitVec - (HL.ext i).vmAddr == (HL.ext i).len⟩ q [s.cpu.gpr.get $o]) := by
      unfold tryRegs pr at h9 ⊢
      kit_norm at h9
      kstep (Run.jcc_fall h9 W.jc_g rfl (cc_b_f (decide_eq_false c2))) => s10 h10
      have k11 := K.sub64rm h10.is $o rax 0 (k0 + 66) ⟨HL.extPtr, 32 * HL.count⟩ (32 * i) (h10.code W.sub_g)
        (h10.perm F.read) (show 32 * i + 8 ≤ 32 * HL.count by omega) (ea_tab' HL.extPtr _)
        (by show (k0 + 63) + 3 = k0 + 66; omega)
      have v11 := F.load_vm h10 hlt
      dsimp only at v11 k11
      rw [v11] at k11
      kreg h10 k11 => s11 h11
      have k12 := K.cmp64rm h11.is $o rax 8 (k0 + 70) ⟨HL.extPtr, 32 * HL.count⟩ (32 * i + 8) (h11.code W.len_g)
        (h11.perm F.read) (show 32 * i + 8 + 8 ≤ 32 * HL.count by omega)
        (ea_off (sp := ⟨HL.extPtr, 32 * HL.count⟩) rfl sext_i32_8)
        (by show (k0 + 66) + 4 = k0 + 70; omega)
      have v12 := F.load_len h11 hlt
      dsimp only at v12 k12
      rw [v12] at k12
      refine (Run.reg h11 k12 rfl).mono ?_
      intro s12 h12
      kit_norm at h12
      exact ⟨_, by kit_norm_goal; exact h12⟩
    refine ExecReach.trans (ExecReach.of_steps hpre4) ?_
    rintro s12 ⟨cx12, h12⟩
    by_cases c3 : (HL.ext i).len.toNat < (span.toBitVec.setWidth 64 + va.toBitVec - (HL.ext i).vmAddr).toNat
    · have hc : decide ((span.toBitVec.setWidth 64 + va.toBitVec - (HL.ext i).vmAddr).toNat < (HL.ext i).len.toNat) = false :=
        decide_eq_false (by omega)
      have hz : (span.toBitVec.setWidth 64 + va.toBitVec - (HL.ext i).vmAddr == (HL.ext i).len) = false := by
        apply beq_eq_false_iff_ne.mpr
        intro heq
        rw [heq] at c3
        exact Nat.lt_irrefl _ c3
      exact (ExecReach.of_steps (Run.jcc_taken h12 W.ja_g rfl (cc_a_t hc hz) hkt)).mono
        fun t ht => Or.inr ⟨_, _, _, _, ht⟩
    have hbe : decide ((span.toBitVec.setWidth 64 + va.toBitVec - (HL.ext i).vmAddr).toNat < (HL.ext i).len.toNat) = true ∨
        (span.toBitVec.setWidth 64 + va.toBitVec - (HL.ext i).vmAddr == (HL.ext i).len) = true := by
      by_cases hl : (span.toBitVec.setWidth 64 + va.toBitVec - (HL.ext i).vmAddr).toNat < (HL.ext i).len.toNat
      · exact Or.inl (decide_eq_true hl)
      · exact Or.inr (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by omega)))
    have hle : (HL.ext i).vmAddr.toNat ≤ va.toNat := by omega
    have hb : va.toNat - (HL.ext i).vmAddr.toNat + span.toNat ≤ (HL.ext i).len.toNat := by omega
    refine ExecReach.trans (ExecReach.of_steps (Run.jcc_fall h12 W.ja_g rfl (cc_a_f hbe))) ?_
    intro s13 h13
    cases wr with
    | false => exact ExecReach.refl (Or.inl ⟨i, _, _, _, hlt, hle, hb, (fun h => by cases h), h13⟩)
    | true =>
      have hpre5 : ExecSteps prof 3 s13 (fun t => ∃ cx cf', Run ⟨s, FastW env (q + 8), env.stack⟩ t
          ⟨Addr.add e (k0 + 81), tryRegs env s $w $o q cx (Addr.add HL.extPtr (32 * i)) va.toBitVec, mem, s.cpu.vec, cf',
            (HL.ext i).flags &&& 3 == 1⟩ q [s.cpu.gpr.get $o]) := by
        unfold tryRegs pr at h13 ⊢
        kit_norm at h13
        kstep (Run.load32 h13 $o rax 24 (k0 + 75) ⟨HL.extPtr, 32 * HL.count⟩ (32 * i + 24) (HL.ext i).flags (W.fl_g rfl)
          F.read (show 32 * i + 24 + 4 ≤ 32 * HL.count by omega)
          (ea_off (sp := ⟨HL.extPtr, 32 * HL.count⟩) rfl sext_i32_24) (F.load_flags h13 hlt)
          (by show (k0 + 72) + 3 = k0 + 75; omega)) => s14 h14
        kreg h14 (K.and32ri h14.is $o 3 (k0 + 78) (h14.code (W.and_g rfl)) (by show (k0 + 75) + 3 = k0 + 78; omega)) => s15 h15
        simp only [zext_trunc32, i32_bv_3] at h15
        refine (Run.reg h15 (K.cmp32ri h15.is $o 1 (k0 + 81) (h15.code (W.one_g rfl)) (by show (k0 + 78) + 3 = k0 + 81; omega)) rfl).mono ?_
        intro s16 h16
        kit_norm at h16
        simp only [zext_trunc32, i32_bv_1] at h16
        exact ⟨_, _, by kit_norm_goal; exact h16⟩
      refine ExecReach.trans (ExecReach.of_steps hpre5) ?_
      rintro s16 ⟨cx16, cf16, h16⟩
      by_cases hf : (HL.ext i).flags &&& 3 = 1
      · refine (ExecReach.of_steps
          (Run.jcc_fall h16 (W.jne_g rfl) rfl (cc_ne_f (beq_iff_eq.mpr hf)))).mono ?_
        intro s17 h17
        exact Or.inl ⟨i, _, _, _, hlt, hle, hb, fun _ => hf, h17⟩
      · exact (ExecReach.of_steps (Run.jcc_taken h16 (W.jne_g rfl) rfl
          (cc_ne_t (beq_eq_false_iff_ne.mpr hf)) hkt)).mono fun t ht => Or.inr ⟨_, _, _, _, ht⟩))

/-- Run one 16-bit guess-way probe starting at `k0`. -/
theorem try_way_run {policy : HostLayout → GuestMem → Prop} {k0 kt dOff : Nat} {disp : Int32}
    (hwo : Pair w o) (henv : EnvOk prof.feat env s) (hq : q + 40 ≤ env.stack.len)
    (hctx : rd64 s.proc.mm.mem (Addr.add env.stack.base (q + 24)) = env.ctx)
    (hm : GuestMapped ver prof.feat env HL m s policy)
    (hd_sext : disp.toBitVec.signExtend 64 = BitVec.ofNat 64 dOff)
    (hd_in : dOff = 0x118 ∨ dOff = 0x11A)
    (hg_len : (k0 + 21) + (Trjitt.Emit.X64Encoder.movzx16rm rax rax disp).length = k0 + 28)
    (hkt : Addr.canonical prof.feat.la57 (Addr.add e kt) = true)
    (W : TryWayCode (fun k bs => CodeK prof.feat ⟨s, FastW env (q + 8), env.stack⟩ (Addr.add e k) bs)
      wr span w o k0 disp kt)
    {cx ax : BitVec 64}
    (h : Run ⟨s, FastW env (q + 8), env.stack⟩ s1 ⟨Addr.add e k0, tryRegs env s w o q cx ax va.toBitVec,
      mem, s.cpu.vec, cf, zf⟩ q [s.cpu.gpr.get o]) :
    ExecReach prof s1 (fun t =>
      (∃ i cx' cf' zf', i < HL.count ∧ (HL.ext i).vmAddr.toNat ≤ va.toNat ∧
        va.toNat - (HL.ext i).vmAddr.toNat + span.toNat ≤ (HL.ext i).len.toNat ∧
        (wr = true → (HL.ext i).flags &&& 3 = 1) ∧
        Run ⟨s, FastW env (q + 8), env.stack⟩ t ⟨Addr.add e (k0 + (if wr then 83 else 72)),
          tryRegs env s w o q cx' (Addr.add HL.extPtr (32 * i)) va.toBitVec, mem, s.cpu.vec, cf', zf'⟩
          q [s.cpu.gpr.get o]) ∨
      ∃ cx' ax' cf' zf', Run ⟨s, FastW env (q + 8), env.stack⟩ t ⟨Addr.add e kt,
        tryRegs env s w o q cx' ax' va.toBitVec, mem, s.cpu.vec, cf', zf'⟩ q [s.cpu.gpr.get o]) := by
  rcases hwo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · try_way_steps rdx rcx
  · try_way_steps rcx rdx

/-- **The 2-way block.** Entered at the miss label, it returns the window's pointer or falls through. -/
theorem try_run {policy : HostLayout → GuestMem → Prop} (hwo : Pair w o) (henv : EnvOk prof.feat env s) (hq : q + 40 ≤ env.stack.len)
    (hctx : rd64 s.proc.mm.mem (Addr.add env.stack.base (q + 24)) = env.ctx)
    (hret : Addr.canonical prof.feat.la57 (rd64 s.proc.mm.mem (Addr.add env.stack.base (q + 8))) = true)
    (hm : GuestMapped ver prof.feat env HL m s policy) (hend : Addr.canonical prof.feat.la57 (Addr.add e (tryEnd wr)) = true)
    (C : TryCode (fun k bs => CodeK prof.feat ⟨s, FastW env (q + 8), env.stack⟩ (Addr.add e k) bs) wr span w o)
    {cx ax : BitVec 64}
    (h : Run ⟨s, FastW env (q + 8), env.stack⟩ s1 ⟨Addr.add e 0, tryRegs env s w o q cx ax va.toBitVec, mem, s.cpu.vec,
      cf, zf⟩ q [s.cpu.gpr.get o]) :
    ExecReach prof s1 (fun t => TryHit env HL m s w o q wr span va mem t ∨ TryMiss env s w o e q wr va mem t) := by
  have hway1 : Addr.canonical prof.feat.la57 (Addr.add e (tryWay1 wr)) = true :=
    C.way1.ctx0.canon (by rcases hwo with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide +kernel)
  refine ExecReach.trans (try_way_run hwo henv hq hctx hm sext_i32_0x118 (.inl rfl)
    (by decide +kernel) hway1 C.way0 h) ?_
  rintro s2 (⟨i, cx', cf', zf', hi, hle, hb, hfl, hhit0⟩ | ⟨cx', ax', cf', zf', hmiss0⟩)
  · have ht0 : 0 + (if wr then 83 else 72) = tryTail wr := by cases wr <;> rfl
    rw [ht0] at hhit0
    exact (try_ret0 hwo henv hq hret hm C hi hle hb hfl hhit0).mono fun _ h => Or.inl h
  · refine ExecReach.trans (try_way_run hwo henv hq hctx hm sext_i32_0x11A (.inr rfl)
      (by cases wr <;> decide +kernel) hend C.way1 hmiss0) ?_
    rintro s3 (⟨i, cx'', cf'', zf'', hi, hle, hb, hfl, hhit1⟩ | ⟨cx'', ax'', cf'', zf'', hmiss1⟩)
    · have ht1 : tryWay1 wr + (if wr then 83 else 72) = tryTail1 wr := by cases wr <;> rfl
      rw [ht1] at hhit1
      exact (try_ret1 hwo henv hq hctx hret hm C hi hle hb hfl hhit1).mono fun _ h => Or.inl h
    · exact ExecReach.refl (Or.inr ⟨_, _, _, _, hmiss1⟩)

end Run

#trjitt_verify_axioms tryCode_of_items
#trjitt_verify_axioms try_run

end Trjitt.Backend.X64StoreFault
