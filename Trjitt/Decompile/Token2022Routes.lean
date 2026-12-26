import Trjitt.Decompile.Token2022Cert

namespace Trjitt.Decompile.Token2022FullSpec
open Sbpf Layout Sym Token Token2022 Token2022Static SvmSyscalls

inductive Route where
  | insufficient | decimals | wrongMint | frozen | self | guard | memo | fee | hook
  deriving BEq, Repr, DecidableEq, Inhabited

structure Shape where
  sl : Nat
  ml : Nat
  dl : Nat
  deriving Repr

def shape : Route → Shape
  | .guard => ⟨171,82,165⟩
  | .memo => ⟨165,82,171⟩
  | .self => ⟨165,82,0⟩
  | .fee => ⟨178,278,182⟩
  | .hook => ⟨171,234,171⟩
  | _ => ⟨165,82,165⟩

def offsets (r : Route) : Fields :=
  let a := shape r
  let mint := after first a.sl
  let dest := after mint a.ml
  let auth := if r == .self then dest + 8 else after dest a.dl
  ⟨mint, dest, auth, after auth 0 + 8⟩

def known (r : Route) : List (Nat × UInt8) :=
  let f := offsets r
  let a := shape r
  let header (h l : Nat) := (h, (255 : UInt8)) :: u64Known (lengthField h) l.toUInt64
  let tag (h : Nat) (ty len : UInt16) := u16Known h ty ++ u16Known (h+2) len
  let s := data first + 166
  let d := data f.dest + 166
  let m := data f.mint + 166
  u64Known 0 4 ++ header first a.sl ++ header f.mint a.ml ++
  (if r == .self then [(f.dest,0)] else header f.dest a.dl) ++
  header f.auth 0 ++ u64Known (f.ix - 8) 10 ++ [(f.ix,12)] ++
  (if a.sl > 165 then [(s-1,2)] else []) ++
  (if a.dl > 165 then [(d-1,2)] else []) ++
  (if a.ml > 82 then (List.range 83).map (fun i => (data f.mint+82+i,0)) ++ [(m-1,1)] else []) ++
  match r with
  | .guard => tag s 11 1
  | .memo => tag d 8 1
  | .hook => tag m 14 64 ++ tag s 15 1 ++ tag d 15 1
  | .fee => tag s 2 8 ++ tag m 1 108 ++ tag d 7 0 ++ tag (d+4) 2 8
  | _ => []

/-- Additional relocated instruction runs and error log literals. -/
def extra : Code :=
  [(46364,
    #[some (.ja (46))]),
   (46383,
    #[some (.jcc64Imm .ne 3 (8) 9999), some (.alu64Imm .and 2 (1)),
      some (.jcc64Imm .eq 2 (9) 0)]),
   (63876,
    #[some (.alu64Imm .mov 6 (0)), some (.alu64Imm .mov 2 (1)),
      some (.alu64Imm .mov 1 (1)), some (.ldx .b8 3 10 (-192)),
      some (.jcc64Reg .ge 9 3 (97)), some (.ldx .b8 4 10 (-184)),
      some (.jcc64Reg .ge 0 4 (98)), some (.jcc64Reg .ne 0 4 (99)),
      some (.alu64Imm .and 1 (1)), some (.jcc64Imm .eq 1 (100) 0),
      some (.alu64Imm .mov 8 (0)), some (.ja (552))]),
   (63888,
    #[some (.alu64Reg .mov 5 (3)), some (.alu64Reg .mov 0 (5)),
      some (.alu64Imm .rsh 0 (1)), some (.alu64Reg .mov 6 (5)),
      some (.alu64Reg .or 5 (0)), some (.alu64Reg .mov 0 (5)),
      some (.alu64Imm .rsh 0 (2)), some (.alu64Reg .or 5 (0)),
      some (.alu64Reg .mov 0 (5)), some (.alu64Imm .rsh 0 (4)),
      some (.alu64Reg .or 5 (0)), some (.alu64Reg .mov 0 (5)),
      some (.alu64Imm .rsh 0 (8)), some (.alu64Reg .or 5 (0)),
      some (.alu64Reg .mov 0 (5)), some (.alu64Imm .rsh 0 (16)),
      some (.alu64Reg .or 5 (0)), some (.alu64Reg .mov 0 (5)),
      some (.alu64Imm .rsh 0 (32)), some (.alu64Reg .or 5 (0)),
      some (.alu64Imm .xor 5 (-1)), some (.alu64Reg .mov 0 (5)),
      some (.alu64Imm .rsh 0 (1)), some (.alu64Reg .and 0 (4)),
      some (.alu64Reg .sub 5 (0)), some (.alu64Reg .mov 8 (5)),
      some (.alu64Reg .and 8 (1)), some (.alu64Imm .rsh 5 (2)),
      some (.alu64Reg .and 5 (1)), some (.alu64Reg .add 8 (5)),
      some (.alu64Reg .mov 5 (8)), some (.alu64Imm .rsh 5 (4)),
      some (.alu64Reg .add 8 (5)), some (.alu64Reg .and 8 (7)),
      some (.alu64Reg .mul 8 (2)), some (.alu64Imm .rsh 8 (56)),
      some (.ldx .b8 5 10 (-184)), some (.jcc64Imm .ne 5 (-87) 0)]),
   (63978,
    #[some (.alu64Imm .mov 1 (0)), some (.ldx .b8 4 10 (-184)),
      some (.jcc64Reg .lt 0 4 (-98)), some (.alu64Imm .mov 2 (0)),
      some (.jcc64Reg .eq 0 4 (-99)), some (.alu64Reg .mov 1 (2)),
      some (.alu64Imm .and 1 (1)), some (.jcc64Imm .ne 1 (-100) 0),
      some (.alu64Reg .sub 0 (4)), some (.alu64Imm .mov 8 (0)),
      some (.alu64Imm .mov 6 (1)), some (.alu64Imm .mov 1 (1)),
      some (.jcc64Reg .lt 9 3 (1)), some (.alu64Imm .mov 1 (0)),
      some (.alu64Reg .sub 0 (1)), some (.alu64Reg .sub 9 (3)),
      some (.ja (445)), some (.alu64Reg .mov 1 (5)),
      some (.alu64Imm .lsh 1 (32)), some (.alu64Imm .rsh 1 (32)),
      some (.stx .b8 10 1 (-240)), some (.jcc64Imm .le 1 (34) 95),
      some (.ldx .b8 4 10 (-192)), some (.alu64Reg .mov 1 (4)),
      some (.alu64Imm .lsh 1 (32)), some (.alu64Imm .rsh 1 (32)),
      some (.alu64Reg .mov 2 (0)), some (.alu64Reg .div 2 (1)),
      some (.alu64Reg .mov 3 (2)), some (.alu64Reg .mul 3 (4)),
      some (.alu64Reg .sub 0 (3)), some (.alu64Imm .lsh 0 (32)),
      some (.alu64Reg .mov 5 (9)), some (.alu64Imm .rsh 5 (32)),
      some (.alu64Reg .or 0 (5)), some (.alu64Reg .div 0 (1)),
      some (.alu64Reg .mov 3 (0)), some (.alu64Reg .mul 3 (4)),
      some (.alu64Reg .sub 5 (3)), some (.alu64Reg .mov 8 (0)),
      some (.alu64Imm .rsh 8 (32)), some (.alu64Reg .or 8 (2)),
      some (.alu64Imm .lsh 9 (32)), some (.alu64Imm .rsh 9 (32)),
      some (.alu64Imm .lsh 5 (32)), some (.alu64Reg .or 5 (9)),
      some (.alu64Reg .mov 9 (5)), some (.alu64Imm .lsh 0 (32)),
      some (.alu64Reg .mov 2 (9)), some (.alu64Reg .div 2 (1)),
      some (.alu64Reg .or 0 (2)), some (.alu64Reg .mul 2 (1)),
      some (.alu64Reg .sub 9 (2)), some (.alu64Reg .mov 6 (0)),
      some (.alu64Imm .mov 0 (0)), some (.ja (406))]),
   (64440,
    #[some (Insn.stx (MemWidth.b8) 7 9 16), some (Insn.stx (MemWidth.b8) 7 6 0),
      some (Insn.stx (MemWidth.b8) 7 0 24), some (Insn.stx (MemWidth.b8) 7 8 8), some (Insn.exit)]),
   (63926,
    #[some (Insn.ldx (MemWidth.b8) 5 10 (-192)), some (Insn.alu64Reg (AluOp.mov) 0 5),
      some (Insn.alu64Imm (AluOp.rsh) 0 1), some (Insn.alu64Reg (AluOp.or) 5 0),
      some (Insn.alu64Reg (AluOp.mov) 0 5), some (Insn.alu64Imm (AluOp.rsh) 0 2),
      some (Insn.alu64Reg (AluOp.or) 5 0), some (Insn.alu64Reg (AluOp.mov) 0 5),
      some (Insn.alu64Imm (AluOp.rsh) 0 4), some (Insn.alu64Reg (AluOp.or) 5 0),
      some (Insn.alu64Reg (AluOp.mov) 0 5), some (Insn.alu64Imm (AluOp.rsh) 0 8),
      some (Insn.alu64Reg (AluOp.or) 5 0), some (Insn.alu64Reg (AluOp.mov) 0 5),
      some (Insn.alu64Imm (AluOp.rsh) 0 16), some (Insn.alu64Reg (AluOp.or) 5 0),
      some (Insn.alu64Reg (AluOp.mov) 0 5), some (Insn.alu64Imm (AluOp.rsh) 0 32),
      some (Insn.alu64Reg (AluOp.or) 5 0), some (Insn.alu64Imm (AluOp.xor) 5 (-1)),
      some (Insn.alu64Reg (AluOp.mov) 0 5), some (Insn.alu64Imm (AluOp.rsh) 0 1),
      some (Insn.alu64Reg (AluOp.and) 0 4), some (Insn.alu64Reg (AluOp.sub) 5 0),
      some (Insn.alu64Reg (AluOp.mov) 4 5), some (Insn.alu64Imm (AluOp.rsh) 4 2),
      some (Insn.alu64Reg (AluOp.and) 5 1), some (Insn.alu64Reg (AluOp.and) 4 1),
      some (Insn.alu64Reg (AluOp.add) 5 4), some (Insn.alu64Reg (AluOp.mov) 3 5),
      some (Insn.alu64Imm (AluOp.rsh) 3 4), some (Insn.alu64Reg (AluOp.add) 5 3),
      some (Insn.alu64Reg (AluOp.and) 5 7), some (Insn.alu64Reg (AluOp.mul) 5 2),
      some (Insn.alu64Imm (AluOp.rsh) 5 56), some (Insn.alu64Imm (AluOp.add) 5 64),
      some (Insn.alu64Reg (AluOp.mov) 0 6), some (Insn.ldx (MemWidth.b8) 7 10 (-200)),
      some (Insn.jcc64Reg (JmpCond.le) 5 8 (-89)), some (Insn.alu64Reg (AluOp.mov) 1 8),
      some (Insn.alu64Imm (AluOp.lsh) 1 32), some (Insn.alu64Imm (AluOp.rsh) 1 32),
      some (Insn.jcc64Imm (JmpCond.le) 1 26 63), some (Insn.alu64Reg (AluOp.mov) 6 9),
      some (Insn.ldx (MemWidth.b8) 2 10 (-192)), some (Insn.alu64Reg (AluOp.div) 6 2),
      some (Insn.alu64Reg (AluOp.mov) 1 6), some (Insn.alu64Reg (AluOp.mul) 1 2),
      some (Insn.alu64Reg (AluOp.sub) 9 1), some (Insn.alu64Imm (AluOp.mov) 8 0),
      some (Insn.alu64Imm (AluOp.mov) 0 0), some (Insn.ja 462)]),
   (63778,
    #[some (Insn.alu64Reg (AluOp.mov) 6 1), some (Insn.alu64Reg (AluOp.mov) 1 10),
      some (Insn.alu64Imm (AluOp.add) 1 (-32)), some (Insn.callImm 63787),
      some (Insn.ldx (MemWidth.b8) 1 10 (-32)), some (Insn.ldx (MemWidth.b8) 2 10 (-24)),
      some (Insn.stx (MemWidth.b8) 6 2 8), some (Insn.stx (MemWidth.b8) 6 1 0), some (Insn.exit),
      some (Insn.stx (MemWidth.b8) 10 5 (-184)), some (Insn.stx (MemWidth.b8) 10 4 (-192)),
      some (Insn.alu64Reg (AluOp.mov) 9 2), some (Insn.stx (MemWidth.b8) 10 1 (-200)),
      some (Insn.lddw 4 6148914691236517205), none, some (Insn.lddw 1 3689348814741910323), none,
      some (Insn.lddw 7 1085102592571150095), none, some (Insn.lddw 2 72340172838076673), none,
      some (Insn.jcc64Imm (JmpCond.ne) 3 88 0), some (Insn.alu64Reg (AluOp.mov) 6 3),
      some (Insn.alu64Reg (AluOp.mov) 0 9), some (Insn.alu64Imm (AluOp.rsh) 0 1),
      some (Insn.alu64Reg (AluOp.mov) 5 9), some (Insn.alu64Reg (AluOp.or) 5 0),
      some (Insn.alu64Reg (AluOp.mov) 0 5), some (Insn.alu64Imm (AluOp.rsh) 0 2),
      some (Insn.alu64Reg (AluOp.or) 5 0), some (Insn.alu64Reg (AluOp.mov) 0 5),
      some (Insn.alu64Imm (AluOp.rsh) 0 4), some (Insn.alu64Reg (AluOp.or) 5 0),
      some (Insn.alu64Reg (AluOp.mov) 0 5), some (Insn.alu64Imm (AluOp.rsh) 0 8),
      some (Insn.alu64Reg (AluOp.or) 5 0), some (Insn.alu64Reg (AluOp.mov) 0 5),
      some (Insn.alu64Imm (AluOp.rsh) 0 16), some (Insn.alu64Reg (AluOp.or) 5 0),
      some (Insn.alu64Reg (AluOp.mov) 0 5), some (Insn.alu64Imm (AluOp.rsh) 0 32),
      some (Insn.alu64Reg (AluOp.or) 5 0), some (Insn.alu64Imm (AluOp.xor) 5 (-1)),
      some (Insn.alu64Reg (AluOp.mov) 0 5), some (Insn.alu64Imm (AluOp.rsh) 0 1),
      some (Insn.alu64Reg (AluOp.and) 0 4), some (Insn.alu64Reg (AluOp.sub) 5 0),
      some (Insn.alu64Reg (AluOp.mov) 8 5), some (Insn.alu64Reg (AluOp.and) 8 1),
      some (Insn.alu64Imm (AluOp.rsh) 5 2), some (Insn.alu64Reg (AluOp.and) 5 1),
      some (Insn.alu64Reg (AluOp.add) 8 5), some (Insn.alu64Reg (AluOp.mov) 5 8),
      some (Insn.alu64Imm (AluOp.rsh) 5 4), some (Insn.alu64Reg (AluOp.add) 8 5),
      some (Insn.alu64Reg (AluOp.and) 8 7), some (Insn.alu64Reg (AluOp.mul) 8 2),
      some (Insn.alu64Imm (AluOp.rsh) 8 56), some (Insn.alu64Imm (AluOp.add) 8 64),
      some (Insn.ldx (MemWidth.b8) 5 10 (-184)), some (Insn.jcc64Imm (JmpCond.eq) 5 87 0)]),
   (52657, #[some (Insn.callSyscall 2914578376), some (Insn.exit)]),
   (46387,
    #[some (Insn.alu64Imm (AluOp.mov) 1 0), some (Insn.ldx (MemWidth.b8) 4 10 (-16)),
      some (Insn.jcc64Imm (JmpCond.gt) 4 (-7) (-10000)), some (Insn.alu64Imm (AluOp.mov) 2 0),
      some (Insn.jcc64Imm (JmpCond.eq) 3 (-8) 9999), some (Insn.alu64Reg (AluOp.mov) 2 1),
      some (Insn.alu64Imm (AluOp.and) 2 1), some (Insn.jcc64Imm (JmpCond.ne) 2 16 0),
      some (Insn.alu64Reg (AluOp.mov) 2 4), some (Insn.alu64Imm (AluOp.add) 2 9999),
      some (Insn.alu64Imm (AluOp.mov) 8 1), some (Insn.alu64Imm (AluOp.mov) 1 1),
      some (Insn.jcc64Reg (JmpCond.lt) 2 4 1), some (Insn.alu64Imm (AluOp.mov) 1 0),
      some (Insn.alu64Reg (AluOp.add) 3 1), some (Insn.alu64Reg (AluOp.mov) 1 10),
      some (Insn.alu64Imm (AluOp.add) 1 (-32)), some (Insn.alu64Imm (AluOp.mov) 4 10000),
      some (Insn.alu64Imm (AluOp.mov) 5 0), some (Insn.callImm 63778),
      some (Insn.ldx (MemWidth.b8) 1 7 8), some (Insn.ldx (MemWidth.b8) 2 10 (-32)),
      some (Insn.jcc64Reg (JmpCond.lt) 1 2 1), some (Insn.alu64Reg (AluOp.mov) 1 2),
      some (Insn.stx (MemWidth.b8) 6 1 8), some (Insn.stx (MemWidth.b8) 6 8 0), some (Insn.exit)]),
   (46369,
    #[some (Insn.ldx (MemWidth.b2) 2 7 16), some (Insn.jcc64Imm (JmpCond.eq) 2 40 0),
      some (Insn.alu64Reg (AluOp.mov) 1 10), some (Insn.alu64Imm (AluOp.add) 1 (-16)),
      some (Insn.alu64Imm (AluOp.mov) 8 0), some (Insn.alu64Imm (AluOp.mov) 3 0),
      some (Insn.alu64Imm (AluOp.mov) 5 0), some (Insn.callImm 66264),
      some (Insn.alu64Imm (AluOp.mov) 2 1), some (Insn.ldx (MemWidth.b8) 3 10 (-8)),
      some (Insn.alu64Imm (AluOp.mov) 1 1), some (Insn.jcc64Imm (JmpCond.le) 3 6 9999)]),
   (46356,
    #[some (Insn.alu64Reg (AluOp.mov) 7 2), some (Insn.alu64Reg (AluOp.mov) 6 1),
      some (Insn.ldx (MemWidth.b8) 1 7 90), some (Insn.jcc64Reg (JmpCond.lt) 3 1 5),
      some (Insn.alu64Imm (AluOp.add) 7 90), some (Insn.alu64Imm (AluOp.mov) 8 1),
      some (Insn.alu64Imm (AluOp.mov) 1 0), some (Insn.jcc64Imm (JmpCond.ne) 4 5 0)]),
   (45164,
    #[some (Insn.alu64Reg (AluOp.mov) 0 1), some (Insn.alu64Imm (AluOp.lsh) 0 32),
      some (Insn.alu64Imm (AluOp.rsh) 0 32), some (Insn.alu64Imm (AluOp.mov) 1 1),
      some (Insn.jcc64Imm (JmpCond.gt) 0 1 68), some (Insn.alu64Imm (AluOp.mov) 1 26),
      some (Insn.jcc64Imm (JmpCond.lt) 0 1 69), some (Insn.alu64Imm (AluOp.mov) 0 69),
      some (Insn.alu64Imm (AluOp.lsh) 0 32), some (Insn.alu64Reg (AluOp.or) 0 1), some (Insn.exit),
      some (Insn.ldx (MemWidth.b4) 2 2 0), some (Insn.alu64Imm (AluOp.lsh) 2 3),
      some (Insn.lddw 3 4295515408), none, some (Insn.alu64Reg (AluOp.add) 3 2),
      some (Insn.ldx (MemWidth.b8) 3 3 0), some (Insn.stx (MemWidth.b8) 1 3 8),
      some (Insn.lddw 3 4295539720), none, some (Insn.alu64Reg (AluOp.add) 3 2),
      some (Insn.ldx (MemWidth.b8) 2 3 0), some (Insn.stx (MemWidth.b8) 1 2 0), some (Insn.exit)]),
   (42382,
    #[some (Insn.alu64Reg (AluOp.mov) 5 3), some (Insn.jcc64Reg (JmpCond.le) 9 1 129),
      some (Insn.alu64Imm (AluOp.mul) 1 48), some (Insn.ldx (MemWidth.b8) 2 10 (-104)),
      some (Insn.alu64Reg (AluOp.add) 2 1), some (Insn.ldx (MemWidth.b8) 1 2 8),
      some (Insn.stx (MemWidth.b8) 10 1 (-112)), some (Insn.ldx (MemWidth.b8) 1 1 0),
      some (Insn.alu64Imm (AluOp.add) 1 1), some (Insn.alu64Imm (AluOp.mov) 3 1),
      some (Insn.jcc64Imm (JmpCond.eq) 1 1 0), some (Insn.alu64Imm (AluOp.mov) 3 0),
      some (Insn.ldx (MemWidth.b8) 6 2 0), some (Insn.ldx (MemWidth.b8) 4 10 (-112)),
      some (Insn.stx (MemWidth.b8) 4 1 0), some (Insn.jcc64Imm (JmpCond.eq) 3 114 1),
      some (Insn.ldx (MemWidth.b8) 7 2 16), some (Insn.ldx (MemWidth.b8) 1 7 0),
      some (Insn.alu64Imm (AluOp.add) 1 1), some (Insn.alu64Imm (AluOp.mov) 3 1),
      some (Insn.jcc64Imm (JmpCond.eq) 1 1 0), some (Insn.alu64Imm (AluOp.mov) 3 0),
      some (Insn.stx (MemWidth.b8) 7 1 0), some (Insn.jcc64Imm (JmpCond.eq) 3 106 1),
      some (Insn.ldx (MemWidth.b1) 1 2 42), some (Insn.stx (MemWidth.b8) 10 1 (-144)),
      some (Insn.ldx (MemWidth.b1) 1 2 41), some (Insn.stx (MemWidth.b8) 10 1 (-136)),
      some (Insn.ldx (MemWidth.b1) 1 2 40), some (Insn.stx (MemWidth.b8) 10 1 (-128)),
      some (Insn.ldx (MemWidth.b8) 4 2 32), some (Insn.ldx (MemWidth.b8) 2 2 24),
      some (Insn.ldx (MemWidth.b8) 1 10 (-80)), some (Insn.alu64Reg (AluOp.mov) 3 5),
      some (Insn.jcc64Reg (JmpCond.ne) 9 1 (-65))]),
   (42352,
    #[some (Insn.alu64Imm (AluOp.add) 0 8), some (Insn.ldx (MemWidth.b8) 1 10 (-104)),
      some (Insn.alu64Reg (AluOp.add) 1 8), some (Insn.ldx (MemWidth.b8) 5 10 (-144)),
      some (Insn.stx (MemWidth.b1) 1 5 42), some (Insn.ldx (MemWidth.b8) 5 10 (-136)),
      some (Insn.stx (MemWidth.b1) 1 5 41), some (Insn.ldx (MemWidth.b8) 5 10 (-128)),
      some (Insn.stx (MemWidth.b1) 1 5 40), some (Insn.stx (MemWidth.b8) 1 4 32),
      some (Insn.stx (MemWidth.b8) 1 2 24), some (Insn.stx (MemWidth.b8) 1 7 16),
      some (Insn.ldx (MemWidth.b8) 2 10 (-112)), some (Insn.stx (MemWidth.b8) 1 2 8),
      some (Insn.stx (MemWidth.b8) 1 6 0), some (Insn.ldx (MemWidth.b4) 2 10 (-5)),
      some (Insn.stx (MemWidth.b4) 1 2 43), some (Insn.ldx (MemWidth.b1) 2 10 (-1)),
      some (Insn.stx (MemWidth.b1) 1 2 47), some (Insn.alu64Reg (AluOp.mov) 1 9),
      some (Insn.alu64Imm (AluOp.add) 1 1), some (Insn.stx (MemWidth.b8) 10 1 (-64)),
      some (Insn.ldx (MemWidth.b8) 7 10 (-152)), some (Insn.alu64Imm (AluOp.add) 9 1),
      some (Insn.alu64Imm (AluOp.add) 8 48), some (Insn.jcc64Reg (JmpCond.ge) 9 3 119)]),
   (42170,
    #[some (Insn.ldx (MemWidth.b8) 1 10 (-8)), some (Insn.stx (MemWidth.b8) 6 1 40),
      some (Insn.ldx (MemWidth.b8) 1 10 (-16)), some (Insn.stx (MemWidth.b8) 6 1 32),
      some (Insn.ldx (MemWidth.b8) 1 10 (-24)), some (Insn.stx (MemWidth.b8) 6 1 24),
      some (Insn.ldx (MemWidth.b8) 1 10 (-32)), some (Insn.stx (MemWidth.b8) 6 1 16),
      some (Insn.ldx (MemWidth.b8) 1 10 (-40)), some (Insn.stx (MemWidth.b8) 6 1 8),
      some (Insn.alu64Imm (AluOp.mov) 1 0), some (Insn.stx (MemWidth.b4) 6 1 0), some (Insn.exit)]),
   (42157,
    #[some (Insn.alu64Reg (AluOp.mov) 6 1), some (Insn.stImm (MemWidth.b8) 10 (-8) 0),
      some (Insn.stImm (MemWidth.b8) 10 (-16) 0), some (Insn.stImm (MemWidth.b8) 10 (-24) 0),
      some (Insn.stImm (MemWidth.b8) 10 (-32) 0), some (Insn.stImm (MemWidth.b8) 10 (-40) 0),
      some (Insn.alu64Reg (AluOp.mov) 1 10), some (Insn.alu64Imm (AluOp.add) 1 (-40)),
      some (Insn.callSyscall 3580583913), some (Insn.jcc64Imm (JmpCond.eq) 0 3 0)]),
   (39756,
    #[some (Insn.callSyscall 544561597), some (Insn.alu64Imm (AluOp.lsh) 8 32),
      some (Insn.alu64Imm (AluOp.rsh) 8 32), some (Insn.jcc64Imm (JmpCond.eq) 8 3 0),
      some (Insn.alu64Reg (AluOp.mov) 9 8), some (Insn.jcc64Imm (JmpCond.ne) 6 (-331) 0)]),
   (39633,
    #[some (Insn.alu64Reg (AluOp.mov) 1 8), some (Insn.callImm 45164),
      some (Insn.alu64Reg (AluOp.mov) 1 0), some (Insn.alu64Imm (AluOp.lsh) 1 32),
      some (Insn.alu64Imm (AluOp.rsh) 1 32), some (Insn.jcc64Imm (JmpCond.ne) 1 114 26),
      some (Insn.alu64Imm (AluOp.rsh) 0 32), some (Insn.stx (MemWidth.b4) 10 0 (-48)),
      some (Insn.alu64Reg (AluOp.mov) 1 10), some (Insn.alu64Imm (AluOp.add) 1 (-80)),
      some (Insn.alu64Reg (AluOp.mov) 2 10), some (Insn.alu64Imm (AluOp.add) 2 (-48)),
      some (Insn.callImm 45175), some (Insn.ldx (MemWidth.b8) 2 10 (-72)),
      some (Insn.ldx (MemWidth.b8) 1 10 (-80)), some (Insn.ja 107)]),
   (39530, #[some (Insn.jcc64Imm (JmpCond.sgt) 1 41 2), some (Insn.jcc64Imm (JmpCond.eq) 1 101 0)]),
   (39452, #[some (Insn.jcc64Imm (JmpCond.sgt) 1 12 12), some (Insn.jcc64Imm (JmpCond.sle) 1 76 5)]),
   (31912,
    #[some (Insn.ldx (MemWidth.b8) 2 10 (-520)), some (Insn.ldx (MemWidth.b8) 1 2 16),
      some (Insn.alu64Imm (AluOp.add) 1 1), some (Insn.stx (MemWidth.b8) 2 1 16),
      some (Insn.ja (-436)), some (Insn.stx (MemWidth.b8) 1 2 0)]),
   (31875,
    #[some (Insn.ldx (MemWidth.b8) 3 10 (-256)), some (Insn.alu64Reg (AluOp.mov) 1 10),
      some (Insn.alu64Imm (AluOp.add) 1 (-424)), some (Insn.ldx (MemWidth.b8) 2 10 (-552)),
      some (Insn.ldx (MemWidth.b8) 4 10 (-560)), some (Insn.callImm 46356),
      some (Insn.ldx (MemWidth.b8) 1 10 (-424)), some (Insn.alu64Imm (AluOp.and) 1 1),
      some (Insn.jcc64Imm (JmpCond.eq) 1 3 0), some (Insn.ldx (MemWidth.b8) 1 10 (-416)),
      some (Insn.stx (MemWidth.b8) 10 1 (-632)), some (Insn.ja (-468))]),
   (31822,
    #[some (Insn.alu64Imm (AluOp.mov) 7 26), some (Insn.ja (-343)),
      some (Insn.alu64Imm (AluOp.mov) 7 0), some (Insn.alu64Imm (AluOp.mov) 9 18),
      some (Insn.ldx (MemWidth.b8) 2 10 (-640)), some (Insn.ldx (MemWidth.b8) 1 2 16),
      some (Insn.alu64Imm (AluOp.add) 1 (-1)), some (Insn.ja 85),
      some (Insn.ldx (MemWidth.b8) 1 10 (-120)), some (Insn.stx (MemWidth.b8) 10 1 (-552)),
      some (Insn.alu64Reg (AluOp.mov) 1 10), some (Insn.alu64Imm (AluOp.add) 1 (-280)),
      some (Insn.callImm 42157), some (Insn.ldx (MemWidth.b4) 1 10 (-280)),
      some (Insn.jcc64Imm (JmpCond.eq) 1 38 0)]),
   (31798,
    #[some (Insn.alu64Reg (AluOp.mov) 1 10), some (Insn.alu64Imm (AluOp.add) 1 (-280)),
      some (Insn.ldx (MemWidth.b8) 2 10 (-584)), some (Insn.ldx (MemWidth.b8) 3 10 (-640)),
      some (Insn.callImm 6432), some (Insn.alu64Imm (AluOp.mov) 3 13),
      some (Insn.ldx (MemWidth.b4) 1 10 (-280)), some (Insn.jcc64Imm (JmpCond.ne) 1 11 0),
      some (Insn.ldx (MemWidth.b8) 1 10 (-272)), some (Insn.ldx (MemWidth.b8) 3 1 0),
      some (Insn.alu64Reg (AluOp.mov) 2 3), some (Insn.ldx (MemWidth.b8) 4 10 (-632)),
      some (Insn.alu64Reg (AluOp.add) 2 4), some (Insn.alu64Imm (AluOp.mov) 4 1),
      some (Insn.jcc64Reg (JmpCond.lt) 2 3 1), some (Insn.alu64Imm (AluOp.mov) 4 0),
      some (Insn.alu64Imm (AluOp.mov) 3 14), some (Insn.alu64Imm (AluOp.and) 4 1),
      some (Insn.jcc64Imm (JmpCond.eq) 4 100 0)]),
   (31756,
    #[some (Insn.ldx (MemWidth.b8) 1 10 (-272)), some (Insn.ldx (MemWidth.b1) 1 1 0),
      some (Insn.jcc64Imm (JmpCond.eq) 1 6 0), some (Insn.alu64Reg (AluOp.mov) 1 10),
      some (Insn.alu64Imm (AluOp.add) 1 (-456)), some (Insn.callImm 20555),
      some (Insn.alu64Imm (AluOp.mov) 9 36), some (Insn.ldx (MemWidth.b4) 7 10 (-456)),
      some (Insn.jcc64Imm (JmpCond.ne) 7 147 26)]),
   (31675,
    #[some (Insn.alu64Reg (AluOp.mov) 1 10), some (Insn.alu64Imm (AluOp.add) 1 (-280)),
      some (Insn.ldx (MemWidth.b8) 2 10 (-624)), some (Insn.ldx (MemWidth.b8) 3 10 (-608)),
      some (Insn.callImm 4286), some (Insn.ldx (MemWidth.b4) 1 10 (-280)),
      some (Insn.jcc64Imm (JmpCond.ne) 1 140 0)]),
   (31515,
    #[some (Insn.ldx (MemWidth.b8) 1 10 (-592)), some (Insn.ldx (MemWidth.b8) 2 1 32),
      some (Insn.ldx (MemWidth.b8) 1 10 (-568)), some (Insn.ldx (MemWidth.b8) 1 1 0),
      some (Insn.ldx (MemWidth.b8) 3 1 0), some (Insn.jcc64Reg (JmpCond.ne) 3 2 20),
      some (Insn.ldx (MemWidth.b8) 2 10 (-592)), some (Insn.ldx (MemWidth.b8) 2 2 40),
      some (Insn.ldx (MemWidth.b8) 3 1 8), some (Insn.jcc64Reg (JmpCond.ne) 3 2 16),
      some (Insn.ldx (MemWidth.b8) 2 10 (-592)), some (Insn.ldx (MemWidth.b8) 2 2 48),
      some (Insn.ldx (MemWidth.b8) 3 1 16), some (Insn.jcc64Reg (JmpCond.ne) 3 2 12),
      some (Insn.ldx (MemWidth.b8) 2 10 (-592)), some (Insn.ldx (MemWidth.b8) 2 2 56),
      some (Insn.ldx (MemWidth.b8) 1 1 24), some (Insn.jcc64Reg (JmpCond.ne) 1 2 8),
      some (Insn.ldx (MemWidth.b8) 1 10 (-272)), some (Insn.ldx (MemWidth.b1) 1 1 0),
      some (Insn.jcc64Imm (JmpCond.eq) 1 5 0), some (Insn.callSyscall 2236820884),
      some (Insn.jcc64Imm (JmpCond.lt) 0 3 2), some (Insn.alu64Imm (AluOp.mov) 9 42),
      some (Insn.alu64Imm (AluOp.mov) 7 0), some (Insn.ja (-60))]),
   (31497,
    #[some (Insn.ldx (MemWidth.b8) 3 1 8), some (Insn.ldx (MemWidth.b8) 4 2 8),
      some (Insn.jcc64Reg (JmpCond.ne) 4 3 7), some (Insn.ldx (MemWidth.b8) 3 1 16),
      some (Insn.ldx (MemWidth.b8) 4 2 16), some (Insn.jcc64Reg (JmpCond.ne) 4 3 4),
      some (Insn.alu64Imm (AluOp.mov) 6 1), some (Insn.ldx (MemWidth.b8) 1 1 24),
      some (Insn.ldx (MemWidth.b8) 2 2 24), some (Insn.jcc64Reg (JmpCond.eq) 2 1 1)]),
   (31481,
    #[some (Insn.ldx (MemWidth.b8) 1 10 (-528)), some (Insn.ldx (MemWidth.b8) 5 10 (-600)),
      some (Insn.ldx (MemWidth.b8) 2 5 16), some (Insn.alu64Imm (AluOp.add) 2 1),
      some (Insn.stx (MemWidth.b8) 5 2 16)]),
   (31340, #[some (Insn.alu64Imm (AluOp.mov) 7 0), some (Insn.ja 141)]),
   (20666,
    #[some (Insn.stx (MemWidth.b4) 6 9 0), some (Insn.stImm (MemWidth.b4) 6 4 36), some (Insn.exit)]),
   (20555,
    #[some (Insn.alu64Reg (AluOp.mov) 6 1), some (Insn.stImm (MemWidth.b8) 10 (-120) 0),
      some (Insn.stImm (MemWidth.b8) 10 (-128) 0), some (Insn.stImm (MemWidth.b8) 10 (-88) 0),
      some (Insn.stImm (MemWidth.b8) 10 (-96) 0), some (Insn.stImm (MemWidth.b8) 10 (-104) 0),
      some (Insn.stImm (MemWidth.b8) 10 (-112) 0), some (Insn.stImm (MemWidth.b1) 10 (-32) 0),
      some (Insn.stImm (MemWidth.b2) 10 (-176) 0), some (Insn.stImm (MemWidth.b8) 10 (-184) 0),
      some (Insn.stImm (MemWidth.b8) 10 (-192) 0), some (Insn.stImm (MemWidth.b8) 10 (-200) 0),
      some (Insn.stImm (MemWidth.b8) 10 (-208) 0), some (Insn.alu64Imm (AluOp.mov) 9 0),
      some (Insn.alu64Reg (AluOp.mov) 2 10), some (Insn.alu64Imm (AluOp.add) 2 (-128)),
      some (Insn.alu64Reg (AluOp.mov) 3 10), some (Insn.alu64Imm (AluOp.add) 3 (-112)),
      some (Insn.alu64Reg (AluOp.mov) 4 10), some (Insn.alu64Imm (AluOp.add) 4 (-32)),
      some (Insn.alu64Reg (AluOp.mov) 5 10), some (Insn.alu64Imm (AluOp.add) 5 (-208)),
      some (Insn.alu64Imm (AluOp.mov) 1 0), some (Insn.callImm 52657),
      some (Insn.jcc64Imm (JmpCond.ne) 0 86 1)]),
   (6463,
    #[some (Insn.stx (MemWidth.b4) 6 1 0), some (Insn.exit), some (Insn.alu64Imm (AluOp.mov) 4 0),
      some (Insn.alu64Imm (AluOp.mov) 3 (-1)), some (Insn.jcc64Imm (JmpCond.ne) 4 (-9) 0),
      some (Insn.alu64Reg (AluOp.mov) 3 1), some (Insn.alu64Imm (AluOp.mov) 4 3),
      some (Insn.jcc64Reg (JmpCond.lt) 8 3 (-10)), some (Insn.alu64Reg (AluOp.sub) 3 2),
      some (Insn.jcc64Imm (JmpCond.ne) 3 4 8), some (Insn.alu64Reg (AluOp.add) 7 2),
      some (Insn.stx (MemWidth.b8) 6 7 8), some (Insn.alu64Imm (AluOp.mov) 1 0),
      some (Insn.ja (-14))]),
   (6443,
    #[some (Insn.ldx (MemWidth.b8) 2 10 (-8)), some (Insn.ldx (MemWidth.b8) 1 10 (-16)),
      some (Insn.jcc64Reg (JmpCond.lt) 2 1 33), some (Insn.jcc64Reg (JmpCond.gt) 2 8 35),
      some (Insn.alu64Reg (AluOp.mov) 3 2), some (Insn.alu64Reg (AluOp.sub) 3 1),
      some (Insn.alu64Imm (AluOp.mov) 4 1), some (Insn.jcc64Imm (JmpCond.ne) 3 10 2),
      some (Insn.alu64Reg (AluOp.mov) 3 7), some (Insn.alu64Reg (AluOp.add) 3 1),
      some (Insn.ldx (MemWidth.b2) 3 3 0), some (Insn.alu64Reg (AluOp.mov) 1 2),
      some (Insn.alu64Reg (AluOp.add) 1 3), some (Insn.jcc64Reg (JmpCond.ge) 1 2 8)]),
   (6432,
    #[some (Insn.alu64Reg (AluOp.mov) 8 3), some (Insn.alu64Reg (AluOp.mov) 7 2),
      some (Insn.alu64Reg (AluOp.mov) 6 1), some (Insn.alu64Reg (AluOp.mov) 1 10),
      some (Insn.alu64Imm (AluOp.add) 1 (-32)), some (Insn.alu64Imm (AluOp.mov) 4 0),
      some (Insn.callImm 3673), some (Insn.ldx (MemWidth.b4) 1 10 (-32)),
      some (Insn.jcc64Imm (JmpCond.ne) 1 2 1)]),
   (4869,
    #[some (Insn.alu64Imm (AluOp.mov) 4 0), some (Insn.alu64Imm (AluOp.mov) 3 (-1)),
      some (Insn.jcc64Imm (JmpCond.ne) 4 (-9) 0), some (Insn.alu64Reg (AluOp.mov) 3 1),
      some (Insn.alu64Imm (AluOp.mov) 4 3), some (Insn.jcc64Reg (JmpCond.lt) 8 3 (-10)),
      some (Insn.alu64Reg (AluOp.sub) 3 2), some (Insn.jcc64Imm (JmpCond.ne) 3 4 108),
      some (Insn.alu64Reg (AluOp.add) 7 2), some (Insn.stx (MemWidth.b8) 6 7 8),
      some (Insn.alu64Imm (AluOp.mov) 1 0), some (Insn.ja (-14))]),
   (4847,
    #[some (Insn.ldx (MemWidth.b8) 2 10 (-8)), some (Insn.ldx (MemWidth.b8) 1 10 (-16)),
      some (Insn.jcc64Reg (JmpCond.lt) 2 1 33), some (Insn.jcc64Reg (JmpCond.gt) 2 8 35),
      some (Insn.alu64Reg (AluOp.mov) 3 2), some (Insn.alu64Reg (AluOp.sub) 3 1),
      some (Insn.alu64Imm (AluOp.mov) 4 1), some (Insn.jcc64Imm (JmpCond.ne) 3 10 2),
      some (Insn.alu64Reg (AluOp.mov) 3 7), some (Insn.alu64Reg (AluOp.add) 3 1),
      some (Insn.ldx (MemWidth.b2) 3 3 0), some (Insn.alu64Reg (AluOp.mov) 1 2),
      some (Insn.alu64Reg (AluOp.add) 1 3), some (Insn.jcc64Reg (JmpCond.ge) 1 2 8)]),
   (4319,
    #[some (Insn.alu64Imm (AluOp.mov) 4 0), some (Insn.alu64Imm (AluOp.mov) 3 (-1)),
      some (Insn.jcc64Imm (JmpCond.ne) 4 (-9) 0), some (Insn.alu64Reg (AluOp.mov) 3 1),
      some (Insn.alu64Imm (AluOp.mov) 4 3), some (Insn.jcc64Reg (JmpCond.lt) 8 3 (-10)),
      some (Insn.alu64Reg (AluOp.sub) 3 2), some (Insn.jcc64Imm (JmpCond.ne) 3 4 1),
      some (Insn.alu64Reg (AluOp.add) 7 2), some (Insn.stx (MemWidth.b8) 6 7 8),
      some (Insn.alu64Imm (AluOp.mov) 1 0), some (Insn.ja (-14))]),
   (4297,
    #[some (Insn.ldx (MemWidth.b8) 2 10 (-8)), some (Insn.ldx (MemWidth.b8) 1 10 (-16)),
      some (Insn.jcc64Reg (JmpCond.lt) 2 1 33), some (Insn.jcc64Reg (JmpCond.gt) 2 8 35),
      some (Insn.alu64Reg (AluOp.mov) 3 2), some (Insn.alu64Reg (AluOp.sub) 3 1),
      some (Insn.alu64Imm (AluOp.mov) 4 1), some (Insn.jcc64Imm (JmpCond.ne) 3 10 2),
      some (Insn.alu64Reg (AluOp.mov) 3 7), some (Insn.alu64Reg (AluOp.add) 3 1),
      some (Insn.ldx (MemWidth.b2) 3 3 0), some (Insn.alu64Reg (AluOp.mov) 1 2),
      some (Insn.alu64Reg (AluOp.add) 1 3), some (Insn.jcc64Reg (JmpCond.ge) 1 2 8)]),
   (4209,
    #[some (Insn.alu64Imm (AluOp.mov) 4 0), some (Insn.alu64Imm (AluOp.mov) 3 (-1)),
      some (Insn.jcc64Imm (JmpCond.ne) 4 (-9) 0), some (Insn.alu64Reg (AluOp.mov) 3 1),
      some (Insn.alu64Imm (AluOp.mov) 4 3), some (Insn.jcc64Reg (JmpCond.lt) 8 3 (-10)),
      some (Insn.alu64Reg (AluOp.sub) 3 2), some (Insn.jcc64Imm (JmpCond.ne) 3 4 1),
      some (Insn.alu64Reg (AluOp.add) 7 2), some (Insn.stx (MemWidth.b8) 6 7 8),
      some (Insn.alu64Imm (AluOp.mov) 1 0), some (Insn.ja (-14))]),
   (4187,
    #[some (Insn.ldx (MemWidth.b8) 2 10 (-8)), some (Insn.ldx (MemWidth.b8) 1 10 (-16)),
      some (Insn.jcc64Reg (JmpCond.lt) 2 1 33), some (Insn.jcc64Reg (JmpCond.gt) 2 8 35),
      some (Insn.alu64Reg (AluOp.mov) 3 2), some (Insn.alu64Reg (AluOp.sub) 3 1),
      some (Insn.alu64Imm (AluOp.mov) 4 1), some (Insn.jcc64Imm (JmpCond.ne) 3 10 2),
      some (Insn.alu64Reg (AluOp.mov) 3 7), some (Insn.alu64Reg (AluOp.add) 3 1),
      some (Insn.ldx (MemWidth.b2) 3 3 0), some (Insn.alu64Reg (AluOp.mov) 1 2),
      some (Insn.alu64Reg (AluOp.add) 1 3), some (Insn.jcc64Reg (JmpCond.ge) 1 2 8)]),
   (3719,
    #[some (Insn.stx (MemWidth.b4) 6 1 0), some (Insn.exit), some (Insn.jcc64Imm (JmpCond.eq) 8 10 0),
      some (Insn.ldx (MemWidth.b8) 1 10 (-8)), some (Insn.stx (MemWidth.b8) 6 1 24),
      some (Insn.ldx (MemWidth.b8) 1 10 (-16)), some (Insn.stx (MemWidth.b8) 6 1 16),
      some (Insn.ldx (MemWidth.b8) 1 10 (-24)), some (Insn.stx (MemWidth.b8) 6 1 8),
      some (Insn.alu64Imm (AluOp.mov) 1 0), some (Insn.ja (-11))]),
   (3712,
    #[some (Insn.alu64Imm (AluOp.mov) 3 0), some (Insn.alu64Imm (AluOp.mov) 2 (-1)),
      some (Insn.jcc64Imm (JmpCond.ne) 3 (-35) 0), some (Insn.alu64Reg (AluOp.mov) 2 1),
      some (Insn.ja (-37))]),
   (3673,
    #[some (Insn.alu64Reg (AluOp.mov) 8 4), some (Insn.alu64Reg (AluOp.mov) 7 3),
      some (Insn.alu64Reg (AluOp.mov) 9 2), some (Insn.alu64Reg (AluOp.mov) 6 1),
      some (Insn.jcc64Imm (JmpCond.eq) 7 39 0), some (Insn.alu64Imm (AluOp.mov) 2 0),
      some (Insn.ja 1), some (Insn.jcc64Reg (JmpCond.ge) 2 7 36),
      some (Insn.alu64Reg (AluOp.mov) 1 10), some (Insn.alu64Imm (AluOp.add) 1 (-24)),
      some (Insn.callImm 46586), some (Insn.ldx (MemWidth.b8) 2 10 (-8)),
      some (Insn.jcc64Reg (JmpCond.lt) 7 2 31), some (Insn.ldx (MemWidth.b8) 3 10 (-16)),
      some (Insn.ldx (MemWidth.b8) 1 10 (-24)), some (Insn.jcc64Reg (JmpCond.lt) 3 1 47),
      some (Insn.jcc64Reg (JmpCond.gt) 3 7 50), some (Insn.alu64Reg (AluOp.mov) 4 3),
      some (Insn.alu64Reg (AluOp.sub) 4 1), some (Insn.jcc64Imm (JmpCond.ne) 4 24 2),
      some (Insn.alu64Reg (AluOp.mov) 4 9), some (Insn.alu64Reg (AluOp.add) 4 1),
      some (Insn.ldx (MemWidth.b2) 1 4 0), some (Insn.jcc64Imm (JmpCond.eq) 1 24 0),
      some (Insn.jcc64Imm (JmpCond.eq) 1 24 2), some (Insn.jcc64Reg (JmpCond.lt) 2 3 46),
      some (Insn.alu64Reg (AluOp.mov) 1 2), some (Insn.alu64Reg (AluOp.sub) 1 3),
      some (Insn.jcc64Imm (JmpCond.ne) 1 28 2), some (Insn.alu64Reg (AluOp.mov) 1 9),
      some (Insn.alu64Reg (AluOp.add) 1 3), some (Insn.ldx (MemWidth.b2) 3 1 0),
      some (Insn.alu64Reg (AluOp.mov) 1 2), some (Insn.alu64Reg (AluOp.add) 1 3),
      some (Insn.alu64Imm (AluOp.mov) 3 1), some (Insn.jcc64Reg (JmpCond.ge) 1 2 3)]),
   (3646,
    #[some (Insn.ldx (MemWidth.b8) 1 10 (-8)), some (Insn.stx (MemWidth.b8) 6 1 24),
      some (Insn.ldx (MemWidth.b8) 1 10 (-16)), some (Insn.stx (MemWidth.b8) 6 1 16),
      some (Insn.ldx (MemWidth.b8) 1 10 (-24)), some (Insn.stx (MemWidth.b8) 6 1 8),
      some (Insn.alu64Imm (AluOp.mov) 1 0), some (Insn.ja (-11))]),
   (2658,
    #[some (Insn.ldx (MemWidth.b8) 1 10 (-8)), some (Insn.stx (MemWidth.b8) 6 1 24),
      some (Insn.ldx (MemWidth.b8) 1 10 (-16)), some (Insn.stx (MemWidth.b8) 6 1 16),
      some (Insn.ldx (MemWidth.b8) 1 10 (-24)), some (Insn.stx (MemWidth.b8) 6 1 8),
      some (Insn.alu64Imm (AluOp.mov) 1 0), some (Insn.ja (-11))]),
   (2354,
    #[some (Insn.ldx (MemWidth.b8) 1 10 (-8)), some (Insn.stx (MemWidth.b8) 6 1 24),
      some (Insn.ldx (MemWidth.b8) 1 10 (-16)), some (Insn.stx (MemWidth.b8) 6 1 16),
      some (Insn.ldx (MemWidth.b8) 1 10 (-24)), some (Insn.stx (MemWidth.b8) 6 1 8),
      some (Insn.alu64Imm (AluOp.mov) 1 0), some (Insn.ja (-11))])]

/-- The error formatter reads both a length table and a relocated
pointer table before calling the logger. -/
def errorStrings : List (Nat × UInt8) :=
  [(1, 25, 541890), (3, 44, 541934), (17, 24, 542512), (18, 48, 542536),
    (36, 83, 543616), (42, 93, 544032)].flatMap fun (code, len, pos) =>
    u64Known (547824 + 8*code) len ++ u64Known (572136 + 8*code) (4294967584 + pos)

def literals : List (Nat × UInt8) := errorStrings ++
  [(539577, 73), (539578, 110), (539579, 115), (539580, 116), (539581, 114), (539582, 117), (539583, 99),
  (539584, 116), (539585, 105), (539586, 111), (539587, 110), (539588, 58), (539589, 32), (539590, 84),
  (539591, 114), (539592, 97), (539593, 110), (539594, 115), (539595, 102), (539596, 101), (539597, 114),
  (539598, 67), (539599, 104), (539600, 101), (539601, 99), (539602, 107), (539603, 101), (539604, 100),
  (543616, 69), (543617, 114), (543618, 114), (543619, 111), (543620, 114), (543621, 58), (543622, 32),
  (543623, 78), (543624, 111), (543625, 32), (543626, 109), (543627, 101), (543628, 109), (543629, 111),
  (543630, 32), (543631, 105), (543632, 110), (543633, 32), (543634, 112), (543635, 114), (543636, 101),
  (543637, 118), (543638, 105), (543639, 111), (543640, 117), (543641, 115), (543642, 32), (543643, 105),
  (543644, 110), (543645, 115), (543646, 116), (543647, 114), (543648, 117), (543649, 99), (543650, 116),
  (543651, 105), (543652, 111), (543653, 110), (543654, 32), (543655, 114), (543656, 101), (543657, 113),
  (543658, 117), (543659, 105), (543660, 114), (543661, 101), (543662, 100), (543663, 32), (543664, 102),
  (543665, 111), (543666, 114), (543667, 32), (543668, 114), (543669, 101), (543670, 99), (543671, 105),
  (543672, 112), (543673, 105), (543674, 101), (543675, 110), (543676, 116), (543677, 32), (543678, 116),
  (543679, 111), (543680, 32), (543681, 114), (543682, 101), (543683, 99), (543684, 101), (543685, 105),
  (543686, 118), (543687, 101), (543688, 32), (543689, 97), (543690, 32), (543691, 116), (543692, 114),
  (543693, 97), (543694, 110), (543695, 115), (543696, 102), (543697, 101), (543698, 114), (544032, 67),
  (544033, 80), (544034, 73), (544035, 32), (544036, 71), (544037, 117), (544038, 97), (544039, 114),
  (544040, 100), (544041, 32), (544042, 105), (544043, 115), (544044, 32), (544045, 101), (544046, 110),
  (544047, 97), (544048, 98), (544049, 108), (544050, 101), (544051, 100), (544052, 44), (544053, 32),
  (544054, 97), (544055, 110), (544056, 100), (544057, 32), (544058, 97), (544059, 32), (544060, 112),
  (544061, 114), (544062, 111), (544063, 103), (544064, 114), (544065, 97), (544066, 109), (544067, 32),
  (544068, 97), (544069, 116), (544070, 116), (544071, 101), (544072, 109), (544073, 112), (544074, 116),
  (544075, 101), (544076, 100), (544077, 32), (544078, 116), (544079, 111), (544080, 32), (544081, 116),
  (544082, 114), (544083, 97), (544084, 110), (544085, 115), (544086, 102), (544087, 101), (544088, 114),
  (544089, 32), (544090, 117), (544091, 115), (544092, 101), (544093, 114), (544094, 32), (544095, 102),
  (544096, 117), (544097, 110), (544098, 100), (544099, 115), (544100, 32), (544101, 119), (544102, 105),
  (544103, 116), (544104, 104), (544105, 111), (544106, 117), (544107, 116), (544108, 32), (544109, 117),
  (544110, 115), (544111, 105), (544112, 110), (544113, 103), (544114, 32), (544115, 97), (544116, 32),
  (544117, 100), (544118, 101), (544119, 108), (544120, 101), (544121, 103), (544122, 97), (544123, 116),
  (544124, 101), (542536, 69), (542537, 114), (542538, 114), (542539, 111), (542540, 114), (542541, 58),
  (542542, 32), (542543, 100), (542544, 101), (542545, 99), (542546, 105), (542547, 109), (542548, 97),
  (542549, 108), (542550, 115), (542551, 32), (542552, 100), (542553, 105), (542554, 102), (542555, 102),
  (542556, 101), (542557, 114), (542558, 101), (542559, 110), (542560, 116), (542561, 32), (542562, 102),
  (542563, 114), (542564, 111), (542565, 109), (542566, 32), (542567, 116), (542568, 104), (542569, 101),
  (542570, 32), (542571, 77), (542572, 105), (542573, 110), (542574, 116), (542575, 32), (542576, 100),
  (542577, 101), (542578, 99), (542579, 105), (542580, 109), (542581, 97), (542582, 108), (542583, 115),
  (541934, 69), (541935, 114), (541936, 114), (541937, 111), (541938, 114), (541939, 58), (541940, 32),
  (541941, 65), (541942, 99), (541943, 99), (541944, 111), (541945, 117), (541946, 110), (541947, 116),
  (541948, 32), (541949, 110), (541950, 111), (541951, 116), (541952, 32), (541953, 97), (541954, 115),
  (541955, 115), (541956, 111), (541957, 99), (541958, 105), (541959, 97), (541960, 116), (541961, 101),
  (541962, 100), (541963, 32), (541964, 119), (541965, 105), (541966, 116), (541967, 104), (541968, 32),
  (541969, 116), (541970, 104), (541971, 105), (541972, 115), (541973, 32), (541974, 77), (541975, 105),
  (541976, 110), (541977, 116), (542512, 69), (542513, 114), (542514, 114), (542515, 111), (542516, 114),
  (542517, 58), (542518, 32), (542519, 65), (542520, 99), (542521, 99), (542522, 111), (542523, 117),
  (542524, 110), (542525, 116), (542526, 32), (542527, 105), (542528, 115), (542529, 32), (542530, 102),
  (542531, 114), (542532, 111), (542533, 122), (542534, 101), (542535, 110), (541890, 69), (541891, 114),
  (541892, 114), (541893, 111), (541894, 114), (541895, 58), (541896, 32), (541897, 105), (541898, 110),
  (541899, 115), (541900, 117), (541901, 102), (541902, 102), (541903, 105), (541904, 99), (541905, 105),
  (541906, 101), (541907, 110), (541908, 116), (541909, 32), (541910, 102), (541911, 117), (541912, 110),
  (541913, 100), (541914, 115)]

open MainnetBench

/-- A path records only input tests, the final write log and a resource bound.
The kernel recomputes the entire instruction path once, independently of b. -/
structure Path where
  steps : Nat
  used : Nat
  rc : UInt64
  tests : List Cond
  stores : Log

def depth (r : Route) : Nat := if r == .guard then 2 else 1

def ctx (gaps : Bool) (r : Route) : Ctx :=
  { mkCtx gaps (known r) ((offsets r).ix+42) with
    code := codeTable ++ extra
    ro := roOffsets gaps literals
    keys := allKeys
    height := depth r
    sysvars := if r == .fee then [⟨SYSVAR_CLOCK_ID,0,40⟩] else [] }

def Path.check (gaps : Bool) (r : Route) (a : Path) : Bool :=
  let hints := a.tests.filterMap fun x => match x with
    | .jcc _ _ _ _ t => some t
    | _ => none
  match Sym.run (ctx gaps r) none (fun _ => false) a.used a.steps entrySt hints [] with
  | .ok (.exit t, [], cs) =>
    decide (cs = a.tests.reverse) && decide (t.regs[0]! = .k a.rc) &&
    decide (t.used = a.used) && decide (t.input = a.stores) &&
    a.stores.all fun x => decide (x.1 + x.2.1.bytes.toNat ≤ (offsets r).ix+42)
  | _ => false

def validRows (p : VerifiedProgram) (rows : Code) : Bool :=
  rows.all fun (s,a) => (List.range a.size).all fun k =>
    decide (s+k < p.numSlots) && decide (p.insns[s+k]? = some a[k]!)

theorem fetchRows {p : VerifiedProgram} {rs : Code}
    (ok : validRows p rs) {pc : Nat} {op : Insn} (hf : rs.fetch pc = some op) :
    Fetch p pc op := by
  induction rs with
  | nil => cases hf
  | cons pair rs ih =>
    obtain ⟨s,a⟩ := pair
    rw [Code.fetch.eq_2] at hf
    rw [validRows,List.all_cons,Bool.and_eq_true] at ok
    split at hf
    · have h := List.all_eq_true.mp ok.1 (pc-s) (List.mem_range.mpr (by omega))
      simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.add_sub_of_le (show s ≤ pc by omega)] at h
      obtain ⟨hs, he⟩ := getElem?_eq_some_iff.mp h.2
      refine ⟨h.1, (getElem!_pos p.insns pc hs).trans (he.trans ?_)⟩
      cases ht : a[pc - s]! <;> simp [ht] at hf ⊢
      exact hf
    · exact ih ok.2 hf

def validBytes (b : ByteArray) (bytes : List (Nat × UInt8)) : Bool :=
  bytes.all fun x => decide (x.1 < b.size) && decide (b.get! x.1 = x.2)

structure Cert (elf : ByteArray) (gaps : Bool := false) extends Token2022Cert elf gaps where
  rows : validRows prog (codeTable ++ extra)
  bytes : validBytes (roImage gaps image.rodata) (roOffsets gaps literals)

/-- Check the full instruction and literal tables for the selected VM layout.
By default use contiguous frames and the region-start image. -/
def certify (elf : ByteArray) (gaps : Bool := false) : Except String (Cert elf gaps) := do
  let c ← Token2022Static.certify elf gaps
  if h : validRows c.prog (codeTable ++ extra) ∧
      validBytes (roImage gaps c.image.rodata) (roOffsets gaps literals) then
    return ⟨c,h.1,h.2⟩
  else throw "unexpected transfer instructions or log data"

theorem literal_read {b : ByteArray} {xs : List (Nat × UInt8)} {i : Nat} {v : UInt8}
    (ok : validBytes b xs) (h : lookup xs i = some v) : b.get! i = v := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    obtain ⟨j,u⟩ := x
    simp only [validBytes, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [lookup] at h
    split at h
    · cases h; subst j; exact ok.1.2
    · exact ih ok.2 h

def Path.Pre (a : Path) (r : Route) (b : ByteArray) : Prop :=
  b.size = (offsets r).ix+42 ∧ (∀ x ∈ known r, b.get! x.1 = x.2) ∧
  ∀ x ∈ a.tests, x.holds (envOf b)

theorem Path.sound {elf b : ByteArray} {gaps : Bool} (c : Cert elf gaps) {r : Route} {a : Path}
    (ok : a.check gaps r) (pre : a.Pre r b)
    {sc : SyscallCfg} (vm : sc.vm = c.prog.cfg) (aligned : sc.checkAligned = true)
    (height : sc.stackHeight = depth r) (crypto : sc.crypto = {})
    (sv : SvRel (ctx gaps r) (envOf b) sc.sysvars)
    (cu : Int64) (fuel : Nat) (budget : (a.used : Int) ≤ cu.toInt) :
    ∃ out, runFuel c.prog (solanaBuiltinSyscallHandler sc) (a.steps + fuel)
        (t22Vm gaps c.image c.prog b cu) = .halt .ok out ∧
      out.getReg 0 = a.rc ∧ out.cu.toInt = cu.toInt - a.used ∧
      out.mem.input.data = Sym.apply (envOf b) a.stores b := by
  obtain ⟨sz, kn, tests⟩ := pre
  have ha : Agrees (ctx gaps r) c.prog :=
    ⟨c.decoded.1.version.symm, c.decoded.2.2.symm, fun _ _ h => fetchRows c.rows h⟩
  have sys : SysOkOn (ctx gaps r).keys (ctx gaps r).cfg sc.sysvars (ctx gaps r).height (ctx gaps r).crypto
      (solanaBuiltinSyscallHandler sc) := by
    have h := sys_ok_builtin_on (ctx gaps r).keys sc aligned
    rw [vm, ← ha.cfg, height, crypto] at h
    exact h
  have base := c.entry_rel b (known r) _ cu sz kn
  have init : Rel (ctx gaps r) (envOf b) cu.toInt entrySt (t22Vm gaps c.image c.prog b cu) :=
    ⟨base.pc,base.nregs,base.nsym,base.regs,base.nframes,base.frames,base.cu,base.stack,base.heap,
     base.input,⟨base.rodata.vaddr,base.rodata.size,fun _ _ h _ => literal_read c.bytes h⟩,
     base.next,base.ext⟩
  unfold check at ok
  dsimp only at ok
  split at ok
  · rename_i t cs hrun
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨rfl,hr⟩,hu⟩,hs⟩,fit⟩ := ok
    obtain ⟨out, rel, k, le, run⟩ := run_sound_exact ha rfl sys sv rfl budget
      _ _ _ _ _ _ _ _ init hrun (fun x hx => tests x (by simpa using hx))
    dsimp only [Out.st,Out.after] at rel le run
    refine ⟨out, ?_, ?_, by rw [rel.cu,hu], ?_⟩
    · rw [show a.steps + fuel = k + (a.steps - k + fuel) by omega, run]
    · change out.regs[0]! = _
      rw [rel.regs 0 (by decide),hr]; rfl
    · rw [rel_input_eq_apply rel sz rfl kn,hs]
      rw [hs,sz]
      exact fun x hx => of_decide_eq_true (List.all_eq_true.mp fit x hx)
  · cases ok

#trjitt_verify_axioms fetchRows
#trjitt_verify_axioms literal_read
#trjitt_verify_axioms certify
#trjitt_verify_axioms Path.sound

def setArm : Cond → Bool → Cond
  | .jcc w c a b _, t => .jcc w c a b t
  | .call x, _ => .call x

def guards (r : Route) : List Cond :=
  let f := offsets r
  let m := f.mint
  let d := f.dest
  let a := f.auth
  let ix := f.ix
  let common := seg1Prefix m d a ix
  let funds := Cond.jcc false .ge (.rd .b8 src) (.rd .b8 (ix+1)) true
  let distinct := Cond.jcc false .ne (.rd .b8 (first+8)) (.rd .b8 (d+8)) true
  let owner := Cond.jcc false .ne (.rd .b1 (data first+72)) (.k 1) true
  let enabled (h : Nat) := Cond.jcc false .eq (.rd .b1 (data h+170)) (.k 0) false
  match r with
  | .frozen => common.take 21 ++ [.jcc false .eq (.rd .b1 (data first+108)) (.k 2) true]
  | .insufficient => common.take 22 ++ [setArm funds false]
  | .wrongMint => common.take 27 ++ [.jcc false .ne (.rd .b8 (data first)) (.rd .b8 (m+8)) true]
  | .decimals => common.take 32 ++ [setArm (decimalsCond m ix) true]
  | .guard => common ++ [distinct] ++ keyEqConds (a+8) (data first+32) ++ [enabled first]
  | .memo => ownerSeg1Chrono m d a ix ++ [enabled d]
  | .self =>
    let flags := headerFlagConds m d a
    flags.take 6 ++ flags.drop 9 ++ progOwnerConds first ++ progOwnerConds first ++
    common.drop 20 ++ (keyEqConds 16 16).take 3 ++
    [.jcc false .eq (.rd .b8 40) (.rd .b8 40) true,owner] ++
    keyEqConds (data first+32) (a+8) ++ authNonMultisigConds a ix
  | .fee =>
    common ++ [.jcc false .lt (.var 2) (.rd .b8 (data m+260)) false] ++
    (ownerSeg1Chrono m d a ix).drop 33 ++
    [.jcc false .eq (.rd .b4 (data first+109)) (.k 1) false]
  | .hook => []

def stamps (r : Route) : Log :=
  let f := offsets r
  let a := shape r
  [(f.auth+4,.b4,.k 0)] ++
    (if r == .self then [] else [(f.dest+4,.b4,.k a.dl.toUInt64)]) ++
    [(f.mint+4,.b4,.k a.ml.toUInt64),(first+4,.b4,.k a.sl.toUInt64)]

def path (r : Route) (steps cu : Nat) (rc : UInt64) : Path :=
  ⟨steps, cu, rc, guards r, stamps r⟩

def fundsPath := path .insufficient 1163 1403 1
def frozenPath := path .frozen 1158 1398 17
def mintPath := path .wrongMint 1228 1468 3
def decimalsPath := path .decimals 1282 1522 18
def guardPath := path .guard 1624 1964 42
def memoPath := path .memo 1744 2084 36
def selfPath := path .self 1427 1557 0

end Trjitt.Decompile.Token2022FullSpec
