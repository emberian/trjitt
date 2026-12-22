import Trjitt.Emit.X64Avx512Encoder

/-!
Test-vector generator for `tests/avx512_encoder_llvm_mc.py`.

    lake env lean --run tests/Avx512EncoderVectors.lean OUT.tsv

writes one line per instruction instance: Intel-syntax assembly, a tab, and the bytes
`Trjitt.Emit.X64Avx512Encoder` produces for it (lower-case hex). The Python driver assembles the
same text with `llvm-mc` and compares the bytes.
-/

open Trjitt.Emit.X64Avx512Encoder

namespace Avx512Vectors

def gpr64 : Array String :=
  #["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi",
    "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]

def gpr32 : Array String :=
  #["eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi",
    "r8d", "r9d", "r10d", "r11d", "r12d", "r13d", "r14d", "r15d"]

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList[n % 16]!

def hex (b : ByteArray) : String :=
  String.ofList (b.toList.flatMap fun x => [hexDigit (x.toNat / 16), hexDigit x.toNat])

def maskTxt (k : Nat) (z : Bool) : String :=
  if k = 0 then "" else s!" \{k{k}}" ++ (if z then " {z}" else "")

/-- `[base + scale*index + disp]` with a vector or general index. -/
def memTxt (m : Mem) (vsib : Bool := false) : String :=
  let idx := match m.index with
    | none => ""
    | some i => s!" + {2 ^ m.scale}*" ++ (if vsib then s!"zmm{i}" else gpr64[i]!)
  let d := if m.disp = 0 then "" else if m.disp < 0 then s!" - {-m.disp}" else s!" + {m.disp}"
  s!"[{gpr64[m.base]!}{idx}{d}]"

def zmms : List Nat := [0, 1, 7, 8, 15, 16, 23, 24, 31]
def zmmsFew : List Nat := [0, 9, 18, 31]
def masks : List (Nat × Bool) := [(0, false), (1, false), (5, true), (7, false)]
def gprs : List Nat := [0, 1, 4, 5, 7, 8, 12, 13, 15]

/-- Memory operands covering `disp0`, the `rbp` / `r13` forced displacement, the `rsp` / `r12`
    forced SIB, compressed `disp8*N` at both ends of its range for tuple size `n`, `disp32`, and
    indexed forms. -/
def mems (n : Int) : List Mem :=
  let bases := [0, 3, 4, 5, 6, 8, 12, 13, 15]
  let disps : List Int := [0, n, -n, 127 * n, -128 * n, 128 * n, -129 * n, 1, 305419896, -7]
  let plain := bases.flatMap fun b => disps.map fun d => ({ base := b, disp := d } : Mem)
  let indexed : List Mem :=
    [ { base := 0, index := some 1, scale := 3 },
      { base := 5, index := some 9, scale := 0 },
      { base := 13, index := some 15, scale := 2, disp := n },
      { base := 4, index := some 0, scale := 1, disp := 2 * n },
      { base := 12, index := some 13, scale := 3, disp := 4096 },
      { base := 9, index := some 5, scale := 2, disp := -n } ]
  plain ++ indexed

def vsibMems : List Mem :=
  [0, 5, 4, 12, 13, 15].flatMap fun b =>
    [(0, 0, (0 : Int)), (7, 3, 8), (8, 0, -8), (15, 1, 1016), (16, 2, 1024), (31, 3, 123), (24, 0, -1024)].map
      fun (i, s, d) => ({ base := b, index := some i, scale := s, disp := d } : Mem)

abbrev Out := Array (String × ByteArray)

def emit (o : Out) (txt : String) (f : ByteArray → ByteArray) : Out :=
  o.push (txt, f ByteArray.empty)

/-- `mn zmm {k}{z}, zmm, zmm/m512/bcst`, optionally with a trailing immediate. -/
def rvm (o : Out) (mn : String) (op : EvexOp) (bcst : Option String) (imm : Option Nat := none)
    (memKw : String := "zmmword") : Out := Id.run do
  let mut o := o
  let it := match imm with | some i => s!", {i}" | none => ""
  let fin (b : ByteArray) := match imm with | some i => push b i | none => b
  for d in zmms do
    for v in zmmsFew do
      for s in zmmsFew do
        for (k, z) in masks do
          o := emit o s!"{mn} zmm{d}{maskTxt k z}, zmm{v}, zmm{s}{it}"
            fun b => fin (evexRR op b d v s k z)
  for m in mems op.n do
    for (d, v, k, z) in [(0, 1, 0, false), (9, 18, 3, false), (31, 31, 7, true), (16, 8, 1, false)] do
      o := emit o s!"{mn} zmm{d}{maskTxt k z}, zmm{v}, {memKw} ptr {memTxt m}{it}"
        fun b => fin (evexRM op b d v m k z)
  match bcst with
  | none => pure ()
  | some bt =>
    for m in mems op.nb do
      for (d, v, k, z) in [(2, 3, 0, false), (17, 30, 2, true)] do
        o := emit o s!"{mn} zmm{d}{maskTxt k z}, zmm{v}, {bt} ptr {memTxt m}{if bt == "qword" then "{1to8}" else "{1to16}"}{it}"
          fun b => fin (evexRM op b d v m k z true)
  return o

/-- `mn zmm(vvvv) {k}{z}, zmm/m512/bcst, imm8` with the opcode extension in `ModRM.reg`. -/
def shiftImm (o : Out) (mn : String) (op : EvexOp) (ext : Nat) (bt : String) : Out := Id.run do
  let mut o := o
  for d in zmms do
    for s in zmmsFew do
      for (k, z) in masks do
        for imm in [1, 31, 63] do
          o := emit o s!"{mn} zmm{d}{maskTxt k z}, zmm{s}, {imm}" fun b => evexRRI op b ext d s imm k z
  for m in mems op.n do
    o := emit o s!"{mn} zmm20 \{k3}, zmmword ptr {memTxt m}, 32" fun b => evexRMI op b ext 20 m 32 3
  for m in mems op.nb do
    let tag := if bt == "qword" then "{1to8}" else "{1to16}"
    o := emit o s!"{mn} zmm5, {bt} ptr {memTxt m}{tag}, 7" fun b => evexRMI op b ext 5 m 7 0 false true
  return o

/-- `mn dst {k}{z}, src` for register and memory sources. `dn` / `sn` name the registers. -/
def rm2 (o : Out) (mn : String) (op : EvexOp) (dn sn : Nat → String) (memKw : Option String)
    (dsts srcs : List Nat) (withMask : Bool := true) (pfx : String := "") : Out := Id.run do
  let mut o := o
  for d in dsts do
    for s in srcs do
      for (k, z) in (if withMask then masks else [(0, false)]) do
        o := emit o s!"{pfx}{mn} {dn d}{maskTxt k z}, {sn s}" fun b => evexRR op b d 0 s k z
  match memKw with
  | none => pure ()
  | some kw =>
    for m in mems op.n do
      for (d, k, z) in (if withMask then [(0, 0, false), (27, 6, true)] else [(0, 0, false), (27, 0, false)]) do
        o := emit o s!"{pfx}{mn} {dn d}{maskTxt k z}, {kw} ptr {memTxt m}" fun b => evexRM op b d 0 m k z
  return o

/-- Store form `mn dst/mem {k}{z}, src`: the source register is in `ModRM.reg`. -/
def mr2 (o : Out) (mn : String) (op : EvexOp) (dn sn : Nat → String) (memKw : Option String)
    (dsts srcs : List Nat) (regReg : Bool) (imm : Option Nat := none) (withMask : Bool := true)
    (pfx : String := "") : Out := Id.run do
  let mut o := o
  let it := match imm with | some i => s!", {i}" | none => ""
  let fin (b : ByteArray) := match imm with | some i => push b i | none => b
  if regReg then
    for d in dsts do
      for s in srcs do
        for (k, z) in (if withMask then masks else [(0, false)]) do
          o := emit o s!"{pfx}{mn} {dn d}{maskTxt k z}, {sn s}{it}" fun b => fin (evexRR op b s 0 d k z)
  match memKw with
  | none => pure ()
  | some kw =>
    for m in mems op.n do
      for (s, k) in [(0, 0), (27, 6), (31, 1)] do
        if withMask || k = 0 then
          o := emit o s!"{pfx}{mn} {kw} ptr {memTxt m}{maskTxt k false}, {sn s}{it}"
            fun b => fin (evexRM op b s 0 m k)
  return o

def zn (i : Nat) : String := s!"zmm{i}"
def yn (i : Nat) : String := s!"ymm{i}"
def xn (i : Nat) : String := s!"xmm{i}"
def kn (i : Nat) : String := s!"k{i}"
def g64 (i : Nat) : String := gpr64[i]!
def g32 (i : Nat) : String := gpr32[i]!

def cmp (o : Out) (mn : String) (op : EvexOp) (bt : String) (preds : List (Option Nat)) : Out :=
  Id.run do
  let mut o := o
  let tag := if bt == "qword" then "{1to8}" else "{1to16}"
  for p in preds do
    let it := match p with | some i => s!", {i}" | none => ""
    let fin (b : ByteArray) := match p with | some i => push b i | none => b
    for d in [0, 1, 5, 7] do
      for v in zmmsFew do
        for s in zmmsFew do
          for k in [0, 1, 6] do
            o := emit o s!"{mn} k{d}{maskTxt k false}, zmm{v}, zmm{s}{it}"
              fun b => fin (evexRR op b d v s k)
    for m in (mems op.n).take 24 do
      o := emit o s!"{mn} k2 \{k1}, zmm19, zmmword ptr {memTxt m}{it}" fun b => fin (evexRM op b 2 19 m 1)
    for m in (mems op.nb).take 24 do
      o := emit o s!"{mn} k3, zmm4, {bt} ptr {memTxt m}{tag}{it}"
        fun b => fin (evexRM op b 3 4 m 0 false true)
  return o

def kops (o : Out) : Out := Id.run do
  let mut o := o
  let ks := [0, 1, 2, 5, 7]
  for (mn, op) in [("kandb", Op.kandb), ("kandnb", Op.kandnb), ("korb", Op.korb),
      ("kxnorb", Op.kxnorb), ("kxorb", Op.kxorb)] do
    for a in ks do
      for b in ks do
        for c in ks do
          o := emit o s!"{mn} k{a}, k{b}, k{c}" fun x => vexRR op x a b c
  for (mn, op) in [("knotb", Op.knotb), ("kortestb", Op.kortestb), ("ktestb", Op.ktestb),
      ("kmovb", Op.kmovbLd)] do
    for a in ks do
      for b in ks do
        o := emit o s!"{mn} k{a}, k{b}" fun x => vexRR op x a 0 b
  for m in mems 1 do
    for a in [1, 7] do
      o := emit o s!"kmovb k{a}, byte ptr {memTxt m}" fun x => vexRM Op.kmovbLd x a m
      o := emit o s!"kmovb byte ptr {memTxt m}, k{a}" fun x => vexRM Op.kmovbSt x a m
  for a in ks do
    for g in gprs do
      o := emit o s!"kmovb k{a}, {g32 g}" fun x => vexRR Op.kmovbFromGpr x a 0 g
      o := emit o s!"kmovb {g32 g}, k{a}" fun x => vexRR Op.kmovbToGpr x g 0 a
      o := emit o s!"kmovw k{a}, {g32 g}" fun x => vexRR Op.kmovwFromGpr x a 0 g
      o := emit o s!"kmovw {g32 g}, k{a}" fun x => vexRR Op.kmovwToGpr x g 0 a
      o := emit o s!"kmovq k{a}, {g64 g}" fun x => vexRR Op.kmovqFromGpr x a 0 g
  return o

def gathers (o : Out) : Out := Id.run do
  let mut o := o
  for m in vsibMems do
    for (r, k) in [(1, 1), (17, 7), (30, 2)] do
      if some r ≠ m.index then
        o := emit o s!"vpgatherqq zmm{r} \{k{k}}, qword ptr {memTxt m true}"
          fun b => evexVsib Op.vpgatherqq b r m k
        o := emit o s!"vpscatterqq qword ptr {memTxt m true} \{k{k}}, zmm{r}"
          fun b => evexVsib Op.vpscatterqq b r m k
  return o

def legacy (o : Out) : Out := Id.run do
  let mut o := o
  for m in mems 1 do
    for imm in [1, 0x80, 0xFE] do
      o := emit o s!"or byte ptr {memTxt m}, {imm}" fun b => orMem8Imm b m imm
      o := emit o s!"and byte ptr {memTxt m}, {imm}" fun b => andMem8Imm b m imm
      o := emit o s!"mov byte ptr {memTxt m}, {imm}" fun b => movMem8Imm b m imm
    for r in [0, 1, 5, 8, 13, 15] do
      o := emit o s!"cmp {g64 r}, qword ptr {memTxt m}" fun b => cmpRegMem64 b r m
      o := emit o s!"add {g64 r}, qword ptr {memTxt m}" fun b => addRegMem64 b r m
      o := emit o s!"mov {g64 r}, qword ptr {memTxt m}" fun b => movRegMem64 b r m
    o := emit o s!"call qword ptr {memTxt m}" fun b => callMem b m
    o := emit o s!"jmp qword ptr {memTxt m}" fun b => jmpMem b m
  for d in gprs do
    for s in gprs do
      o := emit o s!"tzcnt {g64 d}, {g64 s}" fun b => tzcnt64 b d s
  o := emit o "vzeroupper" vzeroupper
  return o

def all : Out := Id.run do
  let mut o : Out := #[]
  for (mn, op) in [("vpaddq", Op.vpaddq), ("vpsubq", Op.vpsubq), ("vpmuludq", Op.vpmuludq),
      ("vpandq", Op.vpandq), ("vpandnq", Op.vpandnq), ("vporq", Op.vporq), ("vpxorq", Op.vpxorq),
      ("vpmullq", Op.vpmullq), ("vpsllvq", Op.vpsllvq), ("vpsrlvq", Op.vpsrlvq),
      ("vpsravq", Op.vpsravq), ("vpblendmq", Op.vpblendmq), ("vpminuq", Op.vpminuq),
      ("vpmaxuq", Op.vpmaxuq), ("vpermq", Op.vpermq)] do
    o := rvm o mn op (some "qword")
  for (mn, op) in [("vpaddd", Op.vpaddd), ("vpsubd", Op.vpsubd), ("vpmulld", Op.vpmulld),
      ("vpsllvd", Op.vpsllvd), ("vpsrlvd", Op.vpsrlvd), ("vpsravd", Op.vpsravd)] do
    o := rvm o mn op (some "dword")
  o := rvm o "vpshufb" Op.vpshufb none
  for imm in [0, 0xCA, 0xFF] do
    o := rvm o "vpternlogq" Op.vpternlogq (some "qword") (some imm)
  for imm in [1, 7] do
    o := rvm o "valignq" Op.valignq (some "qword") (some imm)
  for (mn, op) in [("vpsllq", Op.vpsllqX), ("vpsrlq", Op.vpsrlqX), ("vpsraq", Op.vpsraqX)] do
    -- the count operand is an xmm register or an m128
    o := Id.run do
      let mut o := o
      for d in zmms do
        for v in zmmsFew do
          for s in zmmsFew do
            for (k, z) in masks do
              o := emit o s!"{mn} zmm{d}{maskTxt k z}, zmm{v}, xmm{s}" fun b => evexRR op b d v s k z
      for m in mems op.n do
        o := emit o s!"{mn} zmm21 \{k4}, zmm3, xmmword ptr {memTxt m}" fun b => evexRM op b 21 3 m 4
      return o
  o := shiftImm o "vpsllq" Op.vpshiftqImm Op.extSll "qword"
  o := shiftImm o "vpsrlq" Op.vpshiftqImm Op.extSrl "qword"
  o := shiftImm o "vpsraq" Op.vpsraqImm Op.extSra "qword"
  o := shiftImm o "vpslld" Op.vpshiftdImm Op.extSll "dword"
  o := shiftImm o "vpsrld" Op.vpshiftdImm Op.extSrl "dword"
  o := shiftImm o "vpsrad" Op.vpshiftdImm Op.extSra "dword"
  for (mn, ld, st) in [("vmovdqa64", Op.vmovdqa64Ld, Op.vmovdqa64St),
      ("vmovdqu64", Op.vmovdqu64Ld, Op.vmovdqu64St), ("vmovdqa32", Op.vmovdqa32Ld, Op.vmovdqa32St),
      ("vmovdqu8", Op.vmovdqu8Ld, Op.vmovdqu8St)] do
    o := rm2 o mn ld zn zn (some "zmmword") zmms zmms
    o := mr2 o mn st zn zn (some "zmmword") [] [] false
  o := rm2 o "vpbroadcastq" Op.vpbroadcastqGpr zn g64 none zmms gprs
  o := rm2 o "vpbroadcastd" Op.vpbroadcastdGpr zn g32 none zmms gprs
  o := rm2 o "vpbroadcastq" Op.vpbroadcastq zn xn (some "qword") zmms zmms
  o := rm2 o "vpmovzxdq" Op.vpmovzxdq zn yn (some "ymmword") zmms zmms
  o := rm2 o "vpmovsxdq" Op.vpmovsxdq zn yn (some "ymmword") zmms zmms
  o := rm2 o "vpmovzxwq" Op.vpmovzxwq zn xn (some "xmmword") zmms zmms
  o := rm2 o "vpmovsxwq" Op.vpmovsxwq zn xn (some "xmmword") zmms zmms
  o := rm2 o "vpmovzxbq" Op.vpmovzxbq zn xn (some "qword") zmms zmms
  o := rm2 o "vpmovsxbq" Op.vpmovsxbq zn xn (some "qword") zmms zmms
  o := mr2 o "vpmovqd" Op.vpmovqd yn zn (some "ymmword") zmms zmms true
  o := mr2 o "vpmovqw" Op.vpmovqw xn zn (some "xmmword") zmms zmms true
  o := mr2 o "vpmovqb" Op.vpmovqb xn zn (some "qword") zmms zmms true
  o := mr2 o "vpcompressq" Op.vpcompressq zn zn (some "zmmword") zmms zmms true
  o := rm2 o "vpexpandq" Op.vpexpandq zn zn (some "zmmword") zmms zmms
  o := mr2 o "vextracti64x4" Op.vextracti64x4 yn zn (some "ymmword") zmms zmms true (some 1)
  o := rm2 o "vpmovm2q" Op.vpmovm2q zn kn none zmms [0, 1, 5, 7] false
  o := rm2 o "vpmovq2m" Op.vpmovq2m kn zn none [0, 1, 5, 7] zmms false
  o := rm2 o "vmovq" Op.vmovqFromGpr xn g64 none zmms gprs false "{evex} "
  o := mr2 o "vmovq" Op.vmovqToGpr g64 xn none gprs zmms true none false "{evex} "
  o := cmp o "vpcmpuq" Op.vpcmpuq "qword" ([0, 1, 2, 4, 5, 6].map some)
  o := cmp o "vpcmpq" Op.vpcmpq "qword" ([0, 1, 2, 4, 5, 6].map some)
  o := cmp o "vpcmpud" Op.vpcmpud "dword" ([0, 1, 2, 4, 5, 6].map some)
  o := cmp o "vpcmpd" Op.vpcmpd "dword" ([0, 1, 2, 4, 5, 6].map some)
  o := cmp o "vptestmq" Op.vptestmq "qword" [none]
  o := cmp o "vptestnmq" Op.vptestnmq "qword" [none]
  o := cmp o "vptestmd" Op.vptestmd "dword" [none]
  o := cmp o "vptestnmd" Op.vptestnmd "dword" [none]
  o := gathers o
  o := kops o
  o := legacy o
  return o

end Avx512Vectors

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    let vs := Avx512Vectors.all
    IO.FS.withFile path .write fun h => do
      for (txt, bytes) in vs do
        h.putStrLn s!"{txt}\t{Avx512Vectors.hex bytes}"
    IO.println s!"{vs.size} vectors"
    return 0
  | _ =>
    IO.eprintln "usage: Avx512EncoderVectors OUT.tsv"
    return 2
