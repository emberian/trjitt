import Trjitt.Decompile.SymTail
import Trjitt.Decompile.Token2022Cert
import Trjitt.Decompile.VerifiedTokenFastPath

/-!
# The paths of SPL Token around the life of a token account

The instructions the deployed program runs for

* Transfer and TransferChecked whose authority is one of the two token accounts, or which name one account
  more than the program needs (`Layout`, 27 of them, each with and without a delegate, for wrapped SOL and
  others, and for an amount of zero);
* CloseAccount, to the owner or to another account (`Closing`);
* SyncNative and InitializeAccount3, which read the rent sysvar (`Sync`, `Init`),

and what they do to a serialized input: `Layout.ran`, `Closing.ran` and `runs_ran`. Accounts whose length no
path checks, the authority, the additional account and the destination of a close, may have any length
(`SymTail`). `TokenLifecycleCheck1` to `4` run the paths in the kernel; `TokenLifecycleBytecode` speaks of
accounts.
-/

namespace Trjitt.Decompile.TokenLifecycle
open Sbpf MainnetBench SvmSyscalls Layout Sym FastLane RoundTrip Analysis
open Token2022Static (u64Known hasInternalCall)
open TokenFastPath (Certificate Ran)

set_option maxRecDepth 8000

/-- The instructions of the paths below, by the PC each run starts at. -/
def codeTable : Code := [
  (225, #[some (.ldx .b1 2 1 0), some (.jcc64Imm .eq 2 109 3), some (.jcc64Imm .ne 2 116 4), some (.ldx .b8 2 1 88),
    some (.jcc64Imm .ne 2 114 165), some (.ldx .b1 2 1 10512), some (.jcc64Imm .ne 2 112 255),
    some (.ldx .b8 2 1 10592), some (.jcc64Imm .ne 2 110 82), some (.ldx .b1 2 1 20936),
    some (.jcc64Imm .ne 2 108 255), some (.ldx .b8 2 1 21016), some (.jcc64Imm .ne 2 106 165),
    some (.ldx .b1 2 1 31440), some (.jcc64Imm .ne 2 104 255)]),
  (336, #[some (.ldx .b8 2 1 88), some (.jcc64Imm .ne 2 6 165), some (.ldx .b1 2 1 10512),
    some (.jcc64Imm .ne 2 4 255), some (.ldx .b8 2 1 10592), some (.jcc64Imm .ne 2 2 165), some (.ldx .b1 2 1 21016),
    some (.jcc64Imm .eq 2 3937 255), some (.alu64Reg .mov 0 1), some (.alu64Imm .add 0 8), some (.ldx .b8 7 1 0),
    some (.jcc64Imm .eq 7 107 0), some (.stx .b8 10 0 (-2072)), some (.ldx .b8 2 1 88), some (.alu64Reg .add 1 2),
    some (.alu64Imm .add 1 10351), some (.alu64Imm .and 1 (-8)), some (.jcc64Imm .eq 7 8 1),
    some (.jcc64Imm .ne 7 3255 2), some (.ldx .b1 2 1 0), some (.jcc64Imm .ne 2 5116 255),
    some (.stx .b8 10 1 (-2064)), some (.ldx .b8 2 1 80), some (.alu64Reg .add 1 2), some (.alu64Imm .add 1 10343),
    some (.alu64Imm .and 1 (-8)), some (.alu64Reg .mov 4 0), some (.alu64Reg .mov 0 1), some (.ldx .b8 9 0 0),
    some (.jcc64Imm .eq 9 91 0), some (.ldx .b1 5 0 8), some (.jcc64Imm .eq 5 92 255), some (.alu64Imm .add 9 (-1)),
    some (.alu64Reg .mov 8 0), some (.alu64Imm .add 8 9), some (.jcc64Imm .sgt 5 3351 11),
    some (.jcc64Imm .sgt 5 3426 6), some (.jcc64Imm .eq 5 3503 0), some (.jcc64Imm .eq 5 3629 1),
    some (.jcc64Imm .ne 5 3737 3), some (.jcc64Imm .lt 9 3850 8), some (.jcc64Imm .le 7 3852 2),
    some (.ldx .b8 1 4 80), some (.jcc64Imm .ne 1 4610 165), some (.ldx .b1 1 4 196), some (.jcc64Imm .gt 1 4608 2),
    some (.alu64Reg .mov 5 4), some (.alu64Imm .mov 6 9), some (.jcc64Imm .eq 1 6171 0), some (.ldx .b8 8 8 0),
    some (.ldx .b8 3 10 (-2064)), some (.jcc64Reg .eq 5 3 5386), some (.ldx .b8 2 3 80),
    some (.jcc64Imm .ne 2 4600 165), some (.ldx .b1 2 3 196), some (.jcc64Imm .gt 2 4598 2),
    some (.jcc64Imm .eq 2 6163 0), some (.alu64Imm .mov 9 17), some (.alu64Imm .mov 6 0),
    some (.jcc64Imm .eq 1 3396 2), some (.jcc64Imm .eq 2 3395 2), some (.alu64Reg .mov 4 5), some (.ldx .b8 1 4 152),
    some (.jcc64Reg .lt 1 8 5380), some (.stx .b8 10 1 (-2088)), some (.alu64Imm .mov 9 3), some (.ldx .b8 1 3 88),
    some (.ldx .b8 2 4 88), some (.jcc64Reg .ne 2 1 3387), some (.ldx .b8 1 3 96), some (.ldx .b8 2 4 96),
    some (.jcc64Reg .ne 2 1 3384), some (.ldx .b8 1 3 104), some (.ldx .b8 2 4 104), some (.jcc64Reg .ne 2 1 3381),
    some (.stx .b8 10 7 (-2120)), some (.ldx .b8 1 3 112), some (.ldx .b8 2 4 112), some (.jcc64Reg .ne 2 1 3377),
    some (.alu64Reg .mov 7 10), some (.alu64Imm .add 7 (-2048)), some (.ldx .b8 0 10 (-2056)), some (.ldx .b8 1 0 8),
    some (.alu64Reg .mov 4 5), some (.ldx .b1 2 4 160), some (.jcc64Imm .ne 2 3700 1), some (.ldx .b8 2 4 164),
    some (.jcc64Reg .ne 2 1 3698)]),
  (3610, #[some (.alu64Reg .mov 2 10), some (.alu64Imm .add 2 (-2072)), some (.alu64Reg .mov 3 7),
    some (.jcc64Imm .lt 7 88 6)]),
  (3702, #[some (.jcc64Imm .sle 3 131 2), some (.jcc64Imm .eq 3 137 3), some (.jcc64Imm .ne 3 147 4),
    some (.ldx .b1 3 1 0), some (.jcc64Imm .ne 3 1996 255), some (.stx .b8 2 1 8), some (.ldx .b8 3 1 80),
    some (.alu64Reg .add 1 3), some (.alu64Imm .add 1 10343), some (.alu64Imm .and 1 (-8)), some (.ldx .b1 3 1 0),
    some (.jcc64Imm .ne 3 1998 255), some (.stx .b8 2 1 16), some (.ldx .b8 3 1 80), some (.alu64Reg .add 1 3),
    some (.alu64Imm .add 1 10343), some (.alu64Imm .and 1 (-8)), some (.ldx .b1 3 1 0),
    some (.jcc64Imm .ne 3 2000 255), some (.stx .b8 2 1 24), some (.ja (-3365)), some (.jcc64Imm .sgt 5 96 17),
    some (.jcc64Imm .eq 5 158 12), some (.jcc64Imm .eq 5 314 15), some (.jcc64Imm .ne 5 386 17),
    some (.jcc64Imm .eq 7 502 0), some (.ldx .b8 1 4 40), some (.lddw 2 10637895772709248262), none,
    some (.jcc64Reg .ne 1 2 1833), some (.ldx .b8 1 4 48), some (.lddw 2 12428223917890587609), none,
    some (.jcc64Reg .ne 1 2 1829), some (.ldx .b8 1 4 56), some (.lddw 2 10463932726783620124), none,
    some (.jcc64Reg .ne 1 2 1825), some (.ldx .b8 1 4 64), some (.lddw 2 12178014311288245306), none,
    some (.jcc64Reg .ne 1 2 1821), some (.jcc64Imm .ne 7 487 1), some (.alu64Reg .mov 9 4),
    some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-32)), some (.callImm 11537), some (.ldx .b4 1 10 (-32)),
    some (.jcc64Imm .ne 1 1112 0), some (.ldx .b8 6 10 (-16)), some (.ldx .b8 2 10 (-24)), some (.alu64Reg .mov 4 9),
    some (.ldx .b8 8 4 80), some (.alu64Reg .mov 1 8), some (.alu64Imm .add 1 128), some (.alu64Reg .mul 1 2),
    some (.lddw 2 4607182418800017408), none, some (.jcc64Reg .eq 6 2 1085)]),
  (3798, #[some (.exit), some (.jcc64Imm .eq 5 110 7), some (.jcc64Imm .eq 5 256 8), some (.jcc64Imm .ne 5 311 9),
    some (.jcc64Imm .lt 7 427 3), some (.ldx .b8 3 10 (-2064)), some (.jcc64Reg .eq 4 3 940),
    some (.alu64Imm .mov 9 0), some (.ldx .b8 1 4 80), some (.jcc64Imm .ne 1 1354 165), some (.ldx .b1 1 4 196),
    some (.jcc64Imm .gt 1 1352 2), some (.jcc64Imm .eq 1 1475 0), some (.ldx .b1 1 4 197),
    some (.jcc64Imm .eq 1 2 1), some (.ldx .b8 1 4 152), some (.jcc64Imm .ne 1 1461 0), some (.ldx .b1 1 4 217),
    some (.jcc64Imm .eq 1 449 1), some (.alu64Reg .mov 1 4), some (.alu64Imm .add 1 120), some (.ja 448),
    some (.jcc64Imm .eq 5 163 18)]),
  (3841, #[some (.ldx .b1 3 1 0), some (.jcc64Imm .ne 3 1843 255), some (.stx .b8 2 1 8), some (.ldx .b8 3 1 80),
    some (.alu64Reg .add 1 3), some (.alu64Imm .add 1 10343), some (.alu64Imm .and 1 (-8)), some (.ldx .b1 3 1 0),
    some (.jcc64Imm .ne 3 1845 255), some (.stx .b8 2 1 16), some (.ja (-3494)), some (.ldx .b1 3 1 0),
    some (.jcc64Imm .ne 3 1875 255), some (.stx .b8 2 1 8), some (.ldx .b8 3 1 80), some (.alu64Reg .add 1 3),
    some (.alu64Imm .add 1 10343), some (.alu64Imm .and 1 (-8)), some (.ldx .b1 3 1 0),
    some (.jcc64Imm .ne 3 1877 255), some (.stx .b8 2 1 16), some (.ldx .b8 3 1 80), some (.alu64Reg .add 1 3),
    some (.alu64Imm .add 1 10343), some (.alu64Imm .and 1 (-8)), some (.ldx .b1 3 1 0),
    some (.jcc64Imm .ne 3 1879 255), some (.stx .b8 2 1 24), some (.ldx .b8 3 1 80), some (.alu64Reg .add 1 3),
    some (.alu64Imm .add 1 10343), some (.alu64Imm .and 1 (-8)), some (.ldx .b1 3 1 0),
    some (.jcc64Imm .ne 3 1881 255), some (.stx .b8 2 1 32), some (.ja (-3519))]),
  (3883, #[some (.jcc64Imm .lt 9 1797 9), some (.jcc64Imm .lt 7 272 4), some (.alu64Imm .mov 8 3),
    some (.ldx .b8 1 4 80), some (.jcc64Imm .ne 1 466 165), some (.ldx .b1 2 4 196), some (.jcc64Imm .gt 2 464 2),
    some (.stx .b8 10 4 (-2080)), some (.jcc64Imm .eq 2 1909 0), some (.ldx .b1 1 0 17), some (.ldx .b8 9 0 9),
    some (.ldx .b8 3 10 (-2056)), some (.ldx .b8 4 10 (-2080)), some (.jcc64Reg .eq 4 3 2020),
    some (.ldx .b8 5 3 80), some (.jcc64Imm .ne 5 455 165), some (.ldx .b1 5 3 196), some (.jcc64Imm .gt 5 453 2),
    some (.jcc64Imm .eq 5 1899 0), some (.alu64Imm .mov 8 0), some (.jcc64Imm .eq 2 1181 2),
    some (.jcc64Imm .eq 5 1180 2), some (.ldx .b8 4 10 (-2080)), some (.ldx .b8 5 4 152),
    some (.jcc64Reg .ge 5 9 1329)]),
  (3984, #[some (.jcc64Imm .le 9 242 31), some (.jcc64Imm .lt 7 244 2), some (.ldx .b8 6 4 80),
    some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-32)), some (.callImm 11537), some (.ldx .b4 1 10 (-32)),
    some (.jcc64Imm .eq 1 871 1), some (.alu64Imm .add 6 128), some (.ldx .b8 1 10 (-24)), some (.alu64Reg .mul 1 6),
    some (.ldx .b8 6 10 (-16)), some (.lddw 2 4607182418800017408), none, some (.jcc64Reg .eq 6 2 565)]),
  (4122, #[some (.alu64Imm .mov 9 4), some (.ldx .b8 2 4 120), some (.jcc64Reg .ne 2 1 (-293)),
    some (.ldx .b8 1 0 16), some (.ldx .b8 2 4 128), some (.jcc64Reg .ne 2 1 (-296)), some (.alu64Imm .mov 6 0),
    some (.ldx .b8 1 0 24), some (.ldx .b8 2 4 136), some (.jcc64Reg .ne 2 1 (-340)), some (.ldx .b8 1 0 32),
    some (.ldx .b8 2 4 144), some (.jcc64Reg .ne 2 1 (-343)), some (.ldx .b8 1 0 80), some (.jcc64Imm .ne 1 870 355)]),
  (4266, #[some (.alu64Reg .mov 1 4), some (.alu64Imm .add 1 221), some (.alu64Reg .mov 0 4),
    some (.ldx .b8 2 4 120), some (.lddw 4 6922371884362248960), none, some (.jcc64Reg .eq 2 4 444),
    some (.jcc64Imm .ne 2 473 0)]),
  (4355, #[some (.alu64Reg .mov 9 6), some (.alu64Imm .mov 0 0), some (.alu64Reg .mov 1 8),
    some (.alu64Imm .lsh 1 32), some (.alu64Imm .rsh 1 32), some (.jcc64Imm .eq 1 (-563) 26)]),
  (4564, #[some (.ldx .b8 3 10 (-2064)), some (.ldx .b8 2 3 8), some (.lddw 4 9548101793880775430), none,
    some (.jcc64Reg .ne 2 4 13), some (.ldx .b8 2 3 16), some (.lddw 4 3873122370134698235), none,
    some (.jcc64Reg .ne 2 4 9), some (.ldx .b8 2 3 24), some (.lddw 4 6141761017446253786), none,
    some (.jcc64Reg .ne 2 4 5), some (.alu64Imm .mov 7 1), some (.ldx .b8 2 3 32), some (.lddw 4 72057594053697688),
    none, some (.jcc64Reg .eq 2 4 1), some (.alu64Imm .mov 7 0), some (.alu64Imm .mov 6 3),
    some (.ldx .b8 2 10 (-2072)), some (.ldx .b8 4 2 80), some (.jcc64Imm .ne 4 1969 165), some (.ldx .b1 4 2 196),
    some (.jcc64Imm .gt 4 1267 2), some (.alu64Imm .mov 6 0), some (.jcc64Imm .ne 4 573 0), some (.ldx .b8 0 2 72),
    some (.jcc64Reg .lt 0 1 1963), some (.alu64Reg .mov 5 3), some (.alu64Imm .add 5 8), some (.alu64Reg .mov 4 2),
    some (.alu64Imm .add 4 88), some (.jcc64Imm .eq 7 23 0), some (.stImm .b1 2 196 1), some (.ldx .b8 3 5 0),
    some (.ldx .b8 6 5 8), some (.ldx .b8 7 5 16), some (.ldx .b8 5 5 24), some (.stx .b8 4 5 24),
    some (.stx .b8 4 7 16), some (.stx .b8 4 6 8), some (.stx .b8 4 3 0), some (.ldx .b8 3 8 0),
    some (.ldx .b8 4 8 8), some (.ldx .b8 5 8 16), some (.ldx .b8 6 8 24), some (.stx .b8 2 6 144),
    some (.stx .b8 2 5 136), some (.stx .b8 2 4 128), some (.stx .b8 2 3 120), some (.stx .b8 2 1 201),
    some (.alu64Reg .sub 0 1), some (.stx .b8 2 0 152), some (.stImm .b1 2 197 1), some (.alu64Imm .mov 0 0),
    some (.ja (-823)), some (.ldx .b8 1 3 40), some (.lddw 0 10637895772709248262), none,
    some (.jcc64Reg .ne 1 0 1048), some (.ldx .b8 1 3 48), some (.lddw 0 12428223917890587609), none,
    some (.jcc64Reg .ne 1 0 1044), some (.ldx .b8 1 3 56), some (.lddw 0 10463932726783620124), none,
    some (.jcc64Reg .ne 1 0 1040), some (.ldx .b8 1 3 64), some (.lddw 0 12178014311288245306), none,
    some (.jcc64Reg .ne 1 0 1036), some (.alu64Imm .mov 9 2), some (.ldx .b8 1 3 80),
    some (.jcc64Imm .ne 1 (-848) 82), some (.ldx .b1 1 3 133), some (.jcc64Imm .ne 1 (-850) 1),
    some (.stImm .b1 2 196 1), some (.ldx .b8 1 5 0), some (.ldx .b8 3 5 8), some (.ldx .b8 0 5 16),
    some (.ldx .b8 5 5 24), some (.stx .b8 4 5 24), some (.stx .b8 4 0 16), some (.stx .b8 4 3 8),
    some (.stx .b8 4 1 0), some (.ldx .b8 1 8 0), some (.ldx .b8 3 8 8), some (.ldx .b8 4 8 16),
    some (.ldx .b8 5 8 24), some (.stx .b8 2 5 144), some (.stx .b8 2 4 136), some (.stx .b8 2 3 128),
    some (.stx .b8 2 1 120), some (.alu64Imm .mov 0 0), some (.ja (-863))]),
  (4747, #[some (.alu64Imm .mov 9 4), some (.ldx .b8 4 10 (-2056)), some (.ldx .b8 2 4 8), some (.ldx .b8 5 1 0),
    some (.jcc64Reg .ne 5 2 (-920)), some (.ldx .b8 2 4 16), some (.ldx .b8 5 1 8), some (.jcc64Reg .ne 5 2 (-923)),
    some (.alu64Imm .mov 6 0), some (.ldx .b8 2 4 24), some (.ldx .b8 5 1 16), some (.jcc64Reg .ne 5 2 (-967)),
    some (.ldx .b8 2 4 32), some (.ldx .b8 1 1 24), some (.jcc64Reg .ne 1 2 (-970)), some (.ldx .b8 1 4 80),
    some (.jcc64Imm .ne 1 116 355)]),
  (4846, #[some (.alu64Imm .mov 6 3), some (.alu64Imm .mov 9 0), some (.jcc64Imm .ne 8 (-1057) 165),
    some (.ldx .b1 2 4 196), some (.jcc64Imm .gt 2 (-1059) 2), some (.jcc64Imm .eq 2 434 0), some (.ldx .b1 2 4 197),
    some (.jcc64Imm .ne 2 304 1), some (.ldx .b8 2 4 72), some (.jcc64Reg .lt 2 1 274), some (.stx .b8 4 1 201),
    some (.alu64Reg .sub 2 1), some (.stx .b8 4 2 152), some (.alu64Imm .mov 0 0), some (.ja (-1063))]),
  (4880, #[some (.ldx .b1 2 4 1), some (.jcc64Imm .eq 2 1923 0), some (.ldx .b8 4 0 72), some (.ldx .b8 2 3 72),
    some (.alu64Reg .add 2 4), some (.stx .b8 3 2 72), some (.alu64Imm .add 0 40), some (.alu64Reg .mov 1 0),
    some (.alu64Imm .mov 2 0), some (.alu64Imm .mov 3 48), some (.callSyscall 930151202), some (.alu64Imm .mov 0 0),
    some (.ja (-1095))]),
  (5007, #[some (.ldx .b1 1 0 1), some (.jcc64Imm .eq 1 1796 0), some (.alu64Reg .mov 4 5),
    some (.jcc64Imm .eq 8 521 0), some (.jcc64Reg .eq 4 3 520), some (.ldx .b8 1 10 (-2088)),
    some (.alu64Reg .sub 1 8), some (.stx .b8 4 1 152), some (.ldx .b8 1 3 80), some (.alu64Imm .mov 9 0),
    some (.alu64Imm .mov 6 3), some (.jcc64Imm .ne 1 (-1227) 165), some (.ldx .b8 1 3 152),
    some (.alu64Reg .add 1 8), some (.stx .b8 3 1 152), some (.alu64Imm .mov 0 0), some (.ldx .b1 1 5 197),
    some (.jcc64Imm .ne 1 (-1227) 1), some (.ldx .b8 1 5 72), some (.alu64Reg .sub 1 8), some (.stx .b8 5 1 72),
    some (.ldx .b8 1 3 72), some (.alu64Reg .add 1 8), some (.stx .b8 3 1 72), some (.ja (-1234))]),
  (5237, #[some (.alu64Imm .mov 6 3), some (.ldx .b8 2 4 88), some (.ldx .b8 0 3 88),
    some (.jcc64Reg .ne 2 0 (-886)), some (.stx .b8 10 9 (-2088)), some (.alu64Reg .mov 9 7), some (.ldx .b8 0 3 96),
    some (.ldx .b8 7 4 96), some (.jcc64Reg .ne 7 0 (-891)), some (.ldx .b8 0 3 104), some (.ldx .b8 7 4 104),
    some (.jcc64Reg .ne 7 0 (-894)), some (.ldx .b8 0 3 112), some (.ldx .b8 7 4 112),
    some (.jcc64Reg .ne 7 0 (-897)), some (.alu64Imm .mov 6 3), some (.ldx .b8 0 10 (-2064)), some (.ldx .b8 7 0 8),
    some (.jcc64Reg .ne 7 2 (-901)), some (.ldx .b8 2 10 (-2080)), some (.ldx .b8 2 2 96), some (.ldx .b8 7 0 16),
    some (.jcc64Reg .ne 7 2 (-905)), some (.ldx .b8 2 10 (-2080)), some (.ldx .b8 2 2 104), some (.ldx .b8 7 0 24),
    some (.jcc64Reg .ne 7 2 (-909)), some (.ldx .b8 2 10 (-2080)), some (.ldx .b8 2 2 112), some (.ldx .b8 7 0 32),
    some (.jcc64Reg .ne 7 2 (-913)), some (.alu64Imm .mov 6 0), some (.ldx .b8 2 0 80),
    some (.jcc64Imm .ne 2 1861 82), some (.ldx .b1 2 0 133), some (.jcc64Imm .eq 2 1075 1)]),
  (5532, #[some (.ldx .b8 1 4 40), some (.lddw 2 10637895772709248262), none, some (.jcc64Reg .ne 1 2 29),
    some (.ldx .b8 1 4 48), some (.lddw 2 12428223917890587609), none, some (.jcc64Reg .ne 1 2 25),
    some (.ldx .b8 1 4 56), some (.lddw 2 10463932726783620124), none, some (.jcc64Reg .ne 1 2 21),
    some (.ldx .b8 1 4 64), some (.lddw 2 12178014311288245306), none, some (.jcc64Reg .ne 1 2 17),
    some (.ldx .b8 1 3 40), some (.lddw 2 10637895772709248262), none, some (.jcc64Reg .ne 1 2 13),
    some (.ldx .b8 1 3 48), some (.lddw 2 12428223917890587609), none, some (.jcc64Reg .ne 1 2 9),
    some (.ldx .b8 1 3 56), some (.lddw 2 10463932726783620124), none, some (.jcc64Reg .ne 1 2 5),
    some (.alu64Imm .mov 0 0), some (.ldx .b8 1 3 64), some (.lddw 2 12178014311288245306), none,
    some (.jcc64Reg .eq 1 2 (-1767))]),
  (5695, #[some (.alu64Imm .lsh 3 3), some (.alu64Reg .mov 4 10), some (.alu64Imm .add 4 (-2072)),
    some (.alu64Reg .add 4 3), some (.ldx .b8 3 4 0), some (.stx .b8 2 3 16), some (.alu64Imm .add 1 8),
    some (.ja (-5341))]),
  (5712, #[some (.alu64Imm .lsh 3 3), some (.alu64Reg .mov 4 10), some (.alu64Imm .add 4 (-2072)),
    some (.alu64Reg .add 4 3), some (.ldx .b8 3 4 0), some (.stx .b8 2 3 16), some (.alu64Imm .add 1 8),
    some (.ldx .b1 3 1 0), some (.jcc64Imm .eq 3 (-2000) 255), some (.alu64Imm .lsh 3 3), some (.alu64Reg .mov 4 10),
    some (.alu64Imm .add 4 (-2072)), some (.alu64Reg .add 4 3), some (.ldx .b8 3 4 0), some (.stx .b8 2 3 24),
    some (.alu64Imm .add 1 8), some (.ja (-5367))]),
  (5747, #[some (.alu64Imm .lsh 3 3), some (.alu64Reg .mov 4 10), some (.alu64Imm .add 4 (-2072)),
    some (.alu64Reg .add 4 3), some (.ldx .b8 3 4 0), some (.stx .b8 2 3 24), some (.alu64Imm .add 1 8),
    some (.ldx .b1 3 1 0), some (.jcc64Imm .eq 3 (-1881) 255), some (.alu64Imm .lsh 3 3), some (.alu64Reg .mov 4 10),
    some (.alu64Imm .add 4 (-2072)), some (.alu64Reg .add 4 3), some (.ldx .b8 3 4 0), some (.stx .b8 2 3 32),
    some (.alu64Imm .add 1 8), some (.ja (-5402))]),
  (6348, #[some (.alu64Imm .mov 6 18), some (.ldx .b1 2 0 132), some (.jcc64Reg .ne 1 2 (-1996)),
    some (.alu64Reg .mov 7 10), some (.alu64Imm .add 7 (-2040)), some (.ldx .b8 0 10 (-2048)), some (.ldx .b8 1 0 8),
    some (.ldx .b8 2 10 (-2080)), some (.ldx .b1 2 2 160), some (.jcc64Imm .ne 2 46 1), some (.ldx .b8 2 10 (-2080)),
    some (.ldx .b8 2 2 164), some (.jcc64Reg .ne 2 1 43)]),
  (6404, #[some (.alu64Imm .mov 6 4), some (.ldx .b8 2 10 (-2080)), some (.ldx .b8 2 2 120),
    some (.jcc64Reg .ne 2 1 (-487)), some (.ldx .b8 1 0 16), some (.ldx .b8 2 10 (-2080)), some (.ldx .b8 2 2 128),
    some (.jcc64Reg .ne 2 1 (-491)), some (.ldx .b8 1 0 24), some (.ldx .b8 2 10 (-2080)), some (.ldx .b8 2 2 136),
    some (.jcc64Reg .ne 2 1 (-495)), some (.ldx .b8 1 0 32), some (.ldx .b8 2 10 (-2080)), some (.ldx .b8 2 2 144),
    some (.alu64Imm .mov 8 0), some (.jcc64Reg .ne 2 1 (-2066)), some (.ldx .b8 1 0 80),
    some (.jcc64Imm .ne 1 147 355)]),
  (6570, #[some (.ldx .b1 1 0 1), some (.jcc64Imm .eq 1 594 0), some (.ldx .b8 1 10 (-2088)),
    some (.jcc64Imm .eq 1 389 0), some (.ldx .b8 1 10 (-2080)), some (.jcc64Reg .eq 1 3 387),
    some (.ldx .b8 1 10 (-2088)), some (.alu64Reg .sub 5 1), some (.ldx .b8 1 10 (-2080)), some (.stx .b8 1 5 152),
    some (.ldx .b8 1 3 80), some (.jcc64Imm .ne 1 552 165), some (.ldx .b8 1 3 152), some (.ldx .b8 2 10 (-2088)),
    some (.alu64Reg .add 1 2), some (.stx .b8 3 1 152), some (.ldx .b8 1 10 (-2080)), some (.ldx .b1 1 1 197),
    some (.jcc64Imm .ne 1 8 1), some (.ldx .b8 2 10 (-2080)), some (.ldx .b8 1 2 72), some (.ldx .b8 4 10 (-2088)),
    some (.alu64Reg .sub 1 4), some (.stx .b8 2 1 72), some (.ldx .b8 1 3 72), some (.alu64Reg .add 1 4),
    some (.stx .b8 3 1 72), some (.alu64Imm .mov 8 26), some (.ja (-2244))]),
  (6963, #[some (.ldx .b8 1 10 (-2080)), some (.ldx .b8 1 1 40), some (.lddw 2 10637895772709248262), none,
    some (.jcc64Reg .ne 1 2 148), some (.ldx .b8 1 10 (-2080)), some (.ldx .b8 1 1 48),
    some (.lddw 2 12428223917890587609), none, some (.jcc64Reg .ne 1 2 143), some (.ldx .b8 1 10 (-2080)),
    some (.ldx .b8 1 1 56), some (.lddw 2 10463932726783620124), none, some (.jcc64Reg .ne 1 2 138),
    some (.ldx .b8 1 10 (-2080)), some (.ldx .b8 1 1 64), some (.lddw 2 12178014311288245306), none,
    some (.jcc64Reg .ne 1 2 133), some (.ldx .b8 1 3 40), some (.lddw 2 10637895772709248262), none,
    some (.jcc64Reg .ne 1 2 129), some (.ldx .b8 1 3 48), some (.lddw 2 12428223917890587609), none,
    some (.jcc64Reg .ne 1 2 125), some (.ldx .b8 1 3 56), some (.lddw 2 10463932726783620124), none,
    some (.jcc64Reg .ne 1 2 121), some (.ldx .b8 1 3 64), some (.lddw 2 12178014311288245306), none,
    some (.jcc64Reg .ne 1 2 117), some (.alu64Imm .mov 8 26), some (.ja (-2646))]),
  (11537, #[some (.alu64Reg .mov 6 1), some (.stImm .b4 10 (-4) 0), some (.stImm .b4 10 (-7) 0),
    some (.alu64Reg .mov 2 10), some (.alu64Imm .add 2 (-24)), some (.alu64Imm .mov 7 0), some (.lddw 1 4295070680),
    none, some (.alu64Imm .mov 3 0), some (.alu64Imm .mov 4 17), some (.callSyscall 331461893),
    some (.jcc64Imm .eq 0 3 0)]),
  (11552, #[some (.ldx .b8 1 10 (-8)), some (.stx .b8 6 1 24), some (.ldx .b8 1 10 (-16)), some (.stx .b8 6 1 16),
    some (.ldx .b8 1 10 (-24)), some (.stx .b8 6 1 8), some (.stx .b4 6 7 0), some (.exit)])]

/-! ## Contexts -/

/-- The configuration of the program with `virtual_address_space_adjustments`, as on mainnet: frames lie
side by side. -/
def config : AgaveConfig :=
  { textVaddr := 4294967584, maxCallDepth := 64, stackFrameSize := 4096, enableStackFrameGaps := false }

/-- The first `size` bytes of the input, of which `known` are given. -/
def context (known : List (Nat × UInt8)) (size : Nat) (keys : List UInt32 := []) (sysvars : List SvShape := [])
    (ro : List (Nat × UInt8) := []) : Ctx :=
  { ver := .v0, cfg := config, code := codeTable
    stack := ⟨0x200000000, 131072⟩, heap := ⟨0x300000000, 32768⟩, input := ⟨0x400000000, size⟩
    rodata := ⟨4294967584, 105456⟩, known, ro, keys, sysvars }

/-- The first machine of a run. Register 2 is variable 0. -/
def start : St :=
  { pc := 225
    regs := #[.k 0, .k 0x400000000, .var 0, .k 0, .k 0, .k 0, .k 0, .k 0, .k 0, .k 0, .k 0x200001000]
    frames := #[], stack := [], heap := [], input := [], used := 0, steps := 0 }

/-! ## Expressions and conditions -/

/-- The address the program computes for what follows an account of `n` bytes whose record is at `p`. -/
def behind (p n : E) : E :=
  .alu false true .and (.alu false true .add (.alu false false .add p n) (.k 10343)) (.k 18446744073709551608)

def plus (e : E) (k : UInt64) : E := match e with | .k a => .k (a + k) | e => .alu false true .add e (.k k)

def eqWord (a b : E) (t : Bool) : List Cond := [.jcc false .ne a b (!t), .jcc false .ne b a (!t)]

/-- The keys at `a` and `b` are the same. -/
def sameKey (a b : Nat) : List Cond :=
  [0, 8, 16, 24].flatMap fun i => eqWord (.rd .b8 (a + i)) (.rd .b8 (b + i)) true

/-- The byte at `i` is `v`, as the branches ask. -/
def isByte (i : Nat) (v : UInt64) : List Cond := [.jcc false .ne (.rd .b1 i) (.k v) false]

/-- An account in use: neither frozen nor uninitialized. -/
def inUse (i : Nat) : List Cond :=
  [.jcc false .gt (.rd .b1 i) (.k 2) false, .jcc false .eq (.rd .b1 i) (.k 0) false, .jcc false .eq (.rd .b1 i) (.k 2) false]

/-- Owned by the token program. -/
def ownedBy (h : Nat) : List Cond :=
  [(0, 10637895772709248262), (8, 12428223917890587609), (16, 10463932726783620124), (24, 12178014311288245306)].flatMap
    fun (i, w) => [.jcc false .ne (.rd .b8 (h + 40 + i)) (.k w) false, .jcc false .eq (.rd .b8 (h + 40 + i)) (.k w) true]

/-! ## The layouts of a transfer -/

/-- Which accounts of a transfer repeat an earlier one, by its place in the list. -/
structure Layout where
  /-- TransferChecked, whose second account is the mint. -/
  checked : Bool
  /-- The account the authority repeats, if it does. -/
  auth : Option Nat
  /-- One account more than the program needs, and the one it repeats, if it does. -/
  extra : Option (Option Nat)
  deriving DecidableEq, Repr

structure Kind where
  native : Bool
  delegate : Bool
  zero : Bool
  deriving DecidableEq, Repr

def kinds : List Kind :=
  [false, true].flatMap fun n => [false, true].flatMap fun d => [false, true].map fun z => ⟨n, d, z⟩

namespace Layout
variable (l : Layout)

def dst : Nat := if l.checked then 20936 else 10512
/-- Where the authority's entry is. -/
def tail : Nat := l.dst + 10504
/-- The record of an account by its place in the list. -/
def record : Nat → Nat
  | 0 => 8
  | 1 => 10512
  | 2 => if l.checked then 20936 else l.tail
  | _ => l.tail
def auth' : Nat := match l.auth with | none => l.tail | some j => l.record j
def count : Nat := (if l.checked then 4 else 3) + (if l.extra.isSome then 1 else 0)
/-- What does not move with the length of an account. -/
def size : Nat := l.tail + (if l.auth.isNone then 88 else 8)

def known : List (Nat × UInt8) :=
  u64Known 0 l.count.toUInt64 ++ u64Known 88 165 ++ u64Known (l.dst + 80) 165 ++
  (if l.checked then u64Known 10592 82 else []) ++
  (match l.auth with | none => [] | some j => [(l.tail, j.toUInt8)])

/-- The address behind the authority's entry. -/
def ptr1 : E :=
  match l.auth with
  | none => behind (.k (0x400000000 + l.tail.toUInt64)) (.rd .b8 (l.tail + 80))
  | some _ => .k (0x400000000 + l.tail.toUInt64 + 8)

/-- The address of the instruction data's length. -/
def ptr2 : E :=
  match l.extra with
  | none => l.ptr1
  | some none => behind l.ptr1 (.var 1)
  | some (some _) => plus l.ptr1 8

/-- Loads behind `size`: variable 1 is the size of the additional account, 2 that of the instruction
data, 3 the amount and 4 the decimals. -/
def looks : List Look :=
  (match l.extra with
    | none => []
    | some none => [⟨l.ptr1, 0, .b1, .k 255⟩, ⟨l.ptr1, 80, .b8, .var 1⟩]
    | some (some j) => [⟨l.ptr1, 0, .b1, .k j.toUInt64⟩]) ++
  [⟨l.ptr2, 0, .b8, .var 2⟩, ⟨l.ptr2, 8, .b1, .k (if l.checked then 12 else 3)⟩] ++
  (if l.checked then [⟨l.ptr2, 9, .b8, .var 3⟩, ⟨l.ptr2, 17, .b1, .var 4⟩] else [⟨plus l.ptr2 9, 0, .b8, .var 3⟩])

/-- What every transfer asks for. -/
def conds : List Cond :=
  let ixn := plus (.var 2) 18446744073709551615
  [.jcc false .eq (.var 2) (.k 0) false, .jcc false .lt ixn (.k (if l.checked then 9 else 8)) false,
    .jcc false .lt (.rd .b8 160) (.var 3) false, .jcc false .ge (.rd .b8 160) (.var 3) true] ++
  isByte l.dst 255 ++ inUse 204 ++ inUse (l.dst + 196) ++
  (if l.auth.isNone then isByte l.tail 255 ++ eqWord (.rd .b8 (l.tail + 80)) (.k 355) false else []) ++
  [.jcc false .eq (.rd .b1 (l.auth' + 1)) (.k 0) false] ++
  sameKey 96 (l.dst + 88) ++ sameKey 128 (l.auth' + 8) ++
  (if l.checked then isByte 10512 255 ++ sameKey 96 10520 ++ [.jcc false .eq (.rd .b1 10645) (.k 1) true] ++
    eqWord (.var 4) (.rd .b1 10644) true else []) ++
  ownedBy 8 ++ ownedBy l.dst

/-- What makes a transfer one of kind `k`. A delegate that is the authority takes another path. -/
def kind (k : Kind) : List Cond :=
  [.jcc false .eq (.var 3) (.k 0) k.zero, .jcc false .ne (.rd .b1 205) (.k 1) (!k.native),
    .jcc false .ne (.rd .b1 168) (.k 1) (!k.delegate)] ++
  (if k.delegate then eqWord (.rd .b8 172) (.rd .b8 (l.auth' + 8)) false else [])

/-- The compute units, as the validator's native path bills them. -/
def units (k : Kind) : Nat :=
  (match l.extra with
    | some x => (if l.checked then 180 else 143) + (if l.auth.isSome then 2 else 0) + (if x.isSome then 2 else 0)
    | none => if l.checked then 187 else 138) +
  (if k.zero then 11 + (if l.checked then 2 else 0) else if k.native then 7 + (if l.checked then 1 else 0) else 0) +
  (if k.delegate then 2 + (if l.checked then 1 else 0) else 0)

/-- The stores of a transfer. -/
def stores (k : Kind) : Log :=
  let sub a := E.alu false false .sub (.rd .b8 a) (.var 3)
  let add a := E.alu false false .add (.rd .b8 a) (.var 3)
  if k.zero then [] else
    (if k.native then [(l.dst + 72, .b8, add (l.dst + 72)), (80, .b8, sub 80)] else []) ++
    [(l.dst + 152, .b8, add (l.dst + 152)), (160, .b8, sub 160)]

/-- Some condition of `acc` is the opposite of one of kind `k`. -/
def denies (acc : List Cond) (k : Kind) : Bool :=
  acc.any fun
    | .jcc w c a b t => (l.kind k).contains (.jcc w c a b (!t))
    | _ => false

/-- What the end of a path has to be, for every kind its conditions allow. -/
def leaf (acc : List Cond) : Out → Bool
  | .exit σ => kinds.all fun k => l.denies acc k ||
      decide (σ.reg 0 = .k 0 ∧ σ.used = l.units k ∧ σ.input = l.stores k)
  | _ => false

def ok : Bool :=
  explore (context l.known l.size) l.conds l.looks (fun _ => false) (fun acc => kinds.all (l.denies acc)) l.leaf
    210 [] start

end Layout

/-- The authority is the source, the destination or an account of its own, and there may be one account
more, any of those before or another one. An authority of its own and no account more is the layout of
`TokenFastPath.transfer_instr`. -/
def layouts : List Layout :=
  [false, true].flatMap fun c =>
    let m := if c then 1 else 0
    [some 0, some (1 + m), none].flatMap fun a =>
      ((if a.isNone then [] else [none]) ++ [some none, some (some 0), some (some (1 + m))] ++ (if c then [some (some 1)] else []) ++
        (if a.isNone then [some (some (2 + m))] else [])).map fun x => ⟨c, a, x⟩


/-! ## CloseAccount

The account at 8, the destination at 10512, then the owner, or the close authority if the account has
one. Neither the destination nor the owner has a known size. -/

structure Closing where
  native : Bool
  /-- The account has a close authority. -/
  other : Bool
  deriving DecidableEq, Repr

def closings : List Closing := [⟨false, false⟩, ⟨false, true⟩, ⟨true, false⟩, ⟨true, true⟩]

namespace Closing

def size : Nat := 10600

def known : List (Nat × UInt8) := u64Known 0 3 ++ u64Known 88 165

/-- The address of the third account's entry. -/
def ptr1 : E := behind (.k 17179879696) (.rd .b8 10592)
/-- The address of the instruction data's length. The third account repeats the destination if `same`. -/
def ptr2 (same : Bool) : E := if same then plus ptr1 8 else behind ptr1 (.var 5)

/-- Variables 1 to 4 are the key of the third account, 5 the size of its data and 6 that of the
instruction data. -/
def looks (same : Bool) : List Look :=
  (if same then [⟨ptr1, 0, .b1, .k 1⟩]
    else [⟨ptr1, 0, .b1, .k 255⟩, ⟨ptr1, 1, .b1, .k 1⟩, ⟨ptr1, 8, .b8, .var 1⟩, ⟨ptr1, 16, .b8, .var 2⟩,
      ⟨ptr1, 24, .b8, .var 3⟩, ⟨ptr1, 32, .b8, .var 4⟩, ⟨ptr1, 80, .b8, .var 5⟩]) ++
  [⟨ptr2 same, 0, .b8, .var 6⟩, ⟨ptr2 same, 8, .b1, .k 9⟩]

def conds (same : Bool) : List Cond :=
  [.jcc false .eq (.var 6) (.k 0) false, .jcc false .gt (.rd .b1 204) (.k 2) false,
    .jcc false .eq (.rd .b1 204) (.k 0) false, .jcc false .eq (.rd .b8 128) (.k 6922371884362248960) false,
    .jcc false .ne (.rd .b8 128) (.k 0) true, .jcc false .ne (if same then .rd .b8 10592 else .var 5) (.k 355) true] ++
  isByte 10512 255 ++ [.jcc false .ne (.rd .b8 10592) (.k 165) true] ++
  (if same then [.jcc false .eq (.rd .b1 10513) (.k 0) false] else [])

/-- The words of the third account's key. -/
def key (same : Bool) (i : Nat) : E := if same then .rd .b8 (10520 + 8 * i) else .var (1 + i)

/-- What makes a close one of kind `c`: who may close the account, and that one of tokens is empty. -/
def kind (same : Bool) (c : Closing) : List Cond :=
  [.jcc false .eq (.rd .b1 205) (.k 1) c.native, .jcc false .eq (.rd .b1 225) (.k 1) c.other] ++
  (if c.native then [] else [.jcc false .ne (.rd .b8 160) (.k 0) false]) ++
  (List.range 4).flatMap fun i => eqWord (.rd .b8 ((if c.other then 229 else 128) + 8 * i)) (key same i) true

def units (same : Bool) (c : Closing) : Nat :=
  (if same then 120 else 118) - (if c.native then 2 else 0) - (if c.other then 1 else 0)

def denies (same : Bool) (acc : List Cond) (c : Closing) : Bool :=
  acc.any fun
    | .jcc w j a b t => (kind same c).contains (.jcc w j a b (!t))
    | _ => false

/-- The machine before `sol_memset_`, which clears the owner, the lamports and the size in the record of
the account. The call costs eleven units, and three instructions follow. -/
def leaf (same : Bool) (acc : List Cond) : Out → Bool
  | .next σ => closings.all fun c => denies same acc c ||
      decide (σ.pc = 4890 ∧ σ.frames.size = 0 ∧ σ.reg 1 = .k 0x400000030 ∧ σ.reg 2 = .k 0 ∧ σ.reg 3 = .k 48 ∧
        σ.used + 14 = units same c ∧ σ.input = [(10584, .b8, .alu false false .add (.rd .b8 10584) (.rd .b8 80))])
  | _ => false

def ok (same : Bool) : Bool :=
  explore (context known size) (conds same) (looks same) (· == 4890) (fun acc => closings.all (denies same acc))
    (leaf same) 120 [] start

end Closing

/-! ## SyncNative and InitializeAccount3

Nothing in their input moves. Both read the rent sysvar: variable 1 is the price of a byte, 2 the
exemption threshold and 3 the share that is burnt. -/

def rentVars : List SvShape := [⟨SYSVAR_RENT_ID, 1, 17⟩]

/-- Where the program keeps the id of the rent sysvar. -/
def rentId : List (Nat × UInt8) := (List.range 32).map fun i => (103096 + i, SYSVAR_RENT_ID.get! i)

/-- The lamports that make a token account exempt from rent. -/
def reserveE : E := .alu false false .mul (.var 1) (.k 293)

/-- The program ends well after `units`, with the stores `stores`, if the conditions `K` hold. -/
def runs (known : List (Nat × UInt8)) (size : Nat) (hints : List Bool) (K : List Cond) (units : Nat) (stores : Log) :
    Bool :=
  match run (context known size [SYS_SOL_MEMSET, SYS_SOL_GET_SYSVAR] rentVars rentId) none (fun _ => false) units units start hints [] with
  | .ok (.exit σ, _, c) => decide (σ.reg 0 = .k 0 ∧ σ.used = units ∧ σ.input = stores) && c.all K.contains
  | _ => false

/-- The rent is exempt with a threshold of 1. -/
def once : Cond := .jcc false .eq (.var 2) (.k 4607182418800017408) true

/-- The account holds at least the reserve. -/
def funded : List Cond := [.jcc false .lt (.rd .b8 80) (.alu false false .mul (.var 1) (.k 293)) false,
  .jcc false .lt (.rd .b8 80) (.alu false false .mul (.k 293) (.var 1)) false]

namespace Sync
def known : List (Nat × UInt8) := u64Known 0 1 ++ u64Known 88 165 ++ u64Known 10512 1 ++ [(10520, 17)]
def conds : List Cond := ownedBy 8 ++ inUse 204 ++ isByte 205 1 ++ [once] ++ funded
def stores : Log :=
  let reserve : E := .alu false false .mul (.k 293) (.var 1)
  [(160, .b8, .alu false false .sub (.rd .b8 80) reserve), (209, .b8, reserve)]
theorem ok : runs known 10553 [false, false, false, false, true, false, false, false, false] conds 201 stores = true := by
  decide +kernel
end Sync

namespace Init
def known : List (Nat × UInt8) :=
  u64Known 0 2 ++ u64Known 88 165 ++ u64Known 10592 82 ++ u64Known 20936 33 ++ [(20944, 18)]
/-- The account is uninitialized. -/
def conds : List Cond := isByte 10512 255 ++ [once, .jcc false .gt (.rd .b1 204) (.k 2) false, .jcc false .ne (.rd .b1 204) (.k 0) false] ++ funded
/-- Of the native mint the program looks at nothing but the address. -/
def other : List Cond := ownedBy 10512 ++ isByte 10645 1 ++ [.jcc false .ne (.rd .b8 10520) (.k 9548101793880775430) true]
def wrapped : List Cond := [.jcc false .ne (.rd .b8 10520) (.k 9548101793880775430) false,
  .jcc false .ne (.rd .b8 10528) (.k 3873122370134698235) false, .jcc false .ne (.rd .b8 10536) (.k 6141761017446253786) false,
  .jcc false .eq (.rd .b8 10544) (.k 72057594053697688) true]
/-- The owner from the instruction data and the address of the mint. -/
def keys : Log := [(128, .b8, .rd .b8 20945), (136, .b8, .rd .b8 20953), (144, .b8, .rd .b8 20961), (152, .b8, .rd .b8 20969)]
def mint : Log := [(96, .b8, .rd .b8 10520), (104, .b8, .rd .b8 10528), (112, .b8, .rd .b8 10536), (120, .b8, .rd .b8 10544)]
def used : Log := [(204, .b1, .k 1)]
def balance : Log :=
  let reserve : E := .alu false false .mul (.var 1) (.k 293)
  [(205, .b1, .k 1), (160, .b8, .alu false false .sub (.rd .b8 80) reserve), (209, .b8, reserve)]
theorem ok : runs known 21009 [false, true, true, false, false, false, false, false, false, false, false] (conds ++ other) 233
    (keys ++ mint ++ used) = true := by decide +kernel
theorem ok_wrapped : runs known 21009 [false, true, false, false, false, true, false, false, false] (conds ++ wrapped) 229
    (balance ++ keys ++ mint ++ used) = true := by decide +kernel
end Init

/-! ## The program -/

/-- What the paths need of the ELF file besides its `Certificate`. -/
structure Covers {elf : ByteArray} (c : Certificate elf) : Prop where
  vas : c.vasAdjust = true
  textAddr : c.image.textVaddr = 4294967584
  roAddr : c.image.rodataVaddr = 4294967584
  roSize : c.image.rodata.size = 105456
  calls : hasInternalCall c.prog = true
  code : (codeTable.all fun q => Token2022Static.checkRunSlots c.image.text q.1 q.2) = true
  rent : (rentId.all fun q => c.image.rodata.get! q.1 == q.2) = true

instance {elf : ByteArray} (c : Certificate elf) : Decidable (Covers c) :=
  decidable_of_iff (c.vasAdjust = true ∧ c.image.textVaddr = 4294967584 ∧ c.image.rodataVaddr = 4294967584 ∧
      c.image.rodata.size = 105456 ∧ hasInternalCall c.prog = true ∧
      (codeTable.all fun q => Token2022Static.checkRunSlots c.image.text q.1 q.2) = true ∧
      (rentId.all fun q => c.image.rodata.get! q.1 == q.2) = true)
    ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩, fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩

section Machine
variable {elf : ByteArray} {c : Certificate elf} (V : Covers c)
include V

theorem Covers.config : c.prog.cfg = config := by
  rw [c.decoded.2.2]
  simp [AgaveConfig.forElf, c.version, V.textAddr, V.vas, Version.lowerRodataVaddr, TokenLifecycle.config]

theorem Covers.fetch {pc : Nat} {i : Insn} (h : codeTable.fetch pc = some i) : Fetch c.prog pc i := by
  have all := V.code
  generalize codeTable = tbl at h all
  induction tbl with
  | nil => cases h
  | cons q rest ih =>
    obtain ⟨s, a⟩ := q
    rw [List.all_cons, Bool.and_eq_true] at all
    unfold Code.fetch at h
    split at h
    · rename_i hr
      have hk : pc - s < a.size := by omega
      have hs := List.all_eq_true.mp all.1 (pc - s) (List.mem_range.mpr hk)
      rw [show s + (pc - s) = pc by omega] at hs
      cases ha : a[pc - s]! with
      | none => rw [ha] at h; cases h
      | some j =>
        rw [ha] at h hs
        cases h
        unfold Token2022Static.checkSlot at hs
        cases hw : readRawWord c.image.text pc with
        | none => rw [hw] at hs; cases hs
        | some w =>
          rw [hw] at hs
          simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hs
          refine c.decoded.1.fetch hw hs.1 ?_
          cases e : decodeAtWithMode .v0 c.image.text pc false with
          | error _ => rw [e] at hs; exact nomatch hs.2
          | ok j => rw [e] at hs; exact congrArg Except.ok (Option.some.inj hs.2)
    · exact ih h all.2

theorem Covers.agrees (known : List (Nat × UInt8)) (size : Nat) (keys : List UInt32) (sv : List SvShape)
    (ro : List (Nat × UInt8)) : Agrees (context known size keys sv ro) c.prog where
  ver := c.decoded.1.version.symm
  cfg := V.config.symm
  code := fun _ _ h => V.fetch h

/-- The variables of a path: the second register, then what the path calls 1, 2 and so on. -/
def env (b : ByteArray) (r2 : UInt64) (vars : List UInt64) : Sym.Env := { ver := .v0, input := b, vars := r2 :: vars }

omit V in
theorem lookup_mem {l : List (Nat × UInt8)} {j : Nat} {v : UInt8} (h : lookup l j = some v) : (j, v) ∈ l := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    obtain ⟨i, w⟩ := y
    simp only [lookup] at h
    split at h
    · rename_i e; cases h; subst e; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

theorem Covers.stack (b : ByteArray) (cu : Int64) (r2 : UInt64) :
    (scenarioVm c.image c.prog b cu r2).mem.stack.data.size = 131072 := by
  change (zeroByteArray (if !hasInternalCall c.prog then 4096
    else if c.image.version.stackFrameGaps then 131072 else 65536)).size = 131072
  rw [V.calls, c.version]
  exact ElfReloc.zeroByteArray_size 131072

theorem Covers.start {b : ByteArray} {r2 : UInt64} {vars : List UInt64} {known : List (Nat × UInt8)} {size : Nat}
    {keys : List UInt32} {sv : List SvShape} {ro : List (Nat × UInt8)} (hs : size ≤ b.size)
    (hkn : ∀ x ∈ known, b.get! x.1 = x.2) (hro : ∀ x ∈ ro, x ∈ rentId) (cu : Int64) :
    Rel (context known size keys sv ro) (env b r2 vars) cu.toInt start (cut size (scenarioVm c.image c.prog b cu r2)) where
  pc := c.decoded.2.1
  nregs := rfl
  nsym := rfl
  regs := fun i hi => by
    have : (cut size (scenarioVm c.image c.prog b cu r2)).regs =
        #[0, 0x400000000, r2, 0, 0, 0, 0, 0, 0, 0, 0x200001000] := by
      simp [cut, scenarioVm, c.version, Version.manualStackFrameBump]
    rw [this]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10) with
      h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> rfl
  nframes := rfl
  frames := fun i hi => absurd hi (by simp [TokenLifecycle.start])
  cu := by simp [scenarioVm, cut, TokenLifecycle.start]
  stack := {
    vaddr := rfl
    size := V.stack b cu r2
    writable := rfl
    bytes := fun j _ => by simp [scenarioVm, cut, cutMem, TokenLifecycle.start, St.cell, Log.byteAt, E.eval, Ir.zeroByteArray_get!] }
  heap := {
    vaddr := rfl
    size := by simp [scenarioVm, cut, cutMem, context]
    writable := rfl
    bytes := fun j _ => by simp [scenarioVm, cut, cutMem, TokenLifecycle.start, St.cell, Log.byteAt, E.eval, Ir.zeroByteArray_get!] }
  input := {
    vaddr := rfl
    size := extract_size hs
    writable := rfl
    bytes := fun j hj => by
      change (b.extract 0 size).get! j = _
      rw [extract_get! hs hj]
      simp only [TokenLifecycle.start, St.cell, Log.byteAt, context]
      cases h : lookup known j with
      | none => simp [E.eval, env]
      | some v => simp [E.eval, hkn _ (lookup_mem h)] }
  rodata := {
    vaddr := by simp [scenarioVm, cut, cutMem, context, c.version, Version.lowerRodataVaddr, V.roAddr]
    size := V.roSize
    bytes := fun j v h _ => by
      have := List.all_eq_true.mp V.rent _ (hro _ (lookup_mem h))
      exact beq_iff_eq.mp this }
  next := rfl
  ext := fun i hi => absurd hi (Nat.not_lt_zero _)

theorem Covers.long {b : ByteArray} {size : Nat} (hs : size ≤ b.size) (cu : Int64) (r2 : UInt64) :
    Long size b (scenarioVm c.image c.prog b cu r2).mem where
  fits := hs
  size := rfl
  rest := fun _ _ => rfl
  vaddr := rfl
  writable := rfl
  stack := by rw [V.stack b cu r2]; exact (by decide : (0x200000000 : UInt64).toNat + 2 * 131072 ≤ 0x400000000)
  heap := by
    have h : (scenarioVm c.image c.prog b cu r2).mem.heap.data.size = 32768 := by
      simp [scenarioVm]
    rw [h]; exact (by decide : (0x300000000 : UInt64).toNat + 32768 ≤ 0x400000000)
  rodata := by
    have h1 : (scenarioVm c.image c.prog b cu r2).mem.rodata.vaddr = 4294967584 := by
      simp [scenarioVm, c.version, Version.lowerRodataVaddr, V.roAddr]
    have h2 : (scenarioVm c.image c.prog b cu r2).mem.rodata.data.size = 105456 := V.roSize
    rw [h1, h2]; decide
  ext := rfl

/-- `Trail.sound` for a path without syscalls. -/
theorem Covers.follow {b : ByteArray} {r2 : UInt64} {vars : List UInt64} {known : List (Nat × UInt8)} {size : Nat}
    {T : List Look} {o : Out} (tr : Trail (context known size) T (env b r2 vars) TokenLifecycle.start o)
    (small : b.size < 2 ^ 63) (hs : size ≤ b.size) (hkn : ∀ x ∈ known, b.get! x.1 = x.2)
    (hl : ∀ x ∈ T, x.holds size (env b r2 vars)) (sys : SyscallHandler) (cu : Int64) (hb : (o.st.used : Int) ≤ cu.toInt) :
    ∃ s, Rel (context known size) (env b r2 vars) cu.toInt o.st (cut size s) ∧ Long size b s.mem ∧
      ∀ fuel, runFuel c.prog sys (o.st.used + fuel) (scenarioVm c.image c.prog b cu r2) = o.after c.prog sys fuel s := by
  have A : Agrees (context known size) c.prog := V.agrees ..
  have R0 : Rel (context known size) (env b r2 vars) cu.toInt TokenLifecycle.start
      (cut (context known size).input.size (scenarioVm c.image c.prog b cu r2)) :=
    V.start hs hkn (by intro x h; cases h) cu
  have S : SysOkOn (context known size).keys (context known size).cfg [] (context known size).height
      (context known size).crypto sys := sysOk_nil ..
  have W : SvRel (context known size) (env b r2 vars) [] := SvRel.nil rfl _ _
  have L : Long (context known size).input.size (env b r2 vars).input (scenarioVm c.image c.prog b cu r2).mem := V.long hs cu r2
  obtain ⟨s, R, L, n, hn, run⟩ := Trail.sound A rfl S W rfl small hl tr hb _ R0 L
  refine ⟨s, R, L, fun fuel => ?_⟩
  have : n = o.st.used := by change 0 + n = _ at hn; omega
  rw [← this]
  exact run fuel

omit V in
theorem units_spent {x cu : Int64} {n : Nat} (h : x.toInt = cu.toInt - n) (hn : (n : Int) ≤ cu.toInt) :
    x = cu - Int64.ofInt n := by
  have hl := cu.toInt_lt
  have hc : (Int64.ofInt n).toInt = n := by
    rw [Int64.toInt_ofInt]
    apply Int.bmod_eq_of_le <;> unfold Int64.size <;> omega
  apply Int64.toInt_inj.mp
  rw [h, Int64.toInt_sub, hc, Int.bmod_eq_of_le (by omega) (by omega)]

omit V in
/-- The conditions of `kind k` do not deny it. -/
theorem denies_false {ρ : Sym.Env} {l : Layout} {k : Kind} (hk : ∀ x ∈ l.kind k, x.holds ρ) {acc : List Cond}
    (ha : ∀ x ∈ acc, x.holds ρ) : l.denies acc k = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨x, hx, hc⟩ := List.any_eq_true.mp h
  cases x with
  | call _ => cases hc
  | jcc w j a b t =>
    have h1 := ha _ hx
    have h2 := hk _ (by simpa using hc)
    simp only [Cond.holds] at h1 h2
    rw [h1] at h2
    cases t <;> cases h2

omit V in
theorem kinds_mem (k : Kind) : k ∈ kinds := by
  obtain ⟨n, d, z⟩ := k
  cases n <;> cases d <;> cases z <;> decide

/-- **A transfer in any layout, on the serialized input.** -/
theorem Layout.ran {l : Layout} (h : l.ok = true) {b : ByteArray} {r2 : UInt64} {vars : List UInt64}
    (small : b.size < 2 ^ 63) (hs : l.size ≤ b.size) (hkn : ∀ x ∈ l.known, b.get! x.1 = x.2)
    (hc : ∀ x ∈ l.conds, x.holds (env b r2 vars)) (hl : ∀ x ∈ l.looks, x.holds l.size (env b r2 vars)) {k : Kind}
    (hk : ∀ x ∈ l.kind k, x.holds (env b r2 vars)) (hf : ∀ x ∈ l.stores k, x.1 + x.2.1.bytes.toNat ≤ l.size) :
    Ran c.image c.prog b r2 (l.units k) (apply (env b r2 vars) (l.stores k) b) := by
  intro sys fuel cu hfuel hcu
  have alive : ∀ acc, (∀ x ∈ acc, x.holds (env b r2 vars)) → (fun acc => kinds.all (l.denies acc)) acc = false := by
    intro acc ha
    rw [Bool.eq_false_iff]
    intro h
    have := List.all_eq_true.mp h k (kinds_mem k)
    rw [denies_false hk ha] at this
    cases this
  unfold Layout.ok at h
  obtain ⟨o, acc, ha, hleaf, tr⟩ := explore_trail alive hc 210 [] start (fun _ h => (nomatch h)) h
  cases o with
  | next σ => cases hleaf
  | exit σ =>
    have e := List.all_eq_true.mp hleaf k (kinds_mem k)
    rw [denies_false hk ha, Bool.false_or, decide_eq_true_eq] at e
    obtain ⟨e0, eu, ei⟩ := e
    obtain ⟨st, R, L, run⟩ := V.follow tr small hs hkn hl sys cu (by change (σ.used : Int) ≤ _; rw [eu]; exact hcu)
    refine ⟨st, ?_, ?_, ?_, ?_⟩
    · have := run (fuel - σ.used)
      change runFuel _ _ (σ.used + _) _ = _ at this
      rw [show σ.used + (fuel - σ.used) = fuel by omega] at this
      exact this
    · have := R.regs 0 (by decide)
      exact this.trans (by change (σ.reg 0).eval _ = 0; rw [e0]; rfl)
    · have := Long.data R L hkn (by show ∀ x ∈ σ.input, _; rw [ei]; exact hf)
      rw [this]; show apply _ σ.input _ = _; rw [ei]; rfl
    · exact units_spent (by have := R.cu; change st.cu.toInt = _ - (σ.used : Int) at this; rw [this, eu]) hcu

/-- What the runtime's handler has to do for these paths (`Sym.sys_ok_builtin_on`). -/
abbrev Handles (sv : SysvarTable) (sys : SyscallHandler) : Prop :=
  SysOkOn [SYS_SOL_MEMSET, SYS_SOL_GET_SYSVAR] config sv 1 {} sys

omit V in
theorem closing_denies {ρ : Sym.Env} {same : Bool} {k : Closing} (hk : ∀ x ∈ Closing.kind same k, x.holds ρ)
    {acc : List Cond} (ha : ∀ x ∈ acc, x.holds ρ) : Closing.denies same acc k = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨x, hx, hc⟩ := List.any_eq_true.mp h
  cases x with
  | call _ => cases hc
  | jcc w j a b t =>
    have h1 := ha _ hx
    have h2 := hk _ (by simpa using hc)
    simp only [Cond.holds] at h1 h2
    rw [h1] at h2
    cases t <;> cases h2

omit V in
theorem closings_mem (k : Closing) : k ∈ closings := by
  obtain ⟨n, o⟩ := k
  cases n <;> cases o <;> decide

/-- `sol_memset_` of 48 zeros at byte 48 of the input, and the three instructions after it. -/
theorem Covers.clear {sv : SysvarTable} {sys : SyscallHandler} (hsys : Handles sv sys) {s : VmState} {N : Nat} {b : ByteArray}
    (L : Long N b s.mem) (hN : 96 ≤ N) (hpc : s.pc = 4890) (hr : s.regs.size = 11) (hfr : s.frames.size = 0)
    (h1 : s.getReg 1 = 0x400000030) (h2 : s.getReg 2 = 0) (h3 : s.getReg 3 = 48) (hst : s.mem.stack.vaddr = 0x200000000)
    (hss : s.mem.stack.data.size = 131072) (hcu : (14 : Int) ≤ s.cu.toInt) :
    ∃ st, (∀ fuel, runFuel c.prog sys (4 + fuel) s = .halt .ok st) ∧ st.getReg 0 = 0 ∧ st.cu.toInt = s.cu.toInt - 14 ∧
      st.mem.input.data.size = s.mem.input.data.size ∧
      ∀ j, st.mem.input.data.get! j = if 48 ≤ j ∧ j < 96 then 0 else s.mem.input.data.get! j := by
  let u : VmState := { s with cu := s.cu - 1, pc := 4891 }
  have hl := s.cu.toInt_lt
  have ucu : u.cu.toInt = s.cu.toInt - 1 := by
    show (s.cu - 1).toInt = _
    rw [Int64.toInt_sub, show (1 : Int64).toInt = 1 from rfl, Int.bmod_eq_of_le (by omega) (by omega)]
  have cost : Contract.memCost u = 10 := by
    unfold Contract.memCost; rw [show u.getReg 3 = 48 from h3]; decide
  have place : locateWrite TokenLifecycle.config u.mem 0x400000030 48 = some (.input, 48) := by
    have a1 : s.mem.stack.sliceOffset TokenLifecycle.config 0x400000030 48 = none := by
      rw [sliceOffset_shape (sh := ⟨0x200000000, 131072⟩) hst hss]; decide +kernel
    have a2 : s.mem.input.offsetOf 0x400000030 48 = some 48 := by
      rw [offsetOf_some, L.vaddr, L.size]
      have := L.fits
      exact ⟨by decide, by decide, by show 48 + 48 ≤ _; omega⟩
    show locateWrite TokenLifecycle.config s.mem _ _ = _
    unfold locateWrite; rw [a1]; dsimp only; rw [a2]
  obtain ⟨t, ht, ⟨shape, tcu, set⟩, W⟩ := hsys.memset (List.mem_cons_self ..) u
    (Int64.le_iff_toInt_le.mpr (by show (0 : Int) ≤ _; omega))
    (by rw [cost]; show (10 : Int) ≤ _; omega)
    (fun _ => ⟨.input, 48, by rw [show u.getReg 1 = 0x400000030 from h1, show u.getReg 3 = 48 from h3]; exact place,
      L.writable⟩)
  rw [cost] at tcu
  have step : stepInsn c.prog sys s = .cont t := by
    have F : Fetch c.prog s.pc (.callSyscall SYS_SOL_MEMSET) := by rw [hpc]; exact V.fetch (by decide +kernel)
    unfold stepInsn
    rw [ite_eq_right (fun h => by have := Int64.le_iff_toInt_le.mp h; change _ ≤ (0 : Int) at this; omega),
      ite_eq_right (Nat.not_le.mpr F.1), F.2]
    dsimp only
    rw [hpc]
    change (match sys SYS_SOL_MEMSET u with | .cont st' => _ | .halt c st' => _) = _
    rw [ht]
  have tpc : t.pc = 4891 := by rw [shape]
  have tfr : t.frames = #[] := by rw [shape]; exact Array.eq_empty_of_size_eq_zero hfr
  have tregs : t.regs = s.regs.set! 0 0 := by rw [shape]
  obtain ⟨l1, l2, -, l4, l5, l6, -⟩ := W.layout
  have tsize : t.mem.input.data.size = s.mem.input.data.size := l5.symm
  let S : Snap := ⟨4891, t.regs, t.mem.input.data⟩
  have hS : S.vm t t.cu = t := by
    have : (⟨base, t.mem.input.data, true⟩ : MemRegion) = t.mem.input := by
      have v1 : t.mem.input.vaddr = base := l4.symm.trans L.vaddr
      have v2 : t.mem.input.writable = true := l6.symm.trans L.writable
      cases hin : t.mem.input with
      | mk v dd wr => rw [hin] at v1 v2; dsimp only at v1 v2; rw [v1, v2]
    unfold Snap.vm
    dsimp only [S]
    rw [this, ← tfr, ← tpc]
  have F1 : Fetch c.prog 4891 (.alu64Imm .mov 0 0) := V.fetch (by decide +kernel)
  have F2 : Fetch c.prog 4892 (.ja (-1095)) := V.fetch (by decide +kernel)
  have F3 : Fetch c.prog 3798 .exit := V.fetch (by decide +kernel)
  have R : Returns c.prog S 3 { (S.put 0 0) with pc := 3798 } :=
    Path.exit (Edge.cons (aluI (s := S) (op := .mov) (d := 0) (imm := 0) (v := 0) F1 rfl)
      (Edge.cons (jump (s := S.put 0 0) (off := -1095) F2) (Path.done c.prog _))) F3
  have low : StackBelow t := by
    show t.mem.stack.vaddr.toNat + 2 * t.mem.stack.data.size ≤ _
    rw [← l1, ← l2]; exact L.stack
  have run := fun fuel => R sys t t.cu fuel low (by show (3 : Int) ≤ _; rw [tcu]; show (3 : Int) ≤ _ - 10; omega)
  rw [hS] at run
  refine ⟨({ (S.put 0 0) with pc := 3798 } : Snap).vm t (t.cu - Int64.ofInt 3), fun fuel => ?_, ?_, ?_, tsize, fun j => ?_⟩
  · rw [show 4 + fuel = (fuel + 3) + 1 by omega, runFuel, step]; exact run fuel
  · show ((t.regs.set! 0 0)[0]!) = 0
    exact getElem_bang_set_bang_self _ _ _ (by rw [tregs, array_set_bang_size, hr]; decide)
  · show (t.cu - Int64.ofInt 3).toInt = _
    rw [Int64.toInt_sub, show (Int64.ofInt 3).toInt = 3 from rfl]
    change t.cu.toInt = _ - 10 at tcu
    rw [Int.bmod_eq_of_le (by omega) (by omega)]; omega
  · show t.mem.input.data.get! j = _
    split
    · rename_i hj
      obtain ⟨rid, off, hloc, bytes⟩ := set (by rw [show u.getReg 3 = 48 from h3]; decide)
      rw [show u.getReg 1 = 0x400000030 from h1, show u.getReg 3 = 48 from h3, place] at hloc
      cases hloc
      have := bytes (j - 48) (by rw [show u.getReg 3 = 48 from h3]; show _ < 48; omega)
      rw [show 48 + (j - 48) = j by omega, show u.getReg 2 = 0 from h2] at this
      exact this
    · rename_i hj
      refine W.input j ?_
      rw [show u.getReg 1 = 0x400000030 from h1, show u.getReg 3 = 48 from h3]
      show ¬(Contract.image _ _ _ _).input j
      unfold Contract.image
      rw [ite_eq_right (by decide), place]
      exact fun h => hj ⟨h.1, h.2⟩

/-- **A close, on the serialized input.** The owner, the lamports and the size in the record of the account
are zero, and the destination has the lamports. -/
theorem Closing.ran {same : Bool} (h : Closing.ok same = true) {b : ByteArray} {r2 : UInt64} {vars : List UInt64}
    (small : b.size < 2 ^ 63) (hs : Closing.size ≤ b.size) (hkn : ∀ x ∈ Closing.known, b.get! x.1 = x.2)
    (hc : ∀ x ∈ Closing.conds same, x.holds (env b r2 vars))
    (hl : ∀ x ∈ Closing.looks same, x.holds Closing.size (env b r2 vars)) {k : Closing}
    (hk : ∀ x ∈ Closing.kind same k, x.holds (env b r2 vars)) {sv : SysvarTable} {sys : SyscallHandler}
    (hsys : Handles sv sys) {fuel : Nat} {cu : Int64} (hf : Closing.units same k ≤ fuel)
    (hcu : (Closing.units same k : Int) ≤ cu.toInt) :
    ∃ st, runFuel c.prog sys fuel (scenarioVm c.image c.prog b cu r2) = .halt .ok st ∧ st.getReg 0 = 0 ∧
      st.cu = cu - Int64.ofInt (Closing.units same k) ∧ st.mem.input.data.size = b.size ∧
      ∀ j, st.mem.input.data.get! j = if 48 ≤ j ∧ j < 96 then 0 else
        (write64 b 10584 (readU64LE b 10584 + readU64LE b 80)).get! j := by
  have alive : ∀ acc, (∀ x ∈ acc, x.holds (env b r2 vars)) → (fun acc => closings.all (Closing.denies same acc)) acc = false := by
    intro acc ha
    rw [Bool.eq_false_iff]
    intro h
    have := List.all_eq_true.mp h k (closings_mem k)
    rw [closing_denies hk ha] at this
    cases this
  unfold Closing.ok at h
  obtain ⟨o, acc, ha, hleaf, tr⟩ := explore_trail alive hc 120 [] start (fun _ h => (nomatch h)) h
  cases o with
  | exit σ => cases hleaf
  | next σ =>
    have e := List.all_eq_true.mp hleaf k (closings_mem k)
    rw [closing_denies hk ha, Bool.false_or, decide_eq_true_eq] at e
    obtain ⟨ep, ef, e1, e2, e3, eu, ei⟩ := e
    obtain ⟨s, R, L, run⟩ := V.follow tr small hs hkn hl sys cu (by change (σ.used : Int) ≤ _; omega)
    have rg : ∀ (r : Reg) (v : UInt64), r.toNat < 11 → σ.reg r = .k v → s.getReg r = v := fun r v hr e => by
      have := R.regs r.toNat hr
      exact this.trans (by change (σ.reg r).eval _ = v; rw [e]; rfl)
    have hc0 : s.cu.toInt = cu.toInt - (σ.used : Int) := R.cu
    obtain ⟨st, go, r0, u, sz, by'⟩ := V.clear hsys L (by decide) (R.pc.trans ep) R.nregs (R.nframes.trans ef)
      (rg 1 _ (by decide) e1) (rg 2 _ (by decide) e2) (rg 3 _ (by decide) e3) R.stack.vaddr R.stack.size (by omega)
    have data := Long.data R L hkn (by
      show ∀ x ∈ σ.input, _; rw [ei]; intro x hx; rw [List.mem_singleton.mp hx]; decide)
    have data : s.mem.input.data = write64 b 10584 (readU64LE b 10584 + readU64LE b 80) := by
      rw [data]; show apply _ σ.input _ = _; rw [ei]; rfl
    refine ⟨st, ?_, r0, units_spent (by omega) hcu, by rw [sz, L.size], fun j => by rw [by', data]⟩
    have := run (4 + (fuel - σ.used - 4))
    change runFuel _ _ (σ.used + _) _ = _ at this
    rw [show σ.used + (4 + (fuel - σ.used - 4)) = fuel by omega] at this
    exact this.trans (go _)

/-- The rent sysvar as the paths read it. -/
def rentWords (rent : ByteArray) : List UInt64 := [readU64LE rent 0, readU64LE rent 8, (rent.get! 16).toUInt64]

omit V in
theorem rent_rel {cx : Ctx} (hcx : cx.sysvars = rentVars) {b : ByteArray} {r2 : UInt64} {sv : SysvarTable} {rent : ByteArray}
    (hr : sv.find SYSVAR_RENT_ID = some rent) (hrs : rent.size = 17) : SvRel cx (env b r2 (rentWords rent)) sv := by
  intro sh hsh
  rw [hcx] at hsh
  rw [List.mem_singleton.mp hsh]
  refine ⟨rent, hr, hrs, fun j hj => ?_⟩
  change j < 17 at hj
  have e : ((SvShape.byte ⟨SYSVAR_RENT_ID, 1, 17⟩ j).eval (env b r2 (rentWords rent))) =
      ((rentWords rent).getD (j / 8) 0 >>> (8 * (j % 8)).toUInt64) &&& 255 := by
    show ((r2 :: rentWords rent).getD (1 + j / 8) 0 >>> _) &&& 255 = _
    rw [Nat.add_comm, List.getD_cons_succ]
  rw [e]
  have at' : ∀ (i k : Nat), k < 8 → rent.get! (i + k) = ((readU64LE rent i >>> (8 * k).toUInt64) &&& 255).toUInt8 := by
    intro i k hk
    rw [and255, UInt8.toUInt8_toUInt64]
    exact (leByte_read rent i k hk).symm
  rcases (by omega : j < 8 ∨ (8 ≤ j ∧ j < 16) ∨ j = 16) with h | h | h
  · rw [show j / 8 = 0 by omega, show j % 8 = j by omega]
    have := at' 0 j h
    rwa [Nat.zero_add] at this
  · rw [show j / 8 = 1 by omega, show j % 8 = j - 8 by omega]
    have := at' 8 (j - 8) (by omega)
    rwa [show 8 + (j - 8) = j by omega] at this
  · subst h
    have w : (rentWords rent).getD 2 0 = (rent.get! 16).toUInt64 := rfl
    rw [show 16 / 8 = 2 from rfl, show 16 % 8 = 0 from rfl, w, bsel_byte, UInt8.toUInt8_toUInt64]

/-- **SyncNative and InitializeAccount3, on the serialized input.** -/
theorem runs_ran {known : List (Nat × UInt8)} {size : Nat} {hints : List Bool} {K : List Cond} {n : Nat} {stores : Log}
    (h : runs known size hints K n stores = true) {b : ByteArray} {r2 : UInt64} (hs : b.size = size)
    (hkn : ∀ x ∈ known, b.get! x.1 = x.2) {sv : SysvarTable} {sys : SyscallHandler} (hsys : Handles sv sys)
    {rent : ByteArray} (hr : sv.find SYSVAR_RENT_ID = some rent) (hrs : rent.size = 17)
    (hK : ∀ x ∈ K, x.holds (env b r2 (rentWords rent))) (hf : ∀ x ∈ stores, x.1 + x.2.1.bytes.toNat ≤ size) {fuel : Nat}
    {cu : Int64} (hfuel : n ≤ fuel) (hcu : (n : Int) ≤ cu.toInt) :
    ∃ st, runFuel c.prog sys fuel (scenarioVm c.image c.prog b cu r2) = .halt .ok st ∧ st.getReg 0 = 0 ∧
      st.mem.input.data = apply (env b r2 (rentWords rent)) stores b ∧ st.cu = cu - Int64.ofInt n := by
  unfold runs at h
  split at h
  · rename_i σ rest conds hrun
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨e0, eu, ei⟩, hc⟩ := h
    let cx := context known size [SYS_SOL_MEMSET, SYS_SOL_GET_SYSVAR] rentVars rentId
    have R0 : Rel cx (env b r2 (rentWords rent)) cu.toInt TokenLifecycle.start (scenarioVm c.image c.prog b cu r2) := by
      have := V.start (r2 := r2) (vars := rentWords rent) (keys := [SYS_SOL_MEMSET, SYS_SOL_GET_SYSVAR]) (sv := rentVars)
        (ro := rentId) (Nat.le_of_eq hs.symm) hkn (fun _ h => h) cu
      have e : cut size (scenarioVm c.image c.prog b cu r2) = scenarioVm c.image c.prog b cu r2 := by
        have : b.extract 0 size = b := svBytes_ext (by rw [extract_size (Nat.le_of_eq hs.symm), hs]) fun j hj => by
          rw [extract_size (Nat.le_of_eq hs.symm)] at hj
          exact extract_get! (Nat.le_of_eq hs.symm) hj
        show ({ scenarioVm c.image c.prog b cu r2 with mem := cutMem size (scenarioVm c.image c.prog b cu r2).mem } : VmState) = _
        unfold cutMem
        rw [show (scenarioVm c.image c.prog b cu r2).mem.input.data = b from rfl, this]
        rfl
      rwa [e] at this
    have W : SvRel cx (env b r2 (rentWords rent)) sv := rent_rel rfl hr hrs
    have A : Agrees cx c.prog := V.agrees ..
    obtain ⟨st, R, k, hk, go⟩ := Token2022Static.run_sound_exact (budget := n) A rfl hsys W rfl hcu n _ _ _ _ _ _ _ R0 hrun
      (fun x hx => hK x (by simpa using List.all_eq_true.mp hc x hx))
    refine ⟨st, ?_, ?_, ?_, ?_⟩
    · have := go (fuel - k)
      have hk : k ≤ n := hk
      rw [show k + (fuel - k) = fuel by omega] at this
      exact this
    · have := R.regs 0 (by decide)
      exact this.trans (by change (σ.reg 0).eval _ = 0; rw [e0]; rfl)
    · have := Token2022Static.rel_input_eq_apply (b := b) R hs rfl hkn (by
        show ∀ x ∈ σ.input, _; rw [ei, hs]; exact hf)
      rw [this]; show apply _ σ.input _ = _; rw [ei]
    · exact units_spent (by have := R.cu; change st.cu.toInt = _ - (σ.used : Int) at this; rw [this, eu]) hcu
  · cases h

#trjitt_verify_axioms Layout.ran
#trjitt_verify_axioms Closing.ran
#trjitt_verify_axioms runs_ran

end Machine
end Trjitt.Decompile.TokenLifecycle
