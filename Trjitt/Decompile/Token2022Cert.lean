import Trjitt.Decompile.SymPlan
import Trjitt.Decompile.TransferChecked
import Trjitt.Decompile.TokenAccount
import Trjitt.Ir.PassBase

/-!
# Certified ELF slice and two-segment `SymPlan` bridge for Token-2022 `TransferChecked`

`Token2022Cert elf gaps` packages the loader and verifier equations for a Token-2022
shared object under the runtime's ELF configuration (`AgaveConfig.forElf`),
together with the relocated instructions (`codeTable`) and read-only log slice
(`roTable`) exercised across base 165-byte accounts, 170-byte `ImmutableOwner`
associated token accounts, and extended `DefaultAccountState` +
`PermanentDelegate` mints.

Each path is checked as a two-instance `SymPlan` cut at the balance-settlement
PC (`31775`), linked across compacted store logs by `Sym.absStC_same` and
discharged against `Sbpf.runFuel` with exact instruction and compute-unit bounds.
-/

namespace Trjitt.Decompile.Token2022Static
open Sbpf MainnetBench SvmSyscalls Layout Sym Token2022

/-- The 28-byte UTF-8 slice `"Instruction: TransferChecked"` logged by `sol_log_`. -/
def roTable : List (Nat × UInt8) :=
  [(539577, 73), (539578, 110), (539579, 115), (539580, 116), (539581, 114),
   (539582, 117), (539583, 99), (539584, 116), (539585, 105), (539586, 111),
   (539587, 110), (539588, 58), (539589, 32), (539590, 84), (539591, 114),
   (539592, 97), (539593, 110), (539594, 115), (539595, 102), (539596, 101),
   (539597, 114), (539598, 67), (539599, 104), (539600, 101), (539601, 99),
   (539602, 107), (539603, 101), (539604, 100)]

/-- Relocated instruction runs fetched along Token-2022 `TransferChecked` paths. -/
def codeTable : Code := [
  (52352, #[some (.alu64Reg .mov 8 5), some (.stx .b8 10 4 (-16)), some (.stx .b8 10 3 (-8)), some (.alu64Reg .mov 9 2), some (.alu64Reg .mov 6 1), some (.callImm 39908), some (.alu64Imm .mov 1 (32)), some (.alu64Imm .mov 2 (8)), some (.callImm 39768), some (.alu64Reg .mov 7 0), some (.jcc64Imm .eq 7 (38) (0)), some (.stx .b8 10 9 (-24)), some (.ldx .b8 1 8 (-4064)), some (.stx .b8 10 1 (-40)), some (.ldx .b8 1 8 (-4072)), some (.stx .b8 10 1 (-32)), some (.ldx .b8 1 8 (-4080)), some (.stx .b8 10 1 (-48)), some (.ldx .b8 9 8 (-4088)), some (.ldx .b8 1 8 (-4096)), some (.stx .b8 7 1 (24)), some (.stImm .b8 7 (16) (0)), some (.stImm .b8 7 (8) (1)), some (.stImm .b8 7 (0) (1)), some (.callImm 39908), some (.alu64Imm .mov 1 (40)), some (.alu64Imm .mov 2 (8)), some (.callImm 39768), some (.jcc64Imm .eq 0 (23) (0)), some (.ldx .b8 1 10 (-48)), some (.stx .b8 0 1 (32)), some (.stx .b8 0 9 (24)), some (.stImm .b8 0 (16) (0)), some (.stImm .b8 0 (8) (1)), some (.stImm .b8 0 (0) (1)), some (.ldx .b8 1 10 (-40)), some (.stx .b1 6 1 (42)), some (.ldx .b8 1 10 (-16)), some (.stx .b1 6 1 (41)), some (.ldx .b8 1 10 (-8)), some (.stx .b1 6 1 (40)), some (.ldx .b8 1 10 (-32)), some (.stx .b8 6 1 (24)), some (.stx .b8 6 0 (16)), some (.stx .b8 6 7 (8)), some (.ldx .b8 1 10 (-24)), some (.stx .b8 6 1 (0)), some (.stImm .b8 6 (32) (0)), some (.exit)]),
  (7400, #[some (.alu64Imm .mov 4 (1)), some (.alu64Imm .mov 3 (0)), some (.stx .b8 1 3 (16)), some (.stx .b8 1 4 (8)), some (.stx .b8 1 2 (0)), some (.exit), some (.alu64Reg .mov 4 2), some (.alu64Imm .add 4 (82)), some (.alu64Imm .mov 5 (0)), some (.alu64Reg .mov 0 4), some (.alu64Reg .add 0 5), some (.ldx .b1 0 0 (0)), some (.jcc64Imm .ne 0 (-22) (0)), some (.alu64Imm .add 5 (1)), some (.jcc64Imm .ne 5 (-6) (83)), some (.ldx .b1 4 2 (165)), some (.jcc64Imm .ne 4 (-26) (1)), some (.alu64Reg .mov 4 2), some (.alu64Imm .add 4 (166)), some (.alu64Imm .add 3 (-166)), some (.ja (-19))]),
  (42468, #[some (.ldx .b8 7 10 (-120)), some (.alu64Reg .add 7 6), some (.alu64Imm .add 7 (10343)), some (.alu64Imm .and 7 (-8)), some (.ldx .b8 1 10 (-72)), some (.stx .b8 10 1 (-104)), some (.alu64Reg .add 1 8), some (.alu64Reg .mov 2 10), some (.alu64Imm .add 2 (-56)), some (.alu64Imm .mov 3 (48)), some (.callImm 63757), some (.alu64Reg .mov 0 7), some (.alu64Reg .mov 1 9), some (.alu64Imm .add 1 (1)), some (.stx .b8 10 1 (-64)), some (.ldx .b8 3 10 (-160)), some (.ldx .b8 7 10 (-152)), some (.alu64Imm .add 9 (1)), some (.alu64Imm .add 8 (48)), some (.jcc64Reg .lt 9 3 (-110)), some (.ja (8)), some (.alu64Imm .mov 1 (0)), some (.ldx .b1 5 2 (1)), some (.alu64Imm .mov 3 (1)), some (.jcc64Imm .ne 5 (-53) (0)), some (.alu64Imm .mov 3 (0)), some (.ldx .b1 5 2 (2)), some (.jcc64Imm .eq 5 (-54) (0)), some (.ja (-54)), some (.alu64Reg .add 7 0), some (.ldx .b8 1 7 (0)), some (.ldx .b8 2 10 (-64)), some (.ldx .b8 3 10 (-184)), some (.stx .b8 3 2 (16)), some (.ldx .b8 2 10 (-72)), some (.stx .b8 3 2 (8)), some (.ldx .b8 2 10 (-80)), some (.stx .b8 3 2 (0)), some (.stx .b8 3 1 (40)), some (.alu64Imm .add 7 (8)), some (.stx .b8 3 7 (32)), some (.alu64Reg .add 7 1), some (.stx .b8 3 7 (24)), some (.exit)]),
  (39787, #[some (.lddw 2 12884901888), none, some (.stx .b8 2 1 (0)), some (.alu64Reg .mov 0 1), some (.exit), some (.alu64Imm .mov 5 (0)), some (.alu64Imm .mov 1 (0)), some (.jcc64Imm .ne 5 (-13) (0)), some (.alu64Reg .mov 1 3), some (.alu64Imm .neg 2 (0)), some (.alu64Reg .and 1 2), some (.lddw 2 12884901896), none, some (.jcc64Reg .ge 1 2 (-14))]),
  (39404, #[some (.alu64Reg .mov 2 1), some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-48)), some (.callImm 42300), some (.ldx .b8 3 10 (-16)), some (.ldx .b8 6 10 (-32)), some (.ldx .b8 7 10 (-40)), some (.ldx .b8 2 10 (-24)), some (.ldx .b8 4 10 (-8)), some (.jcc64Imm .eq 4 (2) (0)), some (.ldx .b1 1 3 (0)), some (.jcc64Imm .eq 1 (61) (255)), some (.stx .b8 10 4 (-4088)), some (.stx .b8 10 3 (-4096)), some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-64)), some (.alu64Reg .mov 5 10), some (.alu64Reg .mov 3 7), some (.alu64Reg .mov 4 6), some (.callImm 37534), some (.ldx .b4 8 10 (-60)), some (.ldx .b4 1 10 (-64)), some (.alu64Imm .mov 9 (0)), some (.alu64Imm .lsh 1 (32)), some (.alu64Imm .rsh 1 (32)), some (.jcc64Imm .ne 1 (22) (26)), some (.jcc64Imm .eq 6 (335) (0)), some (.alu64Imm .add 7 (16)), some (.ja (3)), some (.alu64Imm .add 7 (48)), some (.alu64Imm .add 6 (-1)), some (.jcc64Imm .eq 6 (330) (0)), some (.ldx .b8 1 7 (-8)), some (.ldx .b8 2 1 (0)), some (.alu64Imm .add 2 (-1)), some (.stx .b8 1 2 (0)), some (.jcc64Imm .ne 2 (3) (0)), some (.alu64Reg .mov 1 7), some (.alu64Imm .add 1 (-8)), some (.callImm 52238), some (.ldx .b8 1 7 (0)), some (.ldx .b8 2 1 (0)), some (.alu64Imm .add 2 (-1)), some (.stx .b8 1 2 (0)), some (.jcc64Imm .ne 2 (-16) (0)), some (.alu64Reg .mov 1 7), some (.callImm 52248), some (.ja (-19))]),
  (39766, #[some (.alu64Reg .mov 0 9), some (.exit), some (.lddw 3 12884901888), none, some (.ldx .b8 3 3 (0)), some (.lddw 4 12884934656), none, some (.jcc64Imm .eq 3 (1) (0)), some (.alu64Reg .mov 4 3), some (.alu64Reg .mov 3 4), some (.alu64Reg .sub 3 1), some (.alu64Imm .mov 0 (0)), some (.alu64Imm .mov 5 (1)), some (.jcc64Reg .le 3 4 (12))]),
  (42440, #[some (.ldx .b1 5 2 (2)), some (.jcc64Imm .ne 5 (1) (0)), some (.alu64Imm .mov 4 (0)), some (.ldx .b8 6 2 (80)), some (.stx .b4 2 6 (4)), some (.stx .b8 10 1 (-4064)), some (.alu64Reg .mov 1 2), some (.alu64Imm .add 1 (40)), some (.stx .b8 10 1 (-4072)), some (.alu64Reg .mov 1 2), some (.alu64Imm .add 1 (88)), some (.stx .b8 10 1 (-4088)), some (.alu64Reg .mov 1 2), some (.alu64Imm .add 1 (72)), some (.stx .b8 10 1 (-4096)), some (.stx .b8 10 6 (-4080)), some (.alu64Imm .add 2 (8)), some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-56)), some (.alu64Reg .mov 5 10), some (.callImm 52352), some (.ldx .b8 1 10 (-80)), some (.jcc64Reg .ne 9 1 (5))]),
  (31345, #[some (.ldx .b8 1 10 (-528)), some (.ja (139)), some (.stx .b8 10 4 (-616)), some (.stx .b8 10 5 (-600)), some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-280)), some (.alu64Reg .mov 2 7), some (.stx .b8 10 3 (-608)), some (.callImm 5166), some (.ldx .b4 1 10 (-280)), some (.jcc64Imm .eq 1 (76) (0)), some (.ldx .b8 9 10 (-512)), some (.jcc64Imm .eq 9 (77) (0)), some (.stx .b8 10 7 (-624)), some (.ldx .b8 2 9 (24)), some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-408)), some (.callImm 47133), some (.ldx .b4 7 10 (-408)), some (.jcc64Imm .ne 7 (115) (26)), some (.alu64Imm .mov 7 (0)), some (.alu64Reg .mov 1 9), some (.alu64Imm .mov 9 (3)), some (.ldx .b8 0 10 (-592)), some (.ldx .b8 3 0 (0)), some (.ldx .b8 2 1 (0)), some (.ldx .b8 4 2 (0)), some (.ldx .b8 1 10 (-528)), some (.ldx .b8 5 10 (-600)), some (.jcc64Reg .ne 3 4 (108)), some (.ldx .b8 3 2 (8)), some (.ldx .b8 4 0 (8)), some (.jcc64Reg .ne 4 3 (105)), some (.ldx .b8 3 2 (16)), some (.ldx .b8 4 0 (16)), some (.jcc64Reg .ne 4 3 (102)), some (.ldx .b8 2 2 (24)), some (.ldx .b8 3 0 (24)), some (.jcc64Reg .ne 3 2 (99)), some (.ldx .b8 1 10 (-512)), some (.ldx .b8 1 1 (16)), some (.stx .b8 10 1 (-640)), some (.ldx .b8 1 1 (16)), some (.lddw 2 9223372036854775806), none, some (.jcc64Reg .gt 1 2 (428)), some (.alu64Imm .add 1 (1)), some (.ldx .b8 2 10 (-640)), some (.stx .b8 2 1 (16)), some (.ldx .b8 3 2 (32)), some (.ldx .b8 2 2 (24)), some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-280)), some (.callImm 7383), some (.ldx .b4 9 10 (-268)), some (.ldx .b4 7 10 (-272)), some (.ldx .b8 1 10 (-280)), some (.jcc64Imm .eq 1 (423) (0)), some (.ldx .b8 2 10 (-552)), some (.alu64Imm .and 2 (255)), some (.ldx .b1 1 1 (44)), some (.jcc64Reg .ne 2 1 (417)), some (.alu64Imm .lsh 9 (32)), some (.alu64Reg .or 9 7), some (.ldx .b8 7 10 (-264)), some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-128)), some (.alu64Reg .mov 2 9), some (.alu64Reg .mov 3 7), some (.callImm 4836), some (.alu64Imm .mov 1 (0)), some (.stx .b8 10 1 (-632)), some (.ldx .b4 1 10 (-128)), some (.jcc64Imm .eq 1 (411) (0)), some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-280)), some (.alu64Reg .mov 2 9), some (.alu64Reg .mov 3 7), some (.callImm 4616), some (.ldx .b4 1 10 (-280)), some (.jcc64Imm .ne 1 (414) (0))]),
  (46598, #[some (.alu64Reg .mov 5 0), some (.stx .b8 1 2 (0)), some (.stx .b8 1 5 (16)), some (.stx .b8 1 4 (8)), some (.exit), some (.alu64Imm .mov 6 (0)), some (.alu64Imm .mov 5 (-1)), some (.alu64Imm .mov 4 (-1)), some (.jcc64Imm .ne 6 (-13) (0)), some (.alu64Reg .mov 4 0), some (.alu64Reg .mov 0 2), some (.alu64Imm .add 0 (4)), some (.jcc64Reg .lt 0 2 (-14)), some (.alu64Imm .mov 3 (0)), some (.jcc64Imm .eq 3 (-15) (0))]),
  (52238, #[some (.ldx .b8 1 1 (0)), some (.jcc64Imm .eq 1 (7) (-1)), some (.ldx .b8 2 1 (8)), some (.alu64Imm .add 2 (-1)), some (.stx .b8 1 2 (8)), some (.jcc64Imm .ne 2 (3) (0)), some (.alu64Imm .mov 2 (32)), some (.alu64Imm .mov 3 (8)), some (.callImm 39802), some (.exit), some (.ldx .b8 1 1 (0)), some (.jcc64Imm .eq 1 (7) (-1)), some (.ldx .b8 2 1 (8)), some (.alu64Imm .add 2 (-1)), some (.stx .b8 1 2 (8)), some (.jcc64Imm .ne 2 (3) (0)), some (.alu64Imm .mov 2 (40)), some (.alu64Imm .mov 3 (8)), some (.callImm 39802), some (.exit)]),
  (31275, #[some (.alu64Reg .mov 4 0), some (.alu64Imm .add 4 (48)), some (.jcc64Reg .eq 4 2 (208)), some (.stx .b8 10 2 (-576)), some (.stx .b8 10 5 (-560)), some (.stx .b8 10 0 (-536)), some (.stx .b8 10 1 (-528)), some (.stx .b8 10 4 (-568)), some (.alu64Reg .mov 1 4), some (.alu64Reg .mov 7 3), some (.callImm 52273), some (.alu64Reg .mov 9 0), some (.stx .b8 10 7 (-544)), some (.ldx .b8 2 7 (24)), some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-392)), some (.callImm 47133), some (.ldx .b4 7 10 (-392)), some (.jcc64Imm .ne 7 (48) (26)), some (.ldx .b8 1 10 (-536)), some (.ldx .b8 2 1 (24)), some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-400)), some (.callImm 47133), some (.ldx .b4 7 10 (-400)), some (.jcc64Imm .ne 7 (43) (26)), some (.stx .b8 10 9 (-584)), some (.ldx .b8 1 10 (-544)), some (.ldx .b8 5 1 (16)), some (.ldx .b8 2 5 (16)), some (.ldx .b8 1 10 (-528)), some (.jcc64Imm .ne 2 (600) (0)), some (.alu64Imm .mov 9 (0)), some (.alu64Imm .mov 7 (3)), some (.ldx .b8 3 5 (24)), some (.stImm .b8 5 (16) (-1)), some (.ldx .b8 2 5 (32)), some (.jcc64Imm .eq 2 (170) (355)), some (.jcc64Imm .lt 2 (169) (165)), some (.alu64Imm .mov 7 (9)), some (.ldx .b1 0 3 (108)), some (.alu64Reg .mov 4 0), some (.alu64Imm .add 4 (-1)), some (.alu64Imm .and 4 (255)), some (.jcc64Imm .gt 4 (163) (1)), some (.stx .b8 10 3 (-592)), some (.alu64Imm .mov 7 (1)), some (.alu64Imm .mov 3 (0)), some (.jcc64Imm .eq 2 (8) (165)), some (.ldx .b8 3 10 (-592)), some (.ldx .b1 4 3 (165)), some (.alu64Imm .mov 7 (3)), some (.jcc64Imm .ne 4 (155) (2)), some (.alu64Imm .add 2 (-166)), some (.alu64Reg .mov 7 3), some (.alu64Imm .add 7 (166)), some (.alu64Reg .mov 3 2), some (.alu64Imm .mov 9 (17)), some (.alu64Reg .mov 2 0), some (.jcc64Imm .eq 2 (5) (2)), some (.alu64Imm .mov 9 (1)), some (.ldx .b8 2 10 (-592)), some (.ldx .b8 4 2 (64)), some (.ldx .b8 2 10 (-560)), some (.jcc64Reg .ge 4 2 (7))]),
  (31697, #[some (.ldx .b8 1 10 (-536)), some (.ldx .b8 1 1 (16)), some (.stx .b8 10 1 (-520)), some (.ldx .b8 1 1 (16)), some (.jcc64Imm .ne 1 (362) (0)), some (.alu64Imm .mov 9 (0)), some (.alu64Imm .mov 7 (3)), some (.ldx .b8 1 10 (-520)), some (.ldx .b8 6 1 (24)), some (.stImm .b8 1 (16) (-1)), some (.ldx .b8 1 1 (32)), some (.jcc64Imm .eq 1 (203) (355)), some (.jcc64Imm .lt 1 (202) (165)), some (.alu64Imm .mov 7 (9)), some (.ldx .b1 2 6 (108)), some (.alu64Reg .mov 3 2), some (.alu64Imm .add 3 (-1)), some (.alu64Imm .and 3 (255)), some (.jcc64Imm .gt 3 (196) (1)), some (.alu64Imm .mov 3 (1)), some (.stx .b8 10 3 (-584)), some (.alu64Imm .mov 3 (0)), some (.stx .b8 10 3 (-640)), some (.jcc64Imm .eq 1 (8) (165)), some (.ldx .b1 3 6 (165)), some (.alu64Imm .mov 7 (3)), some (.jcc64Imm .ne 3 (188) (2)), some (.alu64Imm .add 1 (-166)), some (.alu64Reg .mov 3 6), some (.alu64Imm .add 3 (166)), some (.stx .b8 10 3 (-584)), some (.stx .b8 10 1 (-640)), some (.alu64Imm .mov 9 (17)), some (.alu64Reg .mov 1 2), some (.jcc64Imm .eq 1 (179) (2)), some (.alu64Imm .mov 9 (3)), some (.ldx .b8 1 6 (0)), some (.ldx .b8 2 10 (-592)), some (.ldx .b8 2 2 (0)), some (.jcc64Reg .ne 2 1 (174)), some (.ldx .b8 1 6 (8)), some (.ldx .b8 2 10 (-592)), some (.ldx .b8 2 2 (8)), some (.jcc64Reg .ne 2 1 (170)), some (.ldx .b8 1 6 (16)), some (.ldx .b8 2 10 (-592)), some (.ldx .b8 2 2 (16)), some (.jcc64Reg .ne 2 1 (166)), some (.ldx .b8 1 6 (24)), some (.ldx .b8 2 10 (-592)), some (.ldx .b8 2 2 (24)), some (.jcc64Reg .ne 2 1 (162)), some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-280)), some (.ldx .b8 2 10 (-584)), some (.ldx .b8 3 10 (-640)), some (.callImm 4286), some (.ldx .b4 1 10 (-280)), some (.jcc64Imm .eq 1 (9) (1))]),
  (66264, #[some (.stx .b8 10 3 (-16)), some (.stx .b8 10 1 (-8)), some (.alu64Reg .mov 1 2), some (.alu64Imm .lsh 1 (32)), some (.alu64Imm .rsh 1 (32)), some (.alu64Reg .mov 7 4), some (.alu64Imm .lsh 7 (32)), some (.alu64Imm .rsh 7 (32)), some (.alu64Reg .mov 6 2), some (.alu64Imm .rsh 6 (32)), some (.alu64Reg .mov 3 7), some (.alu64Reg .mul 3 1), some (.alu64Reg .mul 7 6), some (.alu64Reg .mov 0 4), some (.alu64Imm .rsh 0 (32)), some (.alu64Reg .mov 9 0), some (.alu64Reg .mul 9 1), some (.alu64Reg .mov 1 9), some (.alu64Reg .add 1 7), some (.alu64Imm .mov 8 (1)), some (.jcc64Reg .lt 1 9 (1)), some (.alu64Imm .mov 8 (0)), some (.alu64Reg .mov 9 1), some (.alu64Imm .lsh 9 (32)), some (.alu64Reg .mov 7 3), some (.alu64Reg .add 7 9), some (.alu64Imm .mov 9 (1)), some (.jcc64Reg .lt 7 3 (1)), some (.alu64Imm .mov 9 (0)), some (.ldx .b8 3 10 (-8)), some (.stx .b8 3 7 (0)), some (.alu64Imm .rsh 1 (32)), some (.alu64Imm .lsh 8 (32)), some (.alu64Reg .or 8 1), some (.ldx .b8 1 10 (-16)), some (.alu64Reg .mul 4 1), some (.alu64Reg .mul 5 2), some (.alu64Reg .add 5 4), some (.alu64Reg .mul 0 6), some (.alu64Reg .add 0 5), some (.alu64Reg .add 0 8), some (.alu64Reg .add 0 9), some (.stx .b8 3 0 (8)), some (.exit)]),
  (47133, #[some (.ldx .b8 4 2 (24)), some (.alu64Imm .mov 3 (26)), some (.lddw 5 18197816669093084670), none, some (.jcc64Reg .ne 4 5 (15)), some (.ldx .b8 4 2 (16)), some (.lddw 5 2814109315776649910), none, some (.jcc64Reg .ne 4 5 (16)), some (.ldx .b8 4 2 (8)), some (.lddw 5 15766377600162546200), none, some (.jcc64Reg .ne 4 5 (17)), some (.ldx .b8 2 2 (0)), some (.lddw 4 16037166466943343878), none, some (.jcc64Reg .eq 2 4 (1))]),
  (31541, #[some (.ldx .b8 8 10 (-536)), some (.alu64Imm .add 8 (96)), some (.ldx .b8 0 10 (-592)), some (.ldx .b1 4 0 (72)), some (.ldx .b1 2 0 (73)), some (.ldx .b1 1 0 (74)), some (.ldx .b1 3 0 (75)), some (.stx .b1 10 3 (-277)), some (.stx .b1 10 1 (-278)), some (.stx .b1 10 2 (-279)), some (.stx .b1 10 4 (-280)), some (.ldx .b8 5 0 (76)), some (.stx .b8 10 5 (-276)), some (.ldx .b8 5 0 (84)), some (.stx .b8 10 5 (-268)), some (.ldx .b8 5 0 (92)), some (.stx .b8 10 5 (-260)), some (.ldx .b8 5 0 (100)), some (.stx .b8 10 5 (-252)), some (.stx .b1 10 7 (-244)), some (.ldx .b8 5 10 (-384)), some (.stx .b8 10 5 (-243)), some (.ldx .b8 5 10 (-376)), some (.stx .b8 10 5 (-235)), some (.ldx .b8 5 10 (-368)), some (.stx .b8 10 5 (-227)), some (.ldx .b8 5 10 (-360)), some (.stx .b8 10 5 (-219)), some (.alu64Imm .and 7 (1)), some (.jcc64Imm .eq 7 (34) (0)), some (.ldx .b8 5 10 (-568)), some (.ldx .b8 5 5 (0)), some (.ldx .b8 0 5 (0)), some (.ldx .b8 7 10 (-243)), some (.jcc64Reg .ne 0 7 (29)), some (.ldx .b8 0 5 (8)), some (.ldx .b8 7 10 (-235)), some (.jcc64Reg .ne 0 7 (26)), some (.ldx .b8 0 5 (16)), some (.ldx .b8 7 10 (-227)), some (.jcc64Reg .ne 0 7 (23)), some (.ldx .b8 5 5 (24)), some (.ldx .b8 0 10 (-219)), some (.jcc64Reg .ne 5 0 (20)), some (.alu64Reg .mov 3 10), some (.alu64Imm .add 3 (-243)), some (.ldx .b8 1 10 (-584)), some (.stx .b8 10 1 (-4096)), some (.alu64Reg .mov 2 8), some (.stx .b8 10 2 (-4088)), some (.ldx .b8 1 10 (-576)), some (.alu64Reg .sub 1 2), some (.alu64Imm .div 1 (48)), some (.stx .b8 10 1 (-4080)), some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-448)), some (.alu64Reg .mov 5 10), some (.ldx .b8 2 10 (-520)), some (.ldx .b8 4 10 (-568)), some (.callImm 38630), some (.ldx .b4 7 10 (-448)), some (.jcc64Imm .eq 7 (71) (26))]),
  (31840, #[some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-346)), some (.alu64Reg .mov 2 9), some (.alu64Reg .mov 3 7), some (.callImm 893), some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-313)), some (.alu64Reg .mov 2 9), some (.alu64Reg .mov 3 7), some (.callImm 716), some (.ldx .b8 1 10 (-345)), some (.stx .b8 10 1 (-80)), some (.ldx .b8 1 10 (-337)), some (.stx .b8 10 1 (-72)), some (.ldx .b8 1 10 (-329)), some (.stx .b8 10 1 (-64)), some (.ldx .b8 1 10 (-321)), some (.stx .b8 10 1 (-56)), some (.ldx .b8 1 10 (-312)), some (.stx .b8 10 1 (-32)), some (.ldx .b8 1 10 (-304)), some (.stx .b8 10 1 (-24)), some (.ldx .b8 1 10 (-296)), some (.stx .b8 10 1 (-16)), some (.ldx .b8 1 10 (-288)), some (.stx .b8 10 1 (-8)), some (.ldx .b8 3 10 (-640)), some (.ldx .b8 1 3 (16)), some (.alu64Imm .add 1 (-1)), some (.ldx .b1 7 10 (-346)), some (.ldx .b1 2 10 (-313)), some (.stx .b8 10 2 (-552)), some (.stx .b8 3 1 (16)), some (.ldx .b8 2 10 (-632)), some (.ja (-413))]),
  (46586, #[some (.alu64Reg .mov 0 2), some (.alu64Imm .add 0 (2)), some (.alu64Imm .mov 3 (1)), some (.alu64Imm .mov 6 (1)), some (.jcc64Reg .ge 0 2 (12))]),
  (3521, #[some (.alu64Reg .mov 8 4), some (.alu64Reg .mov 7 3), some (.alu64Reg .mov 9 2), some (.alu64Reg .mov 6 1), some (.jcc64Imm .eq 7 (39) (0)), some (.alu64Imm .mov 2 (0)), some (.ja (1)), some (.jcc64Reg .ge 2 7 (36)), some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-24)), some (.callImm 46586), some (.ldx .b8 2 10 (-8)), some (.jcc64Reg .lt 7 2 (31)), some (.ldx .b8 3 10 (-16)), some (.ldx .b8 1 10 (-24)), some (.jcc64Reg .lt 3 1 (47)), some (.jcc64Reg .gt 3 7 (50)), some (.alu64Reg .mov 4 3), some (.alu64Reg .sub 4 1), some (.jcc64Imm .ne 4 (24) (2)), some (.alu64Reg .mov 4 9), some (.alu64Reg .add 4 1), some (.ldx .b2 1 4 (0)), some (.jcc64Imm .eq 1 (24) (0)), some (.jcc64Imm .eq 1 (24) (5)), some (.jcc64Reg .lt 2 3 (46)), some (.alu64Reg .mov 1 2), some (.alu64Reg .sub 1 3), some (.jcc64Imm .ne 1 (28) (2)), some (.alu64Reg .mov 1 9), some (.alu64Reg .add 1 3), some (.ldx .b2 3 1 (0)), some (.alu64Reg .mov 1 2), some (.alu64Reg .add 1 3), some (.alu64Imm .mov 3 (1)), some (.jcc64Reg .ge 1 2 (3))]),
  (3141, #[some (.alu64Reg .mov 8 4), some (.alu64Reg .mov 7 3), some (.alu64Reg .mov 9 2), some (.alu64Reg .mov 6 1), some (.jcc64Imm .eq 7 (39) (0)), some (.alu64Imm .mov 2 (0)), some (.ja (1)), some (.jcc64Reg .ge 2 7 (36)), some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-24)), some (.callImm 46586), some (.ldx .b8 2 10 (-8)), some (.jcc64Reg .lt 7 2 (31)), some (.ldx .b8 3 10 (-16)), some (.ldx .b8 1 10 (-24)), some (.jcc64Reg .lt 3 1 (47)), some (.jcc64Reg .gt 3 7 (50)), some (.alu64Reg .mov 4 3), some (.alu64Reg .sub 4 1), some (.jcc64Imm .ne 4 (24) (2)), some (.alu64Reg .mov 4 9), some (.alu64Reg .add 4 1), some (.ldx .b2 1 4 (0)), some (.jcc64Imm .eq 1 (24) (0)), some (.jcc64Imm .eq 1 (24) (13)), some (.jcc64Reg .lt 2 3 (46)), some (.alu64Reg .mov 1 2), some (.alu64Reg .sub 1 3), some (.jcc64Imm .ne 1 (28) (2)), some (.alu64Reg .mov 1 9), some (.alu64Reg .add 1 3), some (.ldx .b2 3 1 (0)), some (.alu64Reg .mov 1 2), some (.alu64Reg .add 1 3), some (.alu64Imm .mov 3 (1)), some (.jcc64Reg .ge 1 2 (3))]),
  (2305, #[some (.alu64Reg .mov 8 4), some (.alu64Reg .mov 7 3), some (.alu64Reg .mov 9 2), some (.alu64Reg .mov 6 1), some (.jcc64Imm .eq 7 (39) (0)), some (.alu64Imm .mov 2 (0)), some (.ja (1)), some (.jcc64Reg .ge 2 7 (36)), some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-24)), some (.callImm 46586), some (.ldx .b8 2 10 (-8)), some (.jcc64Reg .lt 7 2 (31)), some (.ldx .b8 3 10 (-16)), some (.ldx .b8 1 10 (-24)), some (.jcc64Reg .lt 3 1 (47)), some (.jcc64Reg .gt 3 7 (50)), some (.alu64Reg .mov 4 3), some (.alu64Reg .sub 4 1), some (.jcc64Imm .ne 4 (24) (2)), some (.alu64Reg .mov 4 9), some (.alu64Reg .add 4 1), some (.ldx .b2 1 4 (0)), some (.jcc64Imm .eq 1 (24) (0)), some (.jcc64Imm .eq 1 (24) (11)), some (.jcc64Reg .lt 2 3 (46)), some (.alu64Reg .mov 1 2), some (.alu64Reg .sub 1 3), some (.jcc64Imm .ne 1 (28) (2)), some (.alu64Reg .mov 1 9), some (.alu64Reg .add 1 3), some (.ldx .b2 3 1 (0)), some (.alu64Reg .mov 1 2), some (.alu64Reg .add 1 3), some (.alu64Imm .mov 3 (1)), some (.jcc64Reg .ge 1 2 (3))]),
  (3597, #[some (.alu64Reg .mov 8 4), some (.alu64Reg .mov 7 3), some (.alu64Reg .mov 9 2), some (.alu64Reg .mov 6 1), some (.jcc64Imm .eq 7 (39) (0)), some (.alu64Imm .mov 2 (0)), some (.ja (1)), some (.jcc64Reg .ge 2 7 (36)), some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-24)), some (.callImm 46586), some (.ldx .b8 2 10 (-8)), some (.jcc64Reg .lt 7 2 (31)), some (.ldx .b8 3 10 (-16)), some (.ldx .b8 1 10 (-24)), some (.jcc64Reg .lt 3 1 (47)), some (.jcc64Reg .gt 3 7 (50)), some (.alu64Reg .mov 4 3), some (.alu64Reg .sub 4 1), some (.jcc64Imm .ne 4 (24) (2)), some (.alu64Reg .mov 4 9), some (.alu64Reg .add 4 1), some (.ldx .b2 1 4 (0)), some (.jcc64Imm .eq 1 (24) (0)), some (.jcc64Imm .eq 1 (24) (8)), some (.jcc64Reg .lt 2 3 (46)), some (.alu64Reg .mov 1 2), some (.alu64Reg .sub 1 3), some (.jcc64Imm .ne 1 (28) (2)), some (.alu64Reg .mov 1 9), some (.alu64Reg .add 1 3), some (.ldx .b2 3 1 (0)), some (.alu64Reg .mov 1 2), some (.alu64Reg .add 1 3), some (.alu64Imm .mov 3 (1)), some (.jcc64Reg .ge 1 2 (3))]),
  (3217, #[some (.alu64Reg .mov 8 4), some (.alu64Reg .mov 7 3), some (.alu64Reg .mov 9 2), some (.alu64Reg .mov 6 1), some (.jcc64Imm .eq 7 (39) (0)), some (.alu64Imm .mov 2 (0)), some (.ja (1)), some (.jcc64Reg .ge 2 7 (36)), some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-24)), some (.callImm 46586), some (.ldx .b8 2 10 (-8)), some (.jcc64Reg .lt 7 2 (31)), some (.ldx .b8 3 10 (-16)), some (.ldx .b8 1 10 (-24)), some (.jcc64Reg .lt 3 1 (47)), some (.jcc64Reg .gt 3 7 (50)), some (.alu64Reg .mov 4 3), some (.alu64Reg .sub 4 1), some (.jcc64Imm .ne 4 (24) (2)), some (.alu64Reg .mov 4 9), some (.alu64Reg .add 4 1), some (.ldx .b2 1 4 (0)), some (.jcc64Imm .eq 1 (24) (0)), some (.jcc64Imm .eq 1 (24) (14)), some (.jcc64Reg .lt 2 3 (46)), some (.alu64Reg .mov 1 2), some (.alu64Reg .sub 1 3), some (.jcc64Imm .ne 1 (28) (2)), some (.alu64Reg .mov 1 9), some (.alu64Reg .add 1 3), some (.ldx .b2 3 1 (0)), some (.alu64Reg .mov 1 2), some (.alu64Reg .add 1 3), some (.alu64Imm .mov 3 (1)), some (.jcc64Reg .ge 1 2 (3))]),
  (2609, #[some (.alu64Reg .mov 8 4), some (.alu64Reg .mov 7 3), some (.alu64Reg .mov 9 2), some (.alu64Reg .mov 6 1), some (.jcc64Imm .eq 7 (39) (0)), some (.alu64Imm .mov 2 (0)), some (.ja (1)), some (.jcc64Reg .ge 2 7 (36)), some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-24)), some (.callImm 46586), some (.ldx .b8 2 10 (-8)), some (.jcc64Reg .lt 7 2 (31)), some (.ldx .b8 3 10 (-16)), some (.ldx .b8 1 10 (-24)), some (.jcc64Reg .lt 3 1 (47)), some (.jcc64Reg .gt 3 7 (50)), some (.alu64Reg .mov 4 3), some (.alu64Reg .sub 4 1), some (.jcc64Imm .ne 4 (24) (2)), some (.alu64Reg .mov 4 9), some (.alu64Reg .add 4 1), some (.ldx .b2 1 4 (0)), some (.jcc64Imm .eq 1 (24) (0)), some (.jcc64Imm .eq 1 (24) (1)), some (.jcc64Reg .lt 2 3 (46)), some (.alu64Reg .mov 1 2), some (.alu64Reg .sub 1 3), some (.jcc64Imm .ne 1 (28) (2)), some (.alu64Reg .mov 1 9), some (.alu64Reg .add 1 3), some (.ldx .b2 3 1 (0)), some (.alu64Reg .mov 1 2), some (.alu64Reg .add 1 3), some (.alu64Imm .mov 3 (1)), some (.jcc64Reg .ge 1 2 (3))]),
  (3293, #[some (.alu64Reg .mov 8 4), some (.alu64Reg .mov 7 3), some (.alu64Reg .mov 9 2), some (.alu64Reg .mov 6 1), some (.jcc64Imm .eq 7 (39) (0)), some (.alu64Imm .mov 2 (0)), some (.ja (1)), some (.jcc64Reg .ge 2 7 (36)), some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-24)), some (.callImm 46586), some (.ldx .b8 2 10 (-8)), some (.jcc64Reg .lt 7 2 (31)), some (.ldx .b8 3 10 (-16)), some (.ldx .b8 1 10 (-24)), some (.jcc64Reg .lt 3 1 (47)), some (.jcc64Reg .gt 3 7 (50)), some (.alu64Reg .mov 4 3), some (.alu64Reg .sub 4 1), some (.jcc64Imm .ne 4 (24) (2)), some (.alu64Reg .mov 4 9), some (.alu64Reg .add 4 1), some (.ldx .b2 1 4 (0)), some (.jcc64Imm .eq 1 (24) (0)), some (.jcc64Imm .eq 1 (24) (26)), some (.jcc64Reg .lt 2 3 (46)), some (.alu64Reg .mov 1 2), some (.alu64Reg .sub 1 3), some (.jcc64Imm .ne 1 (28) (2)), some (.alu64Reg .mov 1 9), some (.alu64Reg .add 1 3), some (.ldx .b2 3 1 (0)), some (.alu64Reg .mov 1 2), some (.alu64Reg .add 1 3), some (.alu64Imm .mov 3 (1)), some (.jcc64Reg .ge 1 2 (3))]),
  (31775, #[some (.ldx .b8 1 10 (-560)), some (.ldx .b8 3 10 (-616)), some (.alu64Reg .sub 3 1), some (.ldx .b8 2 10 (-592)), some (.stx .b8 2 3 (64)), some (.alu64Imm .mov 9 (14)), some (.ldx .b8 2 10 (-632)), some (.jcc64Reg .lt 1 2 (128)), some (.ldx .b8 2 10 (-560)), some (.ldx .b8 1 10 (-632)), some (.alu64Reg .sub 2 1), some (.ldx .b8 3 6 (64)), some (.alu64Reg .mov 1 3), some (.alu64Reg .add 1 2), some (.alu64Imm .mov 7 (0)), some (.alu64Imm .mov 2 (1)), some (.jcc64Reg .lt 1 3 (1)), some (.alu64Imm .mov 2 (0)), some (.alu64Imm .and 2 (1)), some (.jcc64Imm .ne 2 (117) (0)), some (.stx .b8 6 1 (64)), some (.ldx .b8 1 10 (-632)), some (.jcc64Imm .eq 1 (120) (0))]),
  (38022, #[some (.lddw 1 4295507161), none, some (.alu64Imm .mov 2 (28)), some (.alu64Reg .mov 7 3), some (.callSyscall 544561597), some (.jcc64Imm .ne 7 (366) (10)), some (.ldx .b8 1 8 (1)), some (.ldx .b1 2 8 (9)), some (.stx .b1 10 2 (-327)), some (.stImm .b1 10 (-328) (1)), some (.alu64Reg .mov 2 10), some (.alu64Imm .add 2 (-328)), some (.stx .b8 10 2 (-4088)), some (.stx .b8 10 1 (-4096)), some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-664)), some (.alu64Reg .mov 5 10), some (.ldx .b8 2 10 (-808)), some (.alu64Reg .mov 3 6), some (.alu64Reg .mov 4 9), some (.callImm 31244), some (.ldx .b4 4 10 (-660)), some (.ldx .b4 9 10 (-664)), some (.ja (-430))]),
  (38630, #[some (.alu64Imm .mov 0 (0)), some (.alu64Imm .mov 6 (4)), some (.ldx .b8 8 3 (0)), some (.ldx .b8 7 4 (0)), some (.ldx .b8 9 7 (0)), some (.jcc64Reg .ne 8 9 (114)), some (.ldx .b8 8 7 (8)), some (.ldx .b8 9 3 (8)), some (.jcc64Reg .ne 9 8 (111)), some (.ldx .b8 8 7 (16)), some (.ldx .b8 9 3 (16)), some (.jcc64Reg .ne 9 8 (108)), some (.ldx .b8 7 7 (24)), some (.ldx .b8 3 3 (24)), some (.jcc64Reg .ne 3 7 (105)), some (.ldx .b8 8 5 (-4080)), some (.ldx .b8 3 5 (-4088)), some (.ldx .b8 0 5 (-4096)), some (.ldx .b8 5 4 (24)), some (.ldx .b8 6 5 (0)), some (.ldx .b8 7 2 (0)), some (.jcc64Reg .ne 7 6 (11))]),
  (37534, #[some (.alu64Reg .mov 9 4), some (.alu64Reg .mov 6 3), some (.alu64Reg .mov 0 1), some (.ldx .b8 8 5 (-4096)), some (.ldx .b8 3 5 (-4088)), some (.jcc64Imm .eq 3 (35) (0)), some (.ldx .b1 5 8 (0)), some (.alu64Reg .mov 4 5), some (.alu64Imm .add 4 (-47)), some (.alu64Imm .and 4 (255)), some (.lddw 1 51539607552), none, some (.jcc64Imm .lt 4 (3) (208)), some (.alu64Imm .lsh 5 (32)), some (.alu64Imm .or 5 (26)), some (.alu64Reg .mov 1 5), some (.alu64Reg .mov 4 1), some (.alu64Imm .and 4 (26)), some (.jcc64Imm .ne 4 (22) (26)), some (.alu64Imm .rsh 1 (32)), some (.jcc64Imm .sgt 1 (65) (23)), some (.jcc64Imm .sgt 1 (110) (11))]),
  (2001, #[some (.alu64Reg .mov 8 4), some (.alu64Reg .mov 7 3), some (.alu64Reg .mov 9 2), some (.alu64Reg .mov 6 1), some (.jcc64Imm .eq 7 (39) (0)), some (.alu64Imm .mov 2 (0)), some (.ja (1)), some (.jcc64Reg .ge 2 7 (36)), some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-24)), some (.callImm 46586), some (.ldx .b8 2 10 (-8)), some (.jcc64Reg .lt 7 2 (31)), some (.ldx .b8 3 10 (-16)), some (.ldx .b8 1 10 (-24)), some (.jcc64Reg .lt 3 1 (47)), some (.jcc64Reg .gt 3 7 (50)), some (.alu64Reg .mov 4 3), some (.alu64Reg .sub 4 1), some (.jcc64Imm .ne 4 (24) (2)), some (.alu64Reg .mov 4 9), some (.alu64Reg .add 4 1), some (.ldx .b2 1 4 (0)), some (.jcc64Imm .eq 1 (24) (0)), some (.jcc64Imm .eq 1 (24) (12)), some (.jcc64Reg .lt 2 3 (46)), some (.alu64Reg .mov 1 2), some (.alu64Reg .sub 1 3), some (.jcc64Imm .ne 1 (28) (2)), some (.alu64Reg .mov 1 9), some (.alu64Reg .add 1 3), some (.ldx .b2 3 1 (0)), some (.alu64Reg .mov 1 2), some (.alu64Reg .add 1 3), some (.alu64Imm .mov 3 (1)), some (.jcc64Reg .ge 1 2 (3))]),
  (31244, #[some (.alu64Imm .mov 7 (10)), some (.jcc64Imm .eq 4 (20) (0)), some (.alu64Reg .mov 0 3), some (.alu64Imm .add 0 (48)), some (.ldx .b8 8 5 (-4088)), some (.ldx .b8 5 5 (-4096)), some (.alu64Imm .mov 9 (0)), some (.ldx .b1 6 8 (0)), some (.jcc64Imm .eq 6 (15) (0)), some (.jcc64Imm .eq 4 (232) (1)), some (.stx .b8 10 2 (-520)), some (.ldx .b1 2 8 (1)), some (.stx .b8 10 2 (-552)), some (.alu64Reg .mov 2 3), some (.alu64Imm .add 2 (96)), some (.stx .b8 10 0 (-512)), some (.alu64Reg .mov 0 2), some (.alu64Imm .mul 4 (48)), some (.alu64Reg .mov 2 3), some (.alu64Reg .add 2 4), some (.jcc64Reg .ne 0 2 (10))]),
  (42300, #[some (.alu64Reg .mov 7 2), some (.stx .b8 10 1 (-184)), some (.ldx .b8 2 7 (0)), some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-96)), some (.alu64Imm .mov 9 (0)), some (.stx .b8 10 2 (-160)), some (.alu64Imm .mov 3 (0)), some (.alu64Imm .mov 4 (48)), some (.alu64Imm .mov 5 (0)), some (.callImm 66264), some (.alu64Imm .mov 1 (1)), some (.ldx .b8 2 10 (-88)), some (.jcc64Imm .ne 2 (1) (0)), some (.alu64Imm .mov 1 (0)), some (.ldx .b8 8 10 (-96)), some (.alu64Imm .and 1 (1)), some (.jcc64Imm .ne 1 (3) (0)), some (.lddw 1 9223372036854775800), none, some (.jcc64Reg .le 8 1 (5))]),
  (42432, #[some (.stx .b8 10 0 (-120)), some (.ldx .b1 3 2 (3)), some (.alu64Imm .mov 4 (1)), some (.alu64Imm .mov 1 (1)), some (.jcc64Imm .eq 3 (52) (0))]),
  (42378, #[some (.alu64Reg .mov 2 7), some (.alu64Reg .add 2 0), some (.ldx .b1 1 2 (0)), some (.jcc64Imm .eq 1 (50) (255))]),
  (63757, #[some (.alu64Reg .mov 6 1), some (.callSyscall 1904002211), some (.alu64Reg .mov 0 6), some (.exit)]),
  (893, #[some (.alu64Reg .mov 8 3), some (.alu64Reg .mov 7 2), some (.alu64Reg .mov 6 1), some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-32)), some (.alu64Imm .mov 9 (0)), some (.alu64Imm .mov 4 (0)), some (.callImm 2001), some (.ldx .b4 1 10 (-32)), some (.jcc64Imm .eq 1 (39) (1)), some (.ldx .b8 2 10 (-8)), some (.ldx .b8 1 10 (-16)), some (.jcc64Reg .lt 2 1 (38)), some (.jcc64Reg .gt 2 8 (40)), some (.alu64Reg .mov 3 2), some (.alu64Reg .sub 3 1), some (.jcc64Imm .ne 3 (32) (2)), some (.alu64Reg .mov 3 7), some (.alu64Reg .add 3 1), some (.ldx .b2 3 3 (0)), some (.alu64Reg .mov 1 2), some (.alu64Reg .add 1 3), some (.alu64Imm .mov 4 (1)), some (.jcc64Reg .ge 1 2 (4))]),
  (31659, #[some (.ldx .b8 1 10 (-584)), some (.stx .b8 10 1 (-4096)), some (.stx .b8 10 8 (-4088)), some (.alu64Imm .div 4 (48)), some (.stx .b8 10 4 (-4080)), some (.ldx .b8 3 10 (-592)), some (.alu64Imm .add 3 (32)), some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-432)), some (.alu64Reg .mov 5 10), some (.ldx .b8 2 10 (-520)), some (.ldx .b8 4 10 (-568)), some (.callImm 38630), some (.ldx .b4 7 10 (-432)), some (.jcc64Imm .ne 7 (21) (26)), some (.jcc64Imm .eq 6 (22) (0))]),
  (42326, #[some (.alu64Imm .mov 0 (8)), some (.jcc64Imm .eq 8 (11) (0)), some (.callImm 39908), some (.alu64Imm .mov 9 (8)), some (.alu64Reg .mov 1 8), some (.alu64Imm .mov 2 (8)), some (.callImm 39768), some (.stx .b8 10 0 (-104)), some (.jcc64Imm .eq 0 (-14) (0)), some (.ldx .b8 3 10 (-160)), some (.alu64Reg .mov 1 3), some (.alu64Imm .mov 0 (8)), some (.ja (4))]),
  (31486, #[some (.stx .b4 1 9 (4)), some (.stx .b4 1 7 (0)), some (.exit), some (.stx .b8 10 2 (-632)), some (.ldx .b8 1 10 (-536)), some (.ldx .b8 1 1 (0)), some (.ldx .b8 3 1 (0)), some (.ldx .b8 2 10 (-544)), some (.ldx .b8 2 2 (0)), some (.ldx .b8 4 2 (0)), some (.jcc64Reg .ne 4 3 (10))]),
  (4341, #[some (.alu64Reg .mov 8 3), some (.alu64Reg .mov 7 2), some (.alu64Reg .mov 6 1), some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-32)), some (.alu64Imm .mov 4 (0)), some (.callImm 3521), some (.ldx .b4 1 10 (-32)), some (.jcc64Imm .ne 1 (2) (1)), some (.ldx .b8 4 10 (-28)), some (.ja (18))]),
  (4616, #[some (.alu64Reg .mov 8 3), some (.alu64Reg .mov 7 2), some (.alu64Reg .mov 6 1), some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-32)), some (.alu64Imm .mov 4 (0)), some (.callImm 3293), some (.ldx .b4 1 10 (-32)), some (.jcc64Imm .ne 1 (2) (1)), some (.ldx .b8 4 10 (-28)), some (.ja (18))]),
  (4176, #[some (.alu64Reg .mov 8 3), some (.alu64Reg .mov 7 2), some (.alu64Reg .mov 6 1), some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-32)), some (.alu64Imm .mov 4 (0)), some (.callImm 2305), some (.ldx .b4 1 10 (-32)), some (.jcc64Imm .ne 1 (2) (1)), some (.ldx .b8 4 10 (-28)), some (.ja (18))]),
  (4286, #[some (.alu64Reg .mov 8 3), some (.alu64Reg .mov 7 2), some (.alu64Reg .mov 6 1), some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-32)), some (.alu64Imm .mov 4 (0)), some (.callImm 3597), some (.ldx .b4 1 10 (-32)), some (.jcc64Imm .ne 1 (2) (1)), some (.ldx .b8 4 10 (-28)), some (.ja (18))]),
  (4836, #[some (.alu64Reg .mov 8 3), some (.alu64Reg .mov 7 2), some (.alu64Reg .mov 6 1), some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-32)), some (.alu64Imm .mov 4 (0)), some (.callImm 2609), some (.ldx .b4 1 10 (-32)), some (.jcc64Imm .ne 1 (2) (1)), some (.ldx .b8 4 10 (-28)), some (.ja (18))]),
  (5166, #[some (.alu64Reg .mov 8 3), some (.alu64Reg .mov 7 2), some (.alu64Reg .mov 6 1), some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-32)), some (.alu64Imm .mov 4 (0)), some (.callImm 3141), some (.ldx .b4 1 10 (-32)), some (.jcc64Imm .ne 1 (2) (1)), some (.ldx .b8 3 10 (-28)), some (.ja (19))]),
  (716, #[some (.alu64Reg .mov 8 3), some (.alu64Reg .mov 7 2), some (.alu64Reg .mov 6 1), some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-32)), some (.alu64Imm .mov 9 (0)), some (.alu64Imm .mov 4 (0)), some (.callImm 3217), some (.ldx .b4 1 10 (-32)), some (.jcc64Imm .eq 1 (39) (1))]),
  (32044, #[some (.ldx .b8 2 10 (-520)), some (.ldx .b8 1 2 (16)), some (.alu64Imm .add 1 (1)), some (.stx .b8 2 1 (16)), some (.ldx .b8 2 10 (-600)), some (.ldx .b8 1 2 (16)), some (.alu64Imm .add 1 (1)), some (.stx .b8 2 1 (16)), some (.alu64Imm .mov 7 (26)), some (.ja (-709))]),
  (39908, #[some (.exit)]),
  (42343, #[some (.ldx .b8 2 10 (-104)), some (.stx .b8 10 2 (-72)), some (.stx .b8 10 1 (-80)), some (.stImm .b8 10 (-64) (0)), some (.jcc64Imm .eq 3 (149) (0)), some (.alu64Imm .mov 8 (0)), some (.alu64Imm .mov 9 (0)), some (.stx .b8 10 7 (-152)), some (.ja (26))]),
  (31462, #[some (.ldx .b8 1 10 (-56)), some (.stx .b8 10 1 (-360)), some (.ldx .b8 1 10 (-64)), some (.stx .b8 10 1 (-368)), some (.ldx .b8 1 10 (-72)), some (.stx .b8 10 1 (-376)), some (.ldx .b8 1 10 (-80)), some (.stx .b8 10 1 (-384)), some (.jcc64Imm .ne 6 (18) (2))]),
  (39802, #[some (.exit)]),
  (31507, #[some (.alu64Imm .mov 6 (0)), some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-280)), some (.ldx .b8 2 10 (-624)), some (.ldx .b8 3 10 (-608)), some (.callImm 4176), some (.ldx .b4 1 10 (-280)), some (.jcc64Imm .ne 1 (26) (0))]),
  (3180, #[some (.alu64Imm .mov 3 (0)), some (.alu64Imm .mov 2 (-1)), some (.jcc64Imm .ne 3 (-35) (0)), some (.alu64Reg .mov 2 1), some (.ja (-37)), some (.stImm .b4 6 (4) (3)), some (.alu64Imm .mov 1 (1)), some (.stx .b4 6 1 (0)), some (.exit)]),
  (2344, #[some (.alu64Imm .mov 3 (0)), some (.alu64Imm .mov 2 (-1)), some (.jcc64Imm .ne 3 (-35) (0)), some (.alu64Reg .mov 2 1), some (.ja (-37)), some (.stImm .b4 6 (4) (3)), some (.alu64Imm .mov 1 (1)), some (.stx .b4 6 1 (0)), some (.exit)]),
  (3636, #[some (.alu64Imm .mov 3 (0)), some (.alu64Imm .mov 2 (-1)), some (.jcc64Imm .ne 3 (-35) (0)), some (.alu64Reg .mov 2 1), some (.ja (-37)), some (.stImm .b4 6 (4) (3)), some (.alu64Imm .mov 1 (1)), some (.stx .b4 6 1 (0)), some (.exit)]),
  (3560, #[some (.alu64Imm .mov 3 (0)), some (.alu64Imm .mov 2 (-1)), some (.jcc64Imm .ne 3 (-35) (0)), some (.alu64Reg .mov 2 1), some (.ja (-37)), some (.stImm .b4 6 (4) (3)), some (.alu64Imm .mov 1 (1)), some (.stx .b4 6 1 (0)), some (.exit)]),
  (3256, #[some (.alu64Imm .mov 3 (0)), some (.alu64Imm .mov 2 (-1)), some (.jcc64Imm .ne 3 (-35) (0)), some (.alu64Reg .mov 2 1), some (.ja (-37)), some (.stImm .b4 6 (4) (3)), some (.alu64Imm .mov 1 (1)), some (.stx .b4 6 1 (0)), some (.exit)]),
  (3332, #[some (.alu64Imm .mov 3 (0)), some (.alu64Imm .mov 2 (-1)), some (.jcc64Imm .ne 3 (-35) (0)), some (.alu64Reg .mov 2 1), some (.ja (-37)), some (.stImm .b4 6 (4) (3)), some (.alu64Imm .mov 1 (1)), some (.stx .b4 6 1 (0)), some (.exit)]),
  (7383, #[some (.jcc64Imm .eq 3 (10) (355)), some (.jcc64Imm .le 3 (9) (81)), some (.ldx .b1 4 2 (45)), some (.jcc64Imm .eq 4 (10) (0)), some (.alu64Reg .mov 4 3), some (.alu64Imm .add 4 (-82)), some (.jcc64Imm .eq 4 (10) (0)), some (.jcc64Imm .ge 4 (15) (84))]),
  (2648, #[some (.alu64Imm .mov 3 (0)), some (.alu64Imm .mov 2 (-1)), some (.jcc64Imm .ne 3 (-35) (0)), some (.alu64Reg .mov 2 1), some (.ja (-37)), some (.stImm .b4 6 (4) (3)), some (.alu64Imm .mov 1 (1)), some (.stx .b4 6 1 (0)), some (.exit)]),
  (31765, #[some (.alu64Reg .mov 1 10), some (.alu64Imm .add 1 (-280)), some (.ldx .b8 2 10 (-584)), some (.ldx .b8 3 10 (-640)), some (.callImm 4341), some (.ldx .b4 1 10 (-280)), some (.jcc64Imm .ne 1 (3) (0))]),
  (47151, #[some (.stx .b4 1 3 (0)), some (.exit)]),
  (52273, #[some (.ldx .b8 1 1 (16)), some (.ldx .b8 2 1 (16)), some (.lddw 3 9223372036854775807), none, some (.jcc64Reg .ge 2 3 (2)), some (.ldx .b8 0 1 (32)), some (.exit)]),
  (37666, #[some (.jcc64Imm .sgt 1 (88) (17)), some (.stx .b8 10 0 (-784)), some (.jcc64Imm .sgt 1 (169) (14)), some (.stx .b8 10 2 (-808)), some (.jcc64Imm .eq 1 (351) (12))]),
  (46809, #[some (.ldx .b4 1 1 (109)), some (.alu64Imm .mov 0 (1)), some (.jcc64Imm .eq 1 (1) (1)), some (.alu64Imm .mov 0 (0)), some (.exit)]),
  (2040, #[some (.alu64Imm .mov 3 (0)), some (.alu64Imm .mov 2 (-1)), some (.jcc64Imm .ne 3 (-35) (0)), some (.alu64Reg .mov 2 1), some (.ja (-37)), some (.stImm .b4 6 (4) (3)), some (.alu64Imm .mov 1 (1)), some (.stx .b4 6 1 (0)), some (.exit)]),
  (921, #[some (.alu64Imm .mov 4 (0)), some (.alu64Imm .mov 3 (-1)), some (.jcc64Imm .ne 4 (-5) (0)), some (.alu64Reg .mov 3 1), some (.jcc64Reg .lt 8 3 (16)), some (.alu64Reg .sub 3 2), some (.jcc64Imm .ne 3 (14) (32)), some (.alu64Reg .add 7 2), some (.ldx .b8 4 7 (24)), some (.ldx .b8 3 7 (16)), some (.ldx .b8 2 7 (8)), some (.ldx .b8 1 7 (0)), some (.jcc64Imm .ne 1 (3) (0))]),
  (4205, #[some (.stx .b8 6 4 (4)), some (.alu64Imm .mov 1 (1)), some (.stx .b4 6 1 (0)), some (.exit)]),
  (4645, #[some (.stx .b8 6 4 (4)), some (.alu64Imm .mov 1 (1)), some (.stx .b4 6 1 (0)), some (.exit)]),
  (38663, #[some (.lddw 2 10637895772709248262), none, some (.jcc64Reg .eq 6 2 (17)), some (.lddw 2 16037166466943343878), none, some (.jcc64Reg .ne 6 2 (76))]),
  (4865, #[some (.stx .b8 6 4 (4)), some (.alu64Imm .mov 1 (1)), some (.stx .b4 6 1 (0)), some (.exit)]),
  (38745, #[some (.ldx .b1 2 4 (40)), some (.jcc64Imm .eq 2 (2) (0)), some (.alu64Imm .mov 0 (26)), some (.ja (1))]),
  (4315, #[some (.stx .b8 6 4 (4)), some (.alu64Imm .mov 1 (1)), some (.stx .b4 6 1 (0)), some (.exit)]),
  (5196, #[some (.stx .b8 6 3 (4)), some (.alu64Imm .mov 1 (1)), some (.stx .b4 6 1 (0)), some (.exit)]),
  (4370, #[some (.stx .b8 6 4 (4)), some (.alu64Imm .mov 1 (1)), some (.stx .b4 6 1 (0)), some (.exit)]),
  (37616, #[some (.ldx .b8 0 10 (-784)), some (.stx .b4 0 4 (4)), some (.stx .b4 0 9 (0)), some (.exit)]),
  (937, #[some (.stx .b8 6 4 (25)), some (.stx .b8 6 3 (17)), some (.stx .b8 6 2 (9)), some (.stx .b8 6 1 (1)), some (.alu64Imm .mov 9 (1)), some (.stx .b1 6 9 (0)), some (.exit)]),
  (31605, #[some (.alu64Reg .mov 5 4), some (.ldx .b8 4 10 (-576)), some (.alu64Reg .sub 4 8), some (.jcc64Imm .ne 5 (50) (1))]),
  (38750, #[some (.stx .b4 1 6 (4)), some (.stx .b4 1 0 (0)), some (.exit)]),
  (31956, #[some (.ldx .b8 1 10 (-552)), some (.alu64Imm .and 1 (1)), some (.jcc64Imm .eq 1 (85) (0))]),
  (31918, #[some (.ldx .b8 1 10 (-592)), some (.callImm 46809), some (.jcc64Imm .eq 0 (35) (0))]),
  (2050, #[some (.ldx .b8 1 10 (-8)), some (.stx .b8 6 1 (24)), some (.ldx .b8 1 10 (-16)), some (.stx .b8 6 1 (16)), some (.ldx .b8 1 10 (-24)), some (.stx .b8 6 1 (8)), some (.alu64Imm .mov 1 (0)), some (.ja (-11))]),
  (765, #[some (.stx .b1 6 9 (0)), some (.exit)]),
  (39768, #[some (.lddw 3 12884901888), none, some (.ldx .b8 3 3 (0)), some (.lddw 4 12884934656), none, some (.jcc64Imm .eq 3 (1) (0))])
]

def t22Cfg (gaps : Bool) : AgaveConfig :=
  { textVaddr := 4294967584, maxCallDepth := 64, stackFrameSize := 4096, enableStackFrameGaps := gaps }

def t22Keys : List UInt32 := [SYS_SOL_MEMCPY, SYS_SOL_LOG]

def checkSlot (text : ByteArray) (pc : Nat) : Option Insn → Bool
  | none => true
  | some i =>
    match readRawWord text pc with
    | some w => w.opc != 0 && decide ((decodeAtWithMode .v0 text pc false).toOption = some i)
    | none => false

def checkRunSlots (text : ByteArray) (s : Nat) (a : Array (Option Insn)) : Bool :=
  (List.range a.size).all fun k => checkSlot text (s + k) a[k]!

def checkCode (text : ByteArray) : Bool :=
  codeTable.all fun p => checkRunSlots text p.1 p.2

/-- The deployed v0 image starts at region 1 offset zero. The loader returns the
slice starting at offset 288. Keep the legacy benchmark slice for gapped runs. -/
def roImage (gaps : Bool) (ro : ByteArray) : ByteArray :=
  if gaps then ro else zeroByteArray 288 ++ ro

def roOffsets (gaps : Bool) (xs : List (Nat × UInt8)) : List (Nat × UInt8) :=
  if gaps then xs else xs.map fun (i,v) => (288+i,v)

def checkRo (gaps : Bool) (rodata : ByteArray) : Bool :=
  (roOffsets gaps roTable).all fun p => decide (p.1 < rodata.size) && (rodata.get! p.1 == p.2)

def hasInternalCall (p : VerifiedProgram) : Bool :=
  p.insns.any fun o => match o with
    | some (.callImm _) | some (.callReg _) => true
    | _ => false

/-- Verified Token-2022 ELF certificate under the runtime's `AgaveConfig.forElf`.
The default type parameter preserves the existing `scenarioVm` WP statements.
Both executable certifiers default to the contiguous production layout. -/
structure Token2022Cert (elf : ByteArray) (gaps : Bool := true) where
  image : LoadedElf
  prog : VerifiedProgram
  loaded : parseElf elf = .ok image
  version : image.version = .v0
  start : image.entryPc = 39404
  textAddr : image.textVaddr = 4294967584
  roAddr : image.rodataVaddr = 4294967584
  roSize : image.rodata.size = 576528
  verified : verifyProgramWithConfig image.version image.text image.entryPc
    (AgaveConfig.forElf image (!gaps)) = .ok prog
  calls : hasInternalCall prog = true
  code : checkCode image.text = true
  ro : checkRo gaps (roImage gaps image.rodata) = true

def certify (elf : ByteArray) (gaps : Bool := false) : Except String (Token2022Cert elf gaps) := do
  match hl : parseElf elf with
  | .error _ => throw "Token-2022 ELF relocation failed"
  | .ok image =>
    if hv : image.version = .v0 then
      if he : image.entryPc = 39404 then
        if ht : image.textVaddr = 4294967584 then
          if hr : image.rodataVaddr = 4294967584 then
            if hs : image.rodata.size = 576528 then
              if hc : checkCode image.text = true then
                if hro : checkRo gaps (roImage gaps image.rodata) = true then
                  match hp : verifyProgramWithConfig image.version image.text image.entryPc
                      (AgaveConfig.forElf image (!gaps)) with
                  | .error _ => throw "Token-2022 sBPF verification failed"
                  | .ok p =>
                    if hcall : hasInternalCall p = true then
                      return ⟨image, p, hl, hv, he, ht, hr, hs, hp, hcall, hc, hro⟩
                    else throw "Token-2022 expected internal calls"
                else throw "Token-2022 rodata slice does not match certified log string"
              else throw "Token-2022 relocated text does not match certified paths"
            else throw "Token-2022 unexpected rodata size"
          else throw "Token-2022 unexpected rodata vaddr"
        else throw "Token-2022 unexpected text vaddr"
      else throw "Token-2022 unexpected entry PC"
    else throw "Token-2022 unexpected sBPF version"

/-- The production VM allocates every physical frame. Only the legacy case
uses the benchmark stack policy. The first v0 frame ends at stack base + 4096. -/
def t22Vm (gaps : Bool) (image : LoadedElf) (p : VerifiedProgram) (b : ByteArray)
    (cu : Int64) : VmState :=
  let stackSize := if gaps then
      (if !hasInternalCall p then 4096 else if image.version.stackFrameGaps then 131072 else 65536)
    else p.cfg.maxCallDepth * p.cfg.stackFrameSize
  let fp := if gaps then
      (if image.version.manualStackFrameBump then 0x200000000 + stackSize.toUInt64
       else 0x200000000 + 4096)
    else 0x200000000 + p.cfg.stackFrameSize.toUInt64
  let roBase := if gaps then (if image.version.lowerRodataVaddr then 0 else image.rodataVaddr)
    else 0x100000000
  { regs := #[0, 0x400000000, 0, 0, 0, 0, 0, 0, 0, 0, fp]
    pc := p.entryPc, cu, frames := #[]
    mem := {
      rodata := { vaddr := roBase, data := roImage gaps image.rodata, writable := false }
      stack := { vaddr := 0x200000000, data := zeroByteArray stackSize, writable := true }
      heap := { vaddr := 0x300000000, data := zeroByteArray 32768, writable := true }
      input := { vaddr := 0x400000000, data := b, writable := true } } }

theorem t22Vm_gapped (image : LoadedElf) (p : VerifiedProgram) (b : ByteArray) (cu : Int64) :
    t22Vm true image p b cu = scenarioVm image p b cu := rfl

def mkCtx (gaps : Bool) (known : List (Nat × UInt8)) (inputSize : Nat) : Ctx :=
  { ver := .v0, cfg := t22Cfg gaps, code := codeTable,
    stack := ⟨0x200000000, if gaps then 131072 else 262144⟩,
    heap := ⟨0x300000000, 32768⟩,
    input := ⟨0x400000000, inputSize⟩,
    rodata := if gaps then ⟨4294967584, 576528⟩ else ⟨0x100000000, 576816⟩,
    known, ro := roOffsets gaps roTable, keys := t22Keys }

def entrySt : St :=
  { pc := 39404,
    regs := #[.k 0, .k 0x400000000, .k 0, .k 0, .k 0, .k 0, .k 0, .k 0, .k 0, .k 0, .k 0x200001000],
    frames := #[], stack := [], heap := [], input := [], used := 0, steps := 0 }

def envOf (b : ByteArray) : Env :=
  { ver := .v0, input := b }

/-! ## Certificate discharges `Agrees` and initial `Rel` -/

private theorem checkSlot_fetch {p : VerifiedProgram} {text : ByteArray}
    (hd : Decoded p .v0 text false) {pc : Nat} {i : Insn}
    (h : checkSlot text pc (some i) = true) : Fetch p pc i := by
  dsimp only [checkSlot] at h
  cases hw : readRawWord text pc with
  | none => rw [hw] at h; cases h
  | some w =>
    rw [hw] at h
    dsimp only at h
    rw [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
    have hdec : decodeAtWithMode .v0 text pc false = .ok i := by
      cases e : decodeAtWithMode .v0 text pc false with
      | error _ => simp [e, Except.toOption] at h
      | ok j =>
        have : some j = some i := by simpa [e, Except.toOption] using h.2
        cases this
        rfl
    exact hd.fetch hw h.1 hdec

private theorem code_fetch_sound {p : VerifiedProgram} {text : ByteArray}
    (hd : Decoded p .v0 text false) :
    ∀ (tbl : Code) {pc : Nat} {i : Insn},
      (tbl.all fun q => checkRunSlots text q.1 q.2) = true →
      tbl.fetch pc = some i → Fetch p pc i
  | [], _, _, _, hf => by simp [Code.fetch] at hf
  | (s, a) :: rest, pc, i, hall, hf => by
    rw [List.all_cons, Bool.and_eq_true] at hall
    rw [Code.fetch.eq_2] at hf
    split at hf
    · rename_i hrange
      have hk : pc - s < a.size := by omega
      have hslot := List.all_eq_true.mp hall.1 (pc - s) (List.mem_range.mpr hk)
      rw [show s + (pc - s) = pc by omega] at hslot
      cases ha : a[pc - s]! with
      | none => simp [ha] at hf
      | some j =>
        simp only [ha, pure, Option.bind_eq_bind, Option.bind_some,
          Option.join_some, Option.some.injEq] at hf
        subst hf
        rw [ha] at hslot
        exact checkSlot_fetch hd hslot
    · exact code_fetch_sound hd rest hall.2 hf

variable {gaps : Bool}

theorem Token2022Cert.decoded {elf : ByteArray} (c : Token2022Cert elf gaps) :
    Decoded c.prog .v0 c.image.text false ∧ c.prog.entryPc = 39404 ∧ c.prog.cfg = t22Cfg gaps := by
  have hv := c.verified
  rw [c.version, c.start] at hv
  obtain ⟨hd, he, hcfg⟩ := decoded_config _ hv
  have hfor : AgaveConfig.forElf c.image (!gaps) = t22Cfg gaps := by
    simp [AgaveConfig.forElf, c.version, c.textAddr, Version.lowerRodataVaddr,
      Version.stackFrameGaps, t22Cfg]
  exact ⟨hd, he, hcfg.trans hfor⟩

theorem Token2022Cert.agrees {elf : ByteArray} (c : Token2022Cert elf gaps)
    (known : List (Nat × UInt8)) (inputSize : Nat) :
    Agrees (mkCtx gaps known inputSize) c.prog where
  ver := c.decoded.1.version.symm
  cfg := c.decoded.2.2.symm
  code := fun _ _ hf => code_fetch_sound c.decoded.1 codeTable c.code hf

private theorem lookup_mem {l : List (Nat × UInt8)} {j : Nat} {v : UInt8}
    (h : lookup l j = some v) : (j, v) ∈ l := by
  induction l with
  | nil => simp [lookup] at h
  | cons p rest ih =>
    obtain ⟨i, w⟩ := p
    simp only [lookup] at h
    split at h
    · rename_i hij
      cases h
      subst hij
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem Token2022Cert.entry_rel {elf : ByteArray} (c : Token2022Cert elf gaps)
    (b : ByteArray) (known : List (Nat × UInt8)) (inputSize : Nat) (cu : Int64)
    (hsz : b.size = inputSize) (hkn : ∀ p ∈ known, b.get! p.1 = p.2) :
    Rel (mkCtx gaps known inputSize) (envOf b) cu.toInt entrySt
      (t22Vm gaps c.image c.prog b cu) := by
  obtain ⟨_, hentry, _⟩ := c.decoded
  refine {
    pc := by simp [t22Vm, entrySt, hentry]
    nregs := by simp [t22Vm]
    nsym := by simp [entrySt]
    regs := fun i hi => by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [t22Vm, entrySt, c.version, c.decoded.2.2, t22Cfg, Version.manualStackFrameBump, E.eval]
    nframes := by simp [t22Vm, entrySt]
    frames := fun i hi => by simp [entrySt] at hi
    cu := by simp [t22Vm, entrySt]
    stack := {
      vaddr := by simp [t22Vm, mkCtx]
      size := by
        cases gaps <;> simp [t22Vm, mkCtx, c.calls, c.version, c.decoded.2.2, t22Cfg,
          Version.stackFrameGaps]
      writable := by simp [t22Vm]
      bytes := fun j _ => by
        simp [t22Vm, entrySt, St.cell, Log.byteAt, E.eval, Ir.zeroByteArray_get!]
    }
    heap := {
      vaddr := by simp [t22Vm, mkCtx]
      size := by simp [t22Vm, mkCtx]
      writable := by simp [t22Vm]
      bytes := fun j _ => by
        simp [t22Vm, entrySt, St.cell, Log.byteAt, E.eval, Ir.zeroByteArray_get!]
    }
    input := {
      vaddr := by simp [t22Vm, mkCtx]
      size := by simp [t22Vm, mkCtx, hsz]
      writable := by simp [t22Vm]
      bytes := fun j _ => by
        simp only [t22Vm, entrySt, St.cell, Log.byteAt, mkCtx]
        cases hlk : lookup known j with
        | some v =>
          have hm := lookup_mem hlk
          have hb := hkn (j, v) hm
          simp [E.eval, hb]
        | none =>
          simp [E.eval, envOf]
    }
    rodata := {
      vaddr := by cases gaps <;> simp [t22Vm, mkCtx, c.version, Version.lowerRodataVaddr, c.roAddr]
      size := by cases gaps <;> simp [t22Vm, mkCtx, roImage, c.roSize]
      bytes := fun j v hlk _ => by
        have hm := lookup_mem hlk
        have hall := List.all_eq_true.mp c.ro (j, v) hm
        simp only [Bool.and_eq_true, beq_iff_eq] at hall
        exact hall.2
    }
    next := by simp [t22Vm, mkCtx]
    ext := fun i hi => by simp [mkCtx] at hi
  }

/-- `solanaBuiltinSyscallHandler sc` meets `SysOkOn t22Keys` for any `sc` with `sc.vm = cfg`
(`sol_memcpy_` and `sol_log_` do not depend on pointer-alignment flags, stack height, or sysvars). -/
theorem sys_ok_t22Keys (sc : SyscallCfg) :
    SysOkOn t22Keys sc.vm {} 1 {} (solanaBuiltinSyscallHandler sc) := by
  have hb := sys_ok_builtin_on t22Keys { sc with checkAligned := true } rfl
  have heq_cpy : ∀ t, solanaBuiltinSyscallHandler { sc with checkAligned := true } SYS_SOL_MEMCPY t =
      solanaBuiltinSyscallHandler sc SYS_SOL_MEMCPY t := fun _ => rfl
  have heq_log : ∀ t, solanaBuiltinSyscallHandler { sc with checkAligned := true } SYS_SOL_LOG t =
      solanaBuiltinSyscallHandler sc SYS_SOL_LOG t := fun _ => rfl
  refine {
    memcpy := fun hk t hc hcost hpre => by
      obtain ⟨t', ht', hok, hw⟩ := hb.memcpy hk t hc hcost hpre
      exact ⟨t', by simpa [heq_cpy] using ht', hok, hw⟩
    memmove := fun hk => by simp [t22Keys, SYS_SOL_MEMMOVE, SYS_SOL_MEMCPY, SYS_SOL_LOG] at hk
    memset := fun hk => by simp [t22Keys, SYS_SOL_MEMSET, SYS_SOL_MEMCPY, SYS_SOL_LOG] at hk
    memcmp := fun hk => by simp [t22Keys, SYS_SOL_MEMCMP, SYS_SOL_MEMCPY, SYS_SOL_LOG] at hk
    log := fun hk t hc hcost hpre => by
      obtain ⟨t', ht', hok⟩ := hb.log hk t hc hcost hpre
      exact ⟨t', by simpa [heq_log] using ht', hok⟩
    typed := fun key _ _ _ _ hty hk => by
      rcases hty with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        simp [t22Keys, SYS_SOL_GET_CLOCK_SYSVAR, SYS_SOL_GET_RENT_SYSVAR, SYS_SOL_MEMCPY, SYS_SOL_LOG] at hk
    getSysvar := fun hk => by simp [t22Keys, SYS_SOL_GET_SYSVAR, SYS_SOL_MEMCPY, SYS_SOL_LOG] at hk
    stackHeight := fun hk => by simp [t22Keys, SYS_SOL_GET_STACK_HEIGHT, SYS_SOL_MEMCPY, SYS_SOL_LOG] at hk
    create := fun hk => by simp [t22Keys, SYS_SOL_CREATE_PROGRAM_ADDRESS, SYS_SOL_MEMCPY, SYS_SOL_LOG] at hk
    find := fun hk => by simp [t22Keys, SYS_SOL_TRY_FIND_PROGRAM_ADDRESS, SYS_SOL_MEMCPY, SYS_SOL_LOG] at hk
    logPubkey := fun hk => by simp [t22Keys, SYS_SOL_LOG_PUBKEY, SYS_SOL_MEMCPY, SYS_SOL_LOG] at hk
    logData := fun hk => by simp [t22Keys, SYS_SOL_LOG_DATA, SYS_SOL_MEMCPY, SYS_SOL_LOG] at hk
  }

/-! ## Step-exact two-instance `SymPlan` execution and memory bridge -/

theorem run_sound_exact {cx : Ctx} {p : VerifiedProgram} {sys : SyscallHandler} {ρ : Env} {c0 : Int}
    {oracle : Option Env} {stop : Nat → Bool} {budget : Nat}
    {sv : SysvarTable} (ha : Agrees cx p) (hv : ρ.ver = cx.ver)
    (hsys : SysOkOn cx.keys cx.cfg sv cx.height cx.crypto sys)
    (hsv : SvRel cx ρ sv) (hcr : ρ.crypto = cx.crypto) (hbud : (budget : Int) ≤ c0) :
    ∀ (n : Nat) (σ : St) (s : VmState) (hints : List Bool) (acc : List Cond) (o : Out)
      (h' : List Bool) (conds : List Cond),
      Rel cx ρ c0 σ s → Sym.run cx oracle stop budget n σ hints acc = .ok (o, h', conds) →
      (∀ x ∈ conds, x.holds ρ) →
      ∃ s', Rel cx ρ c0 o.st s' ∧ ∃ k,
        k ≤ (match o with | .next _ => n - 1 | .exit _ => n) ∧
        ∀ fuel, runFuel p sys (k + fuel) s = o.after p sys fuel s' := by
  intro n
  induction n with
  | zero => intro σ s hints acc o h' conds _ h; cases h
  | succ n ih =>
    intro σ s hints acc o h' conds hR h hc
    simp only [Sym.run] at h
    split at h
    · cases h
      exact ⟨s, hR, 0, Nat.zero_le _, fun fuel => by simp [Out.after]⟩
    · cases hst : step cx oracle σ hints with
      | error _ => rw [hst] at h; cases h
      | ok r =>
        obtain ⟨o1, h1, c1⟩ := r
        rw [hst] at h
        cases o1 with
        | exit t =>
          dsimp only at h
          split at h
          · rename_i hused
            cases h
            have hres := step_sound ha hv hsys hsv hR hst
              (fun x hx => hc x (List.mem_append_left _ hx)) hcr
              (Int.le_trans (Int.ofNat_le.mpr hused) hbud)
            cases hstep : stepInsn p sys s with
            | cont s1 => rw [hstep] at hres; exact hres.elim
            | halt code s1 =>
              rw [hstep] at hres
              cases code <;> first
                | exact hres.elim
                | exact ⟨s1, hres, 1, Nat.succ_le_succ (Nat.zero_le _), fun fuel => by
                    rw [Nat.add_comm, runFuel, hstep]; rfl⟩
          · cases h
        | next t =>
          dsimp only at h
          split at h
          · rename_i hused
            have hn_pos : 0 < n := by
              cases n with
              | zero => simp [Sym.run] at h
              | succ m => omega
            have hc1 : ∀ x ∈ c1, x.holds ρ := fun x hx =>
              hc x (run_acc _ _ _ _ _ _ _ h x (List.mem_append_left _ hx))
            have hres := step_sound ha hv hsys hsv hR hst hc1 hcr
              (Int.le_trans (Int.ofNat_le.mpr hused) hbud)
            cases hstep : stepInsn p sys s with
            | halt code s1 => rw [hstep] at hres; cases code <;> exact hres.elim
            | cont s1 =>
              rw [hstep] at hres
              obtain ⟨s', hR', k, hkle, hk⟩ := ih t s1 h1 (c1 ++ acc) o h' conds hres h hc
              refine ⟨s', hR', k + 1, ?_, fun fuel => ?_⟩
              · cases o <;> dsimp only at hkle ⊢ <;> omega
              · rw [show k + 1 + fuel = (k + fuel) + 1 by omega, runFuel, hstep]
                exact hk fuel
          · cases h

theorem segRun_sound_exact {cx : Ctx} {p : VerifiedProgram} {sys : SyscallHandler} {ρ : Env}
    {c0 : Int} {stop : Nat → Bool} {budget n : Nat} {sv : SysvarTable}
    (ha : Agrees cx p) (hv : ρ.ver = cx.ver)
    (hsys : SysOkOn cx.keys cx.cfg sv cx.height cx.crypto sys) (hsv : SvRel cx ρ sv)
    (hcr : ρ.crypto = cx.crypto) (hbud : (budget : Int) ≤ c0)
    {σ : St} {s : VmState} {hints h' : List Bool} {o : Out} {conds : List Cond}
    (hR : Rel cx ρ c0 σ s) (h : segRun cx stop budget n σ hints = .ok (o, h', conds))
    (hc : ∀ x ∈ conds, x.holds ρ) :
    ∃ s', Rel cx ρ c0 o.st s' ∧ ∃ k,
      k ≤ (match o with | .next _ => n | .exit _ => n + 1) ∧
      ∀ fuel, runFuel p sys (k + fuel) s = o.after p sys fuel s' := by
  unfold segRun at h
  cases hst : step cx none σ hints with
  | error _ => rw [hst] at h; cases h
  | ok r =>
    obtain ⟨o1, h1, c1⟩ := r
    rw [hst] at h
    cases o1 with
    | exit t =>
      dsimp only at h
      split at h
      · rename_i hused
        cases h
        have hres := step_sound ha hv hsys hsv hR hst hc hcr
          (Int.le_trans (Int.ofNat_le.mpr hused) hbud)
        cases hstep : stepInsn p sys s with
        | cont s1 => rw [hstep] at hres; exact hres.elim
        | halt code s1 =>
          rw [hstep] at hres
          cases code <;> first
            | exact hres.elim
            | exact ⟨s1, hres, 1, Nat.succ_le_succ (Nat.zero_le _), fun fuel => by
                rw [Nat.add_comm, runFuel, hstep]; rfl⟩
      · cases h
    | next t =>
      dsimp only at h
      split at h
      · rename_i hused
        have hn_pos : 0 < n := by
          cases n with
          | zero => simp [Sym.run] at h
          | succ m => omega
        have hc1 : ∀ x ∈ c1, x.holds ρ := fun x hx => hc x (run_acc _ _ _ _ _ _ _ h x hx)
        have hres := step_sound ha hv hsys hsv hR hst hc1 hcr
          (Int.le_trans (Int.ofNat_le.mpr hused) hbud)
        cases hstep : stepInsn p sys s with
        | halt code s1 => rw [hstep] at hres; cases code <;> exact hres.elim
        | cont s1 =>
          rw [hstep] at hres
          obtain ⟨s', hR', k, hkle, hk⟩ :=
            run_sound_exact ha hv hsys hsv hcr hbud n t s1 h1 c1 o h' conds hres h hc
          refine ⟨s', hR', k + 1, ?_, fun fuel => ?_⟩
          · cases o <;> dsimp only at hkle ⊢ <;> omega
          · rw [show k + 1 + fuel = (k + fuel) + 1 by omega, runFuel, hstep]
            dsimp only
            rw [hk fuel]
      · cases h

def noVarsE : E → Bool
  | .k _ | .byte _ | .rd _ _ => true
  | .var _ => false
  | .bsel _ v => noVarsE v
  | .cat _ b0 b1 b2 b3 b4 b5 b6 b7 =>
    noVarsE b0 && noVarsE b1 && noVarsE b2 && noVarsE b3 &&
    noVarsE b4 && noVarsE b5 && noVarsE b6 && noVarsE b7
  | .alu _ _ _ a b => noVarsE a && noVarsE b
  | .endian _ a => noVarsE a

theorem noVarsE_eval {ρ ρ' : Env} (hver : ρ'.ver = ρ.ver) (hin : ρ'.input = ρ.input) :
    ∀ {e : E}, noVarsE e = true → e.eval ρ' = e.eval ρ
  | .k _, _ => rfl
  | .byte _, _ => by simp [E.eval, hin]
  | .rd _ _, _ => by simp [E.eval, hin]
  | .var _, h => by simp [noVarsE] at h
  | .bsel _ v, h => by
    simp only [noVarsE] at h
    simp [E.eval, noVarsE_eval hver hin h]
  | .cat _ b0 b1 b2 b3 b4 b5 b6 b7, h => by
    simp only [noVarsE, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    simp [E.eval, noVarsE_eval hver hin h0, noVarsE_eval hver hin h1, noVarsE_eval hver hin h2,
      noVarsE_eval hver hin h3, noVarsE_eval hver hin h4, noVarsE_eval hver hin h5,
      noVarsE_eval hver hin h6, noVarsE_eval hver hin h7]
  | .alu _ _ _ a b, h => by
    simp only [noVarsE, Bool.and_eq_true] at h
    simp [E.eval, hver, noVarsE_eval hver hin h.1, noVarsE_eval hver hin h.2]
  | .endian _ a, h => by
    simp only [noVarsE] at h
    simp [E.eval, noVarsE_eval hver hin h]

def noVarsCond : Cond → Bool
  | .jcc _ _ a b _ => noVarsE a && noVarsE b
  | .call _ => false

theorem noVarsCond_holds {ρ ρ' : Env} (hver : ρ'.ver = ρ.ver) (hin : ρ'.input = ρ.input)
    {c : Cond} (hn : noVarsCond c = true) (hh : c.holds ρ) : c.holds ρ' := by
  cases c with
  | call _ => simp [noVarsCond] at hn
  | jcc w32 op a b t =>
    simp only [noVarsCond, Bool.and_eq_true] at hn
    simpa [Cond.holds, noVarsE_eval hver hin hn.1, noVarsE_eval hver hin hn.2] using hh

def noVarsLog (l : Log) : Bool :=
  l.all fun x => noVarsE x.2.2

/-- Two-segment `SymPlan` checker cut at `stop1`, using `absStC 0` at the cut. -/
def checkPlan2 (cx : Ctx) (stop1 : Nat → Bool) (budget n1 n2 : Nat) (σ0 : St)
    (hints1 hints2 : List Bool) (used : Nat) (expIn : Log) (expC1 expC2 : List Cond) : Bool :=
  (expC2.all noVarsCond) && noVarsLog expIn &&
  match segRun cx stop1 budget n1 σ0 hints1 with
  | .ok (.next σ1, [], c1) =>
    decide (c1 = expC1) && decide (σ1.regs.size = 11) &&
    match segRun cx (fun _ => false) budget n2 (absStC 0 σ1) hints2 with
    | .ok (.exit σ2, [], c2) =>
      decide (σ2.regs[0]! = .k 0) && decide (σ2.used = used) &&
      decide (σ2.input = expIn) && decide (c2 = expC2)
    | _ => false
  | _ => false

/-! ## Connecting symbolic input logs to `Token2022.credited` -/

theorem apply_size (ρ : Env) (b : ByteArray) : ∀ l : Log, (Sym.apply ρ l b).size = b.size
  | [] => rfl
  | (_, _, _) :: l => by simp [Sym.apply, writeBytesLE_size, apply_size ρ b l]

theorem apply_eq_env {ρ ρ' : Env} (hver : ρ'.ver = ρ.ver) (hin : ρ'.input = ρ.input)
    (b : ByteArray) :
    ∀ {l : Log}, noVarsLog l = true → Sym.apply ρ' l b = Sym.apply ρ l b
  | [], _ => rfl
  | (o, w, v) :: l, h => by
    unfold noVarsLog at h
    rw [List.all_cons, Bool.and_eq_true] at h
    simp only [Sym.apply, noVarsE_eval hver hin h.1, apply_eq_env hver hin b h.2]

theorem apply_get! {cx : Ctx} {ρ : Env} {b : ByteArray}
    (hin : ρ.input = b) (hkn : ∀ p ∈ cx.known, b.get! p.1 = p.2) :
    ∀ (l : Log), (∀ x ∈ l, x.1 + x.2.1.bytes.toNat ≤ b.size) →
      ∀ j, j < b.size →
        (Sym.apply ρ l b).get! j = (((Log.byteAt l j).getD (inputByte cx j)).eval ρ).toUInt8
  | [], _, j, _ => by
    simp only [Sym.apply, Log.byteAt, Option.getD_none, inputByte]
    cases hlk : lookup cx.known j with
    | some v =>
      have hb := hkn (j, v) (lookup_mem hlk)
      simp [E.eval, hb]
    | none =>
      simp [E.eval, hin]
  | (o, w, v) :: l, hfit, j, hj => by
    have hf0 := hfit (o, w, v) List.mem_cons_self
    have hfl : ∀ x ∈ l, x.1 + x.2.1.bytes.toNat ≤ b.size :=
      fun x hx => hfit x (List.mem_cons_of_mem _ hx)
    simp only [Sym.apply, Log.byteAt]
    rw [writeBytesLE_get! _ _ _ _ _ (by rw [apply_size]; exact hf0)]
    split
    · rw [Option.getD_some, mkBsel_eval]
      rfl
    · exact apply_get! hin hkn l hfl j hj

theorem rel_input_eq_apply {cx : Ctx} {ρ : Env} {c0 : Int} {σ : St} {s : VmState} {b : ByteArray}
    (hR : Rel cx ρ c0 σ s) (hsz : b.size = cx.input.size) (hin : ρ.input = b)
    (hkn : ∀ p ∈ cx.known, b.get! p.1 = p.2)
    (hfit : ∀ x ∈ σ.input, x.1 + x.2.1.bytes.toNat ≤ b.size) :
    s.mem.input.data = Sym.apply ρ σ.input b := by
  apply svBytes_ext
  · rw [hR.input.size, apply_size, hsz]
  · intro j hj
    rw [hR.input.size] at hj
    rw [hR.input.bytes j hj, apply_get! hin hkn σ.input hfit j (by omega)]
    simp only [St.cell, inputByte]
    cases Log.byteAt σ.input j <;> rfl

/-- Soundness of a kernel-checked two-segment `SymPlan` run from `entrySt`, linked via `absStC_same`. -/
theorem checkPlan2_sound {elf b : ByteArray} (c : Token2022Cert elf gaps)
    {known : List (Nat × UInt8)} {inputSize : Nat}
    {stop1 : Nat → Bool} {budget n1 n2 used : Nat}
    {hints1 hints2 : List Bool} {expIn : Log} {expC1 expC2 : List Cond}
    (hplan : checkPlan2 (mkCtx gaps known inputSize) stop1 budget n1 n2 entrySt
      hints1 hints2 used expIn expC1 expC2 = true)
    (hsz : b.size = inputSize)
    (hkn : ∀ p ∈ known, b.get! p.1 = p.2)
    (hc1 : ∀ x ∈ expC1, x.holds (envOf b))
    (hc2 : ∀ x ∈ expC2, x.holds (envOf b))
    (hfit : ∀ x ∈ expIn, x.1 + x.2.1.bytes.toNat ≤ b.size)
    {sc : SyscallCfg} (hvm : sc.vm = c.prog.cfg)
    (cu : Int64) (fuel : Nat) (hbud : (budget : Int) ≤ cu.toInt) :
    ∃ out,
      runFuel c.prog (solanaBuiltinSyscallHandler sc) ((n1 + n2 + 1) + fuel)
        (t22Vm gaps c.image c.prog b cu) = .halt .ok out ∧
      out.getReg 0 = 0 ∧
      out.cu.toInt = cu.toInt - (used : Int) ∧
      out.mem.input.data = Sym.apply (envOf b) expIn b := by
  let cx := mkCtx gaps known inputSize
  let ρ0 := envOf b
  unfold checkPlan2 at hplan
  change ((expC2.all noVarsCond) && noVarsLog expIn &&
    match segRun cx stop1 budget n1 entrySt hints1 with
    | .ok (.next σ1, [], c1) =>
      decide (c1 = expC1) && decide (σ1.regs.size = 11) &&
      match segRun cx (fun _ => false) budget n2 (absStC 0 σ1) hints2 with
      | .ok (.exit σ2, [], c2) =>
        decide (σ2.regs[0]! = .k 0) && decide (σ2.used = used) &&
        decide (σ2.input = expIn) && decide (c2 = expC2)
      | _ => false
    | _ => false) = true at hplan
  simp only [Bool.and_eq_true] at hplan
  obtain ⟨⟨hnC2, hnIn⟩, hrest⟩ := hplan
  cases hs1 : segRun cx stop1 budget n1 entrySt hints1 with
  | error _ => rw [hs1] at hrest; cases hrest
  | ok r1 =>
    obtain ⟨o1, rem1, c1⟩ := r1
    cases o1 with
    | exit _ => rw [hs1] at hrest; cases hrest
    | next σ1 =>
      cases rem1 with
      | cons _ _ => rw [hs1] at hrest; cases hrest
      | nil =>
        rw [hs1] at hrest
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
        obtain ⟨⟨rfl, hsz1⟩, hrest2⟩ := hrest
        cases hs2 : segRun cx (fun _ => false) budget n2 (absStC 0 σ1) hints2 with
        | error _ => rw [hs2] at hrest2; cases hrest2
        | ok r2 =>
          obtain ⟨o2, rem2, c2⟩ := r2
          cases o2 with
          | next _ => rw [hs2] at hrest2; cases hrest2
          | exit σ2 =>
            cases rem2 with
            | cons _ _ => rw [hs2] at hrest2; cases hrest2
            | nil =>
              rw [hs2] at hrest2
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest2
              obtain ⟨⟨⟨hr0, hused⟩, hinLog⟩, rfl⟩ := hrest2
              have ha : Agrees cx c.prog := c.agrees known inputSize
              have hsys : SysOkOn cx.keys cx.cfg {} cx.height cx.crypto
                  (solanaBuiltinSyscallHandler sc) := by
                have hcfg : sc.vm = t22Cfg gaps := hvm.trans c.decoded.2.2
                simpa [cx, mkCtx, hcfg] using sys_ok_t22Keys sc
              have hR0 : Rel cx ρ0 cu.toInt entrySt (t22Vm gaps c.image c.prog b cu) :=
                c.entry_rel b known inputSize cu hsz hkn
              obtain ⟨s1, hR1, k1, hk1le, hk1⟩ := segRun_sound_exact ha rfl hsys
                (SvRel.nil rfl ρ0 {}) rfl hbud hR0 hs1 hc1
              let ρ1 : Env := { ρ0 with vars := [] ++ linkValsC ρ0 σ1 }
              have hsame : Same cx ρ0 ρ1 σ1 (absStC ([] : List UInt64).length σ1) :=
                absStC_same cx ρ0 σ1 [] hsz1
              have hR1c : Rel cx ρ1 cu.toInt (absStC 0 σ1) s1 := hR1.transfer hsame
              have hc2' : ∀ x ∈ c2, x.holds ρ1 := fun x hx =>
                noVarsCond_holds (ρ := ρ0) (ρ' := ρ1) rfl rfl
                  (List.all_eq_true.mp hnC2 x hx) (hc2 x hx)
              obtain ⟨out, hRout, k2, hk2le, hk2⟩ := segRun_sound_exact ha rfl hsys
                (SvRel.nil rfl ρ1 {}) rfl hbud hR1c hs2 hc2'
              dsimp only [Out.st, Out.after] at hR1 hk1le hk1 hRout hk2le hk2
              refine ⟨out, ?_, ?_, ?_, ?_⟩
              · let extra := (n1 + n2 + 1 - (k1 + k2)) + fuel
                have hsum : (n1 + n2 + 1) + fuel = k1 + (k2 + extra) := by omega
                rw [hsum, hk1 (k2 + extra), hk2 extra]
              · have hreg := hRout.regs 0 (by decide)
                show out.regs[0]! = 0
                rw [hreg, hr0]
                rfl
              · rw [hRout.cu, hused]
              · have hmem := rel_input_eq_apply hRout hsz rfl hkn (by rw [hinLog]; exact hfit)
                rw [hmem, hinLog]
                exact apply_eq_env (ρ := ρ0) (ρ' := ρ1) rfl rfl b hnIn

/-! ## Parametric `TransferChecked` conditions and `credited` equivalence -/

def headerFlagConds (mintH dstH authH : Nat) : List Cond := [
  .jcc false .eq (.rd .b1 11) (.k 0) true,
  .jcc false .ne (.rd .b1 9) (.k 0) false,
  .jcc false .eq (.rd .b1 10) (.k 0) false,
  .jcc false .eq (.rd .b1 (mintH + 3)) (.k 0) true,
  .jcc false .ne (.rd .b1 (mintH + 1)) (.k 0) false,
  .jcc false .eq (.rd .b1 (mintH + 2)) (.k 0) false,
  .jcc false .eq (.rd .b1 (dstH + 3)) (.k 0) true,
  .jcc false .ne (.rd .b1 (dstH + 1)) (.k 0) false,
  .jcc false .eq (.rd .b1 (dstH + 2)) (.k 0) false,
  .jcc false .eq (.rd .b1 (authH + 3)) (.k 0) true,
  .jcc false .ne (.rd .b1 (authH + 1)) (.k 0) true,
  .jcc false .ne (.rd .b1 (authH + 2)) (.k 0) false
]

def progOwnerConds (h : Nat) : List Cond := [
  .jcc false .ne (.rd .b8 (h + 64)) (.k 18197816669093084670) false,
  .jcc false .ne (.rd .b8 (h + 56)) (.k 2814109315776649910) false,
  .jcc false .ne (.rd .b8 (h + 48)) (.k 15766377600162546200) false,
  .jcc false .eq (.rd .b8 (h + 40)) (.k 16037166466943343878) true
]

def stateInitConds (stateOff : Nat) : List Cond := [
  .jcc false .gt (.alu false true .and (.alu false true .add (.rd .b1 stateOff) (.k 18446744073709551615)) (.k 255)) (.k 1) false,
  .jcc false .eq (.rd .b1 stateOff) (.k 2) false
]

def keyEqConds (a b : Nat) : List Cond := [
  .jcc false .ne (.rd .b8 a) (.rd .b8 b) false,
  .jcc false .ne (.rd .b8 (a + 8)) (.rd .b8 (b + 8)) false,
  .jcc false .ne (.rd .b8 (a + 16)) (.rd .b8 (b + 16)) false,
  .jcc false .ne (.rd .b8 (a + 24)) (.rd .b8 (b + 24)) false
]

def decimalsCond (mintH ix : Nat) : Cond :=
  let d := ix + 9
  let r := E.rd .b1 d
  .jcc false .ne
    (.alu false true .and
      (.cat .b8 (.byte d) (.bsel 1 r) (.bsel 2 r) (.bsel 3 r) (.bsel 4 r) (.bsel 5 r) (.bsel 6 r) (.bsel 7 r))
      (.k 255))
    (.rd .b1 (data mintH + 44)) false

def authNonMultisigConds (authH ix : Nat) : List Cond := [
  .jcc false .ne (.rd .b8 (ix + 10)) (.rd .b8 (authH + 40)) true,
  .jcc false .eq (.rd .b8 (authH + 40)) (.k 10637895772709248262) false,
  .jcc false .ne (.rd .b8 (authH + 40)) (.k 16037166466943343878) true
]

def seg1Prefix (mintH dstH authH ix : Nat) : List Cond :=
  headerFlagConds mintH dstH authH ++
  progOwnerConds first ++
  progOwnerConds dstH ++
  stateInitConds (data first + 108) ++
  [.jcc false .ge (.rd .b8 (amountField first)) (.rd .b8 (ix + 1)) true] ++
  progOwnerConds mintH ++
  keyEqConds (data first) (mintH + 8) ++
  [.jcc false .eq (.rd .b1 (data mintH + 45)) (.k 0) false,
   decimalsCond mintH ix]

def seg1Suffix (dstH authH ix : Nat) : List Cond :=
  authNonMultisigConds authH ix ++
  stateInitConds (data dstH + 108) ++
  keyEqConds (data first) (data dstH)

def ownerSeg1Chrono (mintH dstH authH ix : Nat) : List Cond :=
  seg1Prefix mintH dstH authH ix ++
  [.jcc false .ne (.rd .b8 (first + 8)) (.rd .b8 (dstH + 8)) true,
   .jcc false .ne (.rd .b1 (data first + 72)) (.k 1) true] ++
  keyEqConds (data first + 32) (authH + 8) ++
  seg1Suffix dstH authH ix

def kycOwnerSeg1Chrono (mintH dstH authH ix : Nat) : List Cond :=
  let pd := data mintH + 175
  seg1Prefix mintH dstH authH ix ++
  [.jcc false .ne (.rd .b8 pd) (.k 0) true,
   .jcc false .ne (.rd .b8 (first + 8)) (.rd .b8 (dstH + 8)) true,
   .jcc false .ne (.rd .b8 (authH + 8)) (.rd .b8 pd) true,
   .jcc false .ne (.rd .b1 (data first + 72)) (.k 1) true] ++
  keyEqConds (data first + 32) (authH + 8) ++
  seg1Suffix dstH authH ix

def kycPermSeg1Chrono (mintH dstH authH ix : Nat) : List Cond :=
  let pd := data mintH + 175
  seg1Prefix mintH dstH authH ix ++
  [.jcc false .ne (.rd .b8 pd) (.k 0) true,
   .jcc false .ne (.rd .b8 (first + 8)) (.rd .b8 (dstH + 8)) true] ++
  keyEqConds (authH + 8) pd ++
  keyEqConds pd (authH + 8) ++
  seg1Suffix dstH authH ix

def seg2Chrono (dstH ix : Nat) : List Cond := [
  .jcc false .lt (.rd .b8 (ix + 1)) (.k 0) false,
  .jcc false .lt
    (.alu false false .add (.rd .b8 (amountField dstH))
      (.alu false false .sub (.rd .b8 (ix + 1)) (.k 0)))
    (.rd .b8 (amountField dstH)) false,
  .jcc false .eq (.rd .b4 (data first + 109)) (.k 1) false
]

def expectedInLog (srcLen mintLen dstLen : UInt64) (mintH dstH authH ix : Nat) : Log := [
  (amountField dstH, .b8,
    .alu false false .add (.rd .b8 (amountField dstH))
      (.alu false false .sub (.rd .b8 (ix + 1)) (.k 0))),
  (amountField first, .b8,
    .alu false false .sub (.rd .b8 (amountField first)) (.rd .b8 (ix + 1))),
  (authH + 4, .b4, .k 0),
  (dstH + 4,  .b4, .k dstLen),
  (mintH + 4, .b4, .k mintLen),
  (first + 4, .b4, .k srcLen)
]

/-- Little-endian byte expansion of a 64-bit constant at offset `o`, for `Ctx.known`. -/
def u64Known (o : Nat) (v : UInt64) : List (Nat × UInt8) :=
  (List.range 8).map fun k => (o + k, ((v >>> (8 * k).toUInt64) &&& 255).toUInt8)

/-- Little-endian byte expansion of a 16-bit constant at offset `o`, for `Ctx.known`. -/
def u16Known (o : Nat) (v : UInt16) : List (Nat × UInt8) :=
  [(o, v.toUInt8), (o + 1, (v >>> 8).toUInt8)]

/-- The 5 extension bytes of a 170-byte `ImmutableOwner` ATA (`AccountType = 2`, tag `7`, len `0`). -/
def immOwnerTlvKnown (header : Nat) : List (Nat × UInt8) :=
  (data header + 165, 2) :: u16Known (data header + 166) 7 ++ u16Known (data header + 168) 0

/-- The Mint TLV structural bytes of a 207-byte KYC Mint (`82..165` zero padding,
`AccountType::Mint = 1`, `DefaultAccountState` `(6, 1)`, `PermanentDelegate` `(12, 32)`). -/
def kycMintTlvKnown (mintH : Nat) : List (Nat × UInt8) :=
  ((List.range 83).map fun k => (data mintH + 82 + k, 0)) ++
  [(data mintH + 165, 1)] ++
  u16Known (data mintH + 166) 6 ++ u16Known (data mintH + 168) 1 ++
  u16Known (data mintH + 171) 12 ++ u16Known (data mintH + 173) 32

/-- Structural `Ctx.known` bytes for a four-account `TransferChecked` layout. -/
def layoutKnown (srcImm dstImm kycMint : Bool) : List (Nat × UInt8) :=
  let srcLen : Nat := if srcImm then 170 else 165
  let mintLen : Nat := if kycMint then 207 else 82
  let dstLen : Nat := if dstImm then 170 else 165
  let mintH := after first srcLen
  let dstH := after mintH mintLen
  let authH := after dstH dstLen
  let ix := after authH 0 + 8
  u64Known 0 4 ++
  [(first, 255)] ++ u64Known (lengthField first) srcLen.toUInt64 ++
  (if srcImm then immOwnerTlvKnown first else []) ++
  [(mintH, 255)] ++ u64Known (lengthField mintH) mintLen.toUInt64 ++
  (if kycMint then kycMintTlvKnown mintH else []) ++
  [(dstH, 255)] ++ u64Known (lengthField dstH) dstLen.toUInt64 ++
  (if dstImm then immOwnerTlvKnown dstH else []) ++
  [(authH, 255)] ++ u64Known (lengthField authH) 0 ++
  u64Known (ix - 8) 10 ++ [(ix, 12)]

theorem expectedIn_eq_credited (b : ByteArray) {srcLen mintLen dstLen : UInt64}
    (hsrc : readU64LE b (lengthField first) = srcLen)
    (hmint : readU64LE b (lengthField (fields b).mint) = mintLen)
    (hdst : readU64LE b (lengthField (fields b).dest) = dstLen)
    (hauth : readU64LE b (lengthField (fields b).auth) = 0) :
    Sym.apply (envOf b)
      (expectedInLog srcLen mintLen dstLen (fields b).mint (fields b).dest (fields b).auth (fields b).ix) b =
      Token2022.credited b 0 := by
  let f := fields b
  have hsame := Token2022.stamp_inputs b
  obtain ⟨es, ed, _, ea⟩ := hsame
  change Sym.apply (envOf b) (expectedInLog srcLen mintLen dstLen f.mint f.dest f.auth f.ix) b =
    Token2022.settle f (Token2022.stamp b f) 0
  have hstamp :
      writeBytesLE
        (writeBytesLE
          (writeBytesLE
            (writeBytesLE b (first + 4) .b4 srcLen)
            (f.mint + 4) .b4 mintLen)
          (f.dest + 4) .b4 dstLen)
        (f.auth + 4) .b4 0 = Token2022.stamp b f := by
    dsimp only [f, Token2022.stamp]
    rw [hsrc, hmint, hdst, hauth]
  have hev_sub :
      (E.alu false false .sub (.rd .b8 (amountField first)) (.rd .b8 (f.ix + 1))).eval (envOf b) =
        readU64LE (Token2022.stamp b f) Token2022.src - Token2022.request f (Token2022.stamp b f) := by
    rw [es, ea]
    rfl
  have hev_add :
      (E.alu false false .add (.rd .b8 (amountField f.dest))
        (.alu false false .sub (.rd .b8 (f.ix + 1)) (.k 0))).eval (envOf b) =
        readU64LE (Token2022.stamp b f) (Token2022.dst f) +
          (Token2022.request f (Token2022.stamp b f) - 0) := by
    rw [ed, ea]
    rfl
  simp only [expectedInLog, Sym.apply]
  have hk0 : (E.k 0).eval (envOf b) = 0 := rfl
  have hkD : (E.k dstLen).eval (envOf b) = dstLen := rfl
  have hkM : (E.k mintLen).eval (envOf b) = mintLen := rfl
  have hkS : (E.k srcLen).eval (envOf b) = srcLen := rfl
  rw [hk0, hkD, hkM, hkS, hstamp, hev_sub, hev_add]
  rfl

/-- Every byte outside the four 4-byte original-length header stamps and the two 8-byte balance
words is preserved verbatim in `Token2022.credited b 0`. -/
def inSpan (off len j : Nat) : Prop := off ≤ j ∧ j < off + len

theorem credited_untouched (b : ByteArray) (j : Nat)
    (h0 : ¬inSpan (first + 4) 4 j)
    (h1 : ¬inSpan ((fields b).mint + 4) 4 j)
    (h2 : ¬inSpan ((fields b).dest + 4) 4 j)
    (h3 : ¬inSpan ((fields b).auth + 4) 4 j)
    (hs : ¬within64 Token2022.src j)
    (hd : ¬within64 (Token2022.dst (fields b)) j) :
    (Token2022.credited b 0).get! j = b.get! j := by
  unfold Token2022.credited Token2022.settle Token2022.stamp
  rw [write64_outside _ _ hd, write64_outside _ _ hs]
  dsimp only
  unfold inSpan at h0 h1 h2 h3
  rw [Ir.writeBytesLE_get!_out _ _ _ .b4 _ (by change j < _ ∨ _ + 4 ≤ j; omega),
      Ir.writeBytesLE_get!_out _ _ _ .b4 _ (by change j < _ ∨ _ + 4 ≤ j; omega),
      Ir.writeBytesLE_get!_out _ _ _ .b4 _ (by change j < _ ∨ _ + 4 ≤ j; omega),
      Ir.writeBytesLE_get!_out _ _ _ .b4 _ (by change j < _ ∨ _ + 4 ≤ j; omega)]

#trjitt_verify_axioms certify
#trjitt_verify_axioms t22Vm_gapped
#trjitt_verify_axioms Token2022Cert.decoded
#trjitt_verify_axioms Token2022Cert.agrees
#trjitt_verify_axioms Token2022Cert.entry_rel
#trjitt_verify_axioms sys_ok_t22Keys
#trjitt_verify_axioms checkPlan2_sound
#trjitt_verify_axioms expectedIn_eq_credited
#trjitt_verify_axioms credited_untouched

end Trjitt.Decompile.Token2022Static
