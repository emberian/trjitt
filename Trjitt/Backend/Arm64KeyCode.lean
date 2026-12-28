-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64ColdCode

/-!
# The code of a comparison of two keys on a cold path

`emitKeyColdToBuf` as a list (`keyColdL`), in the pieces its proof runs: a round of the loop, the way on, the trap and the end of the units.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim Trjitt.Emit.Arm64Encoder Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper
open Trjitt.Backend.Arm64IsaLemmas (xTmp1 xTmp2 xTmp3 xCtx xCu xWin0 xWin1)

set_option autoImplicit false

/-- One load: the address, the call of the helper, and the word if it was found. -/
def keyLoadL (rd base : BitVec 5) (off : UInt64) (load : UInt32) (miss : Nat) : List L :=
  .mv 13#5 off :: .w (ubfx 15#5 17#5 3 3).op :: .w (addLsl 13#5 13#5 15#5 3#6).op :: .w (encodeAddReg64 13#5 13#5 base) :: .w (movz 14#5 8#16 0#2).op ::
    .w (push' 30#5 13#5 (BitVec.ofInt 7 (-2))).op :: blTo load :: .w (pop' 30#5 15#5 2#7).op :: .w (encodeCbz64 13#5 (BitVec.ofNat 19 miss)) :: [.w (encodeLoadWidth .b8 rd 13#5 0#12)]

/-- Behind the loads of a round. -/
def keyCompL (offA offB : UInt64) : List L :=
  ws [cmpR 16#5 13#5, addI 13#5 17#5 64#12, csel 17#5 13#5 17#5 Cond.ne, addI 17#5 17#5 8#12, ubfx 15#5 17#5 3 3, cmpI 15#5 4#12] ++
    [.w (encodeBcond Cond.ne (BitVec.ofInt 19 (1 - (measureKeyRoundWords offA offB : Int))))]

def keyRoundL (a b : BitVec 5) (offA offB : UInt64) (load : UInt32) : List L :=
  ws [movz 16#5 0#16 0#2] ++ (keyLoadL 16#5 a offA load (measureKeyLoadWords offB + 17) ++ (keyLoadL 13#5 b offB load 16 ++ keyCompL offA offB))

/-- All eight loads were served. -/
def keyGoL (isNe : Bool) (movPc : Nat) (tgt next : UInt32) : List L :=
  ws [cmpI 12#5 16#12] ++ (.w (encodeBcond Cond.lt (BitVec.ofNat 19 (movPc + 23))) :: (ws [subI 12#5 12#5 16#12, cmpI 17#5 32#12] ++
    [.w (encodeBcond (if isNe then Cond.eq else Cond.ne) 2#19), bTo tgt, bTo next]))

/-- The slot of the load that faulted, counted from the comparison, in `x16`. The first word is for a load of the second key. -/
def keySlotL : List L :=
  ws [movz 16#5 1#16 0#2, ubfx 17#5 17#5 3 3, addLsl 16#5 16#5 17#5 2#6, cmpI 17#5 0#12, subI 13#5 16#5 1#12, csel 16#5 13#5 16#5 Cond.ne, cmpR 12#5 16#5]

/-- The trap. -/
def keyTrapL (pc : Nat) (av : UInt32) : List L :=
  ws [subR 12#5 12#5 16#5, subI 12#5 12#5 1#12] ++ (.mv 13#5 (UInt64.ofNat pc) ::
    (ws [addR 13#5 13#5 16#5, str64I 13#5 0#5 24#12, str64I 15#5 0#5 31#12, movz 13#5 8#16 0#2, str32I 13#5 0#5 64#12, str32I 14#5 0#5 65#12] ++ [bTo av]))

/-- The end of the units. -/
def keyShortL (pc : Nat) (ooc : UInt32) : List L :=
  .mv 13#5 (UInt64.ofNat pc) :: (ws [addR 13#5 13#5 12#5, str64I 13#5 0#5 24#12, movz 12#5 0#16 0#2] ++ [bTo ooc])

def keyColdL (a b : BitVec 5) (offA offB : UInt64) (isNe : Bool) (pc : Nat) (tgt next load ooc av : UInt32) : List L :=
  ws [movz 17#5 0#16 0#2] ++ (keyRoundL a b offA offB load ++ (keyGoL isNe (measureMovImm64Words (UInt64.ofNat pc)) tgt next ++
    (keySlotL ++ (.w (encodeBcond Cond.le (BitVec.ofNat 19 (measureMovImm64Words (UInt64.ofNat pc) + 10))) :: (keyTrapL pc av ++ keyShortL pc ooc)))))

theorem keyLoad_code (b : CodeBuf) (rd base : BitVec 5) (off : UInt64) (load : UInt32) (miss : Nat) : emitKeyLoadToBuf b rd base off load miss = codeOf (keyLoadL rd base off load miss) b := rfl

theorem plain_keyRound (a b : BitVec 5) (offA offB : UInt64) (load : UInt32) : plain (keyRoundL a b offA offB load) = true := rfl

theorem plain_keyRest (isNe : Bool) (m pc : Nat) (tgt next ooc av : UInt32) (w : BitVec 32) :
    plain (keyGoL isNe m tgt next ++ (keySlotL ++ (.w w :: (keyTrapL pc av ++ keyShortL pc ooc)))) = true := rfl

theorem keyRound_code (c : CodeBuf) (x y : BitVec 5) (offA offB : UInt64) (load : UInt32) : codeOf (keyRoundL x y offA offB load) c =
    codeOf (keyCompL offA offB) (emitKeyLoadToBuf (emitKeyLoadToBuf (codeOf (ws [movz 16#5 0#16 0#2]) c) 16#5 x offA load (measureKeyLoadWords offB + 17)) 13#5 y offB load 16) := by
  unfold keyRoundL
  rw [codeOf_append rfl rfl, codeOf_append rfl rfl, codeOf_append rfl rfl]
  rfl

theorem key_code (b : CodeBuf) (x y : BitVec 5) (offA offB : UInt64) (isNe : Bool) (pc : Nat) (tgt next load ooc av : UInt32) :
    emitKeyColdToBuf b x y offA offB isNe pc tgt next load ooc av = codeOf (keyColdL x y offA offB isNe pc tgt next load ooc av) b := by
  unfold keyColdL
  rw [codeOf_append rfl (plain_append (plain_keyRound ..) (plain_keyRest ..)), codeOf_append (plain_keyRound ..) (plain_keyRest ..), keyRound_code]
  unfold emitKeyColdToBuf
  dsimp only
  rw [show codeOf (ws [movz 16#5 0#16 0#2]) (codeOf (ws [movz 17#5 0#16 0#2]) b) = (b.emitArm64Word (encodeMovz64 xWin1 0#16 0#2)).emitArm64Word (encodeMovz64 xWin0 0#16 0#2) from rfl]
  generalize emitKeyLoadToBuf (emitKeyLoadToBuf _ _ _ _ _ _) _ _ _ _ _ = c
  unfold keyCompL keyGoL
  generalize BitVec.ofInt 19 _ = w1
  generalize measureMovImm64Words (UInt64.ofNat pc) = m
  generalize BitVec.ofNat 19 _ = w2
  generalize BitVec.ofNat 19 (m + 10) = w3
  rfl

theorem plain_key (x y : BitVec 5) (offA offB : UInt64) (isNe : Bool) (pc : Nat) (tgt next load ooc av : UInt32) :
    plain (keyColdL x y offA offB isNe pc tgt next load ooc av) = true := rfl

theorem len_keyLoad (rd base : BitVec 5) (off : UInt64) (load : UInt32) (miss : Nat) : len (keyLoadL rd base off load miss) = measureKeyLoadWords off := by
  simp only [keyLoadL, len, L.len, measureKeyLoadWords]

theorem len_keyRound (a b : BitVec 5) (offA offB : UInt64) (load : UInt32) : len (keyRoundL a b offA offB load) = measureKeyRoundWords offA offB := by
  simp only [keyRoundL, keyCompL, len_append, len_keyLoad, ws_len, len, L.len, List.length_cons, List.length_nil, measureKeyRoundWords]
  omega

#trjitt_verify_axioms key_code

end Trjitt.Backend.Arm64Cold
