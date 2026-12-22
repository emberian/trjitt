import Trjitt.Backend.ColdPoolDict

/-!
# What an instruction word decodes to does not depend on where it stands

Except for `lddw`, which reads the word behind it, and a relative call. The pool builder relies on it when it looks up an
instruction it has encoded before.
-/

namespace Trjitt.Backend.ColdOp

open Trjitt.Sbpf Trjitt.Ir

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem decode_local {ver : Version} {text : ByteArray} {perm : Bool} {pc pc' : Nat} {w : RawWord} (h1 : readRawWord text pc = some w)
    (h2 : readRawWord text pc' = some w) (hl : w.opc ≠ 0x18) (hc : w.opc ≠ 0x85) {i : Insn}
    (hd : decodeAtWithMode ver text pc perm = .ok i) : decodeAtWithMode ver text pc' perm = .ok i := by
  unfold decodeAtWithMode at hd ⊢
  simp only [h1, h2, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hd ⊢
  revert hd
  split
  all_goals first
    | exact absurd (by assumption) hl
    | exact absurd (by assumption) hc
    | exact id
    | (intro h; cases h; done)
    | ((repeat' split) <;> first
        | exact id
        | (intro h; cases h; done))

#trjitt_verify_axioms decode_local

end Trjitt.Backend.ColdOp
