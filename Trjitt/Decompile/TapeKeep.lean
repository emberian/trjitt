-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.FissionRecord
import Trjitt.Decompile.TapeHost

/-!
# One program run, recorded, certified and written as code

`keep` takes a program and one of its runs: the accounts it was given and its instruction. It records the path
(`FissionRecord.lean`), has it certified, writes its code (`TapeLower.lean`) and has that checked. It gives nothing that did
not pass both checks. What it gives is good for is `keep_sound` (`TapeKept.lean`).

`trjitt_cabi_keep_run` is the C interface's `trjitt_keep_run`, with the result as words.
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert

/-- A path of one program: its certificate, the text of its code, the program the verifier makes of that, and the notes. -/
structure Kept where
  cert : Cert
  /-- What the program returns, when it ends well. -/
  ret : RetHint
  text : ByteArray
  dag : Dag
  paths : Array Path
  prog : VerifiedProgram
  code : PathCode

/-- The code needs nothing but its frame: no accounts where they are mapped, and no system calls. -/
def Acts.alone : Acts → Bool
  | .stop _ => true
  | .seq (.far _) _ | .seq (.derive ..) _ => false
  | .seq _ k => k.alone
  | .fork _ _ a b => a.alone && b.alone

/-- **Keep the path** of the run that `job` describes (`Record.rdJob`) of the program `P`. -/
def keep (P : Prog) (job : ByteArray) : Except String Kept :=
  match Record.rdJob.run { w := job } with
  | .error e => .error e
  | .ok ((limit, T, S), _) =>
    match Record.recordRet #[P] T S limit with
    | .error e => .error e
    | .ok (cert, ret) =>
      if certifyFissionTape #[P] cert = true ∧ (cert.code = 0 → retOk #[P] cert ret = true ∧ ret.len ≤ 8 * ret.words.size) then
        match (mergeTapes #[cert.tape]).bind fun p => (lowerDeep #[P] p).map fun L => (p, L) with
        | .error e => .error e
        | .ok (p, L) =>
          match verifyProgramWithConfig .v0 L.text 0 (.forVersion .v0) with
          | .error e => .error s!"verifier: {repr e}"
          | .ok prog =>
            let F := L.code.leaves.getD 0 default
            if L.text.size / 8 < 2 ^ 23 ∧ codeOk #[P] prog p.dag p.paths L.code = true ∧ p.paths.size = 1 ∧ (p.paths.getD 0 default).t = cert.tape ∧ L.code.nest = 0 ∧ L.code.acts.alone = true ∧
                F.puts.all (·.d.isNone) = true ∧ F.rets.map (·.1) = ret.words.toList then .ok { cert, ret, text := L.text, dag := p.dag, paths := p.paths, prog, code := L.code }
            else .error "code that is not the tape"
      else .error "a path that is not certified"

/-! ## As words -/

def pushU64 (b : ByteArray) (v : UInt64) : ByteArray := (List.range 8).foldl (fun b i => b.push (byteOf v i)) b

def Src.words : Src → UInt64 × UInt64
  | .word j => (0, j.toUInt64)
  | .lit c => (1, c)

/-- 1; the units it needs and the result it gives; how many inputs and results there are; the units used, as below; the size
of the code; how many bytes the program returns, and in how many words. Then the frame's words that hold account words before the run, as (word, address); the results, as (width,
address, 0 and a word of the frame or 1 and the value); the words of what it returns, as (0 and a word of the frame or 1 and the value); the code. -/
def Kept.words (k : Kept) : ByteArray :=
  let C := k.code
  let F := C.leaves.getD 0 default
  let h := [1, k.cert.limit.toUInt64, k.cert.code, C.inputs.size.toUInt64, F.puts.length.toUInt64, F.units.words.1, F.units.words.2, k.text.size.toUInt64,
    k.ret.len.toUInt64, F.rets.length.toUInt64]
  let b := h.foldl pushU64 (.emptyWithCapacity (80 + 16 * C.inputs.size + 32 * F.puts.length + 16 * F.rets.length + k.text.size))
  let b := C.inputs.foldl (fun b p => pushU64 (pushU64 b p.1.toUInt64) p.2.toUInt64) b
  let b := F.puts.foldl (fun b p => pushU64 (pushU64 (pushU64 (pushU64 b p.w.bytes) p.a.toUInt64) p.x.words.1) p.x.words.2) b
  let b := F.rets.foldl (fun b p => pushU64 (pushU64 b p.2.words.1) p.2.words.2) b
  b ++ k.text

/-- `Kept.words`, or 0 and why there is none. -/
@[export trjitt_cabi_keep_run]
def keepRunCAbi (elf job : ByteArray) : ByteArray :=
  match (progOf elf).bind (keep · job) with
  | .ok k => k.words
  | .error e => pushU64 .empty 0 ++ e.toUTF8

end Trjitt.Decompile.TapeCode
