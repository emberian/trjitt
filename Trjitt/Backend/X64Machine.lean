import ZellicX86.Spec.Step
import ZellicX86.Spec.MemoryEval
import Trjitt.Emit.X64Encoder

/-! # Shared ZellicX86 execution environment for proofs and ISA tests -/

namespace Trjitt.Backend.X64Machine

open Trjitt.Emit.X64Encoder

private def x64CodePage    : Nat := 0x100
private def x64CtxPage     : Nat := 0x200
private def x64StackPage   : Nat := 0x300
private def x64MemPage     : Nat := 0x400
def x64CodeBase    : ZellicX86.Addr := BitVec.ofNat 64 (x64CodePage * 4096)
def x64CtxBase     : ZellicX86.Addr := BitVec.ofNat 64 (x64CtxPage * 4096)
def x64StackInitSp : ZellicX86.Addr := BitVec.ofNat 64 (x64StackPage * 4096 + 0xFF8)
def x64MemBase     : ZellicX86.Addr := BitVec.ofNat 64 (x64MemPage * 4096)
def x64RetAddr     : ZellicX86.Addr := 0x000000000010F000#64

def zellicBaseProfile : ZellicX86.Profile :=
  let feat : ZellicX86.Features := {
    ssse3 := false, sse41 := false, sha := false, bmi1 := false, lzcnt := false,
    avx := false, avx512f := false, apx := false, pku := false, nx := true,
    la57 := false, sse42 := false, bmi2 := false, avx2 := false, avx512bw := false,
    avx512dq := false, avx512vl := false, movbe := false, rdtscp := false, sse3 := false,
    fma := false, cetSs := false, rtm := false, hle := false, xsavec := false
  }
  {
    vendor := .intel
    feat := feat
    aux := { hwcap := 0, hwcap2 := 0, minSigStkSz := 2048 }
    cpus := 1
    cpuid := fun _ _ _ => { eax := 0, ebx := 0, ecx := 0, edx := 0 }
    xcr0 := none
    mxcsrMask := 0xFFFF
    tscAux := fun _ => 0
    fdpExcptnOnly := false
    fcsDeprecated := false
    amdErrPtrs := false
    linux := {
      vdsoData := fun _ => false
      vdsoText := []
      compatBrk := false
    }
  }

/-- Quiet deterministic `ZellicX86.Oracle`: zero environment events between instructions,
    and answers `Request.undefined w` with either `0` (`fillOnes = false`) or `allOnes`
    (`fillOnes = true`) so we verify our tests never depend on Intel/AMD undefined status flags. -/
def mkQuietOracle (fillOnes : Bool) : ZellicX86.Oracle := fun _ r =>
  match r with
  | .undefined w => if fillOnes then BitVec.allOnes w else BitVec.zero w
  | .pick _ => ⟨0, Nat.zero_lt_succ _⟩
  | .between _ => ⟨[], fun _ h => nomatch h⟩
  | .read _ _ => .data [] (Nat.zero_le _)
  | .readFail _ _ => none
  | .write _ _ => .wrote 0 (Nat.zero_le _)
  | .writeRefused _ => none
  | .writeFault _ _ _ => .wrote 0 (Nat.zero_le _)
  | .fileAttrs _ => { noexec := false, append := false, swap := false, writeSealed := false }
  | .place _ => 0#64
  | .memFail _ => none
  | .growFail _ => false
  | .hugeFail _ => false
  | .dataLimitIgnored => false
  | .tsc => 0#64
  | .xinuse req => ⟨req, by simp⟩
  | .randomCount _ => .ok ⟨0, Nat.zero_lt_succ _⟩
  | .randomBytes k => ⟨List.replicate k 0, List.length_replicate⟩
  | .readlink .. => .target []
  | .stat _ => .error ⟨1, by omega⟩
  | .openAt .. => .error ⟨1, by omega⟩
  | .seekPast .. => false
  | .seek .. => .ok ⟨0, by decide⟩
  | .ioctlGet _ _ _ => .error ⟨1, by omega⟩
  | .close _ => none
  | .fdGrow _ => .error ⟨1, by omega⟩
  | .fcntl .. => none
  | .positional .. => false
  | .resumeIds _ => ⟨(0#32, 0#32, 0#32), ⟨by simp; omega, by simp; omega⟩⟩
  | .setRlimit .. => none
  | .queued _ => false
  | .initPkru => ⟨0#32, by decide⟩
  | .clock _ => { sec := 0#64, nsec := ⟨0, by decide⟩ }
  | .rtcAlarm => false
  | .timezone => 0#64
  | .cpuNode _ => ⟨(0#32, 0#32), by simp; omega⟩

private def mkZellicFrame (b : ByteArray) (start : Nat := 0) : ZellicX86.Frame := fun off =>
  let idx := start + off.toNat
  if idx < b.size then BitVec.ofNat 8 (b.get! idx).toNat else 0#8

private def mkZellicStackFrame : ZellicX86.Frame :=
  let retBytes := le64 x64RetAddr.toNat.toUInt64
  fun off =>
    let idx := off.toNat
    if idx ≥ 0xFF8 then retBytes.getD (idx - 0xFF8) 0#8 else 0#8

/-- Concrete execution for up to two pages of code, with disjoint code,
    context, host stack and data mappings. -/
def loadImage (code ctxBuf initMem : ByteArray) : ZellicX86.State :=
  let rxProt : ZellicX86.Prot := { read := true, write := false, exec := true }
  let rwProt : ZellicX86.Prot := { read := true, write := true,  exec := false }
  let rwxProt : ZellicX86.Prot := { read := true, write := true, exec := true }
  let mkMap (prot : ZellicX86.Prot) (backing area : Nat) : ZellicX86.Mapping := {
    prot := prot, backing := backing, pkey := 0, special := false,
    origin := none, area := area, maxProt := rwxProt, growsDown := false
  }
  let cover : List (Nat × Nat) := [(x64CodePage, 2), (x64CtxPage, 1), (x64StackPage, 1), (x64MemPage, 1)]
  let pageMap : ZellicX86.PageNum → Option ZellicX86.Mapping :=
    ZellicX86.mapOn cover fun p =>
      if p == BitVec.ofNat 52 x64CodePage then some (mkMap rxProt 0 0)
      else if p == BitVec.ofNat 52 (x64CodePage + 1) && code.size > 4096 then some (mkMap rxProt 4 0)
      else if p == BitVec.ofNat 52 x64CtxPage then some (mkMap rwProt 1 1)
      else if p == BitVec.ofNat 52 x64StackPage then some (mkMap rwProt 2 2)
      else if p == BitVec.ofNat 52 x64MemPage then some (mkMap rwProt 3 3)
      else none
  let backings : Nat → ZellicX86.Backing := fun idx =>
    match idx with
    | 0 => .priv (mkZellicFrame code)
    | 1 => .priv (mkZellicFrame ctxBuf)
    | 2 => .priv mkZellicStackFrame
    | 3 => .priv (mkZellicFrame initMem)
    | 4 => .priv (mkZellicFrame code 4096)
    | _ => .priv (fun _ => 0#8)
  let mem : ZellicX86.Memory := {
    map := pageMap
    backings := backings
    files := { page := fun _ _ => 0#8, size := fun _ => 0, denyWrite := fun _ => false, regular := fun _ => false }
    growsDown := []
    fresh := 5
    cover := cover
    covers := ZellicX86.mapOn_covers
  }
  let gprs : ZellicX86.Gprs := {
    rax := 0, rcx := 0, rdx := 0, rbx := 0,
    rsp := x64StackInitSp, rbp := 0, rsi := 0, rdi := x64CtxBase,
    r8 := 0, r9 := 0, r10 := 0, r11 := 0, r12 := 0, r13 := 0, r14 := 0, r15 := 0
  }
  let rflags : ZellicX86.Rflags := {
    cf := false, pf := false, af := false, zf := false, sf := false,
    tf := false, if_ := true, df := false, of := false, iopl := 0,
    nt := false, rf := false, vm := false, ac := false, vif := false,
    vip := false, id := false
  }
  let cpu : ZellicX86.Cpu := {
    gpr := gprs
    rip := x64CodeBase
    rflags := rflags
    seg := { cs := 0x33, ss := 0x2B, ds := 0, es := 0, fs := 0, gs := 0, fsBase := 0, gsBase := 0 }
    x87 := { st := fun _ => 0, fcw := 0x037F, fsw := 0, full := 0, fop := 0, fip := 0, fdp := 0 }
    vec := { zmm := fun _ => 0, k := fun _ => 0, mxcsr := 0x1F80 }
    pkru := 0
  }
  let proc : ZellicX86.Proc := {
    mm := { mem := mem, brkMin := 0x500000, brk := 0x500000, startBrk := 0x500000, startData := 0x500000, endData := 0x500000 }
    files := fun _ => none
    opens := { pos := fun _ => { offset := 0, append := false, flags := 0 }, next := 0 }
    sighand := fun _ => ZellicX86.SigAction.dfl
    signal := { pending := [], rlimits := fun _ => { cur := ZellicX86.RLIM_INFINITY, max := ZellicX86.RLIM_INFINITY }, unkillable := false }
    fdMax := 64
  }
  let thread : ZellicX86.ThreadK := {
    tid := 1, sigmask := 0, pending := [], altStack := ZellicX86.AltStack.disabled,
    rseq := none, clearChildTid := 0, robustList := 0, cpuidFaults := false,
    tscFaults := false, shstk := none, uid := 1000
  }
  { proc := proc, cpu := cpu, thread := thread }

def readZellicU64LE (m : ZellicX86.Memory) (addr : ZellicX86.Addr) : UInt64 :=
  let b0 := (m.readByte addr).toNat.toUInt64
  let b1 := (m.readByte (addr.add 1)).toNat.toUInt64 <<< 8
  let b2 := (m.readByte (addr.add 2)).toNat.toUInt64 <<< 16
  let b3 := (m.readByte (addr.add 3)).toNat.toUInt64 <<< 24
  let b4 := (m.readByte (addr.add 4)).toNat.toUInt64 <<< 32
  let b5 := (m.readByte (addr.add 5)).toNat.toUInt64 <<< 40
  let b6 := (m.readByte (addr.add 6)).toNat.toUInt64 <<< 48
  let b7 := (m.readByte (addr.add 7)).toNat.toUInt64 <<< 56
  b0 ||| b1 ||| b2 ||| b3 ||| b4 ||| b5 ||| b6 ||| b7

end Trjitt.Backend.X64Machine
