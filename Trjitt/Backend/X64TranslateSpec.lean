import Trjitt.Backend.X64StoreFaultProofs

/-!
# What a call of an address-translation helper returns

The slow path of a guest load or store calls `translateLoad` or `translateStore` with the guest
address in `rax` and the width in `rcx`. `Returned` is the part of the machine state such a call
keeps, whether or not the store path called the host on the way. `LoadTranslated` and
`StoreTranslated` say what the returned pointer means for the guest access.
-/

namespace Trjitt.Backend.X64StoreFault
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86
open Trjitt.Sbpf Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.X64Encoder
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64XmmProofs

/-- The bytes of the two window tables in the entry frame whose `rsp` is `stack.base + top`:
    `[entry_rsp + 56, entry_rsp + 216)`. -/
def TableBytes (env : HostEnv) (top : Nat) (a : Addr) : Prop :=
  env.stack.base.toNat + top + 56 ≤ a.toNat ∧ a.toNat < env.stack.base.toNat + top + 216

/-- A translation helper entered in state `s` with `rsp = stack.base + hi` returned `res` in
    state `s'`. Control is at the return address with `rsp` popped and `rax = res`; every other
    general register is that of `s`. The code image, the context and stack mappings and every
    native-stack byte from `rsp` up are kept, the window tables of the entry frame at `top`
    excepted: a host callback refreshes those. `ctx.regs` is kept too: the cold stepper holds the
    guest registers there. -/
structure Returned (feat : Features) (env : HostEnv) (hi top : Nat) (s : State) (res : BitVec 64)
    (s' : State) : Prop where
  rip    : s'.cpu.rip = rd64 s.proc.mm.mem (Addr.add env.stack.base hi)
  rax    : s'.cpu.gpr.get rax = res
  rsp    : s'.cpu.gpr.get rsp = Addr.add env.stack.base (hi + 8)
  keep   : Keep [Trjitt.Emit.X64Encoder.rax, Trjitt.Emit.X64Encoder.rsp] s.cpu.gpr s'.cpu.gpr
  xmm5   : xmmLo s' 5 = xmmLo s 5
  xmm6   : xmmLo s' 6 = xmmLo s 6
  tf     : s'.cpu.rflags.tf = false
  ac     : s'.cpu.rflags.ac = false
  df     : s'.cpu.rflags.df = false
  pkru   : s'.cpu.pkru = s.cpu.pkru
  shstk  : s'.thread.shstk = none
  env_ok : EnvOk feat env s'
  tramp  : TrampOk feat env s.proc.mm.mem → TrampOk feat env s'.proc.mm.mem
  regs   : RegsKept env s.proc.mm.mem s'.proc.mm.mem
  code   : SpanKept env.code s.proc.mm.mem s'.proc.mm.mem
  frames : ∀ a : Addr, env.stack.base.toNat + hi ≤ a.toNat →
             a.toNat < env.stack.base.toNat + env.stack.len → ¬ TableBytes env top a →
             s'.proc.mm.mem.readByte a = s.proc.mm.mem.readByte a

/-- What a load helper's result means for the guest load of `w` bytes at `addr`: `0` when the
    guest load faults, otherwise a non-null pointer to readable bytes that hold the guest's
    value. -/
structure LoadTranslated (ver : Version) (feat : Features) (cfg : AgaveConfig) (env : HostEnv)
    (L : HostLayout) (m : GuestMem) (w : MemWidth) (addr : UInt64) (res : BitVec 64)
    (s' : State) (P : HostLayout → GuestMem → Prop := by table_policy) : Prop where
  mapped : GuestMapped ver feat env L m s' P
  fault  : m.loadWithCfg cfg w addr = none → res = 0
  hit    : ∀ v, m.loadWithCfg cfg w addr = some v →
             res ≠ 0 ∧ X86SpanPerm feat s' ⟨res, w.bytes.toNat⟩ .read ∧
             (ofBytesLE (8 * w.bytes.toNat) (readBytes s'.proc.mm.mem res w.bytes.toNat)).setWidth
               64 = v.toBitVec
  /-- The result is the place of these bytes. -/
  place  : res ≠ 0 → X64OpSimMem.WinPtr L m addr.toNat w.bytes.toNat false res

/-- What a store helper's result means, under the layout `L'` in force when it returns. The flat
    regions stay where they were, and spare memory for the pending entries at entry (`s`) leaves
    spare memory for those still pending. -/
structure StoreTranslated (ver : Version) (feat : Features) (cfg : AgaveConfig) (env : HostEnv)
    (L L' : HostLayout) (m : GuestMem) (w : MemWidth) (addr v : UInt64) (res : BitVec 64)
    (s s' : State) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  flat  : L'.flatPtr = L.flatPtr
  serv  : L.Servable feat env m s → L'.Servable feat env m s'
  trans : Translated ver feat cfg env L' m w addr v res s'

/-- A zero return with a negative entry meter. The same layout maps the guest
    memory and preserves servability if it held on entry. This predicate records neither the
    reason for refusal nor whether a callback occurred. -/
structure StoreRefused (ver : Version) (feat : Features) (env : HostEnv) (L L' : HostLayout) (m : GuestMem)
    (res : BitVec 64) (s s' : State) (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) : Prop where
  low    : (s.cpu.gpr.get Trjitt.Emit.X64Encoder.r15).toInt < 0
  zero   : res = 0
  layout : L' = L
  serv   : L.Servable feat env m s → L.Servable feat env m s'
  mapped : GuestMapped ver feat env L m s'

/-- The host serves every store fault the guest semantics accepts, given spare memory for the
    pending entries. -/
def ServesFaults {ver : Version} {prof : Profile} {env : HostEnv} {sys : SyscallHandler}
    (H : HostCallContract ver prof env sys) : Prop :=
  ∀ {s L m vaddr width cu}, FaultEntry ver prof.feat env L m vaddr width cu s →
    L.Servable prof.feat env m s → GuestStoreOk m vaddr width → H.canServe s

end Trjitt.Backend.X64StoreFault
