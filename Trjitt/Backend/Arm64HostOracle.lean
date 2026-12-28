import Trjitt.Backend.Arm64Adequacy
import Trjitt.Backend.RegionTable
import Trjitt.Backend.MemSyscalls

/-!
# Host-call contract for the ARM64 backend

ARM64 code leaves its image through `BLR` to `ctx.syscall_trampoline` with `x0 = ctx`, for guest
syscalls and for the `FAULT_STORE_AV` callback. `HostCallContract` states what one such call may
do and `oracleMachine` adds it to LNSym as one transition. The guest-memory layout (`HostLayout`,
`ExtEntry`, `Owner`) is the one the x86-64 backend uses: both backends read the same C structs.

LNSym keeps the program outside memory and has no page permissions, so the contract is about
bytes, registers and the program map only. It does not implement `BLR` and `BR`; `RegBranch` adds
them to the machine.
-/

namespace Trjitt.Backend.Arm64HostOracle

open BitVec
open Trjitt.Sbpf Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.X64HostOracle (ExtEntry HostLayout TableOk Candidate Owner Apart span guestDisjoint
  flatPtrOff flatLenOff flatWptrOff flatWlenOff flatBase GuestStoreOk GuestLoadOk HostSide SideResult)
open Trjitt.Backend.Arm64ProofBase Trjitt.Backend.Arm64ExtStepper Trjitt.Emit.Arm64Encoder

/-! ## 1. Memory reads -/

theorem add_toNat {a : BitVec 64} {i : Nat} (h : a.toNat + i < 2 ^ 64) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- A multi-byte read depends only on the bytes it covers. -/
theorem read_congr {s t : ArmState} {n : Nat} {a : BitVec 64} (hn : n < 2 ^ 64)
    (h : ∀ i, i < n → t.mem (a + BitVec.ofNat 64 i) = s.mem (a + BitVec.ofNat 64 i)) :
    read_mem_bytes n a t = read_mem_bytes n a s := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, Memory.State.read_mem_bytes_eq_mem_read_bytes,
    Memory.getLsbD_read_bytes (by omega), Memory.getLsbD_read_bytes (by omega), h _ (by omega)]

/-- A 4-byte store is read back by a 4-byte load at the same address. -/
theorem read4_write4_same (a : BitVec 64) (v : BitVec 32) (s : ArmState) (ha : a.toNat + 4 ≤ 2 ^ 64) :
    read_mem_bytes 4 a (write_mem_bytes 4 a v s) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hadd : (a + BitVec.ofNat 64 (j / 8)).toNat = a.toNat + j / 8 := add_toNat (by omega)
  rw [Memory.State.read_mem_bytes_eq_mem_read_bytes, Memory.getLsbD_read_bytes (by omega),
    Memory.write_mem_bytes_eq_mem_write_bytes, Memory.getLsbD_write_bytes ha]
  have hnlt : ¬ a + BitVec.ofNat 64 (j / 8) < a := by rw [BitVec.lt_def, hadd]; omega
  have hnge : ¬ (a + BitVec.ofNat 64 (j / 8)).toNat ≥ a.toNat + 4 := by rw [hadd]; omega
  have hsub : (a + BitVec.ofNat 64 (j / 8) - a).toNat = j / 8 := by
    rw [BitVec.toNat_sub, hadd]; omega
  rw [ite_eq_right hnlt, ite_eq_right hnge, hsub, BitVec.getLsbD_extractLsByte]
  have h1 : j % 8 ≤ 7 := by omega
  have h2 : j / 8 * 8 + j % 8 = j := by omega
  simp [hj, h1, h2]

/-- A 4-byte store leaves every other byte alone. -/
theorem mem_write4_other (a x : BitVec 64) (v : BitVec 32) (s : ArmState) (ha : a.toNat + 4 ≤ 2 ^ 64)
    (hx : x.toNat < a.toNat ∨ a.toNat + 4 ≤ x.toNat) :
    (write_mem_bytes 4 a v s).mem x = s.mem x := by
  rw [Memory.write_mem_bytes_eq_mem_write_bytes]
  dsimp only
  rcases hx with h | h
  · exact Memory.write_bytes_eq_of_le (by omega) ha
  · exact Memory.write_bytes_eq_of_ge (by omega) ha

/-! ## 2. The native context -/

/-- What `ctx.halt_pc` holds at entry when the image may answer memory system calls itself (`TRJITT_HOST_ANSWER_MEM`). No pc is that
    large, and hosts that know nothing of it leave zero, the pc of the last halt or `2 ^ 64 - 1` there. -/
abbrev memLeaveWord : BitVec 64 := 0xFFFFFFFFFFFFFFFE#64

/-- The context every callback receives, the address range of the image, and the native stack. `image` is
    what a load finds in the image: compiled code reads its fault table and pc table from there. -/
structure HostEnv where
  ctx   : BitVec 64
  code  : HostSpan
  stack : HostSpan
  image : Memory
  /-- The host's callback answers the memory system calls as the built-in handler does, so the image may answer them itself. -/
  answers : Bool := false

/-- `TrjittNativeCtx` is `0x918` bytes. -/
def HostEnv.ctxSpan (env : HostEnv) : HostSpan := ⟨env.ctx, 0x918⟩

/-- The context and the native stack are canonical, disjoint, and apart from the image. -/
structure EnvWf (env : HostEnv) : Prop where
  ctx_canon   : env.ctxSpan.canonicalLa48
  stack_canon : env.stack.canonicalLa48
  code_canon  : env.code.canonicalLa48
  ctx_stack   : env.ctxSpan.disjoint env.stack
  ctx_code    : env.ctxSpan.disjoint env.code
  stack_code  : env.stack.disjoint env.code

def HostEnv.field64 (env : HostEnv) (s : ArmState) (off : Nat) : BitVec 64 :=
  read_mem_bytes 8 (env.ctx + BitVec.ofNat 64 off) s

def HostEnv.field32 (env : HostEnv) (s : ArmState) (off : Nat) : BitVec 32 :=
  read_mem_bytes 4 (env.ctx + BitVec.ofNat 64 off) s

abbrev HostEnv.cu (env : HostEnv) (s : ArmState) : BitVec 64 := env.field64 s 0x58
abbrev HostEnv.exitCode (env : HostEnv) (s : ArmState) : BitVec 32 := env.field32 s 0x60
abbrev HostEnv.syscallId (env : HostEnv) (s : ArmState) : BitVec 32 := env.field32 s 0x64
abbrev HostEnv.tramp (env : HostEnv) (s : ArmState) : BitVec 64 := env.field64 s 0xB0
abbrev HostEnv.faultVaddr (env : HostEnv) (s : ArmState) : BitVec 64 := env.field64 s 0xF8
abbrev HostEnv.faultLen (env : HostEnv) (s : ArmState) : BitVec 32 := env.field32 s 0x100
abbrev HostEnv.faultKind (env : HostEnv) (s : ArmState) : BitVec 32 := env.field32 s 0x104

theorem EnvWf.ctx_add {env : HostEnv} (h : EnvWf env) {i : Nat} (hi : i ≤ 0x918) :
    (env.ctx + BitVec.ofNat 64 i).toNat = env.ctx.toNat + i := by
  have := h.ctx_canon
  unfold HostSpan.canonicalLa48 la48UserLimit HostEnv.ctxSpan at this
  dsimp only at this
  exact add_toNat (by omega)

/-! ## 3. Guest memory as the host lays it out -/

/-- The table entry `e` is stored at `a`. -/
def EntryAt (e : ExtEntry) (s : ArmState) (a : BitVec 64) : Prop :=
  read_mem_bytes 8 a s = e.vmAddr ∧ read_mem_bytes 8 (a + 8#64) s = e.len ∧
  read_mem_bytes 8 (a + 16#64) s = e.hostPtr ∧ read_mem_bytes 4 (a + 24#64) s = e.flags

/-- The guest memory `m` is what the host state `s` holds under layout `L`. -/
structure GuestMapped (ver : Version) (env : HostEnv) (L : HostLayout) (m : GuestMem)
    (s : ArmState)
    (tables : HostLayout → GuestMem → Prop := by table_policy) : Prop where
  flat_vaddr    : ∀ rid, rid ≠ .rodata → (getRegion m rid).vaddr = flatBase rid
  flat_size     : ∀ rid, rid ≠ .rodata → (getRegion m rid).data.size ≤ 2 ^ 32
  rodata_vaddr  : if ver.lowerRodataVaddr then m.rodata.vaddr = 0
                  else env.field64 s 0xA8 = m.rodata.vaddr.toBitVec
  rodata_ro     : m.rodata.writable = false
  rodata_nowrap : m.rodata.vaddr.toNat + m.rodata.data.size ≤ 2 ^ 64
  rodata_low    : m.rodata.vaddr.toNat + m.rodata.data.size ≤ 2 * 2 ^ 32
  rodata_size   : m.rodata.data.size ≤ 2 ^ 32
  flat_ptr      : ∀ rid, env.field64 s (flatPtrOff rid) = L.flatPtr rid
  flat_len      : ∀ rid, env.field64 s (flatLenOff rid) = BitVec.ofNat 64 (getRegion m rid).data.size
  flat_wptr     : ∀ rid, rid ≠ .rodata → env.field64 s (flatWptrOff rid) = L.flatPtr rid
  flat_wlen     : ∀ rid, rid ≠ .rodata → env.field64 s (flatWlenOff rid) =
                    BitVec.ofNat 64 (L.opened rid)
  /-- `ctx.halt_pc` (`+0xC0`), which emitted code writes only when it halts, asks for such answers only where the host would
      give them. -/
  leave         : env.field64 s 0xC0 = memLeaveWord → env.answers = true
  flat_sync     : ∀ rid i, i < (getRegion m rid).data.size →
                    s.mem (L.flatPtr rid + BitVec.ofNat 64 i) =
                      ((getRegion m rid).data.get! i).toBitVec
  ext_count     : env.field64 s 0x110 = BitVec.ofNat 64 L.count
  ext_ptr       : env.field64 s 0x108 = L.extPtr
  ext_ptr_ne    : L.count ≠ 0 → L.extPtr ≠ 0
  ext_at        : ∀ k, k < L.count →
                    EntryAt (L.ext k) s (L.extPtr + BitVec.ofNat 64 (32 * k))
  ext_ok        : tables L m
  ext_sync      : ∀ i j, i < m.extRegions.size → j < (m.extRegions[i]!).data.size →
                    s.mem (L.acct i + BitVec.ofNat 64 j) = ((m.extRegions[i]!).data.get! j).toBitVec
  ext_sorted    : ∀ i j, i < j → j < m.extRegions.size →
                    (m.extRegions[i]!).vaddr.toNat + (m.extRegions[i]!).data.size ≤
                      (m.extRegions[j]!).vaddr.toNat
  ext_nowrap    : ∀ i, i < m.extRegions.size →
                    (m.extRegions[i]!).vaddr.toNat + (m.extRegions[i]!).data.size ≤ 2 ^ 64
  ext_flat_disj : ∀ i, i < m.extRegions.size → ∀ rid,
                    guestDisjoint (m.extRegions[i]!) (getRegion m rid)
  owned_canon   : ∀ sp, L.Owns m sp → sp.canonicalLa48
  owned_sep     : ∀ sp, L.Owns m sp → sp.disjoint env.ctxSpan ∧ sp.disjoint env.stack
  owned_code    : ∀ sp, L.Owns m sp → sp.disjoint env.code
  owned_nonnull : ∀ sp, L.Owns m sp → sp.len ≠ 0 → sp.base ≠ 0
  apart         : Apart L m
  /-- The policy is one native code can run under. -/
  policy_ok     : X64HostOracle.TablePolicy tables := by infer_instance

/-- `GuestMapped` survives any change of state that keeps the owned spans and the region and
    table fields of the context. -/
theorem GuestMapped.frame {tables : HostLayout → GuestMem → Prop} {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem}
    {s t : ArmState} (h : GuestMapped ver env L m s tables)
    (hown : ∀ sp, L.Owns m sp → ∀ a : BitVec 64, sp.base.toNat ≤ a.toNat →
      a.toNat < sp.base.toNat + sp.len → t.mem a = s.mem a)
    (hctx : ∀ i, (0x68 ≤ i ∧ i < 0xF8) ∨ (0x108 ≤ i ∧ i < 0x118) →
      t.mem (env.ctx + BitVec.ofNat 64 i) = s.mem (env.ctx + BitVec.ofNat 64 i)) :
    GuestMapped ver env L m t tables := by
  have hf : ∀ off, (0x68 ≤ off ∧ off + 8 ≤ 0xF8) ∨ (0x108 ≤ off ∧ off + 8 ≤ 0x118) →
      env.field64 t off = env.field64 s off := by
    intro off hoff
    apply read_congr (by omega)
    intro k hk
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hctx _ (by omega)
  have ho : ∀ sp, L.Owns m sp → ∀ i, i < sp.len →
      t.mem (sp.base + BitVec.ofNat 64 i) = s.mem (sp.base + BitVec.ofNat 64 i) := by
    intro sp hsp i hi
    have hc := h.owned_canon sp hsp
    unfold HostSpan.canonicalLa48 la48UserLimit at hc
    have hn : (sp.base + BitVec.ofNat 64 i).toNat = sp.base.toNat + i := add_toNat (by omega)
    exact hown sp hsp _ (by omega) (by omega)
  have htab : ∀ i, i < L.count → ∀ j n, j + n ≤ 32 →
      read_mem_bytes n (L.extPtr + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 j) t =
        read_mem_bytes n (L.extPtr + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 j) s := by
    intro i hi j n hj
    apply read_congr (by omega)
    intro k hk
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact ho _ .table _ (show 32 * i + (j + k) < 32 * L.count by omega)
  refine
    { h with
      rodata_vaddr := ?_
      flat_ptr := fun rid => (hf _ (by cases rid <;> decide)).trans (h.flat_ptr rid)
      flat_len := fun rid => (hf _ (by cases rid <;> decide)).trans (h.flat_len rid)
      flat_wptr := fun rid hr => (hf _ (by cases rid <;> decide)).trans (h.flat_wptr rid hr)
      flat_wlen := fun rid hr => (hf _ (by cases rid <;> decide)).trans (h.flat_wlen rid hr)
      leave := fun e => h.leave ((hf _ (by decide)).symm.trans e)
      flat_sync := fun rid i hi => (ho _ (.flat rid) i hi).trans (h.flat_sync rid i hi)
      ext_count := (hf _ (by decide)).trans h.ext_count
      ext_ptr := (hf _ (by decide)).trans h.ext_ptr
      ext_at := ?_
      ext_sync := fun i j hi hj => (ho _ (.ext i hi) j hj).trans (h.ext_sync i j hi hj) }
  · have h0 := h.rodata_vaddr
    split
    · rename_i hv; simpa [hv] using h0
    · rename_i hv
      rw [hf _ (by decide)]
      simpa [hv] using h0
  · intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := h.ext_at i hi
    refine ⟨?_, (htab i hi 8 8 (by omega)).trans h2, (htab i hi 16 8 (by omega)).trans h3,
      (htab i hi 24 4 (by omega)).trans h4⟩
    have h0 := htab i hi 0 8 (by omega)
    simp only [BitVec.add_zero] at h0
    exact h0.trans h1

/-! ## 4. One call of `ctx.syscall_trampoline(ctx)` -/

/-- AAPCS64 conditions at the callee's first instruction. -/
structure CallAbi (env : HostEnv) (s : ArmState) : Prop where
  x0    : r (.GPR 0#5) s = env.ctx
  align : (r (.GPR 31#5) s).toNat % 16 = 0
  sp_in : env.stack.base.toNat ≤ (r (.GPR 31#5) s).toNat ∧
          (r (.GPR 31#5) s).toNat + 16 ≤ env.stack.base.toNat + env.stack.len
  err   : r .ERR s = .None

/-- What compiled code finds in memory whenever it runs: the context's trampoline is a host address
    outside the image, and the image reads as it was written. -/
structure HostReady (env : HostEnv) (s : ArmState) : Prop where
  nonnull : env.tramp s ≠ 0#64
  outside : ¬ (env.code.base.toNat ≤ (env.tramp s).toNat ∧
    (env.tramp s).toNat < env.code.base.toNat + env.code.len)
  image   : ∀ x : BitVec 64, env.code.base.toNat ≤ x.toNat → x.toNat < env.code.base.toNat + env.code.len →
    s.mem x = env.image x

/-- The bytes `HostReady` reads: the trampoline's word in the context, and the image. -/
def ReadyByte (env : HostEnv) (x : BitVec 64) : Prop :=
  (env.ctx.toNat + 0xB0 ≤ x.toNat ∧ x.toNat < env.ctx.toNat + 0xB8) ∨
  (env.code.base.toNat ≤ x.toNat ∧ x.toNat < env.code.base.toNat + env.code.len)

/-- They are off the native stack, and the rest of the context. -/
theorem EnvWf.ready_apart {env : HostEnv} (h : EnvWf env) {x : BitVec 64} (hx : ReadyByte env x) :
    (x.toNat < env.stack.base.toNat ∨ env.stack.base.toNat + env.stack.len ≤ x.toNat) ∧
    (x.toNat < env.ctx.toNat ∨ (env.ctx.toNat + 0xB0 ≤ x.toNat ∧ x.toNat < env.ctx.toNat + 0xB8) ∨
      env.ctx.toNat + 0x918 ≤ x.toNat) := by
  have h1 := h.ctx_stack
  have h2 := h.ctx_code
  have h3 := h.stack_code
  unfold HostSpan.disjoint HostEnv.ctxSpan at h1 h2
  unfold HostSpan.disjoint at h3
  unfold ReadyByte at hx
  dsimp only at h1 h2
  omega

/-- They are off everything the guest owns. -/
theorem GuestMapped.ready_apart {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem} {s : ArmState}
    {P : HostLayout → GuestMem → Prop} (h : GuestMapped ver env L m s P) {x : BitVec 64} (hx : ReadyByte env x)
    {sp : HostSpan} (ho : L.Owns m sp) :
    x.toNat < sp.base.toNat ∨ sp.base.toNat + sp.len ≤ x.toNat := by
  have h1 := (h.owned_sep sp ho).1
  have h2 := h.owned_code sp ho
  unfold HostSpan.disjoint HostEnv.ctxSpan at h1
  unfold HostSpan.disjoint at h2
  unfold ReadyByte at hx
  dsimp only at h1
  omega

theorem HostReady.congr {env : HostEnv} (hw : EnvWf env) {s t : ArmState} (h : HostReady env s)
    (hmem : ∀ x : BitVec 64, ReadyByte env x → t.mem x = s.mem x) : HostReady env t := by
  have e : env.tramp t = env.tramp s := by
    refine read_congr (by decide) (fun k hk => hmem _ (.inl ⟨?_, ?_⟩)) <;>
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, hw.ctx_add (by omega)] <;> omega
  exact ⟨by rw [e]; exact h.nonnull, by rw [e]; exact h.outside, fun x h1 h2 => (hmem x (.inr ⟨h1, h2⟩)).trans (h.image x h1 h2)⟩

/-- What every call preserves: the callee returns to `x30` with the same stack pointer, keeps
    `x19 .. x29`, the program, and every stack byte at or above the caller's stack pointer, and
    leaves a usable trampoline in the context (it may install another one) and the image as it was. -/
structure AapcsReturn (env : HostEnv) (s t : ArmState) : Prop where
  pc      : r .PC t = r (.GPR 30#5) s
  sp      : r (.GPR 31#5) t = r (.GPR 31#5) s
  saved   : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → r (.GPR i) t = r (.GPR i) s
  err     : r .ERR t = .None
  program : t.program = s.program
  frames  : ∀ a : BitVec 64, (r (.GPR 31#5) s).toNat ≤ a.toNat →
              a.toNat < env.stack.base.toNat + env.stack.len → t.mem a = s.mem a
  ready   : HostReady env s → HostReady env t

/-- State at the first instruction of a `FAULT_STORE_AV` callback. -/
structure FaultEntry (ver : Version) (env : HostEnv) (L : HostLayout) (m : GuestMem)
    (vaddr : UInt64) (width : Nat) (cu : BitVec 64) (s : ArmState)
    (tables : HostLayout → GuestMem → Prop := by table_policy) : Prop where
  abi    : CallAbi env s
  kind   : env.faultKind s = 2
  fvaddr : env.faultVaddr s = vaddr.toBitVec
  flen   : env.faultLen s = BitVec.ofNat 32 width
  -- the context holds the low 32 bits only, so without this one state would be a fault of many widths
  width_pos : 1 ≤ width
  width_le : width ≤ 8
  exit0  : env.exitCode s = 0
  cu     : env.cu s = cu
  mapped : GuestMapped ver env L m s tables

/-- `ctx.regs[0..10]` read as they did. The cold stepper holds the guest's registers there while the host looks at a store. -/
def RegsHeld (env : HostEnv) (s t : ArmState) : Prop :=
  ∀ x : BitVec 64, env.ctx.toNat ≤ x.toNat → x.toNat < env.ctx.toNat + 0x58 → t.mem x = s.mem x

/-- A successful store callback makes the retry hit. Failure preserves the opened
    lengths of the flat regions. The remapped account entries can have different COW flags. -/
structure FaultResult (ver : Version) (env : HostEnv) (L : HostLayout) (m : GuestMem)
    (vaddr : UInt64) (width : Nat) (cu : BitVec 64) (s t : ArmState)
    (tables : HostLayout → GuestMem → Prop := by table_policy) : Prop where
  cu    : env.cu t = cu
  regs  : RegsHeld env s t
  remap : ∃ L' : HostLayout, L'.flatPtr = L.flatPtr ∧ GuestMapped ver env L' m t tables ∧
            (env.exitCode t = 0 →
              L'.StoreHit vaddr width ∧ env.faultVaddr t = 0 ∧ env.faultLen t = 0 ∧
              env.faultKind t = 0) ∧
            (env.exitCode t ≠ 0 → L'.opened = L.opened)

/-- The native load path translates the `width` bytes at `vaddr` without asking the host: they lie in a
    flat region (`rodata`, `stack`, `heap`, or `input`), or the entry the search finds for `vaddr`
    holds them. -/
def ArmLoadHit (L : HostLayout) (m : GuestMem) (vaddr : UInt64) (width : Nat) : Prop :=
  (∃ rid, (getRegion m rid).vaddr.toNat ≤ vaddr.toNat ∧
    vaddr.toNat - (getRegion m rid).vaddr.toNat + width ≤ (getRegion m rid).data.size) ∨
  ∃ k, Candidate L vaddr k ∧ vaddr.toNat - (L.ext k).vmAddr.toNat + width ≤ (L.ext k).len.toNat

/-- Entry to a load-fault callback records its ABI, descriptor, meter, mapping and
    lack of a current load hit. A candidate carrying the lazy-read flag requires a separate
    dispatch argument. -/
structure LoadFaultEntry (ver : Version) (env : HostEnv) (L : HostLayout) (m : GuestMem)
    (vaddr : UInt64) (width : Nat) (cu : BitVec 64) (s : ArmState)
    (tables : HostLayout → GuestMem → Prop := by table_policy) : Prop where
  abi       : CallAbi env s
  kind      : env.faultKind s = 1
  fvaddr    : env.faultVaddr s = vaddr.toBitVec
  flen      : env.faultLen s = BitVec.ofNat 32 width
  width_pos : 1 ≤ width
  width_lt  : width < 2 ^ 32
  exit0     : env.exitCode s = 0
  cu        : env.cu s = cu
  mapped    : GuestMapped ver env L m s tables
  missed    : ¬ L.LoadHit m vaddr width

/-- State after a `FAULT_LOAD_AV` (`1`) callback returned. On success (`ctx.exit_code = 0`) it has opened the bytes:
    the retried load hits (`ArmLoadHit L' m vaddr width`), and `fault_vaddr`, `fault_len`, `fault_kind` are zero. -/
structure LoadFaultResult (ver : Version) (env : HostEnv) (L : HostLayout) (m : GuestMem)
    (vaddr : UInt64) (width : Nat) (cu : BitVec 64) (s t : ArmState)
    (tables : HostLayout → GuestMem → Prop := by table_policy) : Prop where
  cu    : env.cu t = cu
  regs  : RegsHeld env s t
  remap : ∃ L' : HostLayout, L'.flatPtr = L.flatPtr ∧ GuestMapped ver env L' m t tables ∧
            (env.exitCode t = 0 →
              ArmLoadHit L' m vaddr width ∧ L.Wider L' ∧
              env.faultVaddr t = 0 ∧ env.faultLen t = 0 ∧ env.faultKind t = 0) ∧
            (env.exitCode t ≠ 0 →
              L'.opened = L.opened ∧ L'.count = L.count ∧ L'.ext = L.ext)

/-- `ctx.regs[0..10]` and `ctx.cu` hold the registers and meter of `vm`. -/
def CtxHolds (env : HostEnv) (vm : VmState) (s : ArmState) : Prop :=
  (∀ i, i < 11 → env.field64 s (8 * i) = (vm.regs[i]!).toBitVec) ∧ env.cu s = vm.cu.toBitVec

/-- State at the first instruction of the callback for guest syscall `hash`. -/
structure SyscallEntry (ver : Version) (env : HostEnv) (L : HostLayout) (vm : VmState)
    (hash : UInt32) (s : ArmState)
    (tables : HostLayout → GuestMem → Prop := by table_policy) : Prop where
  abi    : CallAbi env s
  kind   : env.faultKind s = 0
  id     : env.syscallId s = hash.toBitVec
  exit0  : env.exitCode s = 0
  regs   : RegsWf vm
  holds  : CtxHolds env vm s
  mapped : GuestMapped ver env L vm.mem s tables

/-- State after the callback for guest syscall `hash`: the context holds `sys hash vm`. ARM64
    code rebuilds its region tables after a syscall, so the other regions may move, unless the host left
    the hint `TRJITT_HOST_REGIONS_UNCHANGED` (`0x80000000`) in `fault_kind`: it promises that the flat
    regions are where they were and open as far. The guest stack always stays: every active call frame saves a host
    pointer into it. -/
def SyscallResult (ver : Version) (env : HostEnv) (sys : SyscallHandler) (L : HostLayout)
    (vm : VmState) (hash : UInt32) (t : ArmState)
    (tables : HostLayout → GuestMem → Prop := by table_policy) : Prop :=
  match sys hash vm with
  | .cont vm' =>
    env.exitCode t = 0 ∧ CtxHolds env vm' t ∧
    ∃ L' : HostLayout, GuestMapped ver env L' vm'.mem t tables ∧
      L'.flatPtr .stack = L.flatPtr .stack ∧
      (env.faultKind t = 0x80000000#32 →
        L'.flatPtr = L.flatPtr ∧ L'.opened = L.opened ∧
        ∀ rid, (getRegion vm'.mem rid).vaddr = (getRegion vm.mem rid).vaddr ∧
               (getRegion vm'.mem rid).data.size = (getRegion vm.mem rid).data.size ∧
               (getRegion vm'.mem rid).writable = (getRegion vm.mem rid).writable)
  | .halt code vm' =>
    env.exitCode t ≠ 0 ∧ (code ≠ .syscallAbort → env.exitCode t = code.toUInt32.toBitVec) ∧
    CtxHolds env vm' t ∧ ∃ L' : HostLayout, GuestMapped ver env L' vm'.mem t tables

/-- What one call may do: `call s g t g'` relates the machine state and the host's private guest
    state at the callee's first instruction to those after its `RET`. -/
structure HostCallContract (ver : Version) (env : HostEnv) (sys : SyscallHandler)
    (tables : HostLayout → GuestMem → Prop := by table_policy) where
  call : ArmState → HostSide → ArmState → HostSide → Prop
  /-- A host that lets the image answer memory system calls goes on as the built-in handler does where that one goes on. -/
  mem : env.answers = true → MemSyscalls.BuiltinMem sys
  /-- Fault states the host promises to serve. -/
  canServe : ArmState → Prop
  aapcs : ∀ {s g t g'}, call s g t g' → AapcsReturn env s t
  fault_sound : ∀ {s g t g' L m vaddr width cu}, call s g t g' →
    FaultEntry ver env L m vaddr width cu s tables →
    FaultResult ver env L m vaddr width cu s t tables ∧ g' = g
  /-- The host must open a missing scalar access the guest accepts. -/
  load_live : ∀ {s g t g' L m vaddr width cu}, call s g t g' →
    LoadFaultEntry ver env L m vaddr width cu s tables →
    GuestLoadOk m vaddr width → env.exitCode t = 0
  load_sound : ∀ {s g t g' L m vaddr width cu}, call s g t g' →
    LoadFaultEntry ver env L m vaddr width cu s tables →
    LoadFaultResult ver env L m vaddr width cu s t tables ∧ g' = g
  fault_live : ∀ {s g t g' L m vaddr width cu}, call s g t g' →
    FaultEntry ver env L m vaddr width cu s tables → GuestStoreOk m vaddr width → canServe s →
    env.exitCode t = 0
  sys_sound : ∀ {s t g' L vm hash}, call s (.of vm) t g' →
    SyscallEntry ver env L vm hash s tables →
    SyscallResult ver env sys L vm hash t tables ∧ SideResult sys vm hash g'
  returns : ∀ {s g},
    (((∃ L m vaddr width cu, FaultEntry ver env L m vaddr width cu s tables) ∨
      (∃ L m vaddr width cu, LoadFaultEntry ver env L m vaddr width cu s tables)) ∨
     (∃ L vm hash, SyscallEntry ver env L vm hash s tables ∧ g = .of vm)) → ∃ t g', call s g t g'

/-- On a successful load-fault callback (`ctx.exit_code = 0`), the table shows at least what it showed
    (`L.Wider L'`: the same bytes at the same host addresses with at least the same rights, in rows that may be longer, joined or
    renumbered) and the retried load hits in the returned layout `L'`. -/
theorem HostCallContract.load_open {ver : Version} {env : HostEnv}
    {sys : SyscallHandler} {tables : HostLayout → GuestMem → Prop}
    (H : HostCallContract ver env sys tables)
    {s g t g' L m v n cu} (hc : H.call s g t g')
    (he : LoadFaultEntry ver env L m v n cu s tables) (ok : GuestLoadOk m v n) :
    g' = g ∧ env.exitCode t = 0 ∧ ∃ L' : HostLayout, L'.flatPtr = L.flatPtr ∧
      GuestMapped ver env L' m t tables ∧ L'.LoadHit m v n ∧ L.Wider L' := by
  obtain ⟨hr, hg⟩ := H.load_sound hc he
  obtain ⟨L', hf, hm, served, _⟩ := hr.remap
  have live := H.load_live hc he ok
  exact ⟨hg, live, L', hf, hm, (served live).1, (served live).2.1⟩

#trjitt_verify_axioms HostCallContract.load_open

/-! ## 5. A host for the default handler -/

/-- A callback that writes `exit_code := 7` and returns. -/
def refuseState (env : HostEnv) (s : ArmState) : ArmState :=
  w .PC (r (.GPR 30#5) s) (write_mem_bytes 4 (env.ctx + BitVec.ofNat 64 0x60) 7#32 s)

theorem refuse_mem {env : HostEnv} (hw : EnvWf env) (s : ArmState) {x : BitVec 64}
    (hx : x.toNat < env.ctx.toNat + 0x60 ∨ env.ctx.toNat + 0x64 ≤ x.toNat) :
    (refuseState env s).mem x = s.mem x := by
  have hc := hw.ctx_canon
  unfold HostSpan.canonicalLa48 la48UserLimit HostEnv.ctxSpan at hc
  dsimp only at hc
  have hn := hw.ctx_add (i := 0x60) (by omega)
  unfold refuseState
  rw [ArmState.mem_w_eq_mem]
  exact mem_write4_other _ _ _ _ (by omega) (by omega)

theorem refuse_exit {env : HostEnv} (hw : EnvWf env) (s : ArmState) :
    env.exitCode (refuseState env s) = 7#32 := by
  have hc := hw.ctx_canon
  unfold HostSpan.canonicalLa48 la48UserLimit HostEnv.ctxSpan at hc
  dsimp only at hc
  have hn := hw.ctx_add (i := 0x60) (by omega)
  refine Eq.trans (read_congr (by omega) (s := write_mem_bytes 4 (env.ctx + BitVec.ofNat 64 0x60) 7#32 s)
    fun i _ => ?_) (read4_write4_same _ _ _ (by omega))
  unfold refuseState
  rw [ArmState.mem_w_eq_mem]

theorem refuse_field64 {env : HostEnv} (hw : EnvWf env) (s : ArmState) {off : Nat}
    (hoff : off + 8 ≤ 0x60 ∨ (0x64 ≤ off ∧ off + 8 ≤ 0x118)) :
    env.field64 (refuseState env s) off = env.field64 s off := by
  apply read_congr (by omega)
  intro k hk
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply refuse_mem hw
  rw [hw.ctx_add (by omega)]
  omega

theorem refuse_mapped {ver : Version} {env : HostEnv} (hw : EnvWf env) {L : HostLayout}
    {m : GuestMem} {s : ArmState} {P : HostLayout → GuestMem → Prop} (hm : GuestMapped ver env L m s P) :
    GuestMapped ver env L m (refuseState env s) P := by
  refine hm.frame (fun sp hsp a h1 h2 => refuse_mem hw s ?_) (fun i hi => refuse_mem hw s ?_)
  · have hd := (hm.owned_sep sp hsp).1
    unfold HostSpan.disjoint HostEnv.ctxSpan at hd
    dsimp only at hd
    omega
  · rw [hw.ctx_add (by omega)]
    omega

theorem refuse_aapcs {env : HostEnv} (hw : EnvWf env) {s : ArmState} (habi : CallAbi env s) :
    AapcsReturn env s (refuseState env s) where
  pc := by rw [refuseState, r_of_w_same]
  sp := by rw [refuseState, r_of_w_different (by decide), r_of_write_mem_bytes]
  saved := fun i _ _ => by
    rw [refuseState, r_of_w_different (by simp), r_of_write_mem_bytes]
  err := by rw [refuseState, r_of_w_different (by decide), r_of_write_mem_bytes, habi.err]
  program := by simp [refuseState, w_program, write_mem_bytes_program]
  frames := fun a h1 h2 => by
    have hd := hw.ctx_stack
    have hs := habi.sp_in
    unfold HostSpan.disjoint HostEnv.ctxSpan at hd
    dsimp only at hd
    exact refuse_mem hw s (by omega)
  ready := fun h => h.congr hw (fun x hx => refuse_mem hw s (by have := hw.ready_apart hx; omega))

/-- A host for the default syscall handler: it refuses every fault, aborts every syscall, and
    returns from every call. -/
def refusingHost (ver : Version) (env : HostEnv) (hw : EnvWf env) (hmem : env.answers = true → MemSyscalls.BuiltinMem defaultSyscallHandler) :
    HostCallContract ver env defaultSyscallHandler where
  mem := hmem
  call s g t g' := CallAbi env s ∧ t = refuseState env s ∧ g' = g
  canServe _ := False
  aapcs := fun ⟨habi, ht, _⟩ => ht ▸ refuse_aapcs hw habi
  fault_sound := fun ⟨_, ht, hg⟩ he => by
    subst ht
    refine ⟨⟨(refuse_field64 hw _ (by decide)).trans he.cu, fun x _ h => refuse_mem hw _ (.inl (by omega)), _, rfl, refuse_mapped hw he.mapped,
      fun h0 => ?_, fun _ => rfl⟩, hg⟩
    rw [refuse_exit hw] at h0
    exact absurd h0 (by decide)
  load_sound := fun ⟨_, ht, hg⟩ he => by
    subst ht
    refine ⟨⟨(refuse_field64 hw _ (by decide)).trans he.cu, fun x _ h => refuse_mem hw _ (.inl (by omega)), _, rfl, refuse_mapped hw he.mapped,
      fun h0 => ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩, hg⟩
    rw [refuse_exit hw] at h0
    exact absurd h0 (by decide)
  load_live := fun _ he ok => (he.missed (he.mapped.ext_ok.loadHit ok)).elim
  fault_live := fun _ _ _ h => h.elim
  sys_sound := fun ⟨_, ht, _⟩ he => by
    subst ht
    refine ⟨⟨?_, fun h => absurd rfl h, ⟨fun i hi => ?_, ?_⟩, _, refuse_mapped hw he.mapped⟩,
      fun _ h => nomatch h⟩
    · rw [refuse_exit hw]; decide
    · exact (refuse_field64 hw _ (by omega)).trans (he.holds.1 i hi)
    · exact (refuse_field64 hw _ (by decide)).trans he.holds.2
  returns := by
    rintro s g ((⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, _, he⟩) | ⟨_, _, _, he, _⟩) <;> exact ⟨_, _, he.abi, rfl, rfl⟩

/-! ## 6. The machine -/

/-- The processor is at the first instruction of the callback, outside the image. -/
def AtCallback (env : HostEnv) (s : ArmState) : Prop :=
  r (.GPR 0#5) s = env.ctx ∧ r .PC s = env.tramp s ∧
  ¬ (env.code.base.toNat ≤ (r .PC s).toNat ∧
     (r .PC s).toNat < env.code.base.toNat + env.code.len)

/-- A machine state together with the host's private guest state. -/
abbrev HostedState := ArmState × HostSide

/-- `BLR Xn` and `BR Xn` (Arm ARM C6.2.36, C6.2.38). LNSym decodes both and implements neither
    (`blr_unmodeled`), so the machine takes them from here: this is the one place where the ARM64
    model goes beyond `stepi_arm64_ext`. Both read XZR for register 31. The target is
    read in the original state, even for `BLR X30`. A target of zero can fault at the next fetch. -/
def RegBranch (s t : ArmState) : Prop :=
  r .ERR s = .None ∧ ∃ rn : BitVec 5,
    (fetch_inst (r .PC s) s = some (encodeBlr rn) ∧
        t = w .PC (read_gpr_zr 64 rn s) (w (.GPR 30#5) (r .PC s + 4#64) s)) ∨
    (fetch_inst (r .PC s) s = some (encodeBr rn) ∧ t = w .PC (read_gpr_zr 64 rn s) s)

/-- The stepper alone stops with an error at every `BLR`. -/
theorem blr_unmodeled {s : ArmState} {rn : BitVec 5} (herr : r .ERR s = .None)
    (hf : fetch_inst (r .PC s) s = some (encodeBlr rn)) : r .ERR (stepi_arm64_ext s) ≠ .None := by
  rw [stepi_arm64_ext_eq_of_fetch_decode s _ _ _ herr rfl hf (decode_encodeBlr rn)]
  simp [exec_inst_arm64_ext, exec_inst_arm64_full, exec_inst_arm64, exec_inst,
    BR.exec_uncond_branch_reg, write_err, r_of_w_same]

variable {tables : HostLayout → GuestMem → Prop}

/-- LNSym with the register branches, plus one contract transition whenever the processor is at the
    callback. ISA steps leave the host side alone. -/
def oracleMachine {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    (H : HostCallContract ver env sys tables) : HostMachine HostedState where
  step s t := ((t.1 = stepi_arm64_ext s.1 ∨ RegBranch s.1 t.1) ∧ t.2 = s.2) ∨
    (AtCallback env s.1 ∧ H.call s.1 s.2 t.1 t.2)

/-- Every pure-ISA run is a run of the oracle machine. -/
theorem stepN_oracle {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    (H : HostCallContract ver env sys tables) {k : Nat} {s t : ArmState} (g : HostSide)
    (h : StepN arm64HostMachine k s t) : StepN (oracleMachine H) k (s, g) (t, g) := by
  induction h with
  | zero => exact .zero _
  | @succ _ a b _ hs _ ih =>
    exact .succ (ms₁ := (b, g)) (Or.inl ⟨Or.inl (show b = stepi_arm64_ext a from hs), rfl⟩) ih

/-- Inside the image every step is an ISA step. -/
theorem oracle_step_in_image {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    (H : HostCallContract ver env sys tables) {s t : HostedState}
    (hin : env.code.base.toNat ≤ (r .PC s.1).toNat ∧
      (r .PC s.1).toNat < env.code.base.toNat + env.code.len) :
    (oracleMachine H).step s t ↔ (t.1 = stepi_arm64_ext s.1 ∨ RegBranch s.1 t.1) ∧ t.2 = s.2 :=
  ⟨fun h => h.elim id fun ⟨⟨_, _, hout⟩, _⟩ => absurd hin hout, Or.inl⟩

/-- **One host call.** A `BLR` to the trampoline followed by the callee's return: the machine is
    back after the `BLR` in a state the contract relates to the callee's first instruction. -/
theorem blr_call {ver : Version} {env : HostEnv} {sys : SyscallHandler}
    (H : HostCallContract ver env sys tables) {s : ArmState} {g : HostSide} {rn : BitVec 5}
    (herr : r .ERR s = .None) (hrn : rn ≠ 31#5)
    (hf : fetch_inst (r .PC s) s = some (encodeBlr rn))
    (hx : r (.GPR 0#5) s = env.ctx) (htr : r (.GPR rn) s = env.tramp s)
    (hout : ¬ (env.code.base.toNat ≤ (env.tramp s).toNat ∧
      (env.tramp s).toNat < env.code.base.toNat + env.code.len))
    {t : ArmState} {g' : HostSide}
    (hc : H.call (w .PC (r (.GPR rn) s) (w (.GPR 30#5) (r .PC s + 4#64) s)) g t g') :
    StepN (oracleMachine H) 2 (s, g) (t, g') ∧ r .PC t = r .PC s + 4#64 := by
  refine ⟨.succ (ms₁ := (w .PC (r (.GPR rn) s) (w (.GPR 30#5) (r .PC s + 4#64) s), g))
    (Or.inl ⟨Or.inr ⟨herr, rn, Or.inl ⟨hf, by simp [read_gpr_zr, read_gpr, hrn]⟩⟩, rfl⟩) (.succ (Or.inr ⟨⟨?_, ?_, ?_⟩, hc⟩) (.zero _)), ?_⟩
  · rw [r_of_w_different (by decide), r_of_w_different (by decide)]; exact hx
  · rw [r_of_w_same, htr]
    unfold HostEnv.tramp HostEnv.field64
    exact (read_congr (by decide) (fun _ _ => by simp only [ArmState.mem_w_eq_mem])).symm
  · rw [r_of_w_same, htr]; exact hout
  · rw [(H.aapcs hc).pc, r_of_w_different (by decide), r_of_w_same]

#trjitt_verify_axioms GuestMapped.frame
#trjitt_verify_axioms refusingHost
#trjitt_verify_axioms blr_unmodeled
#trjitt_verify_axioms stepN_oracle
#trjitt_verify_axioms blr_call
#trjitt_verify_axioms oracle_step_in_image

end Trjitt.Backend.Arm64HostOracle
