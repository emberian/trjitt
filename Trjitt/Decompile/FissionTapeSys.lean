import Trjitt.Decompile.FissionTapeStep

/-!
# System calls

The memory calls, the logs that write nothing a program can see, and the clock. What they do is
taken from the handler's contract (`Sym.SysOkOn`), which the built-in handler meets.
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls
open Trjitt.Decompile.Sym (Rgn Shape rgnData)
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-- The system calls the checker follows. -/
def sysKeys : List UInt32 :=
  [SYS_SOL_MEMCPY, SYS_SOL_MEMMOVE, SYS_SOL_MEMSET, SYS_SOL_MEMCMP, SYS_SOL_LOG, SYS_SOL_LOG_PUBKEY, SYS_SOL_GET_CLOCK_SYSVAR,
    SYS_SOL_TRY_FIND_PROGRAM_ADDRESS, SYS_SOL_CREATE_PROGRAM_ADDRESS, SYS_SOL_GET_RENT_SYSVAR, SYS_SOL_GET_SYSVAR, SYS_SOL_LOG_DATA]

/-- What `sol_set_return_data` does, but for the program it notes. -/
def SetOk (cfg : AgaveConfig) (sys : SyscallHandler) : Prop :=
  ∀ t : VmState, Contract.Clean t → (((t.getReg 2 / 250 + 100).toNat : Nat) : Int) ≤ t.cu.toInt → t.getReg 2 ≤ MAX_RETURN_DATA →
    ∀ b, readGuestSlice cfg t.mem (t.getReg 1) (t.getReg 2) = some b →
    ∃ t', sys SYS_SOL_SET_RETURN_DATA t = .cont t' ∧
      t' = { t with regs := t.regs.set! 0 0, cu := t'.cu, returnData := b, returnProgramId := t'.returnProgramId } ∧
      t'.cu.toInt = t.cu.toInt - (t.getReg 2 / 250 + 100).toNat

/-- What `sol_get_return_data` does. -/
def GetOk (cfg : AgaveConfig) (sys : SyscallHandler) : Prop :=
  ∀ t : VmState, Contract.Clean t → t.returnData.size ≤ 1024 →
    let n := min t.returnData.size (t.getReg 2).toNat
    (n = 0 → (100 : Int) ≤ t.cu.toInt → ∃ t', sys SYS_SOL_GET_RETURN_DATA t = .cont t' ∧
      t' = { t with regs := t.regs.set! 0 t.returnData.size.toUInt64, cu := t'.cu } ∧ t'.cu.toInt = t.cu.toInt - 100) ∧
    (n ≠ 0 → ((100 + (n + 32) / 250 : Nat) : Int) ≤ t.cu.toInt → t.returnProgramId.size = 32 →
      (∃ d o, locateWrite cfg t.mem (t.getReg 1) n.toUInt64 = some (d, o) ∧ (d.region t.mem).writable = true) →
      (∃ d o, locateWrite cfg t.mem (t.getReg 3) 32 = some (d, o) ∧ (d.region t.mem).writable = true) →
      ∃ t', sys SYS_SOL_GET_RETURN_DATA t = .cont t' ∧
        t' = { t with regs := t.regs.set! 0 t.returnData.size.toUInt64, cu := t'.cu, mem := t'.mem } ∧
        t'.cu.toInt = t.cu.toInt - (100 + (n + 32) / 250 : Nat) ∧
        ∃ tm : VmState, tm = { t with cu := t'.cu, mem := tm.mem } ∧
          Contract.Within (Contract.writes cfg t (t.getReg 1) n.toUInt64) t tm ∧
          (∃ d o, locateWrite cfg t.mem (t.getReg 1) n.toUInt64 = some (d, o) ∧ ∀ j < n, (d.region tm.mem).data.get! (o + j) = t.returnData.get! j) ∧
          Contract.Within (Contract.writes cfg tm (t.getReg 3) 32) tm t' ∧
          (∃ d o, locateWrite cfg tm.mem (t.getReg 3) 32 = some (d, o) ∧ ∀ j < 32, (d.region t'.mem).data.get! (o + j) = t.returnProgramId.get! j))

/-- The slices that `D` describes from the `idx`-th on are `bs`. -/
def PartsAre (cfg : AgaveConfig) (m : GuestMem) (D : ByteArray) (dOff : Nat) : Nat → List ByteArray → Prop
  | _, [] => True
  | idx, b :: bs => readGuestSlice cfg m (Sbpf.readU64LE D (dOff + idx * 16)) (Sbpf.readU64LE D (dOff + idx * 16 + 8)) = some b ∧
      (Sbpf.readU64LE D (dOff + idx * 16 + 8)).toNat = b.size ∧ PartsAre cfg m D dOff (idx + 1) bs

/-- What `sol_sha256` does. -/
def ShaOk (cfg : AgaveConfig) (sys : SyscallHandler) : Prop :=
  ∀ t : VmState, Contract.Clean t → t.getReg 2 ≤ 64 → Sym.DescsOk cfg t → ∀ D dOff, resolveReadSlice cfg t.mem (t.getReg 1) (t.getReg 2 * 16) = some (D, dOff) →
    ∀ bs, bs.length = (t.getReg 2).toNat → PartsAre cfg t.mem D dOff 0 bs → ((85 + shaUnits bs : Nat) : Int) ≤ t.cu.toInt → (shaDigest bs).size = 32 →
    (∃ d off, locateWrite cfg t.mem (t.getReg 3) 32 = some (d, off) ∧ (d.region t.mem).writable = true) →
    ∃ t', sys SYS_SOL_SHA256 t = .cont t' ∧ Sym.SvRes cfg t t' (85 + shaUnits bs) (t.getReg 3) (shaDigest bs) 0 ∧
      Contract.Within (Contract.writes cfg t (t.getReg 3) 32) t t'

/-- The handler `sys` keeps the contract, its sysvars are the ones the tape reads and the shape names,
it derives addresses with SHA-256 and the curve, and return data is noted as the program's. -/
structure SysFor (F : FEnv) (M : Mem) (sys : SyscallHandler) : Prop where
  ok : ∃ sv, Sym.SysOkOn sysKeys F.P.p.cfg sv 1 {} sys ∧
    ∃ b, sv.find SYSVAR_CLOCK_ID = some b ∧ b.size = 40 ∧ ∀ j, j < 40 → b.get! j = M (clockAt + j)
  rent : ∃ sv, Sym.SysOkOn sysKeys F.P.p.cfg sv 1 {} sys ∧ sv.find SYSVAR_RENT_ID = some F.X.T.rentVar ∧
    ∃ b, sv.find SYSVAR_CLOCK_ID = some b ∧ b.size = 40 ∧ ∀ j, j < 40 → b.get! j = M (clockAt + j)
  set : SetOk F.P.p.cfg sys
  self : ∀ t t', sys SYS_SOL_SET_RETURN_DATA t = .cont t' → t'.returnProgramId = F.self
  get : GetOk F.P.p.cfg sys
  sha : ShaOk F.P.p.cfg sys
  height : ∀ t : VmState, (100 : Int) ≤ t.cu.toInt → ∃ t', sys SYS_SOL_GET_STACK_HEIGHT t = .cont t' ∧
    t' = { t with regs := t.regs.set! 0 F.height.toUInt64, cu := t'.cu } ∧ t'.cu.toInt = t.cu.toInt - 100

section
variable {E : World} {F : FEnv} {δ : Nat → Int} {c0 : Int} {τ τ' : XSt} {s s' : VmState} {sys : SyscallHandler}

/-- What a call that wrote `[dst, dst + len)` left. -/
theorem written {cfg : AgaveConfig} {t t' : VmState} {dst len : UInt64} {dr : Rgn} {dO : Nat} {b : Nat → UInt8}
    (hw : Contract.Within (Contract.writes cfg t dst len) t t') (hdr : dr ≠ .rodata)
    (hl : locateWrite cfg t.mem dst len = some (dr.dst, dO))
    (hin : ∀ j, j < len.toNat → (dr.dst.region t'.mem).data.get! (dO + j) = b j) (r' : Rgn) (j : Nat) :
    bytesOf t'.mem r' j = if r' = dr ∧ dO ≤ j ∧ j < dO + len.toNat then b (j - dO) else bytesOf t.mem r' j := by
  split
  · rename_i h
    obtain ⟨rfl, h1, h2⟩ := h
    have := hin (j - dO) (by omega)
    rw [Sym.region_dst _ hdr, show dO + (j - dO) = j by omega] at this
    exact this
  · rename_i h
    by_cases hr : r' = .rodata
    · subst hr
      simp only [bytesOf, rgnData, hw.rodata]
    · exact Sym.within_frame hw (fun _ => hl) hdr hr j (.inr h)

theorem Shaped.within {e : Contract.Effects} {t t' : VmState} (h : Shaped F t.mem) (hw : Contract.Within e t t') : Shaped F t'.mem := by
  obtain ⟨a1, a2, a3, b1, b2, b3, c1, c2, c3, -⟩ := hw.layout
  exact {
    stackV := a1 ▸ h.stackV, stackN := a2 ▸ h.stackN, stackW := a3 ▸ h.stackW
    heapV := c1 ▸ h.heapV, heapN := c2 ▸ h.heapN, heapW := c3 ▸ h.heapW
    inputV := b1 ▸ h.inputV, inputN := b2 ▸ h.inputN, inputW := b3 ▸ h.inputW
    roV := by rw [hw.rodata]; exact h.roV
    ro := by rw [hw.rodata]; exact h.ro
    ext := by
      have := hw.ext.size
      rw [h.ext] at this
      exact Array.eq_empty_of_size_eq_zero this }

/-- The state after a call that set `r0` to `v`, and left the return data `rt`. -/
theorem sys_simR (h : Sim F E c0 τ s) (hc : (charge E τ : Int) + 1 ≤ c0) {cost : Nat} {t' : VmState}
    {v : UInt64}
    (heq : t' = { Contract.args s with regs := (Contract.args s).regs.set! 0 v, cu := t'.cu, mem := t'.mem, returnData := t'.returnData, returnProgramId := t'.returnProgramId })
    (hcu : t'.cu.toInt = (Contract.args s).cu.toInt - cost) (hshape : Shaped F t'.mem) {τ1 : XSt} (sr : SameRest (τ.charged cost) τ1)
    (hm : ∃ Mc, MemRel F E τ1 (bytesOf t'.mem) Mc) {rt : Option (List Cell)} {rp : ByteArray}
    (hret : RetIs E F.X.wins { τ1 with ret := rt, retPid := rp } t') : Sim F E c0 { τ1.put 0 (.k v) with ret := rt, retPid := rp } t' := by
  have hregs := h.rr.set 0 (x := some (.k v)) (v := v) fun a ha => by cases ha; rfl
  have e1 : t'.pc = s.pc + 1 := by rw [heq]; rfl
  have e2 : t'.regs = s.regs.set! 0 v := by rw [heq]; rfl
  have e3 : t'.frames = s.frames := by rw [heq]; rfl
  exact {
    pc := by rw [e1, h.pc]; exact sr.pc.symm
    nregs := by rw [e2]; exact hregs.2.1
    nsym := by simp only [XSt.put, sr.regs]; exact hregs.1
    regs := fun i hi => by rw [e2]; simp only [XSt.put, sr.regs]; exact hregs.2.2 i hi
    nframes := by rw [e3]; simp only [XSt.put, sr.frames]; exact h.nframes
    frames := fun i hi => by
      simp only [XSt.put, sr.frames] at hi ⊢
      rw [e3]; exact h.frames i hi
    cu := by
      have h1 := (h.tick hc).2
      have h2 := h.cu
      rw [hcu]
      show (s.cu - 1).toInt - _ = _
      simp only [charge, XSt.put, sr.used, sr.hops, sr.calls, XSt.charged] at h2 ⊢
      omega
    shape := hshape
    mem := by obtain ⟨Mc, m⟩ := hm; exact ⟨Mc, m.stack, m.heap, m.pad, m.input, m.acct, m.out⟩
    ret := hret }

/-- The state after a call that set `r0` to 0. -/
theorem sys_sim (h : Sim F E c0 τ s) (hc : (charge E τ : Int) + 1 ≤ c0) {cost : Nat} {t' : VmState}
    (heq : t' = { Contract.args s with regs := (Contract.args s).regs.set! 0 0, cu := t'.cu, mem := t'.mem })
    (hcu : t'.cu.toInt = (Contract.args s).cu.toInt - cost) (hshape : Shaped F t'.mem) {τ1 : XSt} (sr : SameRest (τ.charged cost) τ1)
    (hm : ∃ Mc, MemRel F E τ1 (bytesOf t'.mem) Mc) : Sim F E c0 (τ1.put 0 (.k 0)) t' :=
  sys_simR h hc (by rw [heq]) hcu hshape sr hm (rt := τ1.ret) (rp := τ1.retPid)
    (by rw [heq]; exact fun cs hc => (RetIs.same (τ := τ.charged cost) h.ret sr) cs hc)

theorem charge_sys {cost : Nat} {τ1 : XSt} (sr : SameRest (τ.charged cost) τ1) : charge E (τ1.put 0 (.k 0)) = charge E τ + 1 + cost := by
  simp only [charge, XSt.put, sr.used, sr.hops, sr.calls, XSt.charged]
  omega

theorem Goes.call {k : UInt32} (hi : At F s (.callSyscall k)) (hpos : ¬ s.cu ≤ 0) {t' : VmState}
    (hcall : sys k (Contract.args s) = .cont t') (h : Sim F E c0 τ' t') (hc : charge E τ + 1 ≤ charge E τ') :
    Goes F E sys c0 τ τ' s :=
  Goes.one ((Contract.step_syscall ⟨hi.lt, hi.insn⟩ hpos).trans (Sym.invoke_cont hcall)) h hc

/-- Enough is left for a call that costs `cost`. -/
theorem room (h : Sim F E c0 τ s) {cost : Nat} (hc : ((charge E τ + 1 + cost : Nat) : Int) ≤ c0) :
    ¬ s.cu ≤ 0 ∧ (cost : Int) ≤ (Contract.args s).cu.toInt ∧ Contract.Clean (Contract.args s) := by
  have ht := h.tick (by omega)
  have h2 := h.cu
  refine ⟨ht.1, ?_, Contract.args_cu ht.1⟩
  show _ ≤ (s.cu - 1).toInt
  omega

theorem getReg_args (r : Reg) : (Contract.args s).getReg r = s.getReg r := rfl

theorem memRel_charged {cost : Nat} (h : Sim F E c0 τ s) : ∃ Mc, MemRel F E (τ.charged cost) (bytesOf s.mem) Mc := by
  obtain ⟨Mc, m⟩ := h.mem
  exact ⟨Mc, m.stack, m.heap, m.pad, m.input, m.acct, m.out⟩

theorem same_refl (τ : XSt) : SameRest τ τ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Logs -/

theorem sysLogPubkey_spec (hX : XOk E F.X δ) (hF : FOk F) (hS : SysFor F E.M sys) (h : Sim F E c0 τ s)
    (hi : At F s (.callSyscall SYS_SOL_LOG_PUBKEY)) :
    Spec E (sysLogPubkey F τ) fun τ' => (charge E τ' : Int) ≤ c0 → Goes F E sys c0 τ τ' s := by
  unfold sysLogPubkey
  refine Spec.bind (pin_spec hX h 1) fun q hq => ?_
  obtain ⟨ptr, τ1⟩ := q
  obtain ⟨hr1, h1, hch, -, -⟩ := hq
  dsimp only at hr1 h1 hch ⊢
  obtain ⟨ρ, σ, hG⟩ := h.shape.rel hF h.nregs
  split
  · rename_i x hreg
    obtain ⟨r, o⟩ := x
    refine Spec.pure fun hc => ?_
    rw [charge_sys (same_refl _)] at hc
    obtain ⟨hpos, hroom, hclean⟩ := room h1 hc
    obtain ⟨hres, -⟩ := Sym.resolve_dispatch hG hreg (by decide)
    rw [cfg_eq hF] at hres
    obtain ⟨sv, hok, -⟩ := hS.ok
    obtain ⟨t', hcall, heq, hcu⟩ := hok.logPubkey (by decide) (Contract.args s) hclean hroom ⟨_, _, by
      rw [getReg_args, hr1]; exact hres⟩
    refine Goes.call hi hpos hcall ?_ (by rw [charge_sys (same_refl _)]; omega)
    have hmem : t'.mem = s.mem := by rw [heq]; rfl
    exact sys_sim h1 (by omega) (by rw [hmem]; exact heq) hcu (by rw [hmem]; exact h.shape) (same_refl _)
      (by rw [hmem]; exact memRel_charged h1)
  · exact Spec.fail

theorem constBytes_spec : ∀ (cs : List Cell) (bs : List UInt8), constBytes cs = some bs →
    bs.length = cs.length ∧ ∀ i, (hi : i < cs.length) → cs[i] = .k (bs.getD i 0) := by
  intro cs
  induction cs with
  | nil => intro bs h; cases h; exact ⟨rfl, fun i hi => absurd hi (by simp)⟩
  | cons c cs ih =>
    intro bs h
    cases c with
    | k b =>
      simp only [constBytes, Option.map_eq_some_iff] at h
      obtain ⟨l, hl, rfl⟩ := h
      obtain ⟨g1, g2⟩ := ih l hl
      refine ⟨by simp [g1], fun i hi => ?_⟩
      cases i with
      | zero => rfl
      | succ i => exact g2 i (by simpa using hi)
    | _ => cases h

theorem logCost_eq (len : UInt64) : (if len ≥ 100 then len else 100) = Sym.logCost len := rfl

/-- Cells that say `A k, A (k + 1), …`. -/
def Says (E : World) (F : FEnv) (A : Nat → UInt8) (k : Nat) (cs : List Cell) : Prop :=
  ∀ i, (h : i < cs.length) → cs[i].Good E F.X.wins (A (k + i))

theorem Says.take {A : Nat → UInt8} {k : Nat} {cs : List Cell} (h : Says E F A k cs) (n : Nat) : Says E F A k (cs.take n) := fun i hi => by
  simp only [List.length_take] at hi
  rw [List.getElem_take]
  exact h i (by omega)

theorem Says.drop {A : Nat → UInt8} {k : Nat} {cs : List Cell} (h : Says E F A k cs) (n : Nat) : Says E F A (k + n) (cs.drop n) := fun i hi => by
  simp only [List.length_drop] at hi
  rw [List.getElem_drop, Nat.add_assoc]
  exact h (n + i) (by omega)

theorem Says.word (hX : XOk E F.X δ) {A : Nat → UInt8} {k : Nat} {cs : List Cell} (h : Says E F A k cs) (hn : cs.length ≤ 8) :
    Spec E (word F cs) fun r => WordIs (r.val E) (fun i => A (k + i)) cs.length :=
  word_spec hX.wins hn fun i hi => by rw [Nat.zero_add]; exact h i hi

theorem utf8_ascii_go (buf : ByteArray) : ∀ n i, (∀ j, j < n → buf.get! (i + j) ≤ 0x7F) → isValidUtf8Slice.go buf n i = true := by
  intro n
  induction n with
  | zero => intro i _; rw [isValidUtf8Slice.go.eq_def]
  | succ n ih =>
    intro i h
    have h0 : buf.get! i ≤ 0x7F := h 0 (by omega)
    rw [isValidUtf8Slice.go.eq_def]
    simp only [h0, if_true]
    exact ih (i + 1) fun j hj => by rw [show i + 1 + j = i + (j + 1) by omega]; exact h (j + 1) (by omega)

theorem byte_ascii (b : UInt8) (h : b &&& 0x80 = 0) : b ≤ 0x7F := by
  have : ∀ x : Fin 256, (UInt8.ofNat x.val) &&& 0x80 = 0 → UInt8.ofNat x.val ≤ 0x7F := by decide +kernel
  have e : UInt8.ofNat b.toNat = b := by simp
  have := this ⟨b.toNat, b.toNat_lt⟩
  simp only [e] at this
  exact this h

theorem ascii_spec (hX : XOk E F.X δ) {A : Nat → UInt8} : ∀ (n k : Nat) (cs : List Cell), Says E F A k cs →
    Spec E (ascii F n cs) fun b => b = true → ∀ i, i < cs.length → A (k + i) ≤ 0x7F := by
  intro n
  induction n with
  | zero =>
    intro k cs _
    cases cs with
    | nil => exact Spec.pure fun _ i hi => absurd hi (by simp)
    | cons c l => exact Spec.pure fun h => by cases h
  | succ n ih =>
    intro k cs h
    cases cs with
    | nil => exact Spec.pure fun _ i hi => absurd hi (by simp)
    | cons c l =>
      generalize hC : c :: l = cs at *
      have e : ascii F (n + 1) cs = (do
          let x ← word F (cs.take 8)
          let y ← bin .and x (.k 0x8080808080808080)
          let t ← table
          if F.X.facts.decide t y = some false then ascii F n (cs.drop 8) else pure false) := by subst hC; rfl
      rw [e]
      have hl : (cs.take 8).length = min 8 cs.length := List.length_take
      refine Spec.bind ((h.take 8).word hX (by omega)) fun x hx => Spec.bind (bin_spec _ _ _) fun y hy => Spec.bind Spec.table fun t ok => ?_
      split
      · rename_i hd
        have hz := Facts.decide_sound hX.facts ok hd
        have hy0 : x.val E &&& 0x8080808080808080 = 0 := by
          have : y.val E = 0 := by simpa using hz
          rw [hy] at this
          exact this
        refine (ih (k + 8) _ (h.drop 8)).mono fun b hb ht i hi => ?_
        by_cases g : i < 8
        · have h1 := byteOf_and (x.val E) 0x8080808080808080 g
          rw [hy0, byteOf_zero, hx i g, if_pos (by omega)] at h1
          have h2 : byteOf 0x8080808080808080 i = 0x80 := by
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [h2] at h1
          exact byte_ascii _ h1.symm
        · have := hb ht (i - 8) (by simp only [List.length_drop]; omega)
          rwa [show k + 8 + (i - 8) = k + i by omega] at this
      · exact Spec.pure fun h => by cases h

theorem sysLog_spec (hX : XOk E F.X δ) (hF : FOk F) (hS : SysFor F E.M sys) (h : Sim F E c0 τ s)
    (hi : At F s (.callSyscall SYS_SOL_LOG)) :
    Spec E (sysLog F τ) fun τ' => (charge E τ' : Int) ≤ c0 → Goes F E sys c0 τ τ' s := by
  unfold sysLog
  refine Spec.bind (pin_spec hX h 1) fun q hq => ?_
  obtain ⟨ptr, τ1⟩ := q
  obtain ⟨hr1, h1, hch1, -, -⟩ := hq
  dsimp only at hr1 h1 hch1 ⊢
  refine Spec.bind (pin_spec hX h1 2) fun q hq => ?_
  obtain ⟨len, τ2⟩ := q
  obtain ⟨hr2, h2, hch2, -, -⟩ := hq
  dsimp only at hr2 h2 hch2 ⊢
  obtain ⟨ρ, σ, hG⟩ := h.shape.rel hF h.nregs
  split
  · rename_i r o hreg
    refine Spec.bind (Spec.except (P := fun cs => readCells F τ2 (.flat r o) 0 len.toNat = .ok cs) fun cs hcs => hcs) fun cs hcs => Spec.guard fun hz => ?_
    obtain ⟨hres, hfit⟩ := Sym.resolve_dispatch hG hreg hz
    rw [cfg_eq hF] at hres
    rw [shape_size hF] at hfit
    obtain ⟨Mc, m⟩ := h2.mem
    obtain ⟨g1, g2⟩ := readCells_sound (len := len.toNat) (wr := false) hX m h2.shape.roBytes (show PlaceAt F E len.toNat false r o (.flat r o) from ⟨rfl, rfl⟩) hfit _ 0 cs (by omega) hcs
    have fin : isValidUtf8Slice (rgnData s.mem r) o len.toNat = true →
        Spec E (pure ((τ2.charged (Sym.logCost len).toNat).put 0 (.k 0)) : TM XSt) fun τ' => (charge E τ' : Int) ≤ c0 → Goes F E sys c0 τ τ' s := fun hvalid =>
      Spec.pure fun hch => by
        rw [charge_sys (same_refl _)] at hch
        obtain ⟨hpos, hroom, hclean⟩ := room h2 hch
        obtain ⟨sv, hok, -⟩ := hS.ok
        have e1 : (Contract.args s).getReg 1 = ptr := hr1
        have e2 : (Contract.args s).getReg 2 = len := hr2
        have hcost : (Contract.logCost (Contract.args s)).toNat = (Sym.logCost len).toNat := by
          simp only [Contract.logCost, e2, logCost_eq]
        obtain ⟨t', hcall, heq, hcu, -⟩ := hok.log (by decide) (Contract.args s) hclean (by rw [hcost]; exact hroom)
          ⟨_, _, by rw [e1, e2]; exact hres, by rw [e2]; exact hvalid⟩
        rw [hcost] at hcu
        refine Goes.call hi hpos hcall ?_ (by rw [charge_sys (same_refl _)]; omega)
        have hmem : t'.mem = s.mem := by rw [heq]; rfl
        exact sys_sim h2 (by omega) (by rw [hmem]; exact heq) hcu (by rw [hmem]; exact h.shape) (same_refl _)
          (by rw [hmem]; exact memRel_charged h2)
    split
    · rename_i bytes hbytes
      refine Spec.guard fun hval => fin ?_
      obtain ⟨b1, b2⟩ := constBytes_spec cs bytes hbytes
      rw [Sym.utf8_congr (buf' := ⟨bytes.toArray⟩) (off' := 0) (fun i hi => ?_)]
      · exact hval
      · have hi' : i < cs.length := by omega
        have := (g2 i hi').1
        rw [b2 i hi'] at this
        simp only [Cell.Is, bytesOf, Nat.zero_add] at this ⊢
        rw [this]
        simp only [ByteArray.get!, List.getD_eq_getElem?_getD, Nat.zero_add, List.getElem!_toArray, List.getElem!_eq_getElem?_getD]
        rfl
    · refine Spec.bind (ascii_spec hX (A := fun i => (rgnData s.mem r).get! (o + i)) cs.length 0 cs fun i hi => ?_) fun b hb => Spec.guard fun ht => fin ?_
      · have := g2 i hi
        simpa [bytesOf] using this
      · refine utf8_ascii_go _ _ _ fun j hj => ?_
        have := hb ht j (by omega)
        simpa using this
  · exact Spec.fail

/-! ## Memory calls -/

theorem dst_facts (hF : FOk F) (h : Shaped F s.mem) (hn : s.regs.size = 11) {a len : UInt64} {r : Rgn} {o : Nat}
    (hr : Sym.writeRegion F.cx a len = some (r, o)) :
    r ≠ .rodata ∧ locateWrite F.P.p.cfg s.mem a len = some (r.dst, o) ∧ (r.dst.region s.mem).writable = true ∧
      o + len.toNat ≤ Rgn.size F r := by
  obtain ⟨ρ, σ, hG⟩ := h.rel hF hn
  have := Sym.locate_dispatch hG hr
  rwa [cfg_eq hF, shape_size hF] at this

theorem src_facts (hF : FOk F) (h : Shaped F s.mem) (hn : s.regs.size = 11) {a len : UInt64} {r : Rgn} {o : Nat}
    (hr : Sym.readRegion F.cx a len = some (r, o)) (hz : len ≠ 0) :
    resolveReadSlice F.P.p.cfg s.mem a len = some (rgnData s.mem r, o) ∧ o + len.toNat ≤ Rgn.size F r := by
  obtain ⟨ρ, σ, hG⟩ := h.rel hF hn
  have := Sym.resolve_dispatch hG hr hz
  rwa [cfg_eq hF, shape_size hF] at this

theorem ne_zero_pos {len : UInt64} (h : len ≠ 0) : 0 < len.toNat := by
  rcases Nat.eq_zero_or_pos len.toNat with g | g
  · exact absurd (UInt64.toNat.inj g) h
  · exact g

theorem farApart_sound {len x y : UInt64} {kx ky : Option UInt64} {n : Nat} (hn : n < 2 ^ 32) (h : farApart len kx ky = true)
    (hx : ∀ v, kx = some v → v = x) (hy : ∀ v, ky = some v → v = y)
    (hx' : kx = none → ∃ j, j + len.toNat ≤ n ∧ x = 0x400000000 + j.toUInt64)
    (hy' : ky = none → ∃ j, j + len.toNat ≤ n ∧ y = 0x400000000 + j.toUInt64) (hz : len ≠ 0) : len ≤ absDiffU64 x y := by
  have hp := ne_zero_pos hz
  have key : ∀ a b : UInt64, a.toNat + len.toNat ≤ 0x400000000 → (∃ j, j + len.toNat ≤ n ∧ b = 0x400000000 + j.toUInt64) →
      len ≤ absDiffU64 a b ∧ len ≤ absDiffU64 b a := fun a b ha ⟨j, hj, hb⟩ => by
    have e := input_toNat (j := j) (by omega)
    rw [← hb] at e
    have hle : a ≤ b := UInt64.le_iff_toNat_le.mpr (by omega)
    have hnle : ¬ b ≤ a := fun g => by have := UInt64.le_iff_toNat_le.mp g; omega
    have hs : (b - a).toNat = b.toNat - a.toNat := UInt64.toNat_sub_of_le _ _ hle
    have hr : len ≤ b - a := UInt64.le_iff_toNat_le.mpr (by omega)
    unfold absDiffU64
    constructor
    · split
      · rename_i g; exact absurd g (by first | exact hnle | exact fun q => hnle q | exact fun q => hnle (UInt64.le_of_lt q))
      · exact hr
    · split
      · exact hr
      · rename_i g; exact absurd (by first | exact hle | exact UInt64.lt_of_le_of_ne hle (fun q => by rw [q] at hnle; exact hnle UInt64.le_refl)) g
  unfold farApart at h
  split at h
  · rename_i a b
    rw [← hx a rfl, ← hy b rfl]
    exact of_decide_eq_true h
  · rename_i a
    rw [← hx a rfl]
    exact (key a y (of_decide_eq_true h) (hy' rfl)).1
  · rename_i a
    rw [← hy a rfl]
    exact (key a x (of_decide_eq_true h) (hx' rfl)).2
  · cases h

theorem sysCopy_spec (hX : XOk E F.X δ) (hF : FOk F) (hS : SysFor F E.M sys) (h : Sim F E c0 τ s) (far : Bool)
    (hi : At F s (.callSyscall (if far then SYS_SOL_MEMCPY else SYS_SOL_MEMMOVE))) :
    Spec E (sysCopy F far τ) fun τ' => (charge E τ' : Int) ≤ c0 → Goes F E sys c0 τ τ' s := by
  obtain ⟨sv, hok, -⟩ := hS.ok
  have hcallk : ∀ t : VmState, Contract.Clean t → ((Contract.memCost t).toNat : Int) ≤ t.cu.toInt →
      (t.getReg 3 ≠ 0 → (far = true → t.getReg 3 ≤ absDiffU64 (t.getReg 1) (t.getReg 2)) ∧
        (∃ buf o, resolveReadSlice F.P.p.cfg t.mem (t.getReg 2) (t.getReg 3) = some (buf, o)) ∧
        ∃ rid off, locateWrite F.P.p.cfg t.mem (t.getReg 1) (t.getReg 3) = some (rid, off) ∧ (rid.region t.mem).writable = true) →
      ∃ t', sys (if far then SYS_SOL_MEMCPY else SYS_SOL_MEMMOVE) t = .cont t' ∧ Contract.MoveOk F.P.p.cfg t t' ∧
        Contract.Within (Contract.writes F.P.p.cfg t (t.getReg 1) (t.getReg 3)) t t' := fun t g1 g2 g3 => by
    cases far with
    | true =>
      obtain ⟨t', a, b, c⟩ := hok.memcpy (by decide) t g1 g2 fun hz => ⟨(g3 hz).1 rfl, (g3 hz).2⟩
      exact ⟨t', a, Sym.copyOk_move b, c⟩
    | false => exact hok.memmove (by decide) t g1 g2 fun hz => (g3 hz).2
  unfold sysCopy
  refine Spec.bind (pin_spec hX h 3) fun q hq => ?_
  obtain ⟨len, τ1⟩ := q
  obtain ⟨hr3, h1, hch1, -, -⟩ := hq
  dsimp only at hr3 h1 hch1 ⊢
  have e3 : (Contract.args s).getReg 3 = len := hr3
  have hcost : (Contract.memCost (Contract.args s)).toNat = (memOpCuCost len).toNat := by simp only [Contract.memCost, e3]
  split
  · rename_i hz
    refine Spec.pure fun hch => ?_
    rw [charge_sys (same_refl _)] at hch
    obtain ⟨hpos, hroom, hclean⟩ := room h1 hch
    obtain ⟨t', hcall, ⟨heq, hcu, -⟩, hw⟩ := hcallk _ hclean (by rw [hcost]; exact hroom) fun hn => absurd (e3.trans hz) hn
    rw [hcost] at hcu
    refine Goes.call hi hpos hcall (sys_sim h1 (by omega) heq hcu (Shaped.within (t := Contract.args s) h.shape hw) (same_refl _) ?_) (by rw [charge_sys (same_refl _)]; omega)
    have : bytesOf t'.mem = bytesOf s.mem := by
      funext r j
      by_cases hr : r = .rodata
      · subst hr; simp only [bytesOf, rgnData, hw.rodata]; rfl
      · exact Sym.within_frame (dr := .stack) (dO := 0) hw (fun hn => absurd (e3.trans hz) hn) (by decide) hr j (.inl (e3.trans hz))
    rw [this]
    exact memRel_charged h1
  · rename_i hz
    have hp := ne_zero_pos hz
    refine Spec.bind (reg_spec _ _) fun x2 hx2 => Spec.bind (place_spec hX hF τ1 x2 0 hp false (inputRegion_read hF len hz)) fun q hq => ?_
    obtain ⟨ps, y2, sa⟩ := q
    obtain ⟨-, ⟨rs, os, hrs, hps⟩, hsa, hsa'⟩ := hq
    dsimp only at hps hsa hsa' ⊢
    refine Spec.bind (reg_spec _ _) fun x1 hx1 => Spec.bind (place_spec hX hF τ1 x1 0 hp true (inputRegion_write hF len hz)) fun q hq => ?_
    obtain ⟨pd, y1, da⟩ := q
    obtain ⟨-, ⟨rd, od, hrd, hpd⟩, hda, hda'⟩ := hq
    dsimp only at hpd hda hda' ⊢
    refine Spec.guard fun hfar => ?_
    refine Spec.bind (Spec.except (P := fun cs => readCells F τ1 ps 0 len.toNat = .ok cs) fun cs hcs => hcs) fun cs hcs => ?_
    refine Spec.bind (Spec.except (P := fun τ2 => writeCells F pd 0 cs (τ1.charged (memOpCuCost len).toNat) = .ok τ2) fun _ hcs => hcs)
      fun τ2 hτ2 => Spec.pure fun hch => ?_
    simp only [UInt64.add_zero] at hrs hrd hsa hsa' hda hda'
    have e1 : (Contract.args s).getReg 1 = x1.val E := h1.rr.get hx1
    have e2 : (Contract.args s).getReg 2 = x2.val E := h1.rr.get hx2
    obtain ⟨hres, hfitS⟩ := src_facts hF h.shape h.nregs hrs hz
    obtain ⟨hdr, hloc, hwr, hfitD⟩ := dst_facts hF h.shape h.nregs hrd
    obtain ⟨Mc, m⟩ := h1.mem
    obtain ⟨g1, g2⟩ := readCells_sound hX m h.shape.roBytes hps hfitS _ 0 cs (by omega) hcs
    -- what the state counts does not depend on the bytes
    obtain ⟨-, -, -, sr, -⟩ := writeCells_sound hX hF.frame hpd (b := fun i => bytesOf s.mem rs (os + i)) cs 0 _ _ Mc
      (show MemRel F E (τ1.charged (memOpCuCost len).toNat) (bytesOf s.mem) Mc from ⟨m.stack, m.heap, m.pad, m.input, m.acct, m.out⟩)
      (by omega) (fun i hi => by have := g2 i hi; simp only [Nat.zero_add] at this ⊢; exact this) hτ2
    rw [charge_sys sr] at hch
    obtain ⟨hpos, hroom, hclean⟩ := room h1 hch
    obtain ⟨t', hcall, ⟨heq, hcu, hcopy⟩, hw⟩ := hcallk _ hclean (by rw [hcost]; exact hroom) fun _ => by
      rw [e1, e2, e3]
      refine ⟨fun hf => ?_, ⟨_, _, hres⟩, _, _, hloc, hwr⟩
      rcases hfar with g | g
      · rw [g] at hf; cases hf
      · exact farApart_sound hF.frame.2.2.2.1 g hda hsa hda' hsa' hz
    rw [hcost] at hcu
    obtain ⟨buf, o', rid, off, hres', hloc', hbytes⟩ := hcopy (by rw [e3]; exact hz)
    rw [e2, e3] at hres'
    rw [e1, e3] at hloc' hw
    rw [e3] at hbytes
    rw [show (Contract.args s).mem = s.mem from rfl, hres] at hres'
    rw [show (Contract.args s).mem = s.mem from rfl, hloc] at hloc'
    cases hres'
    cases hloc'
    obtain ⟨m1, -⟩ := write_mem hX hF hpd g1 (fun i hi => by have := g2 i hi; simp only [Nat.zero_add] at this ⊢; exact this)
      (show MemRel F E (τ1.charged (memOpCuCost len).toNat) (bytesOf s.mem) Mc from ⟨m.stack, m.heap, m.pad, m.input, m.acct, m.out⟩) hτ2
      (B' := bytesOf t'.mem) (fun r' j => written (t := Contract.args s) hw hdr hloc (fun j hj => hbytes j hj) r' j)
    exact Goes.call hi hpos hcall (sys_sim h1 (by omega) heq hcu (Shaped.within (t := Contract.args s) h.shape hw) sr m1) (by rw [charge_sys sr]; omega)

theorem sysSet_spec (hX : XOk E F.X δ) (hF : FOk F) (hS : SysFor F E.M sys) (h : Sim F E c0 τ s)
    (hi : At F s (.callSyscall SYS_SOL_MEMSET)) :
    Spec E (sysSet F τ) fun τ' => (charge E τ' : Int) ≤ c0 → Goes F E sys c0 τ τ' s := by
  obtain ⟨sv, hok, -⟩ := hS.ok
  unfold sysSet
  refine Spec.bind (pin_spec hX h 3) fun q hq => ?_
  obtain ⟨len, τ1⟩ := q
  obtain ⟨hr3, h1, hch1, -, -⟩ := hq
  dsimp only at hr3 h1 hch1 ⊢
  have e3 : (Contract.args s).getReg 3 = len := hr3
  have hcost : (Contract.memCost (Contract.args s)).toNat = (memOpCuCost len).toNat := by simp only [Contract.memCost, e3]
  split
  · rename_i hz
    refine Spec.pure fun hch => ?_
    rw [charge_sys (same_refl _)] at hch
    obtain ⟨hpos, hroom, hclean⟩ := room h1 hch
    obtain ⟨t', hcall, ⟨heq, hcu, -⟩, hw⟩ := hok.memset (by decide) _ hclean (by rw [hcost]; exact hroom) fun hn => absurd (e3.trans hz) hn
    rw [hcost] at hcu
    refine Goes.call hi hpos hcall (sys_sim h1 (by omega) heq hcu (Shaped.within (t := Contract.args s) h.shape hw) (same_refl _) ?_) (by rw [charge_sys (same_refl _)]; omega)
    have : bytesOf t'.mem = bytesOf s.mem := by
      funext r j
      by_cases hr : r = .rodata
      · subst hr; simp only [bytesOf, rgnData, hw.rodata]; rfl
      · exact Sym.within_frame (dr := .stack) (dO := 0) hw (fun hn => absurd (e3.trans hz) hn) (by decide) hr j (.inl (e3.trans hz))
    rw [this]
    exact memRel_charged h1
  · rename_i hz
    have hp := ne_zero_pos hz
    refine Spec.bind (reg_spec _ _) fun x1 hx1 => Spec.bind (place_spec hX hF τ1 x1 0 hp true (inputRegion_write hF len hz)) fun q hq => ?_
    obtain ⟨pd, y1, da⟩ := q
    obtain ⟨-, ⟨rd, od, hrd, hpd⟩, -, -⟩ := hq
    dsimp only at hpd ⊢
    refine Spec.bind (reg_spec _ _) fun x2 hx2 => Spec.bind (bin_spec _ _ _) fun b hb => Spec.bind Spec.table fun t ok => ?_
    refine Spec.bind (Spec.except (P := fun τ2 => writeCells F pd 0 (List.replicate len.toNat (storeCell F t b 0)) (τ1.charged (memOpCuCost len).toNat) = .ok τ2)
      fun _ hcs => hcs) fun τ2 hτ2 => Spec.pure fun hch => ?_
    simp only [UInt64.add_zero] at hrd
    have e1 : (Contract.args s).getReg 1 = x1.val E := h1.rr.get hx1
    have e2 : (Contract.args s).getReg 2 = x2.val E := h1.rr.get hx2
    obtain ⟨hdr, hloc, hwr, hfitD⟩ := dst_facts hF h.shape h.nregs hrd
    obtain ⟨Mc, m⟩ := h1.mem
    have hcell : ∀ i, (hi : i < (List.replicate len.toNat (storeCell F t b 0)).length) →
        (List.replicate len.toNat (storeCell F t b 0))[i].Good E F.X.wins ((x2.val E).toUInt8) := fun i hi => by
      rw [List.getElem_replicate]
      have := storeCell_spec hX.wins ok b (i := 0) (by decide)
      have e : byteOf (b.val E) 0 = (x2.val E).toUInt8 := by
        rw [hb]
        simp only [BinOp.eval, Atom.val_k]
        rw [byteOf_and _ _ (by decide), show byteOf (0xFF : UInt64) 0 = 0xFF from by decide, and_ff]
        simp [byteOf]
      rw [e] at this
      exact this
    have m0 : MemRel F E (τ1.charged (memOpCuCost len).toNat) (bytesOf s.mem) Mc := ⟨m.stack, m.heap, m.pad, m.input, m.acct, m.out⟩
    obtain ⟨-, -, -, sr, -⟩ := writeCells_sound hX hF.frame hpd (b := fun _ => (x2.val E).toUInt8) _ 0 _ _ Mc m0 (by simp) hcell hτ2
    rw [charge_sys sr] at hch
    obtain ⟨hpos, hroom, hclean⟩ := room h1 hch
    obtain ⟨t', hcall, ⟨heq, hcu, hset⟩, hw⟩ := hok.memset (by decide) _ hclean (by rw [hcost]; exact hroom) fun _ => by
      rw [e1, e3]
      exact ⟨_, _, hloc, hwr⟩
    rw [hcost] at hcu
    obtain ⟨rid, off, hloc', hbytes⟩ := hset (by rw [e3]; exact hz)
    rw [e1, e3] at hloc' hw
    rw [e2, e3] at hbytes
    rw [show (Contract.args s).mem = s.mem from rfl, hloc] at hloc'
    cases hloc'
    obtain ⟨m1, -⟩ := write_mem hX hF hpd (by simp) hcell m0 hτ2 (B' := bytesOf t'.mem) (fun r' j => written (t := Contract.args s) hw hdr hloc (fun j hj => hbytes j hj) r' j)
    exact Goes.call hi hpos hcall (sys_sim h1 (by omega) heq hcu (Shaped.within (t := Contract.args s) h.shape hw) sr m1) (by rw [charge_sys sr]; omega)

/-! ## The clock -/

theorem sysClock_spec (hX : XOk E F.X δ) (hF : FOk F) (hS : SysFor F E.M sys) (h : Sim F E c0 τ s)
    (hi : At F s (.callSyscall SYS_SOL_GET_CLOCK_SYSVAR)) :
    Spec E (sysClock F τ) fun τ' => (charge E τ' : Int) ≤ c0 → Goes F E sys c0 τ τ' s := by
  obtain ⟨sv, hok, b, hb1, hb2, hb3⟩ := hS.ok
  unfold sysClock
  refine Spec.bind (pin_spec hX h 1) fun q hq => ?_
  obtain ⟨out, τ1⟩ := q
  obtain ⟨hr1, h1, hch1, -, -⟩ := hq
  dsimp only at hr1 h1 hch1 ⊢
  have e1 : (Contract.args s).getReg 1 = out := hr1
  refine Spec.guard fun hlt => ?_
  split
  · rename_i r o hreg
    refine Spec.guard fun hro => ?_
    refine Spec.bind (Spec.except (P := fun τ2 => writeCells F (.flat r o) 0 ((List.range 40).map fun j => .src (clockAt + j)) (τ1.charged 140) = .ok τ2)
      fun _ hcs => hcs) fun τ2 hτ2 => Spec.pure fun hch => ?_
    obtain ⟨hdr, hloc, hwr, hfitD⟩ := dst_facts hF h.shape h.nregs hreg
    obtain ⟨Mc, m⟩ := h1.mem
    have m0 : MemRel F E (τ1.charged 140) (bytesOf s.mem) Mc := ⟨m.stack, m.heap, m.pad, m.input, m.acct, m.out⟩
    have hcell : ∀ i, (hi : i < ((List.range 40).map fun j => Cell.src (clockAt + j)).length) →
        (((List.range 40).map fun j => Cell.src (clockAt + j))[i]).Good E F.X.wins (E.M (clockAt + i)) := fun i hi => by
      simp only [List.getElem_map, List.getElem_range]
      exact ⟨rfl, trivial⟩
    have hpd : PlaceAt F E 40 true r o (.flat r o) := ⟨rfl, rfl⟩
    obtain ⟨-, -, -, sr, -⟩ := writeCells_sound hX hF.frame hpd (b := fun i => E.M (clockAt + i)) _ 0 _ _ Mc m0 (by simp) (by simpa using hcell) hτ2
    rw [charge_sys sr] at hch
    obtain ⟨hpos, hroom, hclean⟩ := room h1 hch
    obtain ⟨t', hcall, ⟨heq, hcu, hset⟩, hw⟩ := hok.typed SYS_SOL_GET_CLOCK_SYSVAR SYSVAR_CLOCK_ID 40 40 140
      (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩) (by decide) _ hclean hroom (by rw [e1]; exact hlt)
      (by
        rw [e1]
        refine ⟨_, _, hloc, hwr, ?_, hro.2⟩
        rcases hro.1 with g | g <;> subst g <;> simp [Sym.Rgn.dst]) b hb1 hb2
    have hsz : (b ++ zeroBytes (40 - 40)).size = 40 := by rw [ByteArray.size_append, hb2, Sym.zeroBytes_size]
    obtain ⟨rid, off, hloc', hbytes⟩ := hset (by rw [hsz]; decide)
    rw [hsz] at hloc' hbytes
    rw [e1] at hloc' hw
    rw [show (Contract.args s).mem = s.mem from rfl] at hloc'
    have hl40 : ((40 : Nat).toUInt64) = 40 := rfl
    rw [hl40] at hloc' hw
    rw [hloc] at hloc'
    cases hloc'
    obtain ⟨m1, -⟩ := write_mem hX hF hpd (by simp) hcell m0 hτ2 (B' := bytesOf t'.mem) (fun r' j => by
      have := written (t := Contract.args s) (b := fun i => E.M (clockAt + i)) hw hdr hloc (fun j hj => by
        have hj' : j < 40 := hj
        rw [hbytes j hj', Sym.append_get!, if_pos (by rw [hb2]; exact hj'), hb3 j hj']) r' j
      rw [show (40 : UInt64).toNat = 40 from rfl] at this
      exact this)
    exact Goes.call hi hpos hcall (sys_sim h1 (by omega) heq hcu (Shaped.within (t := Contract.args s) h.shape hw) sr m1) (by rw [charge_sys sr]; omega)
  · exact Spec.fail

/-! ## Comparison -/

/-- `memcmp` of `n` bytes from `i` on: the difference of the first two that differ. -/
def cmpFrom (A B : Nat → UInt8) : Nat → Nat → UInt64
  | _, 0 => 0
  | i, n + 1 => if A i = B i then cmpFrom A B (i + 1) n else (A i).toUInt64 - (B i).toUInt64

theorem cmp8_from (a b : UInt64) : ∀ n i, cmp8From a b i n = cmpFrom (byteOf a) (byteOf b) i n
  | 0, _ => rfl
  | n + 1, i => by simp only [cmp8From, cmpFrom, cmp8_from a b n (i + 1)]

theorem cmpFrom_same {A B : Nat → UInt8} : ∀ n i, (∀ j, i ≤ j → j < i + n → A j = B j) → cmpFrom A B i n = 0
  | 0, _, _ => rfl
  | n + 1, i, h => by
    rw [cmpFrom, if_pos (h i (Nat.le_refl _) (by omega))]
    exact cmpFrom_same n (i + 1) fun j h1 h2 => h j (by omega) (by omega)

theorem cmpFrom_shift {A B A' B' : Nat → UInt8} {k : Nat} : ∀ n i, (∀ j, i ≤ j → j < i + n → A' j = A (k + j) ∧ B' j = B (k + j)) →
    cmpFrom A' B' i n = cmpFrom A B (k + i) n
  | 0, _, _ => rfl
  | n + 1, i, h => by
    obtain ⟨h1, h2⟩ := h i (Nat.le_refl _) (by omega)
    rw [cmpFrom, cmpFrom, h1, h2, cmpFrom_shift n (i + 1) fun j g1 g2 => h j (by omega) (by omega)]
    rfl

theorem diff_ne {x y : UInt8} (h : x ≠ y) : x.toUInt64 - y.toUInt64 ≠ 0 := fun e => by
  have := (sub_zero_iff _ _).mp e
  exact h (UInt8.toUInt64_inj.mp this)

theorem cmpFrom_add {A B : Nat → UInt8} : ∀ m i n, cmpFrom A B i (m + n) = if cmpFrom A B i m = 0 then cmpFrom A B (i + m) n else cmpFrom A B i m
  | 0, i, n => by simp [cmpFrom]
  | m + 1, i, n => by
    rw [show m + 1 + n = (m + n) + 1 by omega, cmpFrom, cmpFrom]
    split
    · rw [cmpFrom_add m (i + 1) n, show i + 1 + m = i + (m + 1) by omega]
    · rename_i h
      rw [if_neg (diff_ne h)]

theorem cmp8_words {x y : UInt64} {A B : Nat → UInt8} {k m : Nat} (hx : WordIs x (fun i => A (k + i)) m)
    (hy : WordIs y (fun i => B (k + i)) m) (hm : m ≤ 8) : cmp8From x y 0 8 = cmpFrom A B k m := by
  rw [cmp8_from, show 8 = m + (8 - m) by omega, cmpFrom_add]
  have h1 : cmpFrom (byteOf x) (byteOf y) 0 m = cmpFrom A B k m :=
    cmpFrom_shift m 0 fun j _ h2 => ⟨by rw [hx j (by omega), if_pos (by omega)], by rw [hy j (by omega), if_pos (by omega)]⟩
  have h2 : cmpFrom (byteOf x) (byteOf y) (0 + m) (8 - m) = 0 :=
    cmpFrom_same _ _ fun j g1 g2 => by rw [hx j (by omega), hy j (by omega), if_neg (by omega), if_neg (by omega)]
  rw [h1, h2]
  split
  · rename_i e; exact e.symm
  · rfl

theorem go_bytes (s1 s2 : ByteArray) : ∀ (n i1 i2 : Nat) (A B : Nat → UInt8) (i : Nat), (∀ j, j < n → A (i + j) = s1.get! (i1 + j) ∧ B (i + j) = s2.get! (i2 + j)) →
    ∀ j, j < 4 → (le32Bytes (compareBytesDiffAt.go s1 s2 i1 i2 n).toUInt32).get! j = byteOf (cmpFrom A B i n) j := by
  intro n
  induction n with
  | zero =>
    intro i1 i2 A B i _ j hj
    rw [show compareBytesDiffAt.go s1 s2 i1 i2 0 = 0 from rfl, Sym.le32_zero j hj, selByte_eq _ _ (by omega)]
    rfl
  | succ n ih =>
    intro i1 i2 A B i h j hj
    obtain ⟨h1, h2⟩ := h 0 (by omega)
    simp only [Nat.add_zero] at h1 h2
    rw [cmpFrom, compareBytesDiffAt.go, h1, h2]
    by_cases e : s1.get! i1 = s2.get! i2
    · simp only [e, bne_self_eq_false, Bool.false_eq_true, if_false, if_true]
      exact ih (i1 + 1) (i2 + 1) A B (i + 1) (fun q hq => by
        have := h (q + 1) (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 q] using this) j hj
    · have : (s1.get! i1 != s2.get! i2) = true := by simpa using e
      simp only [this, if_true, e, if_false]
      rw [← Sym.le32_sel _ _ j hj, selByte_eq _ _ (by omega)]

theorem Cell.Is.unique {ws : Array Win} {c : Cell} {a b : UInt8} (h : c.Is E ws a) (g : c.Is E ws b) (hu : c ≠ .unk) : a = b := by
  cases c with
  | k _ => exact h.trans g.symm
  | src _ => exact h.trans g.symm
  | srcx _ _ => exact h.trans g.symm
  | nd _ _ => exact h.1.trans g.1.symm
  | unk => exact absurd rfl hu

theorem cmpWords_spec (hX : XOk E F.X δ) {short : Bool} {A B : Nat → UInt8} : ∀ (n k : Nat) (a b : List Cell), a.length = b.length →
    Says E F A k a → Says E F B k b → Spec E (cmpWords F short n a b) fun r => r.val E = cmpFrom A B k a.length := by
  intro n
  induction n with
  | zero => intro k a b _ _ _; exact Spec.fail
  | succ n ih =>
    intro k a b hl ha hb
    cases a with
    | nil => exact Spec.pure rfl
    | cons c0 a0 =>
      generalize hA : c0 :: a0 = a at *
      have unfoldc : cmpWords F short (n + 1) a b = (do
          let acc ← cmpWords F short n (a.drop 8) (b.drop 8)
          if a.take 8 = b.take 8 ∧ .unk ∉ a.take 8 then return acc
          let x ← word F (a.take 8)
          let y ← word F (b.take 8)
          let e ← bin .eq x y
          let t ← table
          if short = true ∧ F.X.facts.decide t e = some true then return acc
          let c ← bin .cmp8 x y
          match c, acc with
          | .k v, _ => return (if v = 0 then acc else c)
          | _, .k 0 => return c
          | _, _ => do
            let z ← bin .eq c (.k 0)
            bin .add c (← bin .mul z acc)) := by subst hA; rfl
      rw [unfoldc]
      refine Spec.bind (ih (k + 8) (a.drop 8) (b.drop 8) (by simp [hl]) (ha.drop 8) (hb.drop 8)) fun acc hacc => ?_
      have hla : (a.take 8).length = min 8 a.length := List.length_take
      have hlb : (b.take 8).length = min 8 a.length := by rw [List.length_take, hl]
      have total : cmpFrom A B k a.length = if cmpFrom A B k (min 8 a.length) = 0 then acc.val E else cmpFrom A B k (min 8 a.length) := by
        rw [hacc, List.length_drop]
        by_cases h8 : 8 ≤ a.length
        · have : a.length = 8 + (a.length - 8) := by omega
          rw [show min 8 a.length = 8 by omega]
          conv => lhs; rw [this]
          rw [cmpFrom_add]
        · rw [show min 8 a.length = a.length by omega, show a.length - 8 = 0 by omega]
          simp only [cmpFrom]
          split
          · assumption
          · rfl
      split
      · rename_i he
        refine Spec.pure ?_
        rw [total, if_pos]
        refine cmpFrom_same _ _ fun j h1 h2 => ?_
        have hj : j - k < (a.take 8).length := by omega
        have hj' : j - k < (b.take 8).length := by omega
        have g1 := ((ha.take 8) (j - k) hj).1
        have g2 := ((hb.take 8) (j - k) hj').1
        have ee : (b.take 8)[j - k] = (a.take 8)[j - k] := by simp only [he.1]
        rw [ee] at g2
        have := g1.unique g2 (fun q => he.2 (q ▸ List.getElem_mem hj))
        rwa [show k + (j - k) = j by omega] at this
      · refine Spec.bind ((ha.take 8).word hX (by omega)) fun x hx => Spec.bind ((hb.take 8).word hX (by omega)) fun y hy =>
          Spec.bind (bin_spec _ _ _) fun e he => Spec.bind Spec.table fun t ok => ?_
        rw [hla] at hx
        rw [hlb] at hy
        split
        · rename_i hd
          have h1 := Facts.decide_sound hX.facts ok hd.2
          rw [he, BinOp.eval, bit_ne, beq_iff_eq] at h1
          have h0 : cmpFrom A B k (min 8 a.length) = 0 := by rw [← cmp8_words hx hy (by omega), h1]; exact cmp8_self _ _ _
          refine Spec.pure ?_
          rw [total, if_pos h0]
        refine Spec.bind (bin_spec _ _ _) fun c hc => ?_
        have hcv : c.val E = cmpFrom A B k (min 8 a.length) := by rw [hc]; exact cmp8_words hx hy (by omega)
        rw [← hcv] at total
        split
        · rename_i v
          simp only [Atom.val_k] at total
          refine Spec.pure ?_
          rw [total]
          by_cases e : v = 0
          · simp only [e, ↓reduceIte]
          · simp only [e, ↓reduceIte, Atom.val_k]
        · refine Spec.pure ?_
          rw [total]
          simp only [Atom.val_k]
          split
          · rename_i e; exact e
          · rfl
        · refine Spec.bind (bin_spec _ _ _) fun z hz => Spec.bind (bin_spec _ _ _) fun m hm => (bin_spec _ _ _).mono fun r hr => ?_
          rw [hr, hm, hz, total]
          simp only [BinOp.eval, Atom.val_k]
          split
          · rename_i e; simp [e, bit]
          · rename_i e
            have : (c.val E == 0) = false := by simpa using e
            simp [this, bit]

theorem concCells_spec (hX : XOk E F.X δ) {A : Nat → UInt8} : ∀ (n k : Nat) (cs : List Cell), Says E F A k cs →
    Spec E (concCells F n cs) fun out => out.length = cs.length ∧ Says E F A k out := by
  intro n
  induction n with
  | zero => intro k cs _; exact Spec.fail
  | succ n ih =>
    intro k cs h
    cases cs with
    | nil => exact Spec.pure ⟨rfl, h⟩
    | cons c0 cs0 =>
      generalize hC : c0 :: cs0 = cs at *
      have hpos : 0 < cs.length := by subst hC; simp
      have unfoldc : concCells F (n + 1) cs = (do
          let h := cs.take 8
          let x ← word F h
          let t ← table
          match F.X.facts.value t x with
          | some v => return (List.range h.length).map (fun i => .k (byteOf v i)) ++ (← concCells F n (cs.drop 8))
          | none => fail "bytes not known") := by subst hC; rfl
      rw [unfoldc]
      dsimp only
      have hl : (cs.take 8).length = min 8 cs.length := List.length_take
      refine Spec.bind ((h.take 8).word hX (by omega)) fun x hx => Spec.bind Spec.table fun t ok => ?_
      split
      · rename_i v hv
        have hv' := Facts.value_sound hX.facts ok hv
        refine Spec.bind (ih (k + 8) _ (h.drop 8)) fun out ho => Spec.pure ⟨by simp [ho.1]; omega, fun i hi => ?_⟩
        by_cases hi8 : i < (cs.take 8).length
        · rw [List.getElem_append_left (by simpa using hi8)]
          simp only [List.getElem_map, List.getElem_range]
          refine ⟨?_, trivial⟩
          simp only [Cell.Is]
          rw [← hv', hx i (by omega), if_pos hi8]
        · have hge : (List.map (fun i => Cell.k (byteOf v i)) (List.range (cs.take 8).length)).length ≤ i := by simpa using hi8
          rw [List.getElem_append_right hge]
          simp only [List.length_append, List.length_map, List.length_range] at hi hge
          have := ho.2 (i - (cs.take 8).length) (by omega)
          simp only [List.length_map, List.length_range]
          have h8 : (cs.take 8).length = 8 := by
            rw [ho.1, List.length_drop] at hi
            omega
          rw [show k + i = k + 8 + (i - (cs.take 8).length) by omega]
          exact this
      · exact Spec.fail

theorem cmpValue_spec (hX : XOk E F.X δ) {A B : Nat → UInt8} {a b : List Cell} (hl : a.length = b.length) (ha : Says E F A 0 a)
    (hb : Says E F B 0 b) : Spec E (cmpValue F a b) fun r => r.val E = cmpFrom A B 0 a.length := by
  unfold cmpValue
  split
  · refine Spec.bind (cmpWords_spec hX 9 0 a b hl ha hb) fun c hc => ?_
    split
    · exact Spec.pure hc
    · exact cmpWords_spec hX 9 0 a b hl ha hb
  · split
    · rename_i he
      refine Spec.pure ?_
      rw [cmpFrom_same]
      · rfl
      · intro j _ h2
        have h2 : j < a.length := by omega
        have g1 := (ha j h2).1
        have g2 := (hb j (hl ▸ h2)).1
        have ee : b[j]'(hl ▸ h2) = a[j] := by simp only [he.1]
        rw [ee] at g2
        have := g1.unique g2 fun q => he.2 (q ▸ List.getElem_mem h2)
        simpa using this
    · refine Spec.bind (concCells_spec hX _ 0 a ha) fun a' h1 => Spec.bind (concCells_spec hX _ 0 b hb) fun b' h2 => ?_
      have := cmpWords_spec (short := true) hX (a.length / 8 + 2) 0 a' b' (by rw [h1.1, h2.1, hl]) h1.2 h2.2
      rwa [h1.1] at this

theorem sysCmp_spec (hX : XOk E F.X δ) (hF : FOk F) (hS : SysFor F E.M sys) (h : Sim F E c0 τ s)
    (hi : At F s (.callSyscall SYS_SOL_MEMCMP)) :
    Spec E (sysCmp F τ) fun τ' => (charge E τ' : Int) ≤ c0 → Goes F E sys c0 τ τ' s := by
  obtain ⟨sv, hok, -⟩ := hS.ok
  unfold sysCmp
  refine Spec.bind (pin_spec hX h 3) fun q hq => ?_
  obtain ⟨len, τ1⟩ := q
  obtain ⟨hr3, h1, hch1, -, -⟩ := hq
  dsimp only at hr3 h1 hch1 ⊢
  refine Spec.guard fun hz => ?_
  have hp := ne_zero_pos hz
  refine Spec.bind (reg_spec _ _) fun x1 hx1 => Spec.bind (place_spec hX hF τ1 x1 0 hp false (inputRegion_read hF len hz)) fun q hq => ?_
  obtain ⟨p1, y1, k1⟩ := q
  obtain ⟨-, ⟨r1, o1, hr1, hp1⟩, -, -⟩ := hq
  dsimp only at hp1 ⊢
  refine Spec.bind (reg_spec _ _) fun x2 hx2 => Spec.bind (place_spec hX hF τ1 x2 0 hp false (inputRegion_read hF len hz)) fun q hq => ?_
  obtain ⟨p2, y2, k2⟩ := q
  obtain ⟨-, ⟨r2, o2, hr2, hp2⟩, -, -⟩ := hq
  dsimp only at hp2 ⊢
  simp only [UInt64.add_zero] at hr1 hr2
  refine Spec.bind (pin_spec hX h1 4) fun q hq => ?_
  obtain ⟨out, τ9⟩ := q
  obtain ⟨hr4, -, -, -, -⟩ := hq
  dsimp only at hr4 ⊢
  split
  · rename_i r o hreg
    refine Spec.guard fun hro => ?_
    refine Spec.bind (Spec.except (P := fun cs => readCells F τ1 p1 0 len.toNat = .ok cs) fun cs hcs => hcs) fun a ha => ?_
    refine Spec.bind (Spec.except (P := fun cs => readCells F τ1 p2 0 len.toNat = .ok cs) fun cs hcs => hcs) fun b hb => ?_
    obtain ⟨hres1, hfit1⟩ := src_facts hF h.shape h.nregs hr1 hz
    obtain ⟨hres2, hfit2⟩ := src_facts hF h.shape h.nregs hr2 hz
    obtain ⟨hdr, hloc, hwr, hfitD⟩ := dst_facts hF h.shape h.nregs hreg
    obtain ⟨Mc, m⟩ := h1.mem
    obtain ⟨a1, a2⟩ := readCells_sound hX m h.shape.roBytes hp1 hfit1 _ 0 a (by omega) ha
    obtain ⟨b1, b2⟩ := readCells_sound hX m h.shape.roBytes hp2 hfit2 _ 0 b (by omega) hb
    refine Spec.bind (cmpValue_spec hX (A := fun i => bytesOf s.mem r1 (o1 + i)) (B := fun i => bytesOf s.mem r2 (o2 + i)) (a1.trans b1.symm) a2 b2)
      fun v hv => Spec.bind Spec.table fun t ok => ?_
    refine Spec.bind (Spec.except (P := fun τ2 => writeCells F (.flat r o) 0 ((List.range 4).map (storeCell F t v)) (τ1.charged (memOpCuCost len).toNat) = .ok τ2)
      fun _ hcs => hcs) fun τ2 hτ2 => Spec.pure fun hch => ?_
    have m0 : MemRel F E (τ1.charged (memOpCuCost len).toNat) (bytesOf s.mem) Mc := ⟨m.stack, m.heap, m.pad, m.input, m.acct, m.out⟩
    have hcell : ∀ i, (hi : i < ((List.range 4).map (storeCell F t v)).length) →
        (((List.range 4).map (storeCell F t v))[i]).Good E F.X.wins (byteOf (v.val E) i) := fun i hi => by
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range]
      exact storeCell_spec hX.wins ok v (by omega)
    have hpd : PlaceAt F E 4 true r o (.flat r o) := ⟨rfl, rfl⟩
    obtain ⟨-, -, -, sr, -⟩ := writeCells_sound hX hF.frame hpd (b := byteOf (v.val E)) _ 0 _ _ Mc m0 (by simp) (by simpa using hcell) hτ2
    rw [charge_sys sr] at hch
    obtain ⟨hpos, hroom, hclean⟩ := room h1 hch
    have e1 : (Contract.args s).getReg 1 = x1.val E := h1.rr.get hx1
    have e2 : (Contract.args s).getReg 2 = x2.val E := h1.rr.get hx2
    have e3 : (Contract.args s).getReg 3 = len := hr3
    have e4 : (Contract.args s).getReg 4 = out := hr4
    have hcost : (Contract.memCost (Contract.args s)).toNat = (memOpCuCost len).toNat := by simp only [Contract.memCost, e3]
    obtain ⟨t', hcall, ⟨heq, hcu, b1', o1', b2', o2', rid, off, hq1, hq2, hq3, hbytes⟩, hw⟩ :=
      hok.memcmp (by decide) _ hclean (by rw [hcost]; exact hroom) (by rw [e3]; exact hz)
        ⟨_, _, by rw [e1, e3]; exact hres1⟩ ⟨_, _, by rw [e2, e3]; exact hres2⟩
        (by
          rw [e4]
          refine ⟨_, _, hloc, hwr, ?_, hro.2⟩
          rcases hro.1 with g | g <;> subst g <;> simp [Sym.Rgn.dst])
    rw [hcost] at hcu
    rw [e1, e3, show (Contract.args s).mem = s.mem from rfl, hres1] at hq1
    rw [e2, e3, show (Contract.args s).mem = s.mem from rfl, hres2] at hq2
    rw [e4, show (Contract.args s).mem = s.mem from rfl, hloc] at hq3
    rw [e4] at hw
    rw [e3] at hbytes
    cases hq1
    cases hq2
    cases hq3
    obtain ⟨m1, -⟩ := write_mem hX hF hpd (by simp) hcell m0 hτ2 (B' := bytesOf t'.mem) (fun r' j => by
      have := written (t := Contract.args s) (b := byteOf (v.val E)) hw hdr hloc (fun j hj => by
        have hj' : j < 4 := hj
        rw [hbytes j hj', hv, a1]
        exact go_bytes _ _ _ _ _ _ _ 0 (fun q _ => by simp [bytesOf]) j hj') r' j
      rw [show (4 : UInt64).toNat = 4 from rfl] at this
      exact this)
    exact Goes.call hi hpos hcall (sys_sim h1 (by omega) heq hcu (Shaped.within (t := Contract.args s) h.shape hw) sr m1)
      (by rw [charge_sys sr]; omega)
  · exact Spec.fail

end

end Trjitt.Decompile.FissionCert
