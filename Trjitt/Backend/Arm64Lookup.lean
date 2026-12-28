import Trjitt.Backend.Arm64ExtWalk

/-!
# The address lookup of the ARM64 load helper

`lookup` composes the overflow guard, the four flat probes and the ext-region walk of
`emitSlowMemHelperToBuf` for loads without stack-frame gaps: words 2 to 63 of the helper, between
the register pushes and the two exits (word 64 on a miss, word 70 on a hit).
-/

namespace Trjitt.Backend.Arm64SlowMem
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Tactics.FrameSpec Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ExtStepper
open Trjitt.Backend.Arm64ProofBase

theorem stepSpec_addReg64Lsl (zones : ZoneMap) (addr : BitVec 64)
    (rd rn rm : BitVec 5) (sh : BitVec 6) (h_rd : rd ≠ 31#5) (h_rn : rn ≠ 31#5) (h_rm : rm ≠ 31#5) :
    Arm64StepSpec stepi_arm64_ext zones 1 (regBit rd.toNat) 0
      (fun s => r .PC s = addr ∧ fetch_inst addr s = some (encodeAddReg64 rd rn rm 0#2 sh))
      (fun s s' => r .PC s' = addr + 4#64 ∧
        r (.GPR rd) s' = r (.GPR rn) s + (r (.GPR rm) s <<< sh.toNat)) :=
  Arm64StepSpec.of_single fun s herr ⟨hpc, hf⟩ => by
    have heq := stepi_ext_eq_stepi_of_decode herr hpc hf (decode_encodeAddReg64 rd rn rm 0#2 sh)
      ⟨trivial, trivial⟩ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [heq, stepi_encodeAddReg64Lsl s addr rd rn rm sh h_rd h_rn h_rm herr hpc hf]
    refine ⟨arm64Frame_w_gpr_w_pc zones rd h_rd _ _ herr, ?_, r_of_w_same⟩
    rw [r_of_w_different (fun h => StateField.noConfusion h), r_of_w_same]

/-- The words `ws` are the program from word `i` on. -/
def HasWords (base : BitVec 64) (i : Nat) (s : ArmState) (ws : List (BitVec 32)) : Prop :=
  ∀ k (hk : k < ws.length), fetch_inst (wordAddr base (i + k)) s = some (ws[k]'hk)

theorem HasWords.append {base : BitVec 64} {i : Nat} {s : ArmState} {a b : List (BitVec 32)}
    (h : HasWords base i s (a ++ b)) : HasWords base i s a ∧ HasWords base (i + a.length) s b := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have h1 := h k (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hk] at h1
  · have h1 := h (a.length + k) (by rw [List.length_append]; omega)
    rw [List.getElem_append_right (by omega)] at h1
    simp only [Nat.add_sub_cancel_left] at h1
    rwa [← Nat.add_assoc] at h1

theorem HasWords.keep {base : BitVec 64} {m : UInt32} {s t : ArmState} {i j : Nat}
    {ws : List (BitVec 32)} (h : HasWords base j s ws) (c : Cur base m s i t) : HasWords base j t ws :=
  fun k hk => c.fetch (h k hk)

/-- Load the table bounds: pointer and count, leave on an empty table, end pointer. -/
def tableWords : List (BitVec 32) :=
  [encodeLdp64Signed xCallDepth xFrameTop xCtx 33#7, encodeCbz64 xFrameTop 16#19,
   encodeAddReg64 xFrameTop xCallDepth xFrameTop 0#2 5#6]

/-- Registers the lookup may write once the guard has set the window registers. -/
def restMask : UInt32 := probeMask ||| regBit 19 ||| regBit 20

/-- Registers the lookup may write. -/
def allMask : UInt32 := lookupMask ||| regBit 19 ||| regBit 20

/-- **The table walk from its setup words.** Word `i` loads the table bounds, the loop head is
    word `i + 3`, and the exits are `i + 17` (no entry) and `i + 23` (found). -/
theorem table (base : BitVec 64) (i : Nat) (es : List Entry) (tab : BitVec 64) (s : ArmState)
    (hpc : r .PC s = wordAddr base i) (herr : r .ERR s = .None)
    (hws : HasWords base i s (tableWords ++ loopWords))
    (hlen : tab.toNat + 32 * es.length < 2 ^ 64)
    (hb : read_mem_bytes 16 (r (.GPR xCtx) s + 0x108#64) s =
      (BitVec.ofNat 64 es.length ++ tab).cast (by decide))
    (hes : ∀ k (hk : k < es.length), EntryIs s (tab + BitVec.ofNat 64 (32 * k))
      es[k].vm es[k].len es[k].host) :
    let v := r (.GPR xWin0) s
    let n := r (.GPR xWin1) s
    match es.find? (fun e => decide (InRegion e.vm e.len v n)) with
    | none => ∃ t, Cur base restMask s (i + 17) t
    | some e => ∃ t, Cur base restMask s (i + 23) t ∧ r (.GPR xTmp1) t = e.host + (v - e.vm) := by
  intro v n
  obtain ⟨hw, hl⟩ := hws.append
  obtain ⟨s1, c1, g1, _, p1, l1⟩ := (Cur.start hpc herr).step (j := i + 1)
    (stepSpec_ldp64Signed _ (wordAddr base i) xCallDepth xFrameTop xCtx 33#7 (by decide) (by decide) (by decide))
    ⟨hpc, hw 0 (by decide), fun h => absurd h (by decide)⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [show (BitVec.signExtend 64 33#7 <<< 3 : BitVec 64) = 0x108#64 by decide, hb] at p1 l1
  have p1' : r (.GPR xCallDepth) s1 = tab := p1.trans (pair_lo _ tab)
  have l1' : r (.GPR xFrameTop) s1 = BitVec.ofNat 64 es.length := l1.trans (pair_hi _ tab)
  have b1 := stepSpec_cbz64 defaultZoneMap (wordAddr base (i + 1)) xFrameTop 16#19 (by decide)
  by_cases hz : BitVec.ofNat 64 es.length = 0#64
  · have : es = [] := by
      have h := congrArg BitVec.toNat hz
      simp only [BitVec.toNat_ofNat] at h
      rw [Nat.mod_eq_of_lt (by omega)] at h
      exact List.eq_nil_of_length_eq_zero (by simpa using h)
    subst this
    obtain ⟨s2, c2, _⟩ := c1.step (j := i + 17) b1 ⟨c1.pc, c1.fetch (hw 1 (by decide))⟩ (fun u hu => by
      rw [hu, l1', ite_eq_left hz]; exact branch19 base (i + 1) 16 (by decide))
    exact ⟨s2, c2.widen (by decide)⟩
  obtain ⟨s2, c2, g2, _⟩ := c1.step (j := i + 2) b1 ⟨c1.pc, c1.fetch (hw 1 (by decide))⟩ (fun u hu => by
    rw [hu, l1', ite_eq_right hz]; exact wordAddr_succ _ _)
  obtain ⟨s3, c3, g3, _, e3⟩ := c2.step (j := i + 3)
    (stepSpec_addReg64Lsl _ (wordAddr base (i + 2)) xFrameTop xCallDepth xFrameTop 5#6
      (by decide) (by decide) (by decide))
    ⟨c2.pc, c2.fetch (hw 2 (by decide))⟩ (fun u hu => hu.1.trans (wordAddr_succ _ _))
  rw [g2.gpr _ (by decide), g2.gpr _ (by decide), p1', l1'] at e3
  have x3 : r (.GPR xCallDepth) s3 = tab :=
    (g3.gpr _ (by decide)).trans ((g2.gpr _ (by decide)).trans p1')
  have m3 : s3.mem = s.mem := c3.frame.mem_eq_of_pure
  have h := walk base (i + 3) es s3 c3.pc c3.frame.err
    (hl.keep c3)
    (by
      rw [e3, x3, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        show (5#6 : BitVec 6).toNat = 5 from rfl, Nat.shiftLeft_eq]
      omega)
    (fun k hk => by
      rw [x3]
      exact ⟨(Arm64HostOracle.read_congr (by decide) (fun j _ => congrFun m3 _)).trans (hes k hk).pair,
        (Arm64HostOracle.read_congr (by decide) (fun j _ => congrFun m3 _)).trans (hes k hk).host⟩)
  dsimp only at h
  rw [c3.frame.gpr xWin0 (by decide), c3.frame.gpr xWin1 (by decide)] at h
  have c3' : Cur base restMask s (i + 3) s3 := c3.widen (by decide)
  split at h <;> rename_i hf
  · obtain ⟨u, cu⟩ := h
    simp only [v, n, hf]
    exact ⟨u, c3'.then (cu.widen (by decide))⟩
  · obtain ⟨u, cu, hu⟩ := h
    simp only [v, n, hf]
    exact ⟨u, c3'.then (cu.widen (by decide)), hu⟩

/-! ## The whole lookup -/

/-- Words 2 to 63 of the load helper when the stack has no guard gaps. -/
def lookupWords (ver : Version) : List (BitVec 32) :=
  guardWords 58 ++ (probeWords 2#16 15#7 53 ++ (probeWords 4#16 19#7 43 ++
    (probeWords 3#16 17#7 33 ++ (rodataWords ver 13#7 23 ++ (tableWords ++ loopWords)))))

/-- What the lookup reads: the pointer and length pairs of the flat regions, the rodata base and
    the ext-region table. Flat regions are listed as table entries, in probe order. -/
structure Tables (ver : Version) (s : ArmState) (stack input heap rodata : Entry)
    (tab : BitVec 64) (es : List Entry) : Prop where
  stack_vm  : stack.vm = 0x200000000#64
  input_vm  : input.vm = 0x400000000#64
  heap_vm   : heap.vm = 0x300000000#64
  rodata_vm : if ver.lowerRodataVaddr then rodata.vm = 0#64
              else read_mem_bytes 8 (r (.GPR xCtx) s + 0xA8#64) s = rodata.vm
  stack_at  : read_mem_bytes 16 (r (.GPR xCtx) s + 0x78#64) s = (stack.len ++ stack.host).cast (by decide)
  input_at  : read_mem_bytes 16 (r (.GPR xCtx) s + 0x98#64) s = (input.len ++ input.host).cast (by decide)
  heap_at   : read_mem_bytes 16 (r (.GPR xCtx) s + 0x88#64) s = (heap.len ++ heap.host).cast (by decide)
  rodata_at : read_mem_bytes 16 (r (.GPR xCtx) s + 0x68#64) s = (rodata.len ++ rodata.host).cast (by decide)
  table_at  : read_mem_bytes 16 (r (.GPR xCtx) s + 0x108#64) s =
                (BitVec.ofNat 64 es.length ++ tab).cast (by decide)
  table_len : tab.toNat + 32 * es.length < 2 ^ 64
  entries   : ∀ k (hk : k < es.length), EntryIs s (tab + BitVec.ofNat 64 (32 * k))
                es[k].vm es[k].len es[k].host

theorem Tables.keep {ver : Version} {s t : ArmState} {st inp hp ro : Entry} {tab : BitVec 64}
    {es : List Entry} (h : Tables ver s st inp hp ro tab es) (hm : t.mem = s.mem)
    (hx : r (.GPR xCtx) t = r (.GPR xCtx) s) : Tables ver t st inp hp ro tab es := by
  have rd : ∀ n a, n < 2 ^ 64 → read_mem_bytes n a t = read_mem_bytes n a s :=
    fun n a hn => Arm64HostOracle.read_congr hn (fun k _ => congrFun hm _)
  refine ⟨h.stack_vm, h.input_vm, h.heap_vm, ?_, ?_, ?_, ?_, ?_, ?_, h.table_len, fun k hk =>
    ⟨(rd _ _ (by decide)).trans (h.entries k hk).pair, (rd _ _ (by decide)).trans (h.entries k hk).host⟩⟩
  · have h0 := h.rodata_vm
    rw [hx, rd _ _ (by decide)]; exact h0
  all_goals rw [hx, rd _ _ (by decide)]
  · exact h.stack_at
  · exact h.input_at
  · exact h.heap_at
  · exact h.rodata_at
  · exact h.table_at

/-- The entry that serves an access of `n` bytes at `v`, first match in probe order. -/
def serve (l : List Entry) (v n : BitVec 64) : Option Entry :=
  l.find? fun e => decide (InRegion e.vm e.len v n)

/-- Where the lookup from word `j` ends for a served or refused access. -/
def Served (m : UInt32) (base : BitVec 64) (j : Nat) (s : ArmState) (v : BitVec 64) : Option Entry → Prop
  | none => ∃ t, Cur base m s (j + 62) t
  | some e => ∃ t, Cur base m s (j + 68) t ∧ r (.GPR xTmp1) t = e.host + (v - e.vm)

theorem Served.after {base : BitVec 64} {i j : Nat} {s t : ArmState} {v : BitVec 64} {o : Option Entry}
    (c : Cur base restMask s i t) (h : Served restMask base j t v o) : Served restMask base j s v o := by
  cases o with
  | none => obtain ⟨u, cu⟩ := h; exact ⟨u, c.then cu⟩
  | some e => obtain ⟨u, cu, hu⟩ := h; exact ⟨u, c.then cu, hu⟩

theorem Served.widen {base : BitVec 64} {j : Nat} {s t : ArmState} {i : Nat} {v : BitVec 64}
    {o : Option Entry} (c : Cur base allMask s i t) (h : Served restMask base j t v o) :
    Served allMask base j s v o := by
  cases o with
  | none => obtain ⟨u, cu⟩ := h; exact ⟨u, c.then (cu.widen (by decide))⟩
  | some e => obtain ⟨u, cu, hu⟩ := h; exact ⟨u, c.then (cu.widen (by decide)), hu⟩

/-- One probe in front of the rest of the lookup. -/
theorem Served.probe {base : BitVec 64} {i j : Nat} {s : ArmState} {e : Entry} {l : List Entry}
    {v n : BitVec 64} {d : Nat} (hj : i + 10 + d = j + 68)
    (hp : (InRegion e.vm e.len v n → ∃ t, Cur base probeMask s (i + 10 + d) t ∧
        r (.GPR xTmp1) t = e.host + (v - e.vm)) ∧
      (¬ InRegion e.vm e.len v n → ∃ t, Cur base probeMask s (i + 10) t))
    (rest : ∀ t, Cur base restMask s (i + 10) t → Served restMask base j t v (serve l v n)) :
    Served restMask base j s v (serve (e :: l) v n) := by
  unfold serve
  by_cases hin : InRegion e.vm e.len v n
  · obtain ⟨t, c, ht⟩ := hp.1 hin
    simp only [List.find?_cons, hin, decide_true]
    exact ⟨t, hj ▸ c.widen (by decide), ht⟩
  · obtain ⟨t, c⟩ := hp.2 hin
    simp only [List.find?_cons, hin, decide_false]
    have c' : Cur base restMask s (i + 10) t := c.widen (by decide)
    exact (rest t c').after c'

/-- **The lookup.** Entered at its first word with the guest address in `xTmp1` and the access
    width in `xTmp2`: it refuses an access whose last byte is past `2^64`, and otherwise finds the
    first region that holds the access, flat regions first. Nothing in memory changes. -/
theorem lookup (ver : Version) (base : BitVec 64) (j : Nat) (s : ArmState)
    (hpc : r .PC s = wordAddr base j) (herr : r .ERR s = .None)
    (hw : HasWords base j s (lookupWords ver)) {st inp hp ro : Entry} {tab : BitVec 64}
    {es : List Entry} (ht : Tables ver s st inp hp ro tab es) :
    let v := r (.GPR xTmp1) s
    let n := r (.GPR xTmp2) s
    Served allMask base j s v (if 2 ^ 64 ≤ v.toNat + (n - 1#64).toNat then none
      else serve (st :: inp :: hp :: ro :: es) v n) := by
  intro v n
  obtain ⟨w0, hw⟩ := hw.append
  obtain ⟨w1, hw⟩ := hw.append
  obtain ⟨w2, hw⟩ := hw.append
  obtain ⟨w3, hw⟩ := hw.append
  obtain ⟨w4, w5⟩ := hw.append
  obtain ⟨t0, c0, v0, n0⟩ := guard base j 58 (by decide) s hpc herr w0
  by_cases hov : 2 ^ 64 ≤ v.toNat + (n - 1#64).toNat
  · rw [ite_eq_left hov] at c0 ⊢
    exact ⟨t0, c0.widen (by decide)⟩
  rw [ite_eq_right hov] at c0 ⊢
  have c0 : Cur base allMask s (j + 5) t0 := c0.widen (by decide)
  refine Served.widen c0 ?_
  have h0 := ht.keep c0.frame.mem_eq_of_pure (c0.frame.gpr _ (by decide))
  -- what every later piece starts from
  have at0 : ∀ {i : Nat} {t : ArmState}, Cur base restMask t0 i t →
      r (.GPR xWin0) t = v ∧ r (.GPR xWin1) t = n ∧ Tables ver t st inp hp ro tab es :=
    fun c => ⟨(c.frame.gpr _ (by decide)).trans v0, (c.frame.gpr _ (by decide)).trans n0,
      h0.keep c.frame.mem_eq_of_pure (c.frame.gpr _ (by decide))⟩
  have q0 : Cur base restMask t0 (j + 5) t0 := (Cur.start c0.pc c0.frame.err).widen (by decide)
  refine Served.probe (i := j + 5) (d := 53) (by omega) ?_ fun t1 k1 => ?_
  · have h := probe base (j + 5) 2#16 15#7 53 (by decide) t0 c0.pc c0.frame.err (w1.keep c0)
      (b := st.vm) (by rw [h0.stack_vm]; decide)
      (by rw [show (BitVec.signExtend 64 15#7 <<< 3 : BitVec 64) = 0x78#64 by decide]; exact h0.stack_at)
    dsimp only at h
    rwa [v0, n0] at h
  obtain ⟨v1, n1, h1⟩ := at0 k1
  have d1 := c0.then (k1.widen (by decide))
  refine Served.probe (i := j + 15) (d := 43) (by omega) ?_ fun t2 k2 => ?_
  · have h := probe base (j + 15) 4#16 19#7 43 (by decide) t1 k1.pc k1.frame.err (w2.keep d1)
      (b := inp.vm) (by rw [h1.input_vm]; decide)
      (by rw [show (BitVec.signExtend 64 19#7 <<< 3 : BitVec 64) = 0x98#64 by decide]; exact h1.input_at)
    dsimp only at h
    rwa [v1, n1] at h
  have k2 := k1.then k2
  obtain ⟨v2, n2, h2⟩ := at0 k2
  have d2 := c0.then (k2.widen (by decide))
  refine Served.probe (i := j + 25) (d := 33) (by omega) ?_ fun t3 k3 => ?_
  · have h := probe base (j + 25) 3#16 17#7 33 (by decide) t2 k2.pc k2.frame.err (w3.keep d2)
      (b := hp.vm) (by rw [h2.heap_vm]; decide)
      (by rw [show (BitVec.signExtend 64 17#7 <<< 3 : BitVec 64) = 0x88#64 by decide]; exact h2.heap_at)
    dsimp only at h
    rwa [v2, n2] at h
  have k3 := k2.then k3
  obtain ⟨v3, n3, h3⟩ := at0 k3
  have d3 := c0.then (k3.widen (by decide))
  refine Served.probe (i := j + 35) (d := 23) (by omega) ?_ fun t4 k4 => ?_
  · have h := probe_rodata ver base (j + 35) 13#7 23 (by decide) t3 k3.pc k3.frame.err
      (fun k hk => (w4.keep d3) k (by simpa [rodataWords, tailWords] using hk))
      (b := ro.vm) h3.rodata_vm
      (by rw [show (BitVec.signExtend 64 13#7 <<< 3 : BitVec 64) = 0x68#64 by decide]; exact h3.rodata_at)
    dsimp only at h
    rwa [v3, n3] at h
  have k4 := k3.then k4
  obtain ⟨v4, n4, h4⟩ := at0 k4
  have d4 := c0.then (k4.widen (by decide))
  have h := table base (j + 45) es tab t4 k4.pc k4.frame.err (w5.keep d4) h4.table_len h4.table_at h4.entries
  dsimp only at h
  rw [v4, n4] at h
  unfold serve
  split at h <;> rename_i hf <;> rw [hf] <;> exact h

#trjitt_verify_axioms table
#trjitt_verify_axioms lookup

end Trjitt.Backend.Arm64SlowMem
