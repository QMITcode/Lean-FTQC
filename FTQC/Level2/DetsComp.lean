/-
# Level 2: the detectors of a concatenated circuit, compositionally

**Claim** (`claim`). After `k` macro steps of `conc C1`:
* the encoded image `encP P` of every level-1 pattern `P` reachable after `k` level-1 ticks is
  reachable;
* every Steane stabilizer generator of a block live after `k` ticks is reachable.

Step: a pattern at the end of macro step `k` is the propagation, location by location, of the
certificate inputs (`macro_step`, `enc_decomp`); the inputs are the encoded preimage (reachable
by the first part), input-block generators (second part) and Z on fresh qubits (`reach_fresh`).

Then every detector row of `conc C1` is a reachable Z-type pattern at the end (`row_reach`,
`enc_row_reach`), and so a detector (`detector_of_prop`).
-/
import FTQC.Level2.Level1Loc

namespace FTQC

namespace Q

namespace L2

open Finset Classical

/-! ## The kernel-checked facts of a type, as statements -/

section Facts

variable {n1 : ℕ}

lemma ok_parts (o : Op n1) : (ltypeOf o).certs.all (certOK (ltypeOf o)) = true ∧
    logOK (ltypeOf o) = true ∧ stabOK (ltypeOf o) = true ∧ rowCovOK (ltypeOf o) = true ∧
    rowsOK (ltypeOf o) = true ∧ freshOK (ltypeOf o) = true := by
  have h := ltypeOf_ok o
  simp only [LType.ok, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.1.1.1.1.1.2, h.1.1.1.1.1.1.2⟩

lemma certOK_sound (L : LType) (c : LCert) (h : certOK L c = true) :
    mprop L.tpl.flatten (certIn L.blk L.inb c) = (c.tx, c.tz) ∧ c.f &&& L.fresh = c.f ∧
      ∀ g ∈ c.gens, g < 6 * L.inb.length := by
  simp only [certOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

lemma logOK_sound (L : LType) (h : logOK L = true) (bx bz : ℕ) (hx : bx < 2 ^ L.nq)
    (hz : bz < 2 ^ L.nq) (hkx : (L.kinds &&& 2 != 0 || bx == 0) = true)
    (hkz : (L.kinds &&& 1 != 0 || bz == 0) = true) :
    ∃ c ∈ L.certs, c.tx = encN L.blk bx ∧ c.tz = encN L.blk bz ∧ (c.ax, c.az) = mprop L.l1 (bx, bz) := by
  unfold logOK at h
  have h1 := List.all_eq_true.mp h bx (List.mem_range.mpr hx)
  have h2 := List.all_eq_true.mp h1 bz (List.mem_range.mpr hz)
  rw [Bool.or_eq_true] at h2
  rcases h2 with h3 | h3
  · rw [hkx, hkz] at h3; simp at h3
  · obtain ⟨c, hc, hc'⟩ := List.any_eq_true.mp h3
    simp only [Bool.and_eq_true, beq_iff_eq] at hc'
    exact ⟨c, hc, hc'.1.1, hc'.1.2, hc'.2⟩

lemma stabOK_sound (L : LType) (h : stabOK L = true) (off : ℕ) (hoff : off ∈ L.outb) (g : ℕ)
    (hg : g < 6) : ∃ c ∈ L.certs, (c.tx, c.tz) = genN [off] g ∧ c.ax = 0 ∧ c.az = 0 := by
  simp only [stabOK, List.all_eq_true, List.mem_range, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq] at h
  obtain ⟨c, hc, ⟨h1, h2⟩, h3⟩ := h off hoff g hg
  exact ⟨c, hc, h1, h2, h3⟩

lemma rowCovOK_sound (L : LType) (h : rowCovOK L = true) (r : List ℕ) (hr : r ∈ L.rows) :
    ∃ c ∈ L.certs, c.tx = 0 ∧ c.tz = rowMask r ∧ c.ax = 0 ∧ c.az = 0 := by
  simp only [rowCovOK, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨c, hc, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := h r hr
  exact ⟨c, hc, h1, h2, h3, h4⟩

lemma rowsOK_sound (L : LType) (h : rowsOK L = true) (r : List ℕ) (hr : r ∈ L.rows) :
    ∀ i ∈ r, i < L.m ∧ ∃ x ∈ L.tpl.flatten, x = .mZ i ∨ x = .mX i := by
  simp only [rowsOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    Bool.or_eq_true, beq_iff_eq] at h
  intro i hi
  obtain ⟨_, h2⟩ := h r hr
  obtain ⟨h3, x, hx, h4⟩ := h2 i hi
  exact ⟨h3, x, hx, h4⟩

lemma inb_eq (o : Op n1) (h : o.isPrep = false) : (ltypeOf o).inb = (ltypeOf o).blk := by
  cases o <;> first | rfl | simp [Op.isPrep] at h

lemma inb_prep (o : Op n1) (h : o.isPrep = true) : (ltypeOf o).inb = [] := by
  cases o <;> first | rfl | simp [Op.isPrep] at h

lemma outb_eq (o : Op n1) (h : o.isMeas = false) : (ltypeOf o).outb = (ltypeOf o).blk := by
  cases o <;> first | rfl | simp [Op.isMeas] at h

lemma kinds_eq (o : Op n1) : (ltypeOf o).kinds = 3 ∨ (∃ q, o = .prepZ q ∧ (ltypeOf o).kinds = 1) ∨
    (∃ q, o = .prepX q ∧ (ltypeOf o).kinds = 2) := by
  cases o
  · exact Or.inr (Or.inl ⟨_, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨_, rfl, rfl⟩)
  all_goals exact Or.inl rfl

end Facts

/-! ## Placed certificate inputs -/

section Placed

variable {n1 : ℕ} {N : ℕ} [NeZero N]

lemma mPP_xor (m a b c d : ℕ) : mPP m (a ^^^ b, c ^^^ d) = mPP m (a, c) + mPP m (b, d) := by
  simp only [mPP, toPat_xor]; rfl

lemma placeP_list_sum (mp : List ℕ) (m : ℕ) (l : List (Pat m × Pat m)) :
    (placeP (N := N) mp m l.sum) = (l.map (placeP mp m)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.sum_cons, placeP_add, ih, List.map_cons, List.sum_cons]

lemma mPP_gensN (m : ℕ) (inb gs : List ℕ) :
    mPP m (gensN inb gs) = (gs.map fun g => mPP m (genN inb g)).sum := by
  have key : ∀ (acc : ℕ × ℕ) (gs : List ℕ),
      mPP m (gs.foldl (fun acc g => (acc.1 ^^^ (genN inb g).1, acc.2 ^^^ (genN inb g).2)) acc) =
        mPP m acc + (gs.map fun g => mPP m (genN inb g)).sum := by
    intro acc gs
    induction gs generalizing acc with
    | nil => simp
    | cons g gs ih =>
      rw [List.foldl_cons, ih, mPP_xor, List.map_cons, List.sum_cons, add_assoc]
  rw [gensN, key]
  simp [mPP, toPat_zero]

lemma certIn_split (L : LType) (c : LCert) :
    mPP L.m (certIn L.blk L.inb c) = mPP L.m (encN L.blk c.ax, encN L.blk c.az) +
      (c.gens.map fun g => mPP L.m (genN L.inb g)).sum + mPP L.m (0, c.f) := by
  simp only [certIn]
  conv_lhs => rw [show encN L.blk c.ax ^^^ (gensN L.inb c.gens).1 =
    (encN L.blk c.ax ^^^ (gensN L.inb c.gens).1) ^^^ 0 from (Nat.xor_zero _).symm]
  rw [mPP_xor, mPP_xor, show ((gensN L.inb c.gens).1, (gensN L.inb c.gens).2) =
    gensN L.inb c.gens from rfl, mPP_gensN]

lemma blk_in_img (G : List (Op n1 × ℕ)) (hG : DJ (N := N) G) (p : Op n1 × ℕ) (hp : p ∈ G)
    (q : Fin n1) (hq : q ∈ p.1.qubits) (Q : Fin N) (hQ : Q.val / 7 = q.val) : Q ∈ imgOf p := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
  have hi : 7 * j + Q.val % 7 < (ltypeOf p.1).m := by
    have := nq_le p.1; rw [nq_eq] at this; omega
  refine mem_imgOf G hG p hp Q (7 * j + Q.val % 7) hi ?_
  rw [mapOf, layout_data p.2 p.1 _ (by rw [nq_eq]; omega)]
  rw [show (7 * j + Q.val % 7) / 7 = j by omega, qubits_val_lt _ _ hj]
  omega

end Placed

instance : Inhabited LCert := ⟨⟨0, 0, 0, 0, [], 0⟩⟩

/-! ## The induction -/

section Induction

variable {n1 : ℕ} [NeZero n1] (C1 : Circuit n1) [NeZero (concN C1)]

/-- the claim after `k` steps -/
def Good (k : ℕ) : Prop :=
  (∀ P, Reach1 C1 k P → Reach C1 k (encP n1 P)) ∧
    (∀ q, live1 C1 k q → ∀ g < 6, Reach C1 k (stabG q g))

lemma MLs_length : (MLs C1).length = C1.ticks.length := by
  show (macroLocs n1 0 (macroList C1)).length = _
  rw [macroLocs_length]; simp [macroList]

lemma MLs_fst (k : ℕ) (hk : k < C1.ticks.length) :
    ((MLs C1)[k]'(by rw [MLs_length]; exact hk)).map Prod.fst = seg C1 k := by
  have := macroLocs_fst 0 (macroList C1) k (by simp [macroList, hk])
  rw [macroList_get C1 k hk] at this
  exact this

lemma mem_G (k : ℕ) (hk : k < C1.ticks.length) (o : Op n1) (ho : o ∈ seg C1 k) :
    ∃ e, (o, e) ∈ (MLs C1)[k]'(by rw [MLs_length]; exact hk) := by
  rw [← MLs_fst C1 k hk, List.mem_map] at ho
  obtain ⟨⟨o', e⟩, he, rfl⟩ := ho
  exact ⟨e, he⟩

lemma fst_mem_seg (k : ℕ) (hk : k < C1.ticks.length) (p : Op n1 × ℕ)
    (hp : p ∈ (MLs C1)[k]'(by rw [MLs_length]; exact hk)) : p.1 ∈ seg C1 k := by
  rw [← MLs_fst C1 k hk]; exact List.mem_map_of_mem hp

lemma qubits_nodup (hV : C1.Valid) (k : ℕ) (hk : k < C1.ticks.length) (o : Op n1)
    (ho : o ∈ seg C1 k) : (o.qubits.map Fin.val).Nodup := by
  have hnd := seg_nodup C1 hV k hk
  have : o.qubits.Nodup := (List.nodup_flatMap.mp hnd).1 o ho
  exact this.map Fin.val_injective

/-- the inputs of a certificate are reachable -/
lemma reach_input (hV : C1.Valid) (hPF : PrepFirst (opsOf (conc C1))) (k : ℕ)
    (hk : k < C1.ticks.length) (hG : DJ (N := concN C1) ((MLs C1)[k]'(by rw [MLs_length]; exact hk)))
    (IH : Good C1 k) (p : Op n1 × ℕ) (hp : p ∈ (MLs C1)[k]'(by rw [MLs_length]; exact hk))
    (c : LCert) (hc : certOK (ltypeOf p.1) c = true) :
    Reach C1 k (placeP (mapOf p) (ltypeOf p.1).m
      ((c.gens.map fun g => mPP (ltypeOf p.1).m (genN (ltypeOf p.1).inb g)).sum +
        mPP (ltypeOf p.1).m (0, c.f))) := by
  have hkM : k < (MLs C1).length := by rw [MLs_length]; exact hk
  obtain ⟨_, hf, hgs⟩ := certOK_sound _ c hc
  rw [placeP_add, placeP_list_sum, List.map_map]
  refine reach_add C1 k _ _ (reach_sum C1 k _ fun x hx => ?_) ?_
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
    have hgl := hgs g hg
    have hpo := fst_mem_seg C1 k hk p hp
    cases hpr : p.1.isPrep
    · rw [inb_eq _ hpr] at hgl ⊢
      have hgl' : g < 6 * p.1.qubits.length := by
        rw [blk_eq, List.length_map, List.length_range, nq_eq] at hgl
        exact hgl
      simp only [Function.comp]
      rw [placed_gen _ hG p hp (qubits_nodup C1 hV k hk _ hpo) g hgl']
      exact IH.2 _ (live_in C1 hV k hk _ hpo hpr _ (List.getElem_mem _)) _ (Nat.mod_lt _ (by norm_num))
    · rw [inb_prep _ hpr] at hgl; simp at hgl
  · refine reach_fresh C1 hPF k hkM p hp c.f fun i _ hi => ?_
    have := congrArg (fun x => x.testBit i) hf
    simp only [Nat.testBit_and, hi, Bool.true_and] at this
    exact this

lemma bitsOf_congr (qs : List (Fin n1)) (x y : Pat n1) (h : ∀ q ∈ qs, x q = y q) :
    bitsOf qs x = bitsOf qs y := by
  unfold bitsOf
  congr 1
  exact List.map_congr_left fun q hq => by rw [h q hq]

lemma bitsOf_zero (q : Fin n1) (x : Pat n1) (h : x q = 0) : bitsOf [q] x = 0 := by
  simp [bitsOf, h]

/-- **Step: encoded patterns.** -/
lemma step_enc (hV : C1.Valid) (hPF1 : PrepFirst (opsOf C1)) (hPF : PrepFirst (opsOf (conc C1)))
    (k : ℕ) (hk : k < C1.ticks.length)
    (hG : DJ (N := concN C1) ((MLs C1)[k]'(by rw [MLs_length]; exact hk)))
    (IH : Good C1 k) (P : Pat n1 × Pat n1) (hP : Reach1 C1 (k + 1) P) :
    Reach C1 (k + 1) (encP n1 P) := by
  have hkM : k < (MLs C1).length := by rw [MLs_length]; exact hk
  set G := (MLs C1)[k]'hkM with hGdef
  obtain ⟨z, rfl⟩ := hP
  set P' := propPat (ops1B C1 k) (0, z) with hP'def
  have hPP : propPat (ops1B C1 (k + 1)) (0, z) = propPat (seg C1 k) P' := by
    rw [ops1B_succ C1 k hk, propPat, List.foldl_append, propPat_seg, tickOps_get C1 k hk]; rfl
  rw [hPP]
  set P := propPat (seg C1 k) P' with hPdef
  -- the level-1 relation on each location
  have hloc : ∀ p ∈ G, bits2 p.1 P = mprop (ltypeOf p.1).l1 (bits2 p.1 P') := by
    intro p hp
    have hpo := fst_mem_seg C1 k hk p hp
    have e : bits2 p.1 P = bits2 p.1 (p.1.fwd P') := by
      simp only [bits2]
      refine Prod.ext (bitsOf_congr _ _ _ fun q hq => ?_) (bitsOf_congr _ _ _ fun q hq => ?_)
      · exact (seg_local C1 hV k hk _ hpo P' q hq).1
      · exact (seg_local C1 hV k hk _ hpo P' q hq).2
    rw [e, loc_bits _ (fun c t hct => by
      have := qubits_nodup C1 hV k hk _ hpo
      rw [hct] at this; simp [Op.qubits] at this; exact fun h => this (congrArg Fin.val h)) P']
  -- the certificates
  have hc : ∀ p ∈ G, ∃ c ∈ (ltypeOf p.1).certs, c.tx = encN (ltypeOf p.1).blk (bits2 p.1 P).1 ∧
      c.tz = encN (ltypeOf p.1).blk (bits2 p.1 P).2 ∧
      (c.ax, c.az) = mprop (ltypeOf p.1).l1 (bits2 p.1 P) := by
    intro p hp
    have hpo := fst_mem_seg C1 k hk p hp
    have hlt : ∀ x : Pat n1, bitsOf p.1.qubits x < 2 ^ (ltypeOf p.1).nq := fun x => by
      rw [nq_eq]; exact bitsOf_lt _ _
    refine logOK_sound _ (ok_parts p.1).2.1 _ _ (hlt _) (hlt _) ?_ ?_
    · rcases kinds_eq p.1 with h | ⟨q, hq, h⟩ | ⟨q, hq, h⟩ <;> rw [h]
      · simp
      · have hin : Op.prepZ q ∈ C1.ticks[k] := by
          have := hpo; rw [hq] at this; unfold seg at this
          rcases List.mem_append.mp this with h' | h'
          · rwa [tickOps_get C1 k hk] at h'
          · simp [Circuit.idles] at h'
        have h0 := (prep_kind C1 hPF1 k hk z hV q).1 hin
        simp only [bits2, hq, Op.qubits]
        rw [bitsOf_zero q _ h0]; decide
      · simp
    · rcases kinds_eq p.1 with h | ⟨q, hq, h⟩ | ⟨q, hq, h⟩ <;> rw [h]
      · simp
      · simp
      · have hin : Op.prepX q ∈ C1.ticks[k] := by
          have := hpo; rw [hq] at this; unfold seg at this
          rcases List.mem_append.mp this with h' | h'
          · rwa [tickOps_get C1 k hk] at h'
          · simp [Circuit.idles] at h'
        have h0 := (prep_kind C1 hPF1 k hk z hV q).2 hin
        simp only [bits2, hq, Op.qubits]
        rw [bitsOf_zero q _ h0]; decide
  choose! cf hcf using hc
  -- the preimage of each certificate is the encoded level-1 preimage
  have hpre : ∀ p ∈ G, (cf p).ax = (bits2 p.1 P').1 ∧ (cf p).az = (bits2 p.1 P').2 := by
    intro p hp
    obtain ⟨_, _, _, h4⟩ := hcf p hp
    rw [hloc p hp] at h4
    have hlt : ∀ x : Pat n1, bitsOf p.1.qubits x < 2 ^ (ltypeOf p.1).nq := fun x => by
      rw [nq_eq]; exact bitsOf_lt _ _
    obtain ⟨_, _, inv⟩ := l1OK_sound _ (ok_l1 p.1) _ _ (hlt P'.1) (hlt P'.2)
    have := h4.trans inv
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  -- the input of the step
  let u : Pat (concN C1) × Pat (concN C1) :=
    (G.map fun p => placeP (mapOf p) (ltypeOf p.1).m (mPP (ltypeOf p.1).m
      (certIn (ltypeOf p.1).blk (ltypeOf p.1).inb (cf p)))).sum + restG G P'
  -- the rest is unchanged by the level-1 tick
  have hrest : (restG G P' : Pat (concN C1) × Pat (concN C1)) = restG G P := by
    refine Prod.ext ?_ ?_ <;> funext Q <;> simp only [restG] <;> split_ifs with hQ
    all_goals first | rfl | skip
    all_goals
      simp only [encP]
      split_ifs with hlt
      · have hav : ∀ o ∈ seg C1 k, (⟨Q.val / 7, hlt⟩ : Fin n1) ∉ o.qubits := by
          intro o ho hqo
          obtain ⟨e, he⟩ := mem_G C1 k hk o ho
          exact hQ ⟨(o, e), he, blk_in_img G hG (o, e) he _ hqo Q rfl⟩
        have := seg_avoid C1 k P' _ hav
        first | exact this.1.symm | exact this.2.symm
      · rfl
  have h1 : propPat (Mf G) u = encP n1 P := by
    rw [macro_step G hG _ _ (fun Q hQ => restG_supp G P' Q hQ), hrest, enc_decomp G hG P]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    obtain ⟨_, h2, h3, _⟩ := hcf p hp
    rw [(certOK_sound _ _ (List.all_eq_true.mp (ok_parts p.1).1 _ (hcf p hp).1)).1, h2, h3]
    rfl
  have h2 : Reach C1 k u := by
    have hsplit : u = encP n1 P' + (G.map fun p => placeP (mapOf p) (ltypeOf p.1).m
        (((cf p).gens.map fun g => mPP (ltypeOf p.1).m (genN (ltypeOf p.1).inb g)).sum +
          mPP (ltypeOf p.1).m (0, (cf p).f))).sum := by
      simp only [u]
      rw [enc_decomp G hG P']
      have : ∀ p ∈ G, placeP (N := concN C1) (mapOf p) (ltypeOf p.1).m (mPP (ltypeOf p.1).m
          (certIn (ltypeOf p.1).blk (ltypeOf p.1).inb (cf p))) = encLoc p P' +
          placeP (mapOf p) (ltypeOf p.1).m
            (((cf p).gens.map fun g => mPP (ltypeOf p.1).m (genN (ltypeOf p.1).inb g)).sum +
              mPP (ltypeOf p.1).m (0, (cf p).f)) := by
        intro p hp
        rw [certIn_split, add_assoc, placeP_add, (hpre p hp).1, (hpre p hp).2]
        rfl
      rw [List.map_congr_left this, List.sum_map_add]
      abel
    rw [hsplit]
    refine reach_add C1 k _ _ (IH.1 P' ⟨z, rfl⟩) (reach_sum C1 k _ fun x hx => ?_)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact reach_input C1 hV hPF k hk hG IH p hp (cf p)
      (List.all_eq_true.mp (ok_parts p.1).1 _ (hcf p hp).1)
  rw [← h1]
  exact reach_step C1 k hkM u h2

end Induction

end L2

end Q

end FTQC
