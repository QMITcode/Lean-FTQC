/-
# Level 2: good fault sets

For `C2 = conc C1`: the decoded level-1 insertions `deltaS C1 σ` of insertions `σ`, and their
main support `mainSupp`. `good2`: if the main support has at most one location, the level-2
decoder returns `ans` on every record of the faulty run.

The structural facts it needs are proved generically (`conc_ticks_length`,
`gsteps_target_length`, `keys_in_rows2`, `syn_in_rows2`) or checked by one pass with masks
(`blocksOK`, `targetsOK`: the blocks of measured level-1 qubits are measured at the macro
boundaries, those of unprepared ones are unprepared, and the correction targets are prepared).
-/
import FTQC.Level2.Level1Final
import FTQC.Level2.DetsComp

namespace FTQC

namespace Q

namespace L2

open Finset

/-! ## Masks of prepared qubits -/

section Masks

variable {N : ℕ}

/-- the masks of the prepared qubits before each tick -/
def prepMasks (N : ℕ) : ℕ → List (List (Op N)) → List ℕ
  | m, [] => [m]
  | m, tk :: rest => m :: prepMasks N (m ||| maskOf (prepQ tk)) rest

lemma prepMasks_get (C : Circuit N) : ∀ t ≤ C.ticks.length,
    (prepMasks N 0 C.ticks).getD t 0 = maskOf (C.preppedBefore t) := by
  have key : ∀ (L : List (List (Op N))) (m : ℕ) (pre : List (List (Op N))),
      m = maskOf (((pre.flatten).filter Op.isPrep).flatMap Op.qubits) →
      ∀ t ≤ L.length, (prepMasks N m L).getD t 0 =
        maskOf ((((pre ++ L.take t).flatten).filter Op.isPrep).flatMap Op.qubits) := by
    intro L
    induction L with
    | nil => intro m pre hm t ht; simp at ht; subst ht; simp [prepMasks, hm]
    | cons tk rest ih =>
      intro m pre hm t ht
      cases t with
      | zero => simp [prepMasks, hm]
      | succ t =>
        simp only [prepMasks, List.getD_cons_succ, List.take_succ_cons]
        rw [ih (m ||| maskOf (prepQ tk)) (pre ++ [tk]) (by
          rw [hm, ← maskOf_append]; simp [prepQ, List.flatten_append, List.filter_append,
            List.flatMap_append]) t (by simpa using ht)]
        simp
  intro t ht
  have := key C.ticks 0 [] (by simp [maskOf]) t ht
  simpa [Circuit.preppedBefore] using this

/-- the blocks of measured level-1 qubits are measured, those of unprepared ones unprepared, at
every macro boundary -/
def blocksOK {n1 : ℕ} (C1 : Circuit n1) (C : Circuit N) : Bool :=
  let mm := measMasks N 0 C.ticks
  let pm := prepMasks N 0 C.ticks
  decide (16 * C1.ticks.length ≤ C.ticks.length) &&
  (List.range (C1.ticks.length + 1)).all fun t => (List.finRange n1).all fun q =>
    (!(decide (q ∈ C1.measuredBefore t)) ||
      (List.range 7).all fun i => decide (7 * q.val + i < N) && (mm.getD (16 * t) 0).testBit (7 * q.val + i)) &&
    (decide (q ∈ C1.preppedBefore t) ||
      (List.range 7).all fun i => decide (7 * q.val + i < N) && !(pm.getD (16 * t) 0).testBit (7 * q.val + i))

/-- the correction targets are prepared at their step -/
def targetsOK (C : Circuit N) (gs : List GStep) : Bool :=
  let pm := prepMasks N 0 C.ticks
  gs.all fun s => decide (s.tick + 1 ≤ C.ticks.length) &&
    s.target.all fun Q => decide (Q < N) && (pm.getD (s.tick + 1) 0).testBit Q

lemma fin_ofNat_eq [NeZero N] (a : ℕ) (h : a < N) : (Fin.ofNat N a : Fin N) = ⟨a, h⟩ :=
  Fin.ext (by simp [Nat.mod_eq_of_lt h])

theorem blocksOK_sound [NeZero N] {n1 : ℕ} (C1 : Circuit n1) (C : Circuit N)
    (h : blocksOK C1 C = true) :
    (∀ t ≤ C1.ticks.length, ∀ q : Fin n1, q ∈ C1.measuredBefore t →
      ∀ i < 7, (Fin.ofNat N (7 * q.val + i)) ∈ C.measuredBefore (16 * t)) ∧
    (∀ t ≤ C1.ticks.length, ∀ q : Fin n1, q ∉ C1.preppedBefore t →
      ∀ i < 7, (Fin.ofNat N (7 * q.val + i)) ∉ C.preppedBefore (16 * t)) := by
  unfold blocksOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not] at h
  obtain ⟨hlen, h⟩ := h
  constructor
  · intro t ht q hq i hi
    obtain ⟨h1, _⟩ := h t (by omega) q
    rcases h1 with h1 | h1
    · exact absurd hq h1
    · obtain ⟨hlt, hb⟩ := h1 i hi
      rw [measMasks_get C _ (by omega)] at hb
      rw [fin_ofNat_eq _ hlt]
      exact mem_of_testBit_maskOf hb
  · intro t ht q hq i hi hmem
    obtain ⟨_, h2⟩ := h t (by omega) q
    rcases h2 with h2 | h2
    · exact hq h2
    · obtain ⟨hlt, hb⟩ := h2 i hi
      rw [prepMasks_get C _ (by omega)] at hb
      rw [fin_ofNat_eq _ hlt] at hmem
      have := testBit_maskOf_of_mem hmem
      simp only at this
      rw [this] at hb
      exact Bool.noConfusion hb

theorem targetsOK_sound (C : Circuit N) (gs : List GStep) (h : targetsOK C gs = true) :
    ∀ s ∈ gs, ∀ Q ∈ s.target, ∀ hQ : Q < N, (⟨Q, hQ⟩ : Fin N) ∈ C.preppedBefore (s.tick + 1) := by
  intro s hs Q hQ hQN
  unfold targetsOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h s hs
  obtain ⟨_, hb⟩ := h2 Q hQ
  rw [prepMasks_get C _ h1] at hb
  exact mem_of_testBit_maskOf (q := ⟨Q, hQN⟩) hb

end Masks

/-! ## Structure of the concatenated circuit -/

section Struct

variable {n1 : ℕ} (C1 : Circuit n1) [NeZero (concN C1)]

theorem conc_ticks_length : (conc C1).ticks.length = 16 * C1.ticks.length := by
  have h1 : ∀ (L : List (List Inst)), (L.flatMap (macroTicks (N := concN C1))).length = 16 * L.length := by
    intro L
    induction L with
    | nil => rfl
    | cons I L ih => simp [List.flatMap_cons, ih, macroTicks]; ring
  simp only [conc]
  rw [h1, macroInsts_eq, List.length_map, macroLocs_length]
  simp [macroList]

lemma mem_gsteps (s : GStep) (hs : s ∈ gsteps C1) : ∃ G ∈ MLs C1, ∃ p ∈ G, ∃ s0 ∈ (ltypeOf p.1).steps,
    s.keys = s0.keys.map (fun i => ((ltypeOf p.1).rows.getD i []).map fun x => (mapOf p).getD x 0) ∧
    s.target = (List.range 7).map fun i => (mapOf p).getD (s0.target + i) 0 := by
  simp only [gsteps, List.mem_flatMap, List.mem_map] at hs
  obtain ⟨⟨insts, k⟩, hk, I, hI, s0, hs0, rfl⟩ := hs
  have hmem : insts ∈ (macroInsts n1 0 (macroList C1)).1 :=
    List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hk)
  rw [macroInsts_eq, List.mem_map] at hmem
  obtain ⟨G, hG, rfl⟩ := hmem
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hI
  exact ⟨G, hG, p, hp, s0, hs0, rfl, rfl⟩

theorem gsteps_target_length : ∀ s ∈ gsteps C1, s.target.length = 7 := by
  intro s hs
  obtain ⟨_, _, p, _, s0, _, _, ht⟩ := mem_gsteps C1 s hs
  rw [ht]; simp

lemma LT_keys (o : Op n1) : ∀ s ∈ (ltypeOf o).steps, ∀ i ∈ s.keys, i < (ltypeOf o).rows.length := by
  have key : ∀ L : LType, (L.steps.all fun s => s.keys.all (· < L.rows.length)) = true →
      ∀ s ∈ L.steps, ∀ i ∈ s.keys, i < L.rows.length := fun L h s hs i hi =>
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h s hs) i hi)
  cases o
  · exact key LT_pz (by decide)
  · exact key LT_px (by decide)
  · exact key LT_cx (by decide)
  · exact key LT_id (by decide)
  · exact key LT_mz (by decide)
  · exact key LT_mx (by decide)

lemma mem_allInsts (G : List (Op n1 × ℕ)) (hG : G ∈ MLs C1) (p : Op n1 × ℕ) (hp : p ∈ G) :
    instOf n1 p ∈ allInsts C1 := by
  simp only [allInsts, macroInsts_eq, List.mem_flatten, List.mem_map]
  exact ⟨_, ⟨G, hG, rfl⟩, List.mem_map_of_mem hp⟩

lemma placed_in_rows2 (rows1 : List ℕ) (G : List (Op n1 × ℕ)) (hG : G ∈ MLs C1) (p : Op n1 × ℕ)
    (hp : p ∈ G) (r : List ℕ) (hr : r ∈ (ltypeOf p.1).rows) :
    r.map (fun x => (mapOf p).getD x 0) ∈ rows2 C1 rows1 := by
  simp only [rows2, List.mem_append, List.mem_flatMap, List.mem_map]
  exact Or.inl ⟨instOf n1 p, mem_allInsts C1 G hG p hp, r, hr, rfl⟩

theorem keys_in_rows2 (rows1 : List ℕ) : ∀ s ∈ gsteps C1, ∀ w ∈ s.keys, w ∈ rows2 C1 rows1 := by
  intro s hs w hw
  obtain ⟨G, hG, p, hp, s0, hs0, hk, _⟩ := mem_gsteps C1 s hs
  rw [hk, List.mem_map] at hw
  obtain ⟨i, hi, rfl⟩ := hw
  have hil := LT_keys p.1 s0 hs0 i hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some]
  exact placed_in_rows2 C1 rows1 G hG p hp _ (List.getElem_mem _)

variable [NeZero n1]

theorem syn_in_rows2 (hV1 : C1.Valid) (rows1 : List ℕ) (q : ℕ) (hq : q < n1) :
    ∀ hh ∈ hrows, synRow hh q ∈ rows2 C1 rows1 := by
  -- the measurement of level-1 qubit `q`
  have hmq : (⟨q, hq⟩ : Fin n1) ∈ (C1.ticks.flatten.filter Op.isMeas).flatMap Op.qubits :=
    hV1.2.2.1.symm.subset (List.mem_finRange _)
  obtain ⟨op, hop, hqo⟩ := List.mem_flatMap.mp hmq
  obtain ⟨hopf, hom⟩ := List.mem_filter.mp hop
  obtain ⟨tk, htk, hotk⟩ := List.mem_flatten.mp hopf
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem htk
  have hseg : op ∈ seg C1 t := by
    unfold seg; rw [tickOps_get C1 t ht]; exact List.mem_append_left _ hotk
  obtain ⟨e, he⟩ := mem_G C1 t ht op hseg
  have hG : (MLs C1)[t]'(by rw [MLs_length]; exact ht) ∈ MLs C1 := List.getElem_mem _
  intro hh hhh
  have key : ∀ (L : LType), L.rows = [[0, 1, 2, 3], [1, 2, 4, 5], [2, 3, 5, 6]] →
      synRow hh q ∈ L.rows.map (fun r => r.map fun x => (dataMap q).getD x 0) := by
    intro L hL
    rw [hL]
    simp only [hrows, List.mem_cons, List.not_mem_nil, or_false] at hhh
    have hd : ∀ x < 7, (dataMap q).getD x 0 = 7 * q + x := fun x hx => by
      rw [dataMap, gd_mr, if_pos hx]
    rcases hhh with rfl | rfl | rfl
    · rw [synRow, show ((List.range 7).filter fun i => Nat.testBit 15 i) = [0, 1, 2, 3] by decide]
      refine List.mem_map.mpr ⟨[0, 1, 2, 3], by simp, ?_⟩
      simp only [List.map_cons, List.map_nil, hd 0 (by norm_num), hd 1 (by norm_num),
        hd 2 (by norm_num), hd 3 (by norm_num), hd 4 (by norm_num), hd 5 (by norm_num),
        hd 6 (by norm_num)]
    · rw [synRow, show ((List.range 7).filter fun i => Nat.testBit 54 i) = [1, 2, 4, 5] by decide]
      refine List.mem_map.mpr ⟨[1, 2, 4, 5], by simp, ?_⟩
      simp only [List.map_cons, List.map_nil, hd 0 (by norm_num), hd 1 (by norm_num),
        hd 2 (by norm_num), hd 3 (by norm_num), hd 4 (by norm_num), hd 5 (by norm_num),
        hd 6 (by norm_num)]
    · rw [synRow, show ((List.range 7).filter fun i => Nat.testBit 108 i) = [2, 3, 5, 6] by decide]
      refine List.mem_map.mpr ⟨[2, 3, 5, 6], by simp, ?_⟩
      simp only [List.map_cons, List.map_nil, hd 0 (by norm_num), hd 1 (by norm_num),
        hd 2 (by norm_num), hd 3 (by norm_num), hd 4 (by norm_num), hd 5 (by norm_num),
        hd 6 (by norm_num)]
  cases op with
  | measZ q' =>
    simp only [Op.qubits, List.mem_singleton] at hqo
    subst hqo
    have := placed_in_rows2 C1 rows1 _ hG _ he
    obtain ⟨r, hr, hre⟩ := List.mem_map.mp (key LT_mz rfl)
    rw [← hre]; exact this r hr
  | measX q' =>
    simp only [Op.qubits, List.mem_singleton] at hqo
    subst hqo
    have := placed_in_rows2 C1 rows1 _ hG _ he
    obtain ⟨r, hr, hre⟩ := List.mem_map.mp (key LT_mx rfl)
    rw [← hre]; exact this r hr
  | _ => simp [Op.isMeas] at hom

end Struct

/-! ## Good fault sets -/

section Good

variable {n1 : ℕ} [NeZero n1] (C1 : Circuit n1) [NeZero (concN C1)]

/-- the decoded level-1 insertions of level-2 insertions `σ` -/
noncomputable def deltaS (σ : ℕ → Pat (concN C1) × Pat (concN C1)) : ℕ → Pat n1 × Pat n1 :=
  deltaOf C1 (cutK n1 (Kproc (conc C1) (gsteps C1) (insT (conc C1) σ)))

/-- the main parts of the decoded insertions sit on at most one level-1 location -/
def MainOne (σ : ℕ → Pat (concN C1) × Pat (concN C1)) : Prop :=
  ∀ k k' (hk : k < C1.locs.length) (hk' : k' < C1.locs.length),
    mainPart (C1.locs.get ⟨k, hk⟩) (deltaS C1 σ k) ≠ 0 →
      mainPart (C1.locs.get ⟨k', hk'⟩) (deltaS C1 σ k') ≠ 0 → k = k'

omit [NeZero (concN C1)] in
lemma deltaOf_beyond (cut : ℕ → Pat n1 × Pat n1) (k : ℕ) (hk : C1.locs.length ≤ k) :
    deltaOf C1 cut k = 0 := by
  unfold deltaOf
  refine Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun i hi => ?_
  rw [if_neg]
  intro he
  have htl := Finset.mem_range.mp ht
  have hil := Finset.mem_range.mp hi
  have e : C1.locs.length = segOff C1 C1.ticks.length := by rw [locs_eq_segs, segsLen]
  have := segOff_mono C1 (show t + 1 ≤ C1.ticks.length by omega)
  simp only [segOff] at this
  omega

/-- **Good fault sets.** If the main parts of the decoded insertions sit on at most one
level-1 location, the level-2 decoder returns `ans` on every record of the faulty run. -/
theorem good2 (hV1 : C1.Valid) (hC1 : CXOk C1) (hPF1 : PrepFirst (opsOf C1))
    (hV2 : (conc C1).Valid) (hDJ : ∀ G ∈ MLs C1, DJ (N := concN C1) G)
    (hPF : PrepFirst (opsOf (conc C1))) (hML : MeasLast (opsOf (conc C1)))
    (hC2 : CXOk (conc C1)) (rows1 : List ℕ)
    (hdet1 : ∀ w ∈ rows1, ∃ z1 : Pat n1, propPat (opsOf C1) (0, z1) = (0, toPat n1 w))
    (hrows1 : ∀ w ∈ rows1, ∀ q, w.testBit q = true → q < n1)
    (G1 : ℕ → ℕ) (ans : ℕ) (hs1 : (chkF n1 rows1 G1 ans C1.locs).1 = true) (h01 : G1 0 = ans)
    (htriv : trivOK n1 C1.locs rows1 = true)
    (hst : stepsOK (conc C1) (gsteps C1) = true) (hbl : blocksOK C1 (conc C1) = true)
    (htg : targetsOK (conc C1) (gsteps C1) = true)
    (σ : ℕ → Pat (concN C1) × Pat (concN C1)) (hσ : SuppLocs (conc C1) σ) (hm : MainOne C1 σ)
    (r : Pat (concN C1)) (hr : prun (conc C1) σ init0 (conc C1).locs.length r () ≠ 0) :
    D2 (conc C1) (gsteps C1) n1 rows1 G1 (rows2 C1 rows1) r = ans := by
  have hn : 7 * n1 ≤ concN C1 := by unfold concN; omega
  obtain ⟨HM, HP⟩ := blocksOK_sound C1 (conc C1) hbl
  rw [dec2_eq (conc C1) hV2 hC2 (gsteps C1) n1 hn rows1 G1 (rows2 C1 rows1)
    (fun w hw r hr => conc_detector C1 hV1 hPF1 hDJ hPF hML hC2 rows1 hdet1 w hw (fun _ => 1) r () hr)
    hst (keys_in_rows2 C1 rows1)
    (fun w1 hw1 => by simp only [rows2, List.mem_append, List.mem_map]; exact Or.inr ⟨w1, hw1, rfl⟩)
    (fun w1 hw1 q hq hh hhh => syn_in_rows2 C1 hV1 rows1 q (hrows1 w1 hw1 q hq) hh hhh)
    σ hσ r hr]
  rw [cut_frame (conc C1) hV2 C1 hV1 (gsteps C1) σ (suppSeg_of _ hV2 σ hσ) (gsteps_target_length C1)
    hst (conc_ticks_length C1) HM HP (targetsOK_sound _ _ htg)]
  exact level1_good C1 hC1 rows1 G1 ans hs1 h01 htriv _ (deltaOf_supp C1 _)
    (deltaOf_beyond C1 _) hm

/-- the level-2 decoder -/
noncomputable def dec2 (rows1 : List ℕ) (G1 : ℕ → ℕ) : Pat (concN C1) → ℕ :=
  D2 (conc C1) (gsteps C1) n1 rows1 G1 (rows2 C1 rows1)

open Classical in
/-- **the bad fault sets**: some insertion on them puts main parts on two level-1 locations -/
noncomputable def Bad2 : Finset (Finset (Loc (conc C1))) :=
  univ.filter fun F => ∃ σ, Allowed (conc C1) F σ ∧ ¬ MainOne C1 σ

/-- **The failure probability is at most that of the bad fault sets.** -/
theorem fail2_le (hV1 : C1.Valid) (hC1 : CXOk C1) (hPF1 : PrepFirst (opsOf C1))
    (hV2 : (conc C1).Valid) (hDJ : ∀ G ∈ MLs C1, DJ (N := concN C1) G)
    (hPF : PrepFirst (opsOf (conc C1))) (hML : MeasLast (opsOf (conc C1)))
    (hC2 : CXOk (conc C1)) (rows1 : List ℕ)
    (hdet1 : ∀ w ∈ rows1, ∃ z1 : Pat n1, propPat (opsOf C1) (0, z1) = (0, toPat n1 w))
    (hrows1 : ∀ w ∈ rows1, ∀ q, w.testBit q = true → q < n1)
    (G1 : ℕ → ℕ) (ans : ℕ) (hs1 : (chkF n1 rows1 G1 ans C1.locs).1 = true) (h01 : G1 0 = ans)
    (htriv : trivOK n1 C1.locs rows1 = true)
    (hst : stepsOK (conc C1) (gsteps C1) = true) (hbl : blocksOK C1 (conc C1) = true)
    (htg : targetsOK (conc C1) (gsteps C1) = true)
    {E : Type} [Fintype E] [DecidableEq E] (P : Finset (Loc (conc C1)) → ℝ) (hP : ∀ F, 0 ≤ P F)
    (adv : Adversary (conc C1) E) (hadv : adv.Valid) (env0 : Finset (Loc (conc C1)) → E → ℂ)
    (henv : EnvNormalized env0) :
    failProb (conc C1) P adv env0 (dec2 C1 rows1 G1) ans ≤ CoverAlgebra.Pr P (Bad2 C1) := by
  refine failProb_le (conc C1) hC2 (dec2 C1 rows1 G1) ans (Bad2 C1) (fun F hF σ hσ r hr => ?_)
    P hP adv hadv env0 henv
  have hm : MainOne C1 σ := by
    by_contra hc
    exact hF (by simp only [Bad2, mem_filter, mem_univ, true_and]; exact ⟨σ, hσ, hc⟩)
  exact good2 C1 hV1 hC1 hPF1 hV2 hDJ hPF hML hC2 rows1 hdet1 hrows1 G1 ans hs1 h01 htriv hst
    hbl htg σ (fun k hk => ⟨(hσ k).2.2 hk |>.1, (hσ k).2.2 hk |>.2⟩) hm r hr

end Good

end L2

end Q

end FTQC
