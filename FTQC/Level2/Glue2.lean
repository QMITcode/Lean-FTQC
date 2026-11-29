/-
# Level 2: the decoded insertion of a location is `mdelta`

`delta_local`: for the level-1 location `(seg C1 t)[i]` with located instance `p` in macro step
`t`, the decoded level-1 insertion `deltaOf C1 (cutK …)` at the location, in bitmasks on its
qubits, is `mdelta` of the masks of the global corrected frame at the start of the macro step and
of the step's insertions, pulled back to the local qubits.
-/
import FTQC.Level2.Glue1

namespace FTQC

namespace Q

namespace L2

open Finset

variable {n1 : ℕ} [NeZero n1] (C1 : Circuit n1) [NeZero (concN C1)]

/-- the local start mask of a location in macro step `t` -/
noncomputable def uM (σ : ℕ → Pat (concN C1) × Pat (concN C1)) (t : ℕ) (p : Op n1 × ℕ) : ℕ × ℕ :=
  patMask (pullP (mapOf p) (ltypeOf p.1).m (Kproc (conc C1) (gsteps C1) (insT (conc C1) σ) (16 * t)))

/-- the local insertion masks of a location in macro step `t` -/
noncomputable def insM (σ : ℕ → Pat (concN C1) × Pat (concN C1)) (t : ℕ) (p : Op n1 × ℕ) :
    ℕ → ℕ × ℕ :=
  fun j => patMask (pullP (mapOf p) (ltypeOf p.1).m (insT (conc C1) σ (16 * t + j)))

lemma inb_nil_prep (o : Op n1) (h : (ltypeOf o).inb = []) : o.isPrep = true := by
  cases o <;> first | rfl | (simp [ltypeOf, LT_cx, LT_id, LT_mz, LT_mx] at h)

lemma prep_unprepped (F : L2Facts C1) (t : ℕ) (ht : t < C1.ticks.length) (o : Op n1)
    (ho : o ∈ C1.ticks[t]) (hp : o.isPrep = true) (q : Fin n1) (hq : q ∈ o.qubits) :
    q ∉ C1.preppedBefore t := by
  intro hmem
  unfold Circuit.preppedBefore at hmem
  obtain ⟨o', ho', hqo'⟩ := List.mem_flatMap.mp hmem
  obtain ⟨ho'f, hp'⟩ := List.mem_filter.mp ho'
  obtain ⟨A, B, hAB⟩ := List.append_of_mem ho
  have hs := opsOf1_split C1 t ht
  rw [hAB] at hs
  have hmem' : o' ∈ ops1B C1 t := ho'f
  exact F.hPF1 (ops1B C1 t ++ A) o (B ++ (C1.ticks.drop (t + 1)).flatten) (by rw [hs]; simp) hp q
    hq o' (List.mem_append_left _ hmem') hqo'

/-- **The decoded insertion of a location, locally.** -/
theorem delta_local (F : L2Facts C1) (σ : ℕ → Pat (concN C1) × Pat (concN C1))
    (hσ : SuppSeg (conc C1) σ) (t : ℕ) (ht : t < C1.ticks.length) (i : ℕ)
    (hi : i < (seg C1 t).length) (p : Op n1 × ℕ)
    (hp : p ∈ (MLs C1)[t]'(by rw [MLs_length]; exact ht)) (hpi : p.1 = (seg C1 t)[i]) :
    bits2 p.1 (deltaOf C1 (cutK n1 (Kproc (conc C1) (gsteps C1) (insT (conc C1) σ)))
      (segOff C1 t + i)) = mdelta (ltypeOf p.1) (uM C1 σ t p) (insM C1 σ t p) := by
  set K := Kproc (conc C1) (gsteps C1) (insT (conc C1) σ) with hK
  have hkM : t < (MLs C1).length := by rw [MLs_length]; exact ht
  have hG := F.hDJ _ (List.getElem_mem hkM)
  have hpo : p.1 ∈ seg C1 t := by rw [hpi]; exact List.getElem_mem _
  rw [deltaOf_at C1 _ t i ht hi]
  have hq : qset C1 t i = p.1.qubits.toFinset := by
    simp [qset, List.getElem?_eq_getElem hi, ← hpi]
  rw [hq, bits2_restrict]
  simp only [dcut]
  rw [bits2_add]
  -- the push of the level-1 operation
  have hpush : bits2 p.1 (propPat (tickOps C1 t) (cutK n1 K t)) =
      mprop (ltypeOf p.1).l1 (bits2 p.1 (cutK n1 K t)) := by
    have e : bits2 p.1 (propPat (tickOps C1 t) (cutK n1 K t)) = bits2 p.1 (p.1.fwd (cutK n1 K t)) := by
      simp only [bits2]
      rw [← propPat_seg]
      refine Prod.ext (bitsOf_congr _ _ _ fun q hq => ?_) (bitsOf_congr _ _ _ fun q hq => ?_)
      · exact (seg_local C1 F.hV1 t ht p.1 hpo _ q hq).1
      · exact (seg_local C1 F.hV1 t ht p.1 hpo _ q hq).2
    rw [e, loc_bits p.1 (fun c t' hct => by
      have := qubits_nodup C1 F.hV1 t ht p.1 hpo
      rw [hct] at this; simp [Op.qubits] at this; exact fun h => this (congrArg Fin.val h))]
  rw [hpush]
  -- the output: the local corrected frame
  have hout : bits2 p.1 (cutK n1 K (t + 1)) =
      mdec (ltypeOf p.1).blk (mK (ltypeOf p.1) (insM C1 σ t p) (uM C1 σ t p) 16) := by
    simp only [cutK]
    rw [cut_bits _ hG p hp, show 16 * (t + 1) = 16 * t + 16 by ring,
      loc_bridge C1 t ht hG p hp _ 16 le_rfl]
    have hu : pullP (mapOf p) (ltypeOf p.1).m (K (16 * t)) = mPP (ltypeOf p.1).m (uM C1 σ t p) :=
      (mPP_patMask _).symm
    have hins : (fun j => pullP (mapOf p) (ltypeOf p.1).m (insT (conc C1) σ (16 * t + j))) =
        fun j => mPP (ltypeOf p.1).m (insM C1 σ t p j) := by
      funext j; exact (mPP_patMask _).symm
    rw [hu, hins, ← mK_sound]
    exact mdec_patMask _ _ _ (blk_offsets p.1)
  rw [hout]
  -- the input
  unfold mdelta
  simp only
  by_cases hinb : (ltypeOf p.1).inb = []
  · rw [if_pos hinb]
    -- a preparation: the input block is not yet prepared, so it decodes to zero
    have hprep : p.1.isPrep = true := inb_nil_prep p.1 hinb
    have hz : bits2 p.1 (cutK n1 K t) = (0, 0) := by
      have hot : p.1 ∈ C1.ticks[t] := by
        have := hpo; unfold seg at this
        rcases List.mem_append.mp this with h | h
        · rwa [tickOps_get C1 t ht] at h
        · simp only [Circuit.idles, List.mem_map] at h
          obtain ⟨_, _, hr⟩ := h; rw [← hr] at hprep; simp [Op.isPrep] at hprep
      obtain ⟨HM, HP⟩ := blocksOK_sound C1 (conc C1) F.hbl
      have hblk0 : ∀ q ∈ p.1.qubits, ∀ r < 7,
          (K (16 * t)).1 (Fin.ofNat (concN C1) (7 * q.val + r)) = 0 ∧
          (K (16 * t)).2 (Fin.ofNat (concN C1) (7 * q.val + r)) = 0 := by
        intro q hq r hr
        have hnp := HP t ht.le q (prep_unprepped C1 F t ht p.1 hot hprep q hq) r hr
        exact unprep_zero (conc C1) F.hV2 (gsteps C1) σ hσ (gsteps_target_length C1) _ (16 * t) hnp
          (fun s hs hst hmem => hnp (preppedBefore_mono _ hst _
            (targetsOK_sound _ _ F.htg s hs _ hmem (Fin.isLt _)))) (16 * t) le_rfl
      have hbits : ∀ x : Pat (concN C1), (∀ q ∈ p.1.qubits, ∀ r < 7,
          x (Fin.ofNat (concN C1) (7 * q.val + r)) = 0) → bitsOf p.1.qubits (rec1 n1 x) = 0 := by
        intro x hx
        unfold bitsOf
        have : (p.1.qubits.map fun q => decide (rec1 n1 x q = 1)) = p.1.qubits.map fun _ => false := by
          refine List.map_congr_left fun q hq => ?_
          have hb : blockbits x q.val = 0 := by
            apply mask_eq 7 _ _ (blockbits_lt _ _) (by norm_num)
            intro r hr
            rw [testBit_blockbits _ _ _ hr, hx q hq r hr]; simp
          simp [rec1, recBit, hb, show Dec 0 = false from rfl, zb]
        rw [this]
        clear this
        induction p.1.qubits with
        | nil => rfl
        | cons a l ih => simp only [List.map_cons, List.foldr_cons, ih]; rfl
      simp only [bits2, cutK]
      rw [hbits _ fun q hq r hr => (hblk0 q hq r hr).1, hbits _ fun q hq r hr => (hblk0 q hq r hr).2]
    rw [hz]
    rfl
  · rw [if_neg hinb]
    simp only [cutK]
    rw [cut_bits _ hG p hp]
    rfl

end L2

end Q

end FTQC
