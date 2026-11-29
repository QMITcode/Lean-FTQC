/-
# Level 2: regions and the pulled insertions

A level-2 location is a tick `s` and a position `r` in the tick's segment, with index
`segOff s + r`. For the located location `p` of macro step `t`:

* `inRec C1 t p k`: location `k` lies in macro step `t` and on the image of `p` (`Rec(p)`).
* `pulled_zero`: if no location of `Rec(p)` carries an insertion, the insertions of the step pulled
  back to `p`'s local qubits vanish.
-/
import FTQC.Level2.Glue3

namespace FTQC

namespace Q

namespace L2

open Finset

variable {N : ℕ} [NeZero N]

lemma loc_index (C : Circuit N) (s r : ℕ) (hs : s < C.ticks.length) (hr : r < (seg C s).length) :
    ∃ h : segOff C s + r < C.locs.length, C.locs.get ⟨segOff C s + r, h⟩ = (seg C s)[r] := by
  have hk : segOff C s + r < C.locs.length := by
    have e : C.locs.length = segOff C C.ticks.length := by rw [locs_eq_segs, segsLen]
    rw [e]
    have := segOff_mono C (show s + 1 ≤ C.ticks.length by omega)
    simp only [segOff] at this; omega
  refine ⟨hk, ?_⟩
  simp only [List.get_eq_getElem]
  rw [← segs_get C C.ticks.length s hs r hr (by rw [← locs_eq_segs]; exact hk)]
  exact List.getElem_of_eq (locs_eq_segs C) hk

lemma pullP_fsum {m : ℕ} (mp : List ℕ) (s : Finset ℕ) (f : ℕ → Pat N × Pat N) :
    pullP mp m (∑ i ∈ s, f i) = ∑ i ∈ s, pullP mp m (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [pullP_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pullP_add, ih]

lemma pull_supp_out {m : ℕ} (mp : List ℕ) (v : Pat N × Pat N) (A : Finset (Fin N))
    (hv : SuppIn A v) (hA : ∀ q ∈ A, q ∉ img mp m) : pullP mp m v = 0 := by
  obtain ⟨h1, h2⟩ := hv
  simp only [supported, mem_filter, mem_univ, true_and] at h1 h2
  simp only [pullP]
  refine Prod.ext ?_ ?_ <;> funext i
  · exact h1 _ fun hq => hA _ hq (Finset.mem_image.mpr ⟨i, mem_univ _, rfl⟩)
  · exact h2 _ fun hq => hA _ hq (Finset.mem_image.mpr ⟨i, mem_univ _, rfl⟩)

/-! ## The region of a location -/

variable {n1 : ℕ} [NeZero n1] (C1 : Circuit n1) [NeZero (concN C1)]

lemma seg_inout (t : ℕ) (ht : t < C1.ticks.length) (hG : DJ (N := concN C1)
    ((MLs C1)[t]'(by rw [MLs_length]; exact ht))) (p : Op n1 × ℕ)
    (hp : p ∈ (MLs C1)[t]'(by rw [MLs_length]; exact ht)) (j : ℕ) (hj : j < 16) :
    ∀ op ∈ seg (conc C1) (16 * t + j), op.Inside (imgOf p) ∨ op.Outside (imgOf p) := by
  intro op hop
  rcases List.mem_append.mp hop with h | h
  · rw [tickOps_conc C1 t j ht hj] at h
    exact (inside_tick _ hG p hp j).1 op h
  · simp only [Circuit.idles, List.mem_map] at h
    obtain ⟨q, _, rfl⟩ := h
    by_cases hq : q ∈ imgOf p
    · exact Or.inl fun r hr => by simp [Op.qubits] at hr; rw [hr]; exact hq
    · exact Or.inr fun r hr => by simp [Op.qubits] at hr; rw [hr]; exact hq

/-- location `k` lies in macro step `t` on the image of `p` -/
def inRec (t : ℕ) (p : Op n1 × ℕ) (k : ℕ) : Prop :=
  ∃ j < 16, ∃ r, ∃ hr : r < (seg (conc C1) (16 * t + j)).length,
    k = segOff (conc C1) (16 * t + j) + r ∧
      ((seg (conc C1) (16 * t + j))[r]).Inside (imgOf (N := concN C1) p)

/-- **No fault in the region: the pulled insertions vanish.** -/
theorem pulled_zero (F : L2Facts C1) (Fs : Finset (Loc (conc C1)))
    (σ : ℕ → Pat (concN C1) × Pat (concN C1)) (hσ : Allowed (conc C1) Fs σ) (t : ℕ)
    (ht : t < C1.ticks.length) (p : Op n1 × ℕ)
    (hp : p ∈ (MLs C1)[t]'(by rw [MLs_length]; exact ht))
    (hF : ∀ ℓ ∈ Fs, ¬ inRec C1 t p ℓ.val) (j : ℕ) (hj : j < 16) :
    pullP (mapOf p) (ltypeOf p.1).m (insT (conc C1) σ (16 * t + j)) = 0 := by
  have hkM : t < (MLs C1).length := by rw [MLs_length]; exact ht
  have hG := F.hDJ _ (List.getElem_mem hkM)
  have hs : 16 * t + j < (conc C1).ticks.length := by rw [conc_ticks_length]; omega
  unfold insT
  rw [pullP_fsum]
  refine Finset.sum_eq_zero fun r hr => ?_
  have hrl := Finset.mem_range.mp hr
  obtain ⟨hk, hget⟩ := loc_index (conc C1) _ r hs hrl
  rcases seg_inout C1 t ht hG p hp j hj _ (List.getElem_mem hrl) with hin | hout
  · have hnot : (⟨segOff (conc C1) (16 * t + j) + r, hk⟩ : Loc (conc C1)) ∉ Fs := fun hm =>
      hF _ hm ⟨j, hj, r, hrl, rfl, hin⟩
    rw [(hσ _).1 hk hnot, pullP_zero]
  · have hsupp := (hσ _).2.2 hk
    rw [hget] at hsupp
    exact pull_supp_out _ _ _ hsupp fun q hq => hout q (List.mem_toFinset.mp hq)

/-- **One fault in the region: the pulled insertions are its own, at its tick.** -/
theorem pulled_single (F : L2Facts C1) (Fs : Finset (Loc (conc C1)))
    (σ : ℕ → Pat (concN C1) × Pat (concN C1)) (hσ : Allowed (conc C1) Fs σ) (t : ℕ)
    (ht : t < C1.ticks.length) (p : Op n1 × ℕ)
    (hp : p ∈ (MLs C1)[t]'(by rw [MLs_length]; exact ht)) (f : Loc (conc C1))
    (hF : ∀ ℓ ∈ Fs, inRec C1 t p ℓ.val → ℓ = f) (jf rf : ℕ) (hjf : jf < 16)
    (hrf : rf < (seg (conc C1) (16 * t + jf)).length)
    (hfv : f.val = segOff (conc C1) (16 * t + jf) + rf) (j : ℕ) (hj : j < 16) :
    pullP (mapOf p) (ltypeOf p.1).m (insT (conc C1) σ (16 * t + j)) =
      if j = jf then pullP (mapOf p) (ltypeOf p.1).m (σ f.val) else 0 := by
  have hkM : t < (MLs C1).length := by rw [MLs_length]; exact ht
  have hG := F.hDJ _ (List.getElem_mem hkM)
  have hs : 16 * t + j < (conc C1).ticks.length := by rw [conc_ticks_length]; omega
  have hterm : ∀ r (hrl : r < (seg (conc C1) (16 * t + j)).length),
      segOff (conc C1) (16 * t + j) + r ≠ f.val →
      pullP (mapOf p) (ltypeOf p.1).m (σ (segOff (conc C1) (16 * t + j) + r)) = 0 := by
    intro r hrl hne
    obtain ⟨hk, hget⟩ := loc_index (conc C1) _ r hs hrl
    rcases seg_inout C1 t ht hG p hp j hj _ (List.getElem_mem hrl) with hin | hout
    · have hnot : (⟨segOff (conc C1) (16 * t + j) + r, hk⟩ : Loc (conc C1)) ∉ Fs := fun hm =>
        hne (congrArg Fin.val (hF _ hm ⟨j, hj, r, hrl, rfl, hin⟩))
      rw [(hσ _).1 hk hnot, pullP_zero]
    · have hsupp := (hσ _).2.2 hk
      rw [hget] at hsupp
      exact pull_supp_out _ _ _ hsupp fun q hq => hout q (List.mem_toFinset.mp hq)
  unfold insT
  rw [pullP_fsum]
  split_ifs with hjj
  · subst hjj
    rw [Finset.sum_eq_single rf]
    · rw [hfv]
    · intro r hr hne
      exact hterm r (Finset.mem_range.mp hr) (by rw [hfv]; omega)
    · intro h; exact absurd (Finset.mem_range.mpr hrf) h
  · refine Finset.sum_eq_zero fun r hr => hterm r (Finset.mem_range.mp hr) ?_
    intro he
    rw [hfv] at he
    have hl : 16 * t + j < 16 * t + jf ∨ 16 * t + jf < 16 * t + j := by omega
    rcases hl with hl | hl
    · have := segOff_mono (conc C1) (show 16 * t + j + 1 ≤ 16 * t + jf by omega)
      simp only [segOff] at this
      have := Finset.mem_range.mp hr; omega
    · have := segOff_mono (conc C1) (show 16 * t + jf + 1 ≤ 16 * t + j by omega)
      simp only [segOff] at this; omega

end L2

end Q

end FTQC
