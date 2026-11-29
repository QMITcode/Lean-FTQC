/-
# Level 2: two faults are harmless, and the cover bound

* `two_good`: with at most two faults, the main parts of the decoded insertions sit on at most one
  level-1 location (`MainOne`), for every allowed insertion.
* `bad2_cover`: every bad fault set contains three locations, so `Pr[Bad2] ≤ C(N, 3) p³`.
-/
import FTQC.Level2.Glue15

namespace FTQC

namespace Q

namespace L2

open Finset

lemma two_mem {α : Type*} [DecidableEq α] (s : Finset α) (hc : s.card ≤ 2) (a b : α) (ha : a ∈ s)
    (hb : b ∈ s) (hab : a ≠ b) (x : α) (hx : x ∈ s) : x = a ∨ x = b := by
  by_contra h
  push_neg at h
  have hsub : ({a, b, x} : Finset α) ⊆ s := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  have h3 : ({a, b, x} : Finset α).card = 3 :=
    Finset.card_eq_three.mpr ⟨a, b, x, hab, Ne.symm h.1, Ne.symm h.2, rfl⟩
  have := Finset.card_le_card hsub
  omega

variable {n1 : ℕ} [NeZero n1] (C1 : Circuit n1) [NeZero (concN C1)]

lemma cx_ne (F : L2Facts C1) (t : ℕ) (ht : t < C1.ticks.length) (i : ℕ)
    (hi : i < (seg C1 t).length) (hi' : i < ((MLs C1)[t]'(by rw [MLs_length]; exact ht)).length)
    (hpi : (((MLs C1)[t]'(by rw [MLs_length]; exact ht))[i]).1 = (seg C1 t)[i]) :
    ∀ c d, (((MLs C1)[t]'(by rw [MLs_length]; exact ht))[i]).1 = .cx c d → c ≠ d := by
  intro c d h
  obtain ⟨hk2, hget⟩ := loc_index C1 t i ht hi
  have hmem : (((MLs C1)[t]'(by rw [MLs_length]; exact ht))[i]).1 ∈ C1.locs := by
    rw [hpi, ← hget]; exact List.get_mem _ _
  exact F.hC1 _ hmem c d h

/-- **Two faults are harmless.** -/
theorem two_good (F : L2Facts C1) (hBB : noBB C1 = true) (Fs : Finset (Loc (conc C1)))
    (hc : Fs.card ≤ 2) (σ : ℕ → Pat (concN C1) × Pat (concN C1)) (hσ : Allowed (conc C1) Fs σ)
    (hσs : SuppSeg (conc C1) σ) : MainOne C1 σ := by
  intro k k' hk hk' h1 h2
  by_contra hne
  obtain ⟨t, ht, i, hi, rfl, hg, hi', hpi⟩ := loc_of C1 k hk
  obtain ⟨t2, ht2, i2, hi2, rfl, hg2, hi2', hpi2⟩ := loc_of C1 k' hk'
  have A1 : ∃ a ∈ Fs, ∃ b ∈ Fs,
      Adm C1 t (((MLs C1)[t]'(by rw [MLs_length]; exact ht))[i]) a.val b.val := by
    by_contra h
    push_neg at h
    exact h1 (loc_main C1 F Fs σ hσ hσs t ht i hi hi' hpi hk h)
  have A2 : ∃ a ∈ Fs, ∃ b ∈ Fs,
      Adm C1 t2 (((MLs C1)[t2]'(by rw [MLs_length]; exact ht2))[i2]) a.val b.val := by
    by_contra h
    push_neg at h
    exact h2 (loc_main C1 F Fs σ hσ hσs t2 ht2 i2 hi2 hi2' hpi2 hk' h)
  obtain ⟨a, ha, b, hb, A1⟩ := A1
  obtain ⟨a', ha', b', hb', A2⟩ := A2
  have hab : a ≠ b := fun e => A1.1 (congrArg Fin.val e)
  have A2' : Adm C1 t2 (((MLs C1)[t2]'(by rw [MLs_length]; exact ht2))[i2]) a.val b.val := by
    have hne' : a' ≠ b' := fun e => A2.1 (congrArg Fin.val e)
    rcases two_mem Fs hc a b ha hb hab a' ha' with h1 | h1 <;>
      rcases two_mem Fs hc a b ha hb hab b' hb' with h2 | h2 <;> rw [h1, h2] at A2 hne'
    · exact absurd rfl hne'
    · exact A2
    · exact adm_symm C1 _ _ _ _ A2
    · exact absurd rfl hne'
  exact overlap C1 F hBB t t2 ht ht2 i i2 hi' hi2' (by rw [hpi]; exact List.getElem_mem _)
    (by rw [hpi2]; exact List.getElem_mem _) (cx_ne C1 F t ht i hi hi' hpi) (cx_ne C1 F t2 ht2 i2 hi2 hi2' hpi2)
    (fun ⟨e1, e2⟩ => by subst e1; subst e2; exact hne rfl) a.val b.val A1 A2'

/-- **Every bad fault set has at least three locations.** -/
theorem bad2_cover (F : L2Facts C1) (hBB : noBB C1 = true) :
    CoverAlgebra.Covered (Bad2 C1) (univ.powersetCard 3) := by
  classical
  intro Fs hF
  simp only [Bad2, mem_filter, mem_univ, true_and] at hF
  obtain ⟨σ, hσ, hm⟩ := hF
  have h3 : 3 ≤ Fs.card := by
    by_contra h
    push_neg at h
    have hsl : SuppLocs (conc C1) σ := fun k hk => ⟨((hσ k).2.2 hk).1, ((hσ k).2.2 hk).2⟩
    exact hm (two_good C1 F hBB Fs (by omega) σ hσ (suppSeg_of _ F.hV2 σ hsl))
  obtain ⟨G', hG, hGc⟩ := Finset.exists_subset_card_eq h3
  exact ⟨G', by simp [Finset.mem_powersetCard, hGc], hG⟩

/-- **The cover bound.** -/
theorem bad2_le (F : L2Facts C1) (hBB : noBB C1 = true) (P : Finset (Loc (conc C1)) → ℝ) (p : ℝ)
    (hP : NoiseLS (conc C1) P p) :
    CoverAlgebra.Pr P (Bad2 C1) ≤ ((conc C1).locs.length.choose 3 : ℝ) * p ^ 3 := by
  refine (CoverAlgebra.L1_cover_bound hP.1 hP.2 (bad2_cover C1 F hBB)).trans (le_of_eq ?_)
  unfold CoverAlgebra.weight CoverAlgebra.wpow
  rw [Finset.sum_congr rfl (fun G' hG => by
    rw [Finset.prod_const, (Finset.mem_powersetCard.mp hG).2])]
  simp [Finset.card_powersetCard]

end L2

end Q

end FTQC
