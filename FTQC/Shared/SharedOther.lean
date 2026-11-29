/-
Stage 4, part 4: the OTHER (unchecked) sector with shared sources, and a generic retry lemma
for joint (old, last) contracts.

Other sector: `J' = J_A ∪ J_B`, `D' = D_A ∪ D_B ∪ f` with `D_A = DAo ∪ DAl`. The delivered
old part is `D_A ∪ D_B`, the delivered last part is `f`. No partner-side step dirt `M`
occurs, so the survivor's latest-step sources are never multiplied with anything at the
same coordinate: the only hypotheses are that the partner's region and the fresh-dirt
sources avoid the survivor's region (old and last). Sharing between the checked sector's
`M` and the survivor's latest step does not enter.
-/
import Mathlib
import FTQC.Cover.CoverAlgebra
import FTQC.Cover.FilterCalculus
import FTQC.Tree.SectorsRetry
import FTQC.Shared.Shared
import FTQC.Shared.SharedRetry

namespace FTQC

set_option linter.unusedSectionVars false

open Finset

namespace Shared

open CoverAlgebra FilterCalculus Stage3

variable {S : Type*} [DecidableEq S] {C : Type*} [DecidableEq C]

section Other

variable [Fintype S] [Fintype C]

/-- Other sector, one attempt. -/
theorem other_attempt {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) {TA SB : Finset S}
    {SL Src : C → Finset S} {JA JB : Finset (Finset S)} {DAo DAl DB f : C → Finset (Finset S)}
    {EJA EJB : Finset (Finset S)} {EAL : Finset C → Finset C → Finset (Finset S)}
    {EB Ef : Finset C → Finset (Finset S)} {piA piB qg : ℝ}
    {muAL : Finset C → Finset C → ℝ} {muB : Finset C → ℝ}
    (hJA : Covered JA EJA) (sJA : ∀ G ∈ EJA, G ⊆ TA) (wJA : weight w EJA ≤ piA)
    (hJB : Covered JB EJB) (sJB : ∀ G ∈ EJB, G ⊆ SB) (wJB : weight w EJB ≤ piB)
    (hAL : ∀ A A', Disjoint A A' → (A ∪ A').Nonempty →
      Covered (jointEv JA DAo DAl A A') (EAL A A'))
    (sAL : ∀ A A', Disjoint A A' → (A ∪ A').Nonempty → ∀ G ∈ EAL A A', G ⊆ TA ∪ A'.biUnion SL)
    (wAL : ∀ A A', Disjoint A A' → (A ∪ A').Nonempty → weight w (EAL A A') ≤ muAL A A')
    (hB : ∀ A, A.Nonempty → Covered (momEv JB DB A) (EB A))
    (sB : ∀ A, A.Nonempty → ∀ G ∈ EB A, G ⊆ SB)
    (wB : ∀ A, A.Nonempty → weight w (EB A) ≤ muB A)
    (hf : ∀ A, A.Nonempty → Covered (momEv ∅ f A) (Ef A))
    (sf : ∀ A, A.Nonempty → ∀ G ∈ Ef A, G ⊆ A.biUnion Src)
    (wf : ∀ A, A.Nonempty → weight w (Ef A) ≤ qg ^ A.card)
    (dTB : Disjoint TA SB) (dLB : ∀ c, Disjoint (SL c) SB) (dTS : ∀ c, Disjoint TA (Src c))
    (dLS : ∀ c c', Disjoint (SL c) (Src c')) (dBS : ∀ c, Disjoint SB (Src c)) :
    (Covered (JA ∪ JB) (EJA ∪ EJB) ∧ (∀ G ∈ EJA ∪ EJB, G ⊆ TA ∪ univ.biUnion SL ∪ SB) ∧
      weight w (EJA ∪ EJB) ≤ piA + piB) ∧
    ∀ A A' : Finset C,
      Covered (jointEv (JA ∪ JB) (fun c => (DAo c ∪ DAl c) ∪ DB c) f A A')
        (pairFam (splitFam (wholeFam EAL) (primeFam EB) A) (primeFam Ef A')) ∧
      (∀ G ∈ pairFam (splitFam (wholeFam EAL) (primeFam EB) A) (primeFam Ef A'),
        G ⊆ (TA ∪ univ.biUnion SL ∪ SB) ∪ A'.biUnion Src) ∧
      weight w (pairFam (splitFam (wholeFam EAL) (primeFam EB) A) (primeFam Ef A')) ≤
        (∑ A2 ∈ A.powerset, wholeMu muAL A2 * prime muB (A \ A2)) * qg ^ A'.card := by
  have hTLB : ∀ A2 : Finset C, Disjoint (TA ∪ A2.biUnion SL) SB := fun A2 =>
    Finset.disjoint_union_left.mpr ⟨dTB, by
      rw [Finset.disjoint_biUnion_left]; exact fun c _ => dLB c⟩
  have hsplit_sub : ∀ A : Finset C, ∀ G ∈ splitFam (wholeFam EAL) (primeFam EB) A,
      G ⊆ TA ∪ univ.biUnion SL ∪ SB := fun A =>
    splitFam_subset
      (fun A2 _ G hG => ((wholeFam_subset sAL A2 G hG).trans
        (Finset.union_subset_union (Finset.Subset.refl _)
          (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ _)))).trans
        Finset.subset_union_left)
      (fun A2 _ G hG => (prime_subset (T := fun _ => SB) sB _ G hG).trans
        Finset.subset_union_right)
  have hdisj : ∀ A' : Finset C, Disjoint (TA ∪ univ.biUnion SL ∪ SB) (A'.biUnion Src) :=
    fun A' => Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨disj_biUnion_of dTS A', biUnion_disj_all dLS univ A'⟩, disj_biUnion_of dBS A'⟩
  refine ⟨⟨L2_cover_union hJA hJB, fun G hG => ?_,
    (L2_weight_union hw _ _).trans (add_le_add wJA wJB)⟩, fun A A' => ⟨?_, ?_, ?_⟩⟩
  · rcases Finset.mem_union.mp hG with h | h
    · exact (sJA G h).trans (Finset.subset_union_left.trans Finset.subset_union_left)
    · exact (sJB G h).trans Finset.subset_union_right
  · intro F hF
    obtain ⟨hj, h1, h2⟩ := mem_jointEv.mp hF
    have ja : F ∉ JA := fun h => hj (Finset.mem_union_left _ h)
    have jb : F ∉ JB := fun h => hj (Finset.mem_union_right _ h)
    have hcov1 : Covered (momEv ∅ (fun c => (DAo c ∪ DAl c) ∪ DB c) A ∩
        univ.filter (fun F => F ∉ JA ∧ F ∉ JB))
        (splitFam (wholeFam EAL) (primeFam EB) A) := by
      refine splitFam_covered (X1 := momEv JA (fun c => DAo c ∪ DAl c)) (X2 := momEv JB DB) ?_
        (fun A2 => wholeFam_covered hAL A2) (prime_covered hB)
      intro F hF
      obtain ⟨hF1, hF2⟩ := Finset.mem_inter.mp hF
      obtain ⟨-, ja', jb'⟩ := Finset.mem_filter.mp hF2
      have h' : ∀ c ∈ A, F ∈ DAo c ∪ DAl c ∨ F ∈ DB c :=
        fun c hc => Finset.mem_union.mp ((mem_momEv.mp hF1).2 c hc)
      obtain ⟨A2, hA2, g1, g2⟩ := exists_split h'
      exact ⟨A2, hA2, mem_momEv.mpr ⟨ja', g1⟩, mem_momEv.mpr ⟨jb', g2⟩⟩
    exact cover_inter hcov1 (prime_covered hf A') F (Finset.mem_inter.mpr
      ⟨Finset.mem_inter.mpr ⟨mem_momEv.mpr ⟨by simp, h1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ja, jb⟩⟩, mem_momEv.mpr ⟨by simp, h2⟩⟩)
  · exact pairFam_subset (hsplit_sub A) (prime_subset sf A')
  · refine weight_pairFam_le hw (hsplit_sub A) (prime_subset sf A') (hdisj A') ?_
      (prime_weight_pow wf A')
    exact splitFam_weight_le hw (T1 := fun A2 => TA ∪ A2.biUnion SL) (T2 := fun _ => SB)
      (wholeFam_subset sAL) (prime_subset (T := fun _ => SB) sB) (fun A2 _ => hTLB A2)
      (wholeFam_weight hw wAL) (prime_weight wB)

/-- Generic retry lemma for joint contracts: if every attempt has its junk covered inside its
old region and its joint (old, last) events covered inside (old region) ∪ (fresh-dirt
sources at the last coordinates), and the rejection of every attempt is covered inside its
old region with weight `≤ ρ`, then the delivered block has the joint contract on the union of
the old regions with latest-step sources `c ↦ ⋃_k Src k c` (failure counted as junk). -/
theorem retry_contract2 {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (K : ℕ)
    {R RR J EJ : ℕ → Finset (Finset S)} {Old : ℕ → Finset S} {Src : ℕ → C → Finset S}
    {D1 D2 : ℕ → C → Finset (Finset S)} {ED : ℕ → Finset C → Finset C → Finset (Finset S)}
    {rho cJ : ℝ} {cD : Finset C → Finset C → ℝ}
    (hRc : ∀ k < K, Covered (R k) (RR k)) (hRs : ∀ k < K, ∀ G ∈ RR k, G ⊆ Old k)
    (hRw : ∀ k < K, weight w (RR k) ≤ rho)
    (hJc : ∀ k < K, Covered (J k) (EJ k)) (hJs : ∀ k < K, ∀ G ∈ EJ k, G ⊆ Old k)
    (hJw : ∀ k < K, weight w (EJ k) ≤ cJ)
    (hDc : ∀ k < K, ∀ A A', Disjoint A A' → (A ∪ A').Nonempty →
      Covered (jointEv (J k) (D1 k) (D2 k) A A') (ED k A A'))
    (hDs : ∀ k < K, ∀ A A', Disjoint A A' → (A ∪ A').Nonempty →
      ∀ G ∈ ED k A A', G ⊆ Old k ∪ A'.biUnion (Src k))
    (hDw : ∀ k < K, ∀ A A', Disjoint A A' → (A ∪ A').Nonempty → weight w (ED k A A') ≤ cD A A')
    (hdis : ∀ i j, i < j → j < K →
      Disjoint (Old i ∪ univ.biUnion (Src i)) (Old j ∪ univ.biUnion (Src j)))
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) (hcJ0 : 0 ≤ cJ) (hcD0 : ∀ A A', 0 ≤ cD A A') :
    Contract2 w ((Finset.range K).biUnion Old) (fun c => (Finset.range K).biUnion fun k => Src k c)
      (deliv R J K ∪ prefixEv R K) (fun c => deliv R (fun k => D1 k c) K)
      (fun c => deliv R (fun k => D2 k c) K) (cJ / (1 - rho) + rho ^ K)
      (fun A A' => cD A A' / (1 - rho)) := by
  classical
  have hLS0 : LS (fun _ => (0 : ℝ)) w := by
    intro G
    simp only [Pr, Finset.sum_const_zero]
    exact wpow_nonneg hw G
  have hdisO : ∀ i j, i < j → j < K → Disjoint (Old i) (Old j) := fun i j hij hj =>
    Finset.disjoint_of_subset_left Finset.subset_union_left
      (Finset.disjoint_of_subset_right Finset.subset_union_left (hdis i j hij hj))
  have junk := M5_generic (P := fun _ => (0 : ℝ)) (fun _ => le_rfl) hLS0 hw (R := R) (Ev := J)
    (RR := RR) (EE := EJ) (A := Old) K hRc hJc hRs hJs hdisO hRw hJw hrho0 hrho1 hcJ0
  have base : Contract2 w ((Finset.range K).biUnion Old)
      (fun c => (Finset.range K).biUnion fun k => Src k c) (deliv R J K)
      (fun c => deliv R (fun k => D1 k c) K) (fun c => deliv R (fun k => D2 k c) K)
      (cJ / (1 - rho)) (fun A A' => cD A A' / (1 - rho)) := by
    refine ⟨⟨_, covered_mono (deliv_subset_firstAccept (R := R) (Ev := J) (K := K)) junk.1,
      junk.2.1, junk.2.2.1⟩, fun A A' hAA hn => ?_⟩
    -- per-attempt families, extended by `∅` outside the hypotheses
    have joint := M5_generic (P := fun _ => (0 : ℝ)) (fun _ => le_rfl) hLS0 hw (R := R)
      (Ev := fun k => jointEv (J k) (D1 k) (D2 k) A A') (RR := RR)
      (EE := fun k => ED k A A') (A := fun k => Old k ∪ A'.biUnion (Src k))
      (rho := rho) (c := cD A A') K hRc (fun k hk => hDc k hk A A' hAA hn)
      (fun k hk G hG => (hRs k hk G hG).trans Finset.subset_union_left)
      (fun k hk => hDs k hk A A' hAA hn)
      (fun i j hij hj => Finset.disjoint_of_subset_left
        (Finset.union_subset_union (Finset.Subset.refl _)
          (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ _)))
        (Finset.disjoint_of_subset_right
          (Finset.union_subset_union (Finset.Subset.refl _)
            (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ _)))
          (hdis i j hij hj)))
      hRw (fun k hk => hDw k hk A A' hAA hn) hrho0 hrho1 (hcD0 A A')
    refine ⟨_, covered_mono (deliv_joint_subset (R := R) (J := J) (D1 := D1) (D2 := D2)
      (K := K) hn) joint.1, fun G hG => ?_, joint.2.2.1⟩
    intro x hx
    obtain ⟨k, hk, hx'⟩ := Finset.mem_biUnion.mp (joint.2.1 G hG hx)
    rcases Finset.mem_union.mp hx' with h | h
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k, hk, h⟩)
    · obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hc,
        Finset.mem_biUnion.mpr ⟨k, hk, hxc⟩⟩)
  have fail : ∃ E : Finset (Finset S), Covered (prefixEv R K) E ∧
      (∀ G ∈ E, G ⊆ (Finset.range K).biUnion Old) ∧ weight w E ≤ rho ^ K := by
    refine ⟨prefixFam RR K, prefix_covered K hRc, prefixFam_subset K hRs, ?_⟩
    rw [weight_prefixFam K hRs hdisO]
    calc ∏ j ∈ Finset.range K, weight w (RR j) ≤ ∏ _j ∈ Finset.range K, rho :=
          Finset.prod_le_prod (fun j _ => weight_nonneg hw _)
            (fun j hj => hRw j (Finset.mem_range.mp hj))
      _ = _ := by simp
  exact base.add_junk hw fail

/-- Other sector through retries: with the per-attempt data of `other_attempt` and rejection
covers (of the checked sector) inside the attempts' old regions, the delivered other-sector
block has the joint contract with old part `deliv (D_A ∪ D_B)` and last part `deliv f`. -/
theorem other_retry {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (K : ℕ)
    {TA SB St0 : ℕ → Finset S} {SL Src : ℕ → C → Finset S}
    {JA JB R RR : ℕ → Finset (Finset S)} {DAo DAl DB f : ℕ → C → Finset (Finset S)}
    {EJA EJB : ℕ → Finset (Finset S)} {EAL : ℕ → Finset C → Finset C → Finset (Finset S)}
    {EB Ef : ℕ → Finset C → Finset (Finset S)} {piA piB qg rho : ℝ}
    {muAL : Finset C → Finset C → ℝ} {muB : Finset C → ℝ}
    (hJA : ∀ k < K, Covered (JA k) (EJA k)) (sJA : ∀ k < K, ∀ G ∈ EJA k, G ⊆ TA k)
    (wJA : ∀ k < K, weight w (EJA k) ≤ piA)
    (hJB : ∀ k < K, Covered (JB k) (EJB k)) (sJB : ∀ k < K, ∀ G ∈ EJB k, G ⊆ SB k)
    (wJB : ∀ k < K, weight w (EJB k) ≤ piB)
    (hAL : ∀ k < K, ∀ A A', Disjoint A A' → (A ∪ A').Nonempty →
      Covered (jointEv (JA k) (DAo k) (DAl k) A A') (EAL k A A'))
    (sAL : ∀ k < K, ∀ A A', Disjoint A A' → (A ∪ A').Nonempty →
      ∀ G ∈ EAL k A A', G ⊆ TA k ∪ A'.biUnion (SL k))
    (wAL : ∀ k < K, ∀ A A', Disjoint A A' → (A ∪ A').Nonempty →
      weight w (EAL k A A') ≤ muAL A A')
    (hB : ∀ k < K, ∀ A, A.Nonempty → Covered (momEv (JB k) (DB k) A) (EB k A))
    (sB : ∀ k < K, ∀ A, A.Nonempty → ∀ G ∈ EB k A, G ⊆ SB k)
    (wB : ∀ k < K, ∀ A, A.Nonempty → weight w (EB k A) ≤ muB A)
    (hf : ∀ k < K, ∀ A, A.Nonempty → Covered (momEv ∅ (f k) A) (Ef k A))
    (sf : ∀ k < K, ∀ A, A.Nonempty → ∀ G ∈ Ef k A, G ⊆ A.biUnion (Src k))
    (wf : ∀ k < K, ∀ A, A.Nonempty → weight w (Ef k A) ≤ qg ^ A.card)
    (hd : ∀ k < K, StepDisj (TA k) (SL k) (SB k) (St0 k) (Src k))
    (hRc : ∀ k < K, Covered (R k) (RR k))
    (hRs : ∀ k < K, ∀ G ∈ RR k, G ⊆ oldR (TA k) (SL k) (SB k) (St0 k))
    (hRw : ∀ k < K, weight w (RR k) ≤ rho)
    (hdis : ∀ i j, i < j → j < K →
      Disjoint (attR (TA i) (SL i) (SB i) (St0 i) (Src i)) (attR (TA j) (SL j) (SB j) (St0 j) (Src j)))
    (hpA : 0 ≤ piA) (hpB : 0 ≤ piB) (hmA : ∀ A A', 0 ≤ muAL A A') (hmB : ∀ A, 0 ≤ muB A)
    (hqg : 0 ≤ qg) (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) :
    Contract2 w ((Finset.range K).biUnion fun k => oldR (TA k) (SL k) (SB k) (St0 k))
      (fun c => (Finset.range K).biUnion fun k => Src k c)
      (deliv R (fun k => JA k ∪ JB k) K ∪ prefixEv R K)
      (fun c => deliv R (fun k => (DAo k c ∪ DAl k c) ∪ DB k c) K)
      (fun c => deliv R (fun k => f k c) K) ((piA + piB) / (1 - rho) + rho ^ K)
      (fun A A' => (∑ A2 ∈ A.powerset, wholeMu muAL A2 * prime muB (A \ A2)) * qg ^ A'.card /
        (1 - rho)) := by
  have one := fun k (hk : k < K) => other_attempt hw (hJA k hk) (sJA k hk) (wJA k hk)
    (hJB k hk) (sJB k hk) (wJB k hk) (hAL k hk) (sAL k hk) (wAL k hk) (hB k hk) (sB k hk)
    (wB k hk) (hf k hk) (sf k hk) (wf k hk) (hd k hk).TB (hd k hk).LB (hd k hk).TS
    (hd k hk).LS (hd k hk).BS
  have hsub : ∀ k, TA k ∪ univ.biUnion (SL k) ∪ SB k ⊆ oldR (TA k) (SL k) (SB k) (St0 k) :=
    fun k => Finset.subset_union_left
  refine retry_contract2 hw K (R := R) (RR := RR) (J := fun k => JA k ∪ JB k)
    (EJ := fun k => EJA k ∪ EJB k) (Old := fun k => oldR (TA k) (SL k) (SB k) (St0 k))
    (Src := Src) (D1 := fun k c => (DAo k c ∪ DAl k c) ∪ DB k c) (D2 := f)
    (ED := fun k A A' => pairFam (splitFam (wholeFam (EAL k)) (primeFam (EB k)) A)
      (primeFam (Ef k) A'))
    hRc hRs hRw (fun k hk => (one k hk).1.1)
    (fun k hk G hG => ((one k hk).1.2.1 G hG).trans (hsub k)) (fun k hk => (one k hk).1.2.2)
    (fun k hk A A' _ _ => ((one k hk).2 A A').1)
    (fun k hk A A' _ _ G hG => (((one k hk).2 A A').2.1 G hG).trans
      (Finset.union_subset_union (hsub k) (Finset.Subset.refl _)))
    (fun k hk A A' _ _ => ((one k hk).2 A A').2.2) hdis hrho0 hrho1 (add_nonneg hpA hpB) ?_
  intro A A'
  exact mul_nonneg (Finset.sum_nonneg fun A2 _ => mul_nonneg (wholeMu_nonneg hmA _)
    (prime_nonneg hmB _)) (pow_nonneg hqg _)

end Other

end Shared

#print axioms Shared.other_attempt
#print axioms Shared.retry_contract2
#print axioms Shared.other_retry

end FTQC
