/-
# Distance-3 Reed-Muller `[[15, 1, 3]]` Magic-State Distillation & Retry Contract (Stage 5)

Certifies the quantum Reed-Muller code `rm15Code : CSSCode 15 4 10` (`HX` weight-8 parity checks
whose columns are `1..15`, `HZ` 10 independent weight-4 even-subcode checks) inside Lean's kernel:
* `rm15_ortho` & `rm15Code`: `HX * HZᵀ = 0` (`[[15, 1, 3]]`, `1 ≤ logicalDim`).
* `rm15_rejects_single_Z` & `rm15_rejects_pair_Z`: every weight-1 and weight-2 Z fault produces a
  nonzero `HX` syndrome (linked to `FTQC.ExRec.rm15_pair_third`'s `105` pairs).
* `rm15_has_dist_three` & `rm15_dZ_witness`: `HasCSSDistance rm15Code 3` with explicit weight-3
  nontrivial Z-logical witness `0, 1, 2`.
* `rm15_distill_retry_L5` & `rm15_distill_quadratic_bound`: using `CoverAlgebra.L5`, `K` disjoint
  15-wire distillation attempts suffer bad-acceptance probability `≤ 455 * p^3 / (1 - 15 * p)` and
  all-rejected probability `≤ (15 * p)^K`, supplying magic states at `O(p²)` (for `K ≥ 2`).
-/
import Mathlib
import FTQC.Cover.CoverAlgebra
import FTQC.ExRec.RM15
import FTQC.HighRate.LDPCFamily

namespace FTQC
namespace HR

open scoped Matrix
open Finset

/-! ## Concrete `[[15, 1, 3]]` Reed-Muller CSS code -/

def rm15HXMasks : List ℕ := [21845, 26214, 30840, 32640]

def rm15HZMasks : List ℕ := [75, 51, 1155, 771, 18435, 12291, 45, 645, 10245, 4233]

def maskToMat (masks : List ℕ) (m n : ℕ) : Matrix (Fin m) (Fin n) (ZMod 2) :=
  Matrix.of fun r c => if (masks.getD r.val 0).testBit c.val then 1 else 0

def rm15HX : Matrix (Fin 4) (Fin 15) (ZMod 2) := maskToMat rm15HXMasks 4 15

def rm15HZ : Matrix (Fin 10) (Fin 15) (ZMod 2) := maskToMat rm15HZMasks 10 15

theorem rm15_ortho : rm15HX * rm15HZ.transpose = 0 := by
  decide

def rm15Code : CSSCode 15 4 10 where
  hx := rm15HX
  hz := rm15HZ
  ortho := rm15_ortho

theorem rm15_logicalDim_ge_one : 1 ≤ rm15Code.logicalDim := by
  simpa using rm15Code.css_logicalDim_ge

/-- Logical Z representative `Z^{⊗ 15}` of `rm15Code`. -/
def rm15LogicalZAll : Fin 15 → ZMod 2 := fun _ => 1

/-- Weight-3 logical Z witness on qubits `0, 1, 2` (`1 ⊕ 2 ⊕ 3 = 0`). -/
def rm15LogicalZWit : Fin 15 → ZMod 2 := fun i => if i.val < 3 then 1 else 0

private lemma zmod2_sum_even_weights {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (heven : ∀ r : Fin m, (∑ c : Fin n, M r c) = 0) (y : Fin m → ZMod 2) :
    (∑ c : Fin n, M.transpose.mulVec y c) = 0 := by
  have h1 : (∑ c : Fin n, M.transpose.mulVec y c) =
      ∑ r : Fin m, y r * ∑ c : Fin n, M r c := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => mul_comm (M r c) (y r)
  rw [h1]
  refine Finset.sum_eq_zero fun r _ => by rw [heven r, mul_zero]

theorem rm15HZ_even_rows (r : Fin 10) : (∑ c : Fin 15, rm15HZ r c) = 0 := by
  revert r; decide

theorem rm15LogicalZAll_mem_kerX : rm15LogicalZAll ∈ rm15Code.kerX := by
  rw [CSSCode.kerX, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  change rm15HX.mulVec rm15LogicalZAll = 0
  decide

theorem rm15LogicalZAll_not_mem_imZ : rm15LogicalZAll ∉ rm15Code.imZ := by
  intro ⟨y, hy⟩
  have hsum := congrArg (fun v : Fin 15 → ZMod 2 => ∑ c : Fin 15, v c) hy
  change (∑ c : Fin 15, rm15HZ.transpose.mulVec y c) = ∑ c : Fin 15, rm15LogicalZAll c at hsum
  rw [zmod2_sum_even_weights rm15HZ rm15HZ_even_rows y] at hsum
  have hones : (∑ _c : Fin 15, rm15LogicalZAll _c) = 1 := by decide
  rw [hones] at hsum
  exact one_ne_zero hsum.symm

theorem rm15LogicalZWit_mem_kerX : rm15LogicalZWit ∈ rm15Code.kerX := by
  rw [CSSCode.kerX, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  change rm15HX.mulVec rm15LogicalZWit = 0
  decide

theorem rm15LogicalZWit_not_mem_imZ : rm15LogicalZWit ∉ rm15Code.imZ := by
  intro ⟨y, hy⟩
  have hsum := congrArg (fun v : Fin 15 → ZMod 2 => ∑ c : Fin 15, v c) hy
  change (∑ c : Fin 15, rm15HZ.transpose.mulVec y c) = ∑ c : Fin 15, rm15LogicalZWit c at hsum
  rw [zmod2_sum_even_weights rm15HZ rm15HZ_even_rows y] at hsum
  have hthree : (∑ c : Fin 15, rm15LogicalZWit c) = 1 := by decide
  rw [hthree] at hsum
  exact one_ne_zero hsum.symm

theorem rm15LogicalZWit_weight : hammingWeightZ2 rm15LogicalZWit = 3 := by
  decide

/-! ## Single- and pair-Z error rejection and CSS distance `3` -/

theorem rm15_rejects_single_Z : ∀ i : Fin 15, rm15HX.mulVec (Pi.single i 1) ≠ 0 := by
  decide

theorem rm15_rejects_pair_Z :
    ∀ i j : Fin 15, i ≠ j → rm15HX.mulVec (Pi.single i 1 + Pi.single j 1) ≠ 0 := by
  decide

theorem rm15_rejects_single_Z_Hz : ∀ i : Fin 15, rm15HZ.mulVec (Pi.single i 1) ≠ 0 := by
  decide

theorem rm15_rejects_pair_Z_Hz :
    ∀ i j : Fin 15, i ≠ j → rm15HZ.mulVec (Pi.single i 1 + Pi.single j 1) ≠ 0 := by
  decide

/-- There are `105` unordered pairs of distinct wires, matching `FTQC.ExRec.rm15_pairs_card`, and
every such pair is detected by `rm15HX` (`rm15_rejects_pair_Z`), while each pair has a unique
third-wire completion (`FTQC.ExRec.rm15_pair_third`). -/
theorem rm15_pair_syndrome_matches_third :
    ∀ i j : Fin 15, i ≠ j →
      ∃ k : Fin 15, k ≠ i ∧ k ≠ j ∧
        rm15HX.mulVec (Pi.single i 1 + Pi.single j 1) = rm15HX.mulVec (Pi.single k 1) := by
  intro i j hij
  obtain ⟨k, hki, hkj, _⟩ := FTQC.ExRec.rm15_pair_third i j hij
  refine ⟨k, hki, hkj, ?_⟩
  revert i j k hki hkj hij
  decide

private lemma eq_single_or_pair_of_weight_lt_three {n : ℕ} (v : Fin n → ZMod 2)
    (hne : v ≠ 0) (hw : hammingWeightZ2 v < 3) :
    (∃ i : Fin n, v = Pi.single i 1) ∨
    (∃ i j : Fin n, i ≠ j ∧ v = Pi.single i 1 + Pi.single j 1) := by
  let S : Finset (Fin n) := Finset.univ.filter fun i => v i ≠ 0
  have hpos : 0 < S.card := hammingWeightZ2_ne_zero_of_pos hne
  have hlt : S.card < 3 := hw
  have h12 : S.card = 1 ∨ S.card = 2 := by omega
  have z_eq_one : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  rcases h12 with hc1 | hc2
  · obtain ⟨i, hiS⟩ := Finset.card_eq_one.mp hc1
    refine Or.inl ⟨i, ?_⟩
    funext k
    have hkS : k ∈ S ↔ k = i := by rw [hiS, Finset.mem_singleton]
    by_cases hki : k = i
    · subst hki
      have hne0 : v k ≠ 0 := (Finset.mem_filter.mp (hkS.mpr rfl)).2
      simp [z_eq_one (v k) hne0]
    · have hk0 : v k = 0 := by
        by_contra hnz
        exact hki (hkS.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hnz⟩))
      simp [hk0, hki]
  · obtain ⟨i, j, hij, hijS⟩ := Finset.card_eq_two.mp hc2
    refine Or.inr ⟨i, j, hij, ?_⟩
    funext k
    have hkS : k ∈ S ↔ k = i ∨ k = j := by rw [hijS]; simp [Finset.mem_insert, Finset.mem_singleton]
    by_cases hki : k = i
    · subst hki
      have hne0 : v k ≠ 0 := (Finset.mem_filter.mp (hkS.mpr (Or.inl rfl))).2
      simp [z_eq_one (v k) hne0, hij]
    · by_cases hkj : k = j
      · subst hkj
        have hne0 : v k ≠ 0 := (Finset.mem_filter.mp (hkS.mpr (Or.inr rfl))).2
        simp [z_eq_one (v k) hne0, Ne.symm hij]
      · have hk0 : v k = 0 := by
          by_contra hnz
          rcases hkS.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hnz⟩) with h | h
          · exact hki h
          · exact hkj h
        simp [hk0, hki, hkj]

theorem rm15_classicalMinDist_HX : ClassicalMinDist rm15HX 3 := by
  intro v hv hne
  by_contra hlt
  push Not at hlt
  rcases eq_single_or_pair_of_weight_lt_three v hne hlt with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact rm15_rejects_single_Z i hv
  · exact rm15_rejects_pair_Z i j hij hv

theorem rm15_classicalMinDist_HZ : ClassicalMinDist rm15HZ 3 := by
  intro v hv hne
  by_contra hlt
  push Not at hlt
  rcases eq_single_or_pair_of_weight_lt_three v hne hlt with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact rm15_rejects_single_Z_Hz i hv
  · exact rm15_rejects_pair_Z_Hz i j hij hv

/-- Kernel-certified CSS distance `≥ 3` for `rm15Code` (`HasCSSDistance rm15Code 3`), matching
the exact Z-logical witness `rm15LogicalZWit` of weight `3`. -/
theorem rm15_has_dist_three : HasCSSDistance rm15Code 3 := by
  constructor
  · intro v hv hnim
    have hne : v ≠ 0 := fun h0 => hnim (h0 ▸ Submodule.zero_mem _)
    have hmul : rm15HZ.mulVec v = 0 := by
      simpa [CSSCode.kerZ, LinearMap.mem_ker, Matrix.mulVecLin_apply] using hv
    exact rm15_classicalMinDist_HZ v hmul hne
  · intro v hv hnim
    have hne : v ≠ 0 := fun h0 => hnim (h0 ▸ Submodule.zero_mem _)
    have hmul : rm15HX.mulVec v = 0 := by
      simpa [CSSCode.kerX, LinearMap.mem_ker, Matrix.mulVecLin_apply] using hv
    exact rm15_classicalMinDist_HX v hmul hne

/-! ## Heralded 15-to-1 distillation retry bound via `CoverAlgebra.L5` -/

/-- **15-to-1 Magic-State Distillation Contract (`CoverAlgebra.L5`):**
Across `K` attempts on pairwise-disjoint 15-wire factory blocks `A k` under `LS P (fun _ => p)`
(`0 ≤ p`, `15 * p < 1`):
* because `rm15_has_dist_three` detects every weight-1 and weight-2 Z fault, any silent accepted
  logical error on attempt `k` requires at least `3` faults in `A k` (covered by `(A k).powersetCard 3`
  of weight `≤ (15.choose 3) * p^3 = 455 * p^3`);
* any rejection in attempt `k` is covered by singletons in `A k` (weight `≤ 15 * p`).
Then the first-accepted failure event has probability `≤ 455 * p^3 / (1 - 15 * p)`, all-rejected
probability is `≤ (15 * p)^K`, and total factory failure is `≤ (15 * p)^K + 455 * p^3 / (1 - 15 * p)`. -/
theorem rm15_distill_retry_L5 {S : Type*} [Fintype S] [DecidableEq S]
    (P : Finset S → ℝ) (hPlaw : CoverAlgebra.IsLaw P)
    {p : ℝ} (hp : 0 ≤ p) (hp15 : 15 * p < 1)
    (hLS : CoverAlgebra.LS P (fun _ => p))
    (K : ℕ) (A : ℕ → Finset S)
    (hAcard : ∀ k < K, (A k).card ≤ 15)
    (hAdisj : ∀ i j, i < j → j < K → Disjoint (A i) (A j))
    (R Ev : ℕ → Finset (Finset S))
    (hRcov : ∀ k < K, ∀ F ∈ R k, (F ∩ A k).Nonempty)
    (hEcov : ∀ k < K, ∀ F ∈ Ev k, 3 ≤ (F ∩ A k).card) :
    CoverAlgebra.Pr P (CoverAlgebra.firstAccept R Ev K) ≤
        455 * p ^ 3 / (1 - 15 * p) ∧
      CoverAlgebra.Pr P (CoverAlgebra.prefixEv R K) ≤ (15 * p) ^ K ∧
      CoverAlgebra.Pr P (CoverAlgebra.prefixEv R K ∪ CoverAlgebra.firstAccept R Ev K) ≤
        (15 * p) ^ K + 455 * p ^ 3 / (1 - 15 * p) := by
  classical
  let RR : ℕ → Finset (Finset S) := fun k => (A k).powersetCard 1
  let EE : ℕ → Finset (Finset S) := fun k => (A k).powersetCard 3
  have hRc : ∀ k < K, CoverAlgebra.Covered (R k) (RR k) := by
    intro k hk F hF
    obtain ⟨s, hs⟩ := hRcov k hk F hF
    rw [Finset.mem_inter] at hs
    refine ⟨{s}, Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr hs.2, Finset.card_singleton s⟩,
      Finset.singleton_subset_iff.mpr hs.1⟩
  have hEc : ∀ k < K, CoverAlgebra.Covered (Ev k) (EE k) := by
    intro k hk F hF
    obtain ⟨G, hGsub, hGcard⟩ := Finset.exists_subset_card_eq (hEcov k hk F hF)
    refine ⟨G, Finset.mem_powersetCard.mpr ⟨hGsub.trans Finset.inter_subset_right, hGcard⟩,
      hGsub.trans Finset.inter_subset_left⟩
  have hRsub : ∀ k < K, ∀ G ∈ RR k, G ⊆ A k := fun k _ G hG =>
    (Finset.mem_powersetCard.mp hG).1
  have hEsub : ∀ k < K, ∀ G ∈ EE k, G ⊆ A k := fun k _ G hG =>
    (Finset.mem_powersetCard.mp hG).1
  have hRwt : ∀ k < K, CoverAlgebra.weight (fun _ : S => p) (RR k) ≤ 15 * p := by
    intro k hk
    unfold CoverAlgebra.weight CoverAlgebra.wpow RR
    have hterm : ∀ G ∈ (A k).powersetCard 1, ∏ _s ∈ G, p = p := by
      intro G hG
      rw [Finset.mem_powersetCard] at hG
      rw [Finset.prod_const, hG.2, pow_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    have hch : (A k).card.choose 1 ≤ 15 := by simpa using hAcard k hk
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hch) hp
  have hEwt : ∀ k < K, CoverAlgebra.weight (fun _ : S => p) (EE k) ≤ 455 * p ^ 3 := by
    intro k hk
    unfold CoverAlgebra.weight CoverAlgebra.wpow EE
    have hterm : ∀ G ∈ (A k).powersetCard 3, ∏ _s ∈ G, p = p ^ 3 := by
      intro G hG
      rw [Finset.mem_powersetCard] at hG
      rw [Finset.prod_const, hG.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    have hch : (A k).card.choose 3 ≤ 455 := by
      have h1 : (A k).card.choose 3 ≤ (15 : ℕ).choose 3 := Nat.choose_le_choose 3 (hAcard k hk)
      have h2 : (15 : ℕ).choose 3 = 455 := by decide
      omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hch) (pow_nonneg hp 3)
  have hc0 : (0 : ℝ) ≤ 455 * p ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hp 3)
  have hrho0 : (0 : ℝ) ≤ 15 * p := mul_nonneg (by norm_num) hp
  have hL5 := (CoverAlgebra.L5 hPlaw.nonneg hLS (fun _ => hp) K hRc hEc hRsub hEsub hAdisj
    hRwt hEwt hrho0 hp15 hc0).2
  have hPreCov : CoverAlgebra.Covered (CoverAlgebra.prefixEv R K) (CoverAlgebra.prefixFam RR K) :=
    CoverAlgebra.prefix_covered K hRc
  have hPreWt : CoverAlgebra.weight (fun _ : S => p) (CoverAlgebra.prefixFam RR K) ≤ (15 * p) ^ K := by
    rw [CoverAlgebra.weight_prefixFam K hRsub hAdisj]
    calc ∏ j ∈ Finset.range K, CoverAlgebra.weight (fun _ : S => p) (RR j)
        ≤ ∏ _j ∈ Finset.range K, (15 * p) :=
          Finset.prod_le_prod (fun j _ => CoverAlgebra.weight_nonneg (fun _ => hp) _)
            (fun j hj => hRwt j (Finset.mem_range.mp hj))
      _ = (15 * p) ^ K := by simp
  have hPre : CoverAlgebra.Pr P (CoverAlgebra.prefixEv R K) ≤ (15 * p) ^ K :=
    (CoverAlgebra.L1_cover_bound hPlaw.nonneg hLS hPreCov).trans hPreWt
  have hUnion : CoverAlgebra.Pr P (CoverAlgebra.prefixEv R K ∪ CoverAlgebra.firstAccept R Ev K) ≤
      (15 * p) ^ K + 455 * p ^ 3 / (1 - 15 * p) := by
    have hPrU : CoverAlgebra.Pr P (CoverAlgebra.prefixEv R K ∪ CoverAlgebra.firstAccept R Ev K) ≤
        CoverAlgebra.Pr P (CoverAlgebra.prefixEv R K) +
          CoverAlgebra.Pr P (CoverAlgebra.firstAccept R Ev K) := by
      unfold CoverAlgebra.Pr
      rw [← Finset.sum_union_inter]
      have hi : 0 ≤ ∑ F ∈ CoverAlgebra.prefixEv R K ∩ CoverAlgebra.firstAccept R Ev K, P F :=
        Finset.sum_nonneg fun F _ => hPlaw.nonneg F
      linarith
    exact hPrU.trans (add_le_add hPre hL5)
  exact ⟨hL5, hPre, hUnion⟩

/-- When `15 * p ≤ 1 / 2` and `2 ≤ K` attempts are permitted, `rm15_distill_retry_L5` delivers
an unconditional `O(p²)` heralded magic-state failure bound `≤ 1135 * p^2`. -/
theorem rm15_distill_quadratic_bound {S : Type*} [Fintype S] [DecidableEq S]
    (P : Finset S → ℝ) (hPlaw : CoverAlgebra.IsLaw P)
    {p : ℝ} (hp : 0 ≤ p) (hp_half : 15 * p ≤ 1 / 2)
    (hLS : CoverAlgebra.LS P (fun _ => p))
    (K : ℕ) (hK : 2 ≤ K) (A : ℕ → Finset S)
    (hAcard : ∀ k < K, (A k).card ≤ 15)
    (hAdisj : ∀ i j, i < j → j < K → Disjoint (A i) (A j))
    (R Ev : ℕ → Finset (Finset S))
    (hRcov : ∀ k < K, ∀ F ∈ R k, (F ∩ A k).Nonempty)
    (hEcov : ∀ k < K, ∀ F ∈ Ev k, 3 ≤ (F ∩ A k).card) :
    CoverAlgebra.Pr P (CoverAlgebra.prefixEv R K ∪ CoverAlgebra.firstAccept R Ev K) ≤
      1135 * p ^ 2 := by
  have hp15 : 15 * p < 1 := by linarith
  have hmain := (rm15_distill_retry_L5 P hPlaw hp hp15 hLS K A hAcard hAdisj R Ev hRcov hEcov).2.2
  have hpow : (15 * p) ^ K ≤ 225 * p ^ 2 := by
    have h0 : 0 ≤ 15 * p := mul_nonneg (by norm_num) hp
    have h1 : 15 * p ≤ 1 := by linarith
    calc (15 * p) ^ K ≤ (15 * p) ^ 2 := pow_le_pow_of_le_one h0 h1 hK
      _ = 225 * p ^ 2 := by ring
  have hcubic : 455 * p ^ 3 / (1 - 15 * p) ≤ 910 * p ^ 2 := by
    have hp1 : p ≤ 1 := by linarith
    have hnum : 455 * p ^ 3 ≤ 455 * p ^ 2 := by
      have : p ^ 3 ≤ p ^ 2 := by nlinarith [sq_nonneg p]
      linarith
    have hden : (1 / 2 : ℝ) ≤ 1 - 15 * p := by linarith
    calc 455 * p ^ 3 / (1 - 15 * p) ≤ 455 * p ^ 2 / (1 / 2 : ℝ) := by
          exact div_le_div_of_nonneg_left (by nlinarith [sq_nonneg p]) (by norm_num) hden |>.trans
            (div_le_div_of_nonneg_right hnum (by norm_num))
      _ = 910 * p ^ 2 := by ring
  linarith

end HR
end FTQC
