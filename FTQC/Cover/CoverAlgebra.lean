/-
Cover algebra for local-stochastic noise (finite setting).
L1 cover bound, L2 alternatives, L3 disjoint sources multiply,
L4 clustered two-event bound, L5 first accepted attempt.
-/
import Mathlib

namespace FTQC

open Finset

namespace CoverAlgebra

variable {S : Type*} [DecidableEq S]

/-- `w^G := ∏_{s ∈ G} w s`. -/
def wpow (w : S → ℝ) (G : Finset S) : ℝ := ∏ s ∈ G, w s

/-- `weight(GG) := ∑_{G ∈ GG} w^G`. -/
def weight (w : S → ℝ) (GG : Finset (Finset S)) : ℝ := ∑ G ∈ GG, wpow w G

/-- The event `E` is covered by the family `GG`. -/
def Covered (E GG : Finset (Finset S)) : Prop := ∀ F ∈ E, ∃ G ∈ GG, G ⊆ F

/-- `Pr[E] := ∑_{F ∈ E} P F`. -/
def Pr (P : Finset S → ℝ) (E : Finset (Finset S)) : ℝ := ∑ F ∈ E, P F

/-- A noise law: nonnegative weights on fault patterns summing to one. -/
structure IsLaw [Fintype S] (P : Finset S → ℝ) : Prop where
  nonneg : ∀ F, 0 ≤ P F
  sum_one : ∑ F, P F = 1

/-- Local-stochastic condition: `Pr[{F | G ⊆ F}] ≤ w^G` for every `G`. -/
def LS [Fintype S] (P : Finset S → ℝ) (w : S → ℝ) : Prop :=
  ∀ G : Finset S, Pr P (univ.filter (fun F => G ⊆ F)) ≤ wpow w G

omit [DecidableEq S] in
lemma wpow_nonneg {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (G : Finset S) : 0 ≤ wpow w G :=
  Finset.prod_nonneg (fun s _ => hw s)

omit [DecidableEq S] in
lemma weight_nonneg {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (GG : Finset (Finset S)) :
    0 ≤ weight w GG :=
  Finset.sum_nonneg (fun G _ => wpow_nonneg hw G)

/-! ### L1: cover bound -/

theorem L1_cover_bound [Fintype S] {P : Finset S → ℝ} {w : S → ℝ}
    (hP : ∀ F, 0 ≤ P F) (hLS : LS P w) {E GG : Finset (Finset S)}
    (hc : Covered E GG) : Pr P E ≤ weight w GG := by
  unfold Pr weight
  calc ∑ F ∈ E, P F
      ≤ ∑ F ∈ E, ∑ G ∈ GG, (if G ⊆ F then P F else 0) := by
        apply Finset.sum_le_sum
        intro F hF
        obtain ⟨G, hG, hGF⟩ := hc F hF
        calc P F = (if G ⊆ F then P F else 0) := by simp [hGF]
          _ ≤ ∑ G ∈ GG, (if G ⊆ F then P F else 0) :=
            Finset.single_le_sum (f := fun G => if G ⊆ F then P F else 0)
              (fun G _ => by dsimp only; split_ifs; exacts [hP F, le_rfl]) hG
    _ = ∑ G ∈ GG, ∑ F ∈ E, (if G ⊆ F then P F else 0) := Finset.sum_comm
    _ ≤ ∑ G ∈ GG, wpow w G := by
        apply Finset.sum_le_sum
        intro G _
        refine le_trans ?_ (hLS G)
        unfold Pr
        rw [← Finset.sum_filter]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro F hF
          rw [Finset.mem_filter] at hF ⊢
          exact ⟨Finset.mem_univ _, hF.2⟩
        · intros
          exact hP _

/-! ### L2: alternatives -/

theorem L2_cover_union {E1 E2 GG1 GG2 : Finset (Finset S)}
    (h1 : Covered E1 GG1) (h2 : Covered E2 GG2) : Covered (E1 ∪ E2) (GG1 ∪ GG2) := by
  intro F hF
  rcases Finset.mem_union.mp hF with h | h
  · obtain ⟨G, hG, hGF⟩ := h1 F h
    exact ⟨G, Finset.mem_union_left _ hG, hGF⟩
  · obtain ⟨G, hG, hGF⟩ := h2 F h
    exact ⟨G, Finset.mem_union_right _ hG, hGF⟩

theorem L2_weight_union {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (GG1 GG2 : Finset (Finset S)) :
    weight w (GG1 ∪ GG2) ≤ weight w GG1 + weight w GG2 := by
  unfold weight
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun G _ => wpow_nonneg hw G)

/-! ### L3: disjoint sources multiply -/

/-- The family `{G1 ∪ G2 | G1 ∈ GG1, G2 ∈ GG2}`. -/
def pairFam (GG1 GG2 : Finset (Finset S)) : Finset (Finset S) :=
  (GG1 ×ˢ GG2).image (fun p => p.1 ∪ p.2)

lemma mem_pairFam {GG1 GG2 : Finset (Finset S)} {G : Finset S} :
    G ∈ pairFam GG1 GG2 ↔ ∃ G1 ∈ GG1, ∃ G2 ∈ GG2, G1 ∪ G2 = G := by
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

/-- Cover part of L3 and L4 (no disjointness needed). -/
theorem cover_inter {E1 E2 GG1 GG2 : Finset (Finset S)}
    (h1 : Covered E1 GG1) (h2 : Covered E2 GG2) :
    Covered (E1 ∩ E2) (pairFam GG1 GG2) := by
  intro F hF
  rw [Finset.mem_inter] at hF
  obtain ⟨G1, hG1, h1F⟩ := h1 F hF.1
  obtain ⟨G2, hG2, h2F⟩ := h2 F hF.2
  exact ⟨G1 ∪ G2, mem_pairFam.mpr ⟨G1, hG1, G2, hG2, rfl⟩, Finset.union_subset h1F h2F⟩

lemma union_inter_left_of {A B G1 G2 : Finset S} (hAB : Disjoint A B)
    (h1 : G1 ⊆ A) (h2 : G2 ⊆ B) : (G1 ∪ G2) ∩ A = G1 := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨h | h, hA⟩
    · exact h
    · exact absurd (h2 h) (Finset.disjoint_left.mp hAB hA)
  · intro h
    exact ⟨Or.inl h, h1 h⟩

lemma union_inter_right_of {A B G1 G2 : Finset S} (hAB : Disjoint A B)
    (h1 : G1 ⊆ A) (h2 : G2 ⊆ B) : (G1 ∪ G2) ∩ B = G2 := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨h | h, hB⟩
    · exact absurd hB (Finset.disjoint_left.mp hAB (h1 h))
    · exact h
  · intro h
    exact ⟨Or.inr h, h2 h⟩

/-- L3 weight: with disjoint source sets the weight of the pair family is exactly the
product (the map `(G1, G2) ↦ G1 ∪ G2` is injective). No sign condition on `w`. -/
theorem L3_weight_eq {w : S → ℝ} {GG1 GG2 : Finset (Finset S)} {A B : Finset S}
    (hA : ∀ G ∈ GG1, G ⊆ A) (hB : ∀ G ∈ GG2, G ⊆ B) (hAB : Disjoint A B) :
    weight w (pairFam GG1 GG2) = weight w GG1 * weight w GG2 := by
  have hinj : ∀ p ∈ GG1 ×ˢ GG2, ∀ q ∈ GG1 ×ˢ GG2,
      p.1 ∪ p.2 = q.1 ∪ q.2 → p = q := by
    rintro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb h
    obtain ⟨ha1, ha2⟩ := Finset.mem_product.mp ha
    obtain ⟨hb1, hb2⟩ := Finset.mem_product.mp hb
    simp only at h
    have e1 : a1 = b1 := by
      rw [← union_inter_left_of hAB (hA a1 ha1) (hB a2 ha2), h,
        union_inter_left_of hAB (hA b1 hb1) (hB b2 hb2)]
    have e2 : a2 = b2 := by
      rw [← union_inter_right_of hAB (hA a1 ha1) (hB a2 ha2), h,
        union_inter_right_of hAB (hA b1 hb1) (hB b2 hb2)]
    rw [e1, e2]
  unfold weight pairFam
  rw [Finset.sum_image hinj]
  have hprod : ∀ p ∈ GG1 ×ˢ GG2, wpow w (p.1 ∪ p.2) = wpow w p.1 * wpow w p.2 := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have hd : Disjoint p.1 p.2 :=
      Finset.disjoint_of_subset_left (hA _ hp1) (Finset.disjoint_of_subset_right (hB _ hp2) hAB)
    exact Finset.prod_union hd
  rw [Finset.sum_congr rfl hprod, Finset.sum_product, Finset.sum_mul_sum]

theorem L3_weight_le {w : S → ℝ} {GG1 GG2 : Finset (Finset S)} {A B : Finset S}
    (hA : ∀ G ∈ GG1, G ⊆ A) (hB : ∀ G ∈ GG2, G ⊆ B) (hAB : Disjoint A B) :
    weight w (pairFam GG1 GG2) ≤ weight w GG1 * weight w GG2 :=
  (L3_weight_eq hA hB hAB).le

/-- L3 in one statement. -/
theorem L3 [Fintype S] {P : Finset S → ℝ} {w : S → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P w)
    {E1 E2 GG1 GG2 : Finset (Finset S)} {A B : Finset S}
    (h1 : Covered E1 GG1) (h2 : Covered E2 GG2)
    (hA : ∀ G ∈ GG1, G ⊆ A) (hB : ∀ G ∈ GG2, G ⊆ B) (hAB : Disjoint A B) :
    Pr P (E1 ∩ E2) ≤ weight w GG1 * weight w GG2 :=
  (L1_cover_bound hP hLS (cover_inter h1 h2)).trans (L3_weight_le hA hB hAB)

/-! ### L4: clustered moment bound, two events -/

theorem L4_weight_le {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (GG1 GG2 : Finset (Finset S)) :
    weight w (pairFam GG1 GG2) ≤ weight w GG1 * weight w GG2
      + ∑ p ∈ (GG1 ×ˢ GG2).filter (fun p => ¬ Disjoint p.1 p.2), wpow w (p.1 ∪ p.2) := by
  unfold weight pairFam
  calc ∑ G ∈ (GG1 ×ˢ GG2).image (fun p => p.1 ∪ p.2), wpow w G
      ≤ ∑ p ∈ GG1 ×ˢ GG2, wpow w (p.1 ∪ p.2) :=
        Finset.sum_image_le_of_nonneg (fun _ _ => wpow_nonneg hw _)
    _ = ∑ p ∈ (GG1 ×ˢ GG2).filter (fun p => Disjoint p.1 p.2), wpow w (p.1 ∪ p.2)
        + ∑ p ∈ (GG1 ×ˢ GG2).filter (fun p => ¬ Disjoint p.1 p.2), wpow w (p.1 ∪ p.2) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ _ := by
        refine add_le_add ?_ le_rfl
        calc ∑ p ∈ (GG1 ×ˢ GG2).filter (fun p => Disjoint p.1 p.2), wpow w (p.1 ∪ p.2)
            = ∑ p ∈ (GG1 ×ˢ GG2).filter (fun p => Disjoint p.1 p.2),
                wpow w p.1 * wpow w p.2 :=
              Finset.sum_congr rfl
                (fun p hp => Finset.prod_union (Finset.mem_filter.mp hp).2)
          _ ≤ ∑ p ∈ GG1 ×ˢ GG2, wpow w p.1 * wpow w p.2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => mul_nonneg (wpow_nonneg hw _) (wpow_nonneg hw _))
          _ = (∑ G ∈ GG1, wpow w G) * ∑ G ∈ GG2, wpow w G := by
              rw [Finset.sum_product, Finset.sum_mul_sum]

/-- L4 in one statement. -/
theorem L4 [Fintype S] {P : Finset S → ℝ} {w : S → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P w)
    (hw : ∀ s, 0 ≤ w s) {E1 E2 GG1 GG2 : Finset (Finset S)}
    (h1 : Covered E1 GG1) (h2 : Covered E2 GG2) :
    Pr P (E1 ∩ E2) ≤ weight w GG1 * weight w GG2
      + ∑ p ∈ (GG1 ×ˢ GG2).filter (fun p => ¬ Disjoint p.1 p.2), wpow w (p.1 ∪ p.2) :=
  (L1_cover_bound hP hLS (cover_inter h1 h2)).trans (L4_weight_le hw GG1 GG2)

/-! ### L5: first accepted attempt (attempts indexed `0, …, K-1`) -/

/-- Covering family for "attempts `0..k-1` all rejected". -/
def prefixFam (RR : ℕ → Finset (Finset S)) : ℕ → Finset (Finset S)
  | 0 => {∅}
  | k + 1 => pairFam (prefixFam RR k) (RR k)

/-- Covering family for "some attempt `k < K` has `R_0 ∧ … ∧ R_{k-1} ∧ E_k`". -/
def firstFam (RR EE : ℕ → Finset (Finset S)) : ℕ → Finset (Finset S)
  | 0 => ∅
  | K + 1 => firstFam RR EE K ∪ pairFam (prefixFam RR K) (EE K)

/-- The event "attempts `0..k-1` all rejected". -/
def prefixEv [Fintype S] (R : ℕ → Finset (Finset S)) : ℕ → Finset (Finset S)
  | 0 => univ
  | k + 1 => prefixEv R k ∩ R k

/-- The event "exists `k < K` with `R_0 ∧ … ∧ R_{k-1} ∧ E_k`". -/
def firstAccept [Fintype S] (R Ev : ℕ → Finset (Finset S)) : ℕ → Finset (Finset S)
  | 0 => ∅
  | K + 1 => firstAccept R Ev K ∪ (prefixEv R K ∩ Ev K)

lemma mem_prefixEv [Fintype S] {R : ℕ → Finset (Finset S)} {F : Finset S} (k : ℕ) :
    F ∈ prefixEv R k ↔ ∀ j < k, F ∈ R j := by
  induction k with
  | zero => simp [prefixEv]
  | succ k ih =>
    simp only [prefixEv, Finset.mem_inter, ih]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · exact h1 j h
      · exact h ▸ h2
    · intro h
      exact ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h k (Nat.lt_succ_self k)⟩

/-- The recursive definition of `firstAccept` is the intended event. -/
lemma mem_firstAccept [Fintype S] {R Ev : ℕ → Finset (Finset S)} {F : Finset S} (K : ℕ) :
    F ∈ firstAccept R Ev K ↔ ∃ k < K, (∀ j < k, F ∈ R j) ∧ F ∈ Ev k := by
  induction K with
  | zero => simp [firstAccept]
  | succ K ih =>
    simp only [firstAccept, Finset.mem_union, Finset.mem_inter, ih, mem_prefixEv]
    constructor
    · rintro (⟨k, hk, h⟩ | h)
      · exact ⟨k, Nat.lt_succ_of_lt hk, h⟩
      · exact ⟨K, Nat.lt_succ_self K, h⟩
    · rintro ⟨k, hk, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h' | h'
      · exact Or.inl ⟨k, h', h⟩
      · subst h'
        exact Or.inr h

lemma prefix_covered [Fintype S] {R RR : ℕ → Finset (Finset S)} (k : ℕ)
    (h : ∀ j < k, Covered (R j) (RR j)) : Covered (prefixEv R k) (prefixFam RR k) := by
  induction k with
  | zero =>
    intro F _
    exact ⟨∅, by simp [prefixFam], Finset.empty_subset _⟩
  | succ k ih =>
    exact cover_inter (ih fun j hj => h j (Nat.lt_succ_of_lt hj)) (h k (Nat.lt_succ_self k))

theorem L5_covered [Fintype S] {R Ev RR EE : ℕ → Finset (Finset S)} (K : ℕ)
    (hR : ∀ k < K, Covered (R k) (RR k)) (hE : ∀ k < K, Covered (Ev k) (EE k)) :
    Covered (firstAccept R Ev K) (firstFam RR EE K) := by
  induction K with
  | zero =>
    intro F hF
    simp [firstAccept] at hF
  | succ K ih =>
    exact L2_cover_union
      (ih (fun k hk => hR k (Nat.lt_succ_of_lt hk)) (fun k hk => hE k (Nat.lt_succ_of_lt hk)))
      (cover_inter (prefix_covered K fun k hk => hR k (Nat.lt_succ_of_lt hk))
        (hE K (Nat.lt_succ_self K)))

lemma prefixFam_subset {RR : ℕ → Finset (Finset S)} {A : ℕ → Finset S} (k : ℕ)
    (h : ∀ j < k, ∀ G ∈ RR j, G ⊆ A j) :
    ∀ G ∈ prefixFam RR k, G ⊆ (Finset.range k).biUnion A := by
  induction k with
  | zero =>
    intro G hG
    simp only [prefixFam, Finset.mem_singleton] at hG
    simp [hG]
  | succ k ih =>
    intro G hG
    obtain ⟨G1, h1, G2, h2, rfl⟩ := mem_pairFam.mp hG
    have i1 := ih (fun j hj => h j (Nat.lt_succ_of_lt hj)) G1 h1
    have i2 := h k (Nat.lt_succ_self k) G2 h2
    rw [Finset.range_add_one, Finset.biUnion_insert]
    exact Finset.union_subset (i1.trans Finset.subset_union_right)
      (i2.trans Finset.subset_union_left)

lemma weight_prefixFam {w : S → ℝ} {RR : ℕ → Finset (Finset S)} {A : ℕ → Finset S} (k : ℕ)
    (hsub : ∀ j < k, ∀ G ∈ RR j, G ⊆ A j)
    (hdis : ∀ i j, i < j → j < k → Disjoint (A i) (A j)) :
    weight w (prefixFam RR k) = ∏ j ∈ Finset.range k, weight w (RR j) := by
  induction k with
  | zero => simp [prefixFam, weight, wpow]
  | succ k ih =>
    have hsub' : ∀ j < k, ∀ G ∈ RR j, G ⊆ A j := fun j hj => hsub j (Nat.lt_succ_of_lt hj)
    have hd : Disjoint ((Finset.range k).biUnion A) (A k) := by
      rw [Finset.disjoint_biUnion_left]
      intro i hi
      exact hdis i k (Finset.mem_range.mp hi) (Nat.lt_succ_self k)
    show weight w (pairFam (prefixFam RR k) (RR k)) = _
    rw [L3_weight_eq (prefixFam_subset k hsub') (hsub k (Nat.lt_succ_self k)) hd,
      ih hsub' (fun i j hij hj => hdis i j hij (Nat.lt_succ_of_lt hj)),
      Finset.prod_range_succ]

/-- L5 weight bound: `weight ≤ c * ∑_{j<K} ρ^j`. -/
theorem L5_weight_le {w : S → ℝ} (hw : ∀ s, 0 ≤ w s)
    {RR EE : ℕ → Finset (Finset S)} {A : ℕ → Finset S} {rho c : ℝ} (K : ℕ)
    (hRsub : ∀ k < K, ∀ G ∈ RR k, G ⊆ A k) (hEsub : ∀ k < K, ∀ G ∈ EE k, G ⊆ A k)
    (hdis : ∀ i j, i < j → j < K → Disjoint (A i) (A j))
    (hR : ∀ k < K, weight w (RR k) ≤ rho) (hE : ∀ k < K, weight w (EE k) ≤ c) :
    weight w (firstFam RR EE K) ≤ c * ∑ j ∈ Finset.range K, rho ^ j := by
  induction K with
  | zero => simp [firstFam, weight]
  | succ K ih =>
    have hK := Nat.lt_succ_self K
    have up : ∀ {k}, k < K → k < K + 1 := fun h => Nat.lt_succ_of_lt h
    have ih' := ih (fun k hk => hRsub k (up hk)) (fun k hk => hEsub k (up hk))
      (fun i j hij hj => hdis i j hij (up hj)) (fun k hk => hR k (up hk))
      (fun k hk => hE k (up hk))
    have hd : Disjoint ((Finset.range K).biUnion A) (A K) := by
      rw [Finset.disjoint_biUnion_left]
      intro i hi
      exact hdis i K (Finset.mem_range.mp hi) hK
    have hpre : weight w (prefixFam RR K) ≤ rho ^ K := by
      rw [weight_prefixFam K (fun k hk => hRsub k (up hk))
        (fun i j hij hj => hdis i j hij (up hj))]
      calc ∏ j ∈ Finset.range K, weight w (RR j) ≤ ∏ _j ∈ Finset.range K, rho :=
            Finset.prod_le_prod (fun j _ => weight_nonneg hw _)
              (fun j hj => hR j (up (Finset.mem_range.mp hj)))
        _ = rho ^ K := by simp
    have hpair : weight w (pairFam (prefixFam RR K) (EE K)) ≤ rho ^ K * c := by
      rw [L3_weight_eq (prefixFam_subset K fun k hk => hRsub k (up hk)) (hEsub K hK) hd]
      exact mul_le_mul hpre (hE K hK) (weight_nonneg hw _)
        ((weight_nonneg hw _).trans hpre)
    calc weight w (firstFam RR EE (K + 1))
        ≤ weight w (firstFam RR EE K) + weight w (pairFam (prefixFam RR K) (EE K)) :=
          L2_weight_union hw _ _
      _ ≤ c * ∑ j ∈ Finset.range K, rho ^ j + rho ^ K * c := add_le_add ih' hpair
      _ = c * ∑ j ∈ Finset.range (K + 1), rho ^ j := by
          rw [Finset.sum_range_succ]; ring

lemma geom_bound {rho : ℝ} (h0 : 0 ≤ rho) (h1 : rho < 1) (K : ℕ) :
    ∑ j ∈ Finset.range K, rho ^ j ≤ 1 / (1 - rho) := by
  rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
  have := pow_nonneg h0 K
  linarith

/-- L5, full statement: probability of the first-accepted-attempt event. -/
theorem L5 [Fintype S] {P : Finset S → ℝ} {w : S → ℝ} (hP : ∀ F, 0 ≤ P F) (hLS : LS P w)
    (hw : ∀ s, 0 ≤ w s)
    {R Ev RR EE : ℕ → Finset (Finset S)} {A : ℕ → Finset S} {rho c : ℝ} (K : ℕ)
    (hRc : ∀ k < K, Covered (R k) (RR k)) (hEc : ∀ k < K, Covered (Ev k) (EE k))
    (hRsub : ∀ k < K, ∀ G ∈ RR k, G ⊆ A k) (hEsub : ∀ k < K, ∀ G ∈ EE k, G ⊆ A k)
    (hdis : ∀ i j, i < j → j < K → Disjoint (A i) (A j))
    (hR : ∀ k < K, weight w (RR k) ≤ rho) (hE : ∀ k < K, weight w (EE k) ≤ c)
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) (hc0 : 0 ≤ c) :
    Pr P (firstAccept R Ev K) ≤ c * ∑ j ∈ Finset.range K, rho ^ j ∧
    Pr P (firstAccept R Ev K) ≤ c / (1 - rho) := by
  have h1 : Pr P (firstAccept R Ev K) ≤ c * ∑ j ∈ Finset.range K, rho ^ j :=
    (L1_cover_bound hP hLS (L5_covered K hRc hEc)).trans
      (L5_weight_le hw K hRsub hEsub hdis hR hE)
  refine ⟨h1, h1.trans ?_⟩
  calc c * ∑ j ∈ Finset.range K, rho ^ j ≤ c * (1 / (1 - rho)) :=
        mul_le_mul_of_nonneg_left (geom_bound hrho0 hrho1 K) hc0
    _ = c / (1 - rho) := by ring

/-! ### Bonus: L1 for an arbitrary measure on fault patterns (no finiteness of `S`) -/

theorem L1_measure {T : Type*} [DecidableEq T] [MeasurableSpace (Finset T)]
    (μ : MeasureTheory.Measure (Finset T)) {w : T → ℝ} (hw : ∀ s, 0 ≤ w s)
    (hLS : ∀ G : Finset T, μ {F | G ⊆ F} ≤ ENNReal.ofReal (wpow w G))
    (E : Set (Finset T)) (GG : Finset (Finset T))
    (hc : ∀ F ∈ E, ∃ G ∈ GG, G ⊆ F) :
    μ E ≤ ENNReal.ofReal (weight w GG) := by
  calc μ E ≤ μ (⋃ G ∈ GG, {F | G ⊆ F}) := by
        apply MeasureTheory.measure_mono
        intro F hF
        obtain ⟨G, hG, h⟩ := hc F hF
        exact Set.mem_biUnion hG h
    _ ≤ ∑ G ∈ GG, μ {F | G ⊆ F} := MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ G ∈ GG, ENNReal.ofReal (wpow w G) := Finset.sum_le_sum fun G _ => hLS G
    _ = ENNReal.ofReal (weight w GG) :=
        (ENNReal.ofReal_sum_of_nonneg fun G _ => wpow_nonneg hw G).symm

end CoverAlgebra

#print axioms CoverAlgebra.L1_cover_bound
#print axioms CoverAlgebra.L2_cover_union
#print axioms CoverAlgebra.L2_weight_union
#print axioms CoverAlgebra.L3
#print axioms CoverAlgebra.L3_weight_eq
#print axioms CoverAlgebra.L4
#print axioms CoverAlgebra.L5
#print axioms CoverAlgebra.mem_firstAccept
#print axioms CoverAlgebra.L1_measure

end FTQC
