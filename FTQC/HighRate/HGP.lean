/-
# Hypergraph Product (HGP) LDPC Code Families & Concrete `[[58, 16, 3]]` Instance

Constructs the Tillich–Zémor hypergraph product `hgpCSS H1 H2` from arbitrary binary
parity-check matrices `H1 : Matrix (Fin m1) (Fin n1) (ZMod 2)` and
`H2 : Matrix (Fin m2) (Fin n2) (ZMod 2)`:
* `hgp_ortho_raw` & `hgpCSS`: CSS commutativity `Hx * Hzᵀ = 0` over `ZMod 2`.
* `hgp_isLDPC`: bounded row weights `≤ max (r1 + c2) (r2 + c1)` and column weights
  `≤ max (max c1 c2) (max r1 r2)`.
* `hgp_logicalDim_ge` & `hgp_self_rate_ge`: `(n1 - m1) * (n2 - m2) ≤ logicalDim` and
  strictly positive constant rate `((n - m)^2) / (n^2 + m^2) ≤ rate` when `m < n`.
* `hgp_distance_ge`: Tillich–Zémor minimum-distance lower bound `HasCSSDistance (hgpCSS H1 H2) d`
  whenever `ClassicalMinDist H1 d`, `ClassicalMinDist H2 d`, `ClassicalMinDist H1ᵀ d`,
  and `ClassicalMinDist H2ᵀ d`.
* `cssSyndromeCirc`, `cssSyndromeCirc_cxok`, `cssSyndromeCirc_valid`,
  `cssSyndromeCirc_peakLive_le`: generic `Valid` and `CXOkH` syndrome extraction circuit
  with `peakLiveQubits ≤ n + 1` (constant 1-ancilla live memory overhead).
* `hamming7` & `hgpHamming58`: kernel-verified `[7, 4, 3]` Hamming code and its
  `[[58, 16, 3]]` hypergraph product CSS code (`IsLDPC 7 4`, `16 ≤ logicalDim`, `d ≥ 3`).
-/
import Mathlib
import FTQC.HighRate.LDPCFamily
import FTQC.HighRate.QuantumExt

namespace FTQC
namespace HR

open scoped Matrix

/-! ## Coordinate Equivalences & Raw HGP Matrices -/

section RawHGP

/-- Reindexing equivalence for HGP physical qubits `(Fin n1 × Fin n2) ⊕ (Fin m1 × Fin m2)`. -/
def hgpQEquiv (n1 n2 m1 m2 : ℕ) :
    ((Fin n1 × Fin n2) ⊕ (Fin m1 × Fin m2)) ≃ Fin (n1 * n2 + m1 * m2) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

/-- Reindexing equivalence for HGP X-checks `Fin m1 × Fin n2`. -/
def hgpRXEquiv (m1 n2 : ℕ) : (Fin m1 × Fin n2) ≃ Fin (m1 * n2) :=
  finProdFinEquiv

/-- Reindexing equivalence for HGP Z-checks `Fin n1 × Fin m2`. -/
def hgpRZEquiv (n1 m2 : ℕ) : (Fin n1 × Fin m2) ≃ Fin (n1 * m2) :=
  finProdFinEquiv

/-- Raw HGP X parity-check matrix indexed by `(Fin m1 × Fin n2) × ((Fin n1 × Fin n2) ⊕ (Fin m1 × Fin m2))`. -/
def hgpHXRaw {m1 n1 m2 n2 : ℕ}
    (H1 : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (H2 : Matrix (Fin m2) (Fin n2) (ZMod 2)) :
    Matrix (Fin m1 × Fin n2) ((Fin n1 × Fin n2) ⊕ (Fin m1 × Fin m2)) (ZMod 2) :=
  fun (i1, j2) q =>
    match q with
    | Sum.inl (j1, j2') => if j2 = j2' then H1 i1 j1 else 0
    | Sum.inr (i1', i2) => if i1 = i1' then H2 i2 j2 else 0

/-- Raw HGP Z parity-check matrix indexed by `(Fin n1 × Fin m2) × ((Fin n1 × Fin n2) ⊕ (Fin m1 × Fin m2))`. -/
def hgpHZRaw {m1 n1 m2 n2 : ℕ}
    (H1 : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (H2 : Matrix (Fin m2) (Fin n2) (ZMod 2)) :
    Matrix (Fin n1 × Fin m2) ((Fin n1 × Fin n2) ⊕ (Fin m1 × Fin m2)) (ZMod 2) :=
  fun (j1, i2) q =>
    match q with
    | Sum.inl (j1', j2) => if j1 = j1' then H2 i2 j2 else 0
    | Sum.inr (i1, i2') => if i2 = i2' then H1 i1 j1 else 0

lemma hgp_ortho_raw {m1 n1 m2 n2 : ℕ}
    (H1 : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (H2 : Matrix (Fin m2) (Fin n2) (ZMod 2)) :
    hgpHXRaw H1 H2 * (hgpHZRaw H1 H2).transpose = 0 := by
  ext ⟨i1, j2⟩ ⟨j1, i2⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type, hgpHXRaw, hgpHZRaw]
  have hL : (∑ x : Fin n1, ∑ y : Fin n2,
      (if j2 = y then H1 i1 x else 0) * (if j1 = x then H2 i2 y else 0)) =
      H1 i1 j1 * H2 i2 j2 := by
    rw [Finset.sum_eq_single j1]
    · rw [Finset.sum_eq_single j2]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ j2) h
    · intro x _ hx
      simp [Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ j1) h
  have hR : (∑ x : Fin m1, ∑ y : Fin m2,
      (if i1 = x then H2 y j2 else 0) * (if i2 = y then H1 x j1 else 0)) =
      H2 i2 j2 * H1 i1 j1 := by
    rw [Finset.sum_eq_single i1]
    · rw [Finset.sum_eq_single i2]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ i2) h
    · intro x _ hx
      simp [Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ i1) h
  rw [hL, hR, mul_comm (H2 i2 j2) (H1 i1 j1)]
  exact CharTwo.add_self_eq_zero (H1 i1 j1 * H2 i2 j2)

/-- Reindexed X parity-check matrix of `hgpCSS H1 H2`. -/
def hgpHX {m1 n1 m2 n2 : ℕ}
    (H1 : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (H2 : Matrix (Fin m2) (Fin n2) (ZMod 2)) :
    Matrix (Fin (m1 * n2)) (Fin (n1 * n2 + m1 * m2)) (ZMod 2) :=
  (hgpHXRaw H1 H2).reindex (hgpRXEquiv m1 n2) (hgpQEquiv n1 n2 m1 m2)

/-- Reindexed Z parity-check matrix of `hgpCSS H1 H2`. -/
def hgpHZ {m1 n1 m2 n2 : ℕ}
    (H1 : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (H2 : Matrix (Fin m2) (Fin n2) (ZMod 2)) :
    Matrix (Fin (n1 * m2)) (Fin (n1 * n2 + m1 * m2)) (ZMod 2) :=
  (hgpHZRaw H1 H2).reindex (hgpRZEquiv n1 m2) (hgpQEquiv n1 n2 m1 m2)

/-- Tillich–Zémor hypergraph product CSS code `hgpCSS H1 H2`. -/
def hgpCSS {m1 n1 m2 n2 : ℕ}
    (H1 : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (H2 : Matrix (Fin m2) (Fin n2) (ZMod 2)) :
    CSSCode (n1 * n2 + m1 * m2) (m1 * n2) (n1 * m2) where
  hx := hgpHX H1 H2
  hz := hgpHZ H1 H2
  ortho := by
    ext r1 r2
    simp only [hgpHX, hgpHZ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.toFun_as_coe, Matrix.zero_apply]
    rw [Fintype.sum_equiv (hgpQEquiv n1 n2 m1 m2).symm
      (fun q => hgpHXRaw H1 H2 ((hgpRXEquiv m1 n2).symm r1) ((hgpQEquiv n1 n2 m1 m2).symm q) *
                hgpHZRaw H1 H2 ((hgpRZEquiv n1 m2).symm r2) ((hgpQEquiv n1 n2 m1 m2).symm q))
      (fun q => hgpHXRaw H1 H2 ((hgpRXEquiv m1 n2).symm r1) q *
                hgpHZRaw H1 H2 ((hgpRZEquiv n1 m2).symm r2) q)
      (fun _ => rfl)]
    have h0 := congr_fun (congr_fun (hgp_ortho_raw H1 H2) ((hgpRXEquiv m1 n2).symm r1))
      ((hgpRZEquiv n1 m2).symm r2)
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using h0

end RawHGP

/-! ## LDPC Degree & Rate Theorems -/

section HGPLDPC

private lemma card_filter_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : β → Prop) [DecidablePred p] [DecidablePred (fun a => p (e a))] :
    (Finset.univ.filter p).card = (Finset.univ.filter fun a => p (e a)).card := by
  refine Finset.card_bij (fun b _ => e.symm b) ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hb ⊢
    exact hb
  · intro b1 _ b2 _ h
    exact e.symm.injective h
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact ⟨e a, by simp [ha], by simp⟩

private lemma card_filter_sum {α β : Type*} [Fintype α] [Fintype β]
    (p : α ⊕ β → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (Finset.univ.filter fun a => p (Sum.inl a)).card +
      (Finset.univ.filter fun b => p (Sum.inr b)).card := by
  classical
  have hdisj : Disjoint
      ((Finset.univ.filter fun a : α => p (Sum.inl a)).image Sum.inl)
      ((Finset.univ.filter fun b : β => p (Sum.inr b)).image Sum.inr) := by
    rw [Finset.disjoint_left]; simp
  have hun : Finset.univ.filter p =
      (Finset.univ.filter fun a : α => p (Sum.inl a)).image Sum.inl ∪
      (Finset.univ.filter fun b : β => p (Sum.inr b)).image Sum.inr := by
    ext q
    cases q with
    | inl a => simp
    | inr b => simp
  calc (Finset.univ.filter p).card
      = _ := congrArg Finset.card hun
    _ = _ := Finset.card_union_of_disjoint hdisj
    _ = _ := by
      rw [Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective]

private lemma card_filter_prod_fst {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (b0 : β) (f : α → ZMod 2) :
    (Finset.univ.filter fun p : α × β => (if b0 = p.2 then f p.1 else 0) ≠ 0).card ≤
      (Finset.univ.filter fun a : α => f a ≠ 0).card := by
  refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
  · intro ⟨a, b⟩ hp
    obtain ⟨_, hp'⟩ := Finset.mem_filter.mp hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    by_cases h : b0 = b
    · simpa [h] using hp'
    · exfalso; simp [h] at hp'
  · intro ⟨a1, b1⟩ hp1 ⟨a2, b2⟩ hp2 hfst
    obtain ⟨_, hp1'⟩ := Finset.mem_filter.mp hp1
    obtain ⟨_, hp2'⟩ := Finset.mem_filter.mp hp2
    have hb1 : b0 = b1 := by by_contra h; simp [h] at hp1'
    have hb2 : b0 = b2 := by by_contra h; simp [h] at hp2'
    exact Prod.ext hfst (hb1.symm.trans hb2)

private lemma card_filter_prod_snd {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (a0 : α) (f : β → ZMod 2) :
    (Finset.univ.filter fun p : α × β => (if a0 = p.1 then f p.2 else 0) ≠ 0).card ≤
      (Finset.univ.filter fun b : β => f b ≠ 0).card := by
  refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
  · intro ⟨a, b⟩ hp
    obtain ⟨_, hp'⟩ := Finset.mem_filter.mp hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    by_cases h : a0 = a
    · simpa [h] using hp'
    · exfalso; simp [h] at hp'
  · intro ⟨a1, b1⟩ hp1 ⟨a2, b2⟩ hp2 hsnd
    obtain ⟨_, hp1'⟩ := Finset.mem_filter.mp hp1
    obtain ⟨_, hp2'⟩ := Finset.mem_filter.mp hp2
    have ha1 : a0 = a1 := by by_contra h; simp [h] at hp1'
    have ha2 : a0 = a2 := by by_contra h; simp [h] at hp2'
    exact Prod.ext (ha1.symm.trans ha2) hsnd

lemma hgp_isLDPC {m1 n1 m2 n2 r1 c1 r2 c2 : ℕ}
    (H1 : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (H2 : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (h1r : ∀ i, rowWeight H1 i ≤ r1) (h1c : ∀ j, colWeight H1 j ≤ c1)
    (h2r : ∀ i, rowWeight H2 i ≤ r2) (h2c : ∀ j, colWeight H2 j ≤ c2) :
    (hgpCSS H1 H2).IsLDPC (max (r1 + c2) (r2 + c1)) (max (max c1 c2) (max r1 r2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rcases (hgpRXEquiv m1 n2).surjective i with ⟨⟨i1, j2⟩, rfl⟩
    unfold rowWeight hammingWeightZ2 hgpCSS hgpHX
    rw [card_filter_equiv (hgpQEquiv n1 n2 m1 m2)]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.toFun_as_coe,
      Equiv.symm_apply_apply, hgpHXRaw]
    rw [card_filter_sum]
    have hl := card_filter_prod_fst j2 (fun j1 => H1 i1 j1)
    have hr := card_filter_prod_snd i1 (fun i2 => H2 i2 j2)
    have hsum : (Finset.univ.filter fun j1 => H1 i1 j1 ≠ 0).card +
        (Finset.univ.filter fun i2 => H2 i2 j2 ≠ 0).card ≤ r1 + c2 :=
      Nat.add_le_add (h1r i1) (h2c j2)
    exact (Nat.add_le_add hl hr).trans (hsum.trans (le_max_left _ _))
  · intro j
    rcases (hgpQEquiv n1 n2 m1 m2).surjective j with ⟨q, rfl⟩
    unfold colWeight hammingWeightZ2 hgpCSS hgpHX
    rw [card_filter_equiv (hgpRXEquiv m1 n2)]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.toFun_as_coe,
      Equiv.symm_apply_apply, hgpHXRaw]
    cases q with
    | inl p =>
      rcases p with ⟨j1, j2⟩
      have hswap : (Finset.univ.filter fun x : Fin m1 × Fin n2 =>
          (if x.2 = j2 then H1 x.1 j1 else 0) ≠ 0) =
          Finset.univ.filter fun x : Fin m1 × Fin n2 =>
            (if j2 = x.2 then H1 x.1 j1 else 0) ≠ 0 := by
        ext x; simp [eq_comm]
      rw [hswap]
      exact ((card_filter_prod_fst j2 (fun i1 => H1 i1 j1)).trans (h1c j1)).trans
        ((le_max_left c1 c2).trans (le_max_left _ _))
    | inr p =>
      rcases p with ⟨i1, i2⟩
      have hswap : (Finset.univ.filter fun x : Fin m1 × Fin n2 =>
          (if x.1 = i1 then H2 i2 x.2 else 0) ≠ 0) =
          Finset.univ.filter fun x : Fin m1 × Fin n2 =>
            (if i1 = x.1 then H2 i2 x.2 else 0) ≠ 0 := by
        ext x; simp [eq_comm]
      rw [hswap]
      exact ((card_filter_prod_snd i1 (fun j2 => H2 i2 j2)).trans (h2r i2)).trans
        ((le_max_right r1 r2).trans (le_max_right _ _))
  · intro i
    rcases (hgpRZEquiv n1 m2).surjective i with ⟨⟨j1, i2⟩, rfl⟩
    unfold rowWeight hammingWeightZ2 hgpCSS hgpHZ
    rw [card_filter_equiv (hgpQEquiv n1 n2 m1 m2)]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.toFun_as_coe,
      Equiv.symm_apply_apply, hgpHZRaw]
    rw [card_filter_sum]
    have hl := card_filter_prod_snd j1 (fun j2 => H2 i2 j2)
    have hr := card_filter_prod_fst i2 (fun i1 => H1 i1 j1)
    have hsum : (Finset.univ.filter fun j2 => H2 i2 j2 ≠ 0).card +
        (Finset.univ.filter fun i1 => H1 i1 j1 ≠ 0).card ≤ r2 + c1 :=
      Nat.add_le_add (h2r i2) (h1c j1)
    exact (Nat.add_le_add hl hr).trans (hsum.trans (le_max_right _ _))
  · intro j
    rcases (hgpQEquiv n1 n2 m1 m2).surjective j with ⟨q, rfl⟩
    unfold colWeight hammingWeightZ2 hgpCSS hgpHZ
    rw [card_filter_equiv (hgpRZEquiv n1 m2)]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.toFun_as_coe,
      Equiv.symm_apply_apply, hgpHZRaw]
    cases q with
    | inl p =>
      rcases p with ⟨j1, j2⟩
      have hswap : (Finset.univ.filter fun x : Fin n1 × Fin m2 =>
          (if x.1 = j1 then H2 x.2 j2 else 0) ≠ 0) =
          Finset.univ.filter fun x : Fin n1 × Fin m2 =>
            (if j1 = x.1 then H2 x.2 j2 else 0) ≠ 0 := by
        ext x; simp [eq_comm]
      rw [hswap]
      exact ((card_filter_prod_snd j1 (fun i2 => H2 i2 j2)).trans (h2c j2)).trans
        ((le_max_right c1 c2).trans (le_max_left _ _))
    | inr p =>
      rcases p with ⟨i1, i2⟩
      have hswap : (Finset.univ.filter fun x : Fin n1 × Fin m2 =>
          (if x.2 = i2 then H1 i1 x.1 else 0) ≠ 0) =
          Finset.univ.filter fun x : Fin n1 × Fin m2 =>
            (if i2 = x.2 then H1 i1 x.1 else 0) ≠ 0 := by
        ext x; simp [eq_comm]
      rw [hswap]
      exact ((card_filter_prod_fst i2 (fun j1 => H1 i1 j1)).trans (h1r i1)).trans
        ((le_max_left r1 r2).trans (le_max_right _ _))

lemma hgp_logicalDim_ge {m1 n1 m2 n2 : ℕ}
    (H1 : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (H2 : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (h1 : m1 ≤ n1) (h2 : m2 ≤ n2) :
    (n1 - m1) * (n2 - m2) ≤ (hgpCSS H1 H2).logicalDim := by
  have hdim := (hgpCSS H1 H2).css_logicalDim_ge
  have hid : (n1 - m1) * (n2 - m2) + m1 * n2 + n1 * m2 = n1 * n2 + m1 * m2 := by
    zify [h1, h2]; ring
  omega

lemma hgp_self_rate_ge {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (hm : m < n) :
    0 < (((n : ℝ) - m) ^ 2) / ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) ∧
    (((n : ℝ) - m) ^ 2) / ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) ≤ (hgpCSS H H).rate := by
  have hlt : (m : ℝ) < n := by exact_mod_cast hm
  have hsub : (0 : ℝ) < (n : ℝ) - m := sub_pos.mpr hlt
  have hden_pos : (0 : ℝ) < (n : ℝ) ^ 2 + (m : ℝ) ^ 2 := by
    have hn : (0 : ℝ) < n := lt_of_le_of_lt (Nat.cast_nonneg m) hlt
    positivity
  refine ⟨div_pos (pow_pos hsub 2) hden_pos, ?_⟩
  unfold CSSCode.rate
  have hk : (((n - m) * (n - m) : ℕ) : ℝ) ≤ ((hgpCSS H H).logicalDim : ℝ) := by
    exact_mod_cast hgp_logicalDim_ge H H hm.le hm.le
  have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - m := Nat.cast_sub hm.le
  have hden : ((n * n + m * m : ℕ) : ℝ) = (n : ℝ) ^ 2 + (m : ℝ) ^ 2 := by
    push_cast; ring
  rw [hden]
  apply div_le_div_of_nonneg_right _ hden_pos.le
  calc (((n : ℝ) - m) ^ 2) = ((n - m : ℕ) : ℝ) * ((n - m : ℕ) : ℝ) := by rw [hcast]; ring
    _ = (((n - m) * (n - m) : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ((hgpCSS H H).logicalDim : ℝ) := hk

end HGPLDPC

/-! ## Tillich–Zémor HGP Distance Theorem -/

section HGPDistance

private lemma linearMap_factor_of_ker_le {K V W U : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]
    (L : V →ₗ[K] W) (M : V →ₗ[K] U) (hker : LinearMap.ker L ≤ LinearMap.ker M) :
    ∃ Q : W →ₗ[K] U, Q.comp L = M := by
  obtain ⟨S, hS⟩ := Submodule.exists_isCompl (LinearMap.range L)
  have hb := Module.Free.chooseBasis K (LinearMap.range L)
  let sec : LinearMap.range L →ₗ[K] V :=
    hb.constr K (fun i => Classical.choose (hb i).2)
  have hsec : ∀ y : LinearMap.range L, L (sec y) = y.1 := by
    intro y
    have hy : y ∈ Submodule.span K (Set.range hb) := by
      rw [hb.span_eq]
      exact Submodule.mem_top
    refine Submodule.span_induction (p := fun y _ => L (sec y) = y.1) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨i, rfl⟩
      simp only [sec, Module.Basis.constr_basis]
      exact Classical.choose_spec (hb i).2
    · simp
    · intro a b _ _ ha hb'
      rw [map_add, map_add]
      change (L (sec a) : W) + L (sec b) = (a : W) + b
      rw [ha, hb']
    · intro c a _ ha
      rw [map_smul, map_smul]
      change c • (L (sec a) : W) = c • (a : W)
      rw [ha]
  let qRange : LinearMap.range L →ₗ[K] U := M.comp sec
  let proj : W →ₗ[K] LinearMap.range L := Submodule.projectionOnto (LinearMap.range L) S hS
  let Q : W →ₗ[K] U := qRange.comp proj
  refine ⟨Q, ?_⟩
  ext v
  simp only [LinearMap.comp_apply, Q, qRange, proj]
  have hmem : L v ∈ LinearMap.range L := LinearMap.mem_range_self L v
  have hproj : Submodule.projectionOnto (LinearMap.range L) S hS (L v) = ⟨L v, hmem⟩ :=
    Submodule.projectionOnto_apply_left hS ⟨L v, hmem⟩
  rw [hproj]
  have hdiff : v - sec ⟨L v, hmem⟩ ∈ LinearMap.ker L := by
    rw [LinearMap.mem_ker, map_sub, hsec, sub_self]
  have hM := hker hdiff
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hM
  exact hM.symm

private lemma extend_on_range_compl {K V W U V2 : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup U] [Module K U] [AddCommGroup V2] [Module K V2]
    (L : V →ₗ[K] W) (P2 P1 : W →ₗ[K] U) :
    ∃ P : W →ₗ[K] U,
      (∀ z : V, P (L z) = P2 (L z)) ∧
      (∀ H : U →ₗ[K] V2,
        H.comp (P2.comp L) = H.comp (P1.comp L) → H.comp P = H.comp P1) := by
  obtain ⟨S, hS⟩ := Submodule.exists_isCompl (LinearMap.range L)
  let proj : W →ₗ[K] LinearMap.range L := Submodule.projectionOnto (LinearMap.range L) S hS
  let pR : W →ₗ[K] W := (LinearMap.range L).subtype.comp proj
  let pS : W →ₗ[K] W := LinearMap.id - pR
  let P : W →ₗ[K] U := P2.comp pR + P1.comp pS
  refine ⟨P, ?_, ?_⟩
  · intro z
    have hz : L z ∈ LinearMap.range L := LinearMap.mem_range_self L z
    have hpR : pR (L z) = L z := by
      change (LinearMap.range L).subtype (proj (↑(⟨L z, hz⟩ : LinearMap.range L))) = L z
      rw [Submodule.projectionOnto_apply_left hS ⟨L z, hz⟩]
      rfl
    have hpS : pS (L z) = 0 := by
      simp [pS, hpR]
    simp [P, hpR, hpS]
  · intro H hEq
    ext w
    have hwR : pR w ∈ LinearMap.range L := (proj w).2
    rcases hwR with ⟨z, hz⟩
    have hEqz := LinearMap.congr_fun hEq z
    simp only [LinearMap.comp_apply] at hEqz
    rw [hz] at hEqz
    simp only [P, pS, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.id_apply, map_add, map_sub]
    rw [hEqz, add_sub_cancel]

private lemma linearMap_eq_mulVecLin {m n : ℕ}
    (f : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)) :
    ∃ A : Matrix (Fin m) (Fin n) (ZMod 2), A.mulVecLin = f := by
  refine ⟨Matrix.of fun i j => f (Pi.single j 1) i, ?_⟩
  apply LinearMap.ext
  intro x
  funext i
  change ((Matrix.of fun i j => f (Pi.single j 1) i) *ᵥ x) i = f x i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  have hx : x = ∑ j : Fin n, x j • Pi.single j (1 : ZMod 2) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma matrix_eq_of_mulVecLin {m n : ℕ} (A B : Matrix (Fin m) (Fin n) (ZMod 2))
    (h : A.mulVecLin = B.mulVecLin) : A = B := by
  ext i j
  have hc := congrFun (LinearMap.congr_fun h (Pi.single j 1)) i
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using hc

private lemma mulVecLin_comp {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) (ZMod 2)) (B : Matrix (Fin m) (Fin n) (ZMod 2)) :
    (A * B).mulVecLin = A.mulVecLin.comp B.mulVecLin := by
  apply LinearMap.ext
  intro x
  funext i
  simp [Matrix.mulVec_mulVec]

private def weightProd {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) : ℕ :=
  (Finset.univ.filter fun p : Fin m × Fin n => M p.1 p.2 ≠ 0).card

private lemma weight_vecMul_le_weightProd {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) (y : Fin m → ZMod 2) :
    hammingWeightZ2 (y ᵥ* M) ≤ weightProd M := by
  classical
  unfold hammingWeightZ2 weightProd
  set T := Finset.univ.filter fun p : Fin m × Fin n => M p.1 p.2 ≠ 0
  have hsub : (Finset.univ.filter fun j : Fin n => (y ᵥ* M) j ≠ 0) ⊆ T.image Prod.snd := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hj
    have hex : ∃ i : Fin m, M i j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hj (by simp [Matrix.vecMul, dotProduct, hall])
    rcases hex with ⟨i, hi⟩
    exact Finset.mem_image.mpr ⟨(i, j), by simp [T, hi], rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private lemma weight_mulVec_le_weightProd {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) (z : Fin n → ZMod 2) :
    hammingWeightZ2 (M *ᵥ z) ≤ weightProd M := by
  classical
  unfold hammingWeightZ2 weightProd
  set T := Finset.univ.filter fun p : Fin m × Fin n => M p.1 p.2 ≠ 0
  have hsub : (Finset.univ.filter fun i : Fin m => (M *ᵥ z) i ≠ 0) ⊆ T.image Prod.fst := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hi
    have hex : ∃ j : Fin n, M i j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hi (by simp [Matrix.mulVec, dotProduct, hall])
    rcases hex with ⟨j, hj⟩
    exact Finset.mem_image.mpr ⟨(i, j), by simp [T, hj], rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private def pullU {m1 n1 m2 n2 : ℕ} (v : Fin (n1 * n2 + m1 * m2) → ZMod 2) :
    Matrix (Fin n1) (Fin n2) (ZMod 2) :=
  fun j1 j2 => v (hgpQEquiv n1 n2 m1 m2 (Sum.inl (j1, j2)))

private def pullW {m1 n1 m2 n2 : ℕ} (v : Fin (n1 * n2 + m1 * m2) → ZMod 2) :
    Matrix (Fin m1) (Fin m2) (ZMod 2) :=
  fun i1 i2 => v (hgpQEquiv n1 n2 m1 m2 (Sum.inr (i1, i2)))

private lemma hammingWeight_eq_weightProd {m1 n1 m2 n2 : ℕ}
    (v : Fin (n1 * n2 + m1 * m2) → ZMod 2) :
    hammingWeightZ2 v = weightProd (pullU v) + weightProd (pullW v) := by
  unfold hammingWeightZ2 weightProd pullU pullW
  rw [card_filter_equiv (hgpQEquiv n1 n2 m1 m2)]
  rw [card_filter_sum]

private lemma mem_kerZ_iff_matEq {m1 n1 m2 n2 : ℕ}
    (H1 : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (H2 : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (v : Fin (n1 * n2 + m1 * m2) → ZMod 2) :
    v ∈ (hgpCSS H1 H2).kerZ ↔ pullU v * H2.transpose = H1.transpose * pullW v := by
  rw [CSSCode.kerZ, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have row_id : ∀ (j1 : Fin n1) (i2 : Fin m2),
      ((hgpCSS H1 H2).hz *ᵥ v) (hgpRZEquiv n1 m2 (j1, i2)) =
        (pullU v * H2.transpose) j1 i2 + (H1.transpose * pullW v) j1 i2 := by
    intro j1 i2
    simp only [hgpCSS, hgpHZ, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.toFun_as_coe, Equiv.symm_apply_apply]
    rw [← Fintype.sum_equiv (hgpQEquiv n1 n2 m1 m2)
      (fun q => hgpHZRaw H1 H2 (j1, i2) q * v (hgpQEquiv n1 n2 m1 m2 q))
      (fun r => hgpHZRaw H1 H2 (j1, i2) ((hgpQEquiv n1 n2 m1 m2).symm r) * v r)
      (fun q => by simp)]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, hgpHZRaw]
    have hL : (∑ x : Fin n1, ∑ y : Fin n2,
        (if j1 = x then H2 i2 y else 0) * v (hgpQEquiv n1 n2 m1 m2 (Sum.inl (x, y)))) =
        (pullU v * H2.transpose) j1 i2 := by
      rw [Finset.sum_eq_single j1]
      · simp [Matrix.mul_apply, Matrix.transpose_apply, pullU, mul_comm]
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ j1) h
    have hR : (∑ x : Fin m1, ∑ y : Fin m2,
        (if i2 = y then H1 x j1 else 0) * v (hgpQEquiv n1 n2 m1 m2 (Sum.inr (x, y)))) =
        (H1.transpose * pullW v) j1 i2 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, pullW]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single i2]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ i2) h
    rw [hL, hR]
  constructor
  · intro hv
    ext j1 i2
    have h0 := congrFun hv (hgpRZEquiv n1 m2 (j1, i2))
    rw [row_id j1 i2, Pi.zero_apply] at h0
    exact CharTwo.add_eq_zero.mp h0
  · intro heq
    ext r
    rcases (hgpRZEquiv n1 m2).surjective r with ⟨⟨j1, i2⟩, rfl⟩
    rw [row_id j1 i2, Pi.zero_apply, heq]
    exact CharTwo.add_self_eq_zero _

private lemma mem_kerX_iff_matEq {m1 n1 m2 n2 : ℕ}
    (H1 : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (H2 : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (v : Fin (n1 * n2 + m1 * m2) → ZMod 2) :
    v ∈ (hgpCSS H1 H2).kerX ↔ H1 * pullU v = pullW v * H2 := by
  rw [CSSCode.kerX, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have row_id : ∀ (i1 : Fin m1) (j2 : Fin n2),
      ((hgpCSS H1 H2).hx *ᵥ v) (hgpRXEquiv m1 n2 (i1, j2)) =
        (H1 * pullU v) i1 j2 + (pullW v * H2) i1 j2 := by
    intro i1 j2
    simp only [hgpCSS, hgpHX, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.toFun_as_coe, Equiv.symm_apply_apply]
    rw [← Fintype.sum_equiv (hgpQEquiv n1 n2 m1 m2)
      (fun q => hgpHXRaw H1 H2 (i1, j2) q * v (hgpQEquiv n1 n2 m1 m2 q))
      (fun r => hgpHXRaw H1 H2 (i1, j2) ((hgpQEquiv n1 n2 m1 m2).symm r) * v r)
      (fun q => by simp)]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, hgpHXRaw]
    have hL : (∑ x : Fin n1, ∑ y : Fin n2,
        (if j2 = y then H1 i1 x else 0) * v (hgpQEquiv n1 n2 m1 m2 (Sum.inl (x, y)))) =
        (H1 * pullU v) i1 j2 := by
      simp only [Matrix.mul_apply, pullU]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single j2]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ j2) h
    have hR : (∑ x : Fin m1, ∑ y : Fin m2,
        (if i1 = x then H2 y j2 else 0) * v (hgpQEquiv n1 n2 m1 m2 (Sum.inr (x, y)))) =
        (pullW v * H2) i1 j2 := by
      rw [Finset.sum_eq_single i1]
      · simp [Matrix.mul_apply, pullW, mul_comm]
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ i1) h
    rw [hL, hR]
  constructor
  · intro hv
    ext i1 j2
    have h0 := congrFun hv (hgpRXEquiv m1 n2 (i1, j2))
    rw [row_id i1 j2, Pi.zero_apply] at h0
    exact CharTwo.add_eq_zero.mp h0
  · intro heq
    ext r
    rcases (hgpRXEquiv m1 n2).surjective r with ⟨⟨i1, j2⟩, rfl⟩
    rw [row_id i1 j2, Pi.zero_apply, heq]
    exact CharTwo.add_self_eq_zero _

private lemma mem_imX_of_matProd {m1 n1 m2 n2 : ℕ}
    (H1 : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (H2 : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (v : Fin (n1 * n2 + m1 * m2) → ZMod 2)
    (P : Matrix (Fin m1) (Fin n2) (ZMod 2))
    (hU : pullU v = H1.transpose * P) (hW : pullW v = P * H2.transpose) :
    v ∈ (hgpCSS H1 H2).imX := by
  refine ⟨fun rx => let p := (hgpRXEquiv m1 n2).symm rx; P p.1 p.2, ?_⟩
  ext q
  rcases (hgpQEquiv n1 n2 m1 m2).surjective q with ⟨s, rfl⟩
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hgpCSS, hgpHX,
    Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.toFun_as_coe,
    Equiv.symm_apply_apply]
  rw [← Fintype.sum_equiv (hgpRXEquiv m1 n2)
    (fun r => hgpHXRaw H1 H2 r s * P r.1 r.2)
    (fun rx => hgpHXRaw H1 H2 ((hgpRXEquiv m1 n2).symm rx) s *
      P ((hgpRXEquiv m1 n2).symm rx).1 ((hgpRXEquiv m1 n2).symm rx).2)
    (fun r => by simp)]
  cases s with
  | inl p =>
    rcases p with ⟨j1, j2⟩
    have hu := congrFun (congrFun hU j1) j2
    simp only [pullU, Matrix.mul_apply, Matrix.transpose_apply] at hu
    rw [hu]
    simp only [Fintype.sum_prod_type, hgpHXRaw]
    refine Finset.sum_congr rfl fun i1 _ => ?_
    rw [Finset.sum_eq_single j2]
    · simp
    · intro y _ hy; rw [if_neg hy, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j2) h
  | inr p =>
    rcases p with ⟨i1, i2⟩
    have hw := congrFun (congrFun hW i1) i2
    simp only [pullW, Matrix.mul_apply, Matrix.transpose_apply] at hw
    rw [hw]
    simp only [Fintype.sum_prod_type, hgpHXRaw]
    rw [Finset.sum_eq_single i1]
    · simp [mul_comm]
    · intro x _ hx; rw [Finset.sum_eq_zero]; intro y _; rw [if_neg hx, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i1) h

private lemma mem_imZ_of_matProd {m1 n1 m2 n2 : ℕ}
    (H1 : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (H2 : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (v : Fin (n1 * n2 + m1 * m2) → ZMod 2)
    (P : Matrix (Fin n1) (Fin m2) (ZMod 2))
    (hU : pullU v = P * H2) (hW : pullW v = H1 * P) :
    v ∈ (hgpCSS H1 H2).imZ := by
  refine ⟨fun rz => let p := (hgpRZEquiv n1 m2).symm rz; P p.1 p.2, ?_⟩
  ext q
  rcases (hgpQEquiv n1 n2 m1 m2).surjective q with ⟨s, rfl⟩
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hgpCSS, hgpHZ,
    Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.toFun_as_coe,
    Equiv.symm_apply_apply]
  rw [← Fintype.sum_equiv (hgpRZEquiv n1 m2)
    (fun r => hgpHZRaw H1 H2 r s * P r.1 r.2)
    (fun rz => hgpHZRaw H1 H2 ((hgpRZEquiv n1 m2).symm rz) s *
      P ((hgpRZEquiv n1 m2).symm rz).1 ((hgpRZEquiv n1 m2).symm rz).2)
    (fun r => by simp)]
  cases s with
  | inl p =>
    rcases p with ⟨j1, j2⟩
    have hu := congrFun (congrFun hU j1) j2
    simp only [pullU, Matrix.mul_apply] at hu
    rw [hu]
    simp only [Fintype.sum_prod_type, hgpHZRaw]
    rw [Finset.sum_eq_single j1]
    · simp [mul_comm]
    · intro x _ hx; rw [Finset.sum_eq_zero]; intro y _; rw [if_neg hx, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j1) h
  | inr p =>
    rcases p with ⟨i1, i2⟩
    have hw := congrFun (congrFun hW i1) i2
    simp only [pullW, Matrix.mul_apply] at hw
    rw [hw]
    simp only [Fintype.sum_prod_type, hgpHZRaw]
    refine Finset.sum_congr rfl fun j1 _ => ?_
    rw [Finset.sum_eq_single i2]
    · simp
    · intro y _ hy; rw [if_neg hy, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i2) h

/-- Tillich–Zémor HGP minimum distance theorem. -/
theorem hgp_distance_ge {m1 n1 m2 n2 d : ℕ}
    (H1 : Matrix (Fin m1) (Fin n1) (ZMod 2))
    (H2 : Matrix (Fin m2) (Fin n2) (ZMod 2))
    (hd1 : ClassicalMinDist H1 d) (hd2 : ClassicalMinDist H2 d)
    (hd1T : ClassicalMinDist H1.transpose d) (hd2T : ClassicalMinDist H2.transpose d) :
    HasCSSDistance (hgpCSS H1 H2) d := by
  refine ⟨?_, ?_⟩
  · intro v hvKer hvNotIm
    have hEq : pullU v * H2.transpose = H1.transpose * pullW v :=
      (mem_kerZ_iff_matEq H1 H2 v).mp hvKer
    by_cases hy : ∀ y : Fin n1 → ZMod 2, H1 *ᵥ y = 0 → (pullU v).transpose *ᵥ y = 0
    · by_cases hz : ∀ z : Fin m2 → ZMod 2, H2.transpose *ᵥ z = 0 → pullW v *ᵥ z = 0
      · exfalso
        have hkerU : LinearMap.ker H1.mulVecLin ≤ LinearMap.ker (pullU v).transpose.mulVecLin :=
          fun y hyk => hy y (LinearMap.mem_ker.mp hyk)
        have hkerW : LinearMap.ker H2.transpose.mulVecLin ≤ LinearMap.ker (pullW v).mulVecLin :=
          fun z hzk => hz z (LinearMap.mem_ker.mp hzk)
        obtain ⟨Q1, hQ1⟩ := linearMap_factor_of_ker_le H1.mulVecLin (pullU v).transpose.mulVecLin hkerU
        obtain ⟨P1T, hP1T⟩ := linearMap_eq_mulVecLin Q1
        obtain ⟨Q2, hQ2⟩ := linearMap_factor_of_ker_le H2.transpose.mulVecLin (pullW v).mulVecLin hkerW
        obtain ⟨P2, hP2⟩ := linearMap_eq_mulVecLin Q2
        have hU : pullU v = H1.transpose * P1T.transpose := by
          have h1 : P1T * H1 = (pullU v).transpose :=
            matrix_eq_of_mulVecLin _ _ (by rw [mulVecLin_comp, hP1T, hQ1])
          have h2 := congrArg Matrix.transpose h1
          simpa [Matrix.transpose_mul] using h2.symm
        have hW : pullW v = P2 * H2.transpose :=
          (matrix_eq_of_mulVecLin _ _ (by rw [mulVecLin_comp, hP2, hQ2])).symm
        let P1 := P1T.transpose
        have hcomm : H1.transpose.mulVecLin.comp (P2.mulVecLin.comp H2.transpose.mulVecLin) =
            H1.transpose.mulVecLin.comp (P1.mulVecLin.comp H2.transpose.mulVecLin) := by
          have hmat : H1.transpose * (P2 * H2.transpose) = H1.transpose * (P1 * H2.transpose) := by
            rw [← hW, ← Matrix.mul_assoc, ← hU, hEq]
          rw [← mulVecLin_comp, ← mulVecLin_comp, ← mulVecLin_comp, ← mulVecLin_comp, hmat]
        obtain ⟨P_lin, hPR, hPL⟩ := extend_on_range_compl (V2 := Fin n1 → ZMod 2)
          H2.transpose.mulVecLin P2.mulVecLin P1.mulVecLin
        obtain ⟨P, hP⟩ := linearMap_eq_mulVecLin P_lin
        have hPW : pullW v = P * H2.transpose := by
          rw [hW]
          exact matrix_eq_of_mulVecLin _ _ (by
            rw [mulVecLin_comp, mulVecLin_comp, hP]
            exact LinearMap.ext (fun z => (hPR z).symm))
        have hPU : pullU v = H1.transpose * P := by
          have hcomp := hPL H1.transpose.mulVecLin hcomm
          rw [hU]
          exact matrix_eq_of_mulVecLin _ _ (by
            rw [mulVecLin_comp, mulVecLin_comp, hP, hcomp])
        exact hvNotIm (mem_imX_of_matProd H1 H2 v P hPU hPW)
      · push Not at hz
        rcases hz with ⟨z, hzKer, hzNe⟩
        have hxKer : H1.transpose *ᵥ (pullW v *ᵥ z) = 0 := by
          rw [Matrix.mulVec_mulVec, ← hEq, ← Matrix.mulVec_mulVec, hzKer, Matrix.mulVec_zero]
        have hd := hd1T (pullW v *ᵥ z) hxKer hzNe
        have hw := weight_mulVec_le_weightProd (pullW v) z
        rw [hammingWeight_eq_weightProd v]
        omega
    · push Not at hy
      rcases hy with ⟨y, hyKer, hyNe⟩
      have hxKer : H2 *ᵥ ((pullU v).transpose *ᵥ y) = 0 := by
        have ht : H2 * (pullU v).transpose = (pullW v).transpose * H1 := by
          have := congrArg Matrix.transpose hEq
          simpa [Matrix.transpose_mul] using this
        rw [Matrix.mulVec_mulVec, ht, ← Matrix.mulVec_mulVec, hyKer, Matrix.mulVec_zero]
      have hd := hd2 ((pullU v).transpose *ᵥ y) hxKer hyNe
      have hw : hammingWeightZ2 ((pullU v).transpose *ᵥ y) ≤ weightProd (pullU v) := by
        simpa [Matrix.mulVec_transpose] using weight_vecMul_le_weightProd (pullU v) y
      rw [hammingWeight_eq_weightProd v]
      omega
  · intro v hvKer hvNotIm
    have hEq : H1 * pullU v = pullW v * H2 :=
      (mem_kerX_iff_matEq H1 H2 v).mp hvKer
    by_cases hy : ∀ y : Fin n2 → ZMod 2, H2 *ᵥ y = 0 → pullU v *ᵥ y = 0
    · by_cases hz : ∀ z : Fin m1 → ZMod 2, H1.transpose *ᵥ z = 0 → (pullW v).transpose *ᵥ z = 0
      · exfalso
        have hkerU : LinearMap.ker H2.mulVecLin ≤ LinearMap.ker (pullU v).mulVecLin :=
          fun y hyk => hy y (LinearMap.mem_ker.mp hyk)
        have hkerW : LinearMap.ker H1.transpose.mulVecLin ≤ LinearMap.ker (pullW v).transpose.mulVecLin :=
          fun z hzk => hz z (LinearMap.mem_ker.mp hzk)
        obtain ⟨Q1, hQ1⟩ := linearMap_factor_of_ker_le H2.mulVecLin (pullU v).mulVecLin hkerU
        obtain ⟨P1, hP1⟩ := linearMap_eq_mulVecLin Q1
        obtain ⟨Q2, hQ2⟩ := linearMap_factor_of_ker_le H1.transpose.mulVecLin (pullW v).transpose.mulVecLin hkerW
        obtain ⟨P2T, hP2T⟩ := linearMap_eq_mulVecLin Q2
        have hU : pullU v = P1 * H2 :=
          (matrix_eq_of_mulVecLin _ _ (by rw [mulVecLin_comp, hP1, hQ1])).symm
        let P2 := P2T.transpose
        have hW : pullW v = H1 * P2 := by
          have h1 : P2T * H1.transpose = (pullW v).transpose :=
            matrix_eq_of_mulVecLin _ _ (by rw [mulVecLin_comp, hP2T, hQ2])
          have h2 := congrArg Matrix.transpose h1
          simpa [P2, Matrix.transpose_mul] using h2.symm
        have hcomm : H1.mulVecLin.comp (P1.mulVecLin.comp H2.mulVecLin) =
            H1.mulVecLin.comp (P2.mulVecLin.comp H2.mulVecLin) := by
          have hmat : H1 * (P1 * H2) = H1 * (P2 * H2) := by
            rw [← hU, hEq, hW, Matrix.mul_assoc]
          rw [← mulVecLin_comp, ← mulVecLin_comp, ← mulVecLin_comp, ← mulVecLin_comp, hmat]
        obtain ⟨P_lin, hPR, hPL⟩ := extend_on_range_compl (V2 := Fin m1 → ZMod 2)
          H2.mulVecLin P1.mulVecLin P2.mulVecLin
        obtain ⟨P, hP⟩ := linearMap_eq_mulVecLin P_lin
        have hPU : pullU v = P * H2 := by
          rw [hU]
          exact matrix_eq_of_mulVecLin _ _ (by
            rw [mulVecLin_comp, mulVecLin_comp, hP]
            exact LinearMap.ext (fun z => (hPR z).symm))
        have hPW : pullW v = H1 * P := by
          have hcomp := hPL H1.mulVecLin hcomm
          rw [hW]
          exact matrix_eq_of_mulVecLin _ _ (by
            rw [mulVecLin_comp, mulVecLin_comp, hP, hcomp])
        exact hvNotIm (mem_imZ_of_matProd H1 H2 v P hPU hPW)
      · push Not at hz
        rcases hz with ⟨z, hzKer, hzNe⟩
        have hxKer : H2.transpose *ᵥ ((pullW v).transpose *ᵥ z) = 0 := by
          have ht : H2.transpose * (pullW v).transpose = (pullU v).transpose * H1.transpose := by
            have h1 := congrArg Matrix.transpose hEq
            simpa [Matrix.transpose_mul] using h1.symm
          rw [Matrix.mulVec_mulVec, ht, ← Matrix.mulVec_mulVec, hzKer, Matrix.mulVec_zero]
        have hd := hd2T ((pullW v).transpose *ᵥ z) hxKer hzNe
        have hw : hammingWeightZ2 ((pullW v).transpose *ᵥ z) ≤ weightProd (pullW v) := by
          simpa [Matrix.mulVec_transpose] using weight_vecMul_le_weightProd (pullW v) z
        rw [hammingWeight_eq_weightProd v]
        omega
    · push Not at hy
      rcases hy with ⟨y, hyKer, hyNe⟩
      have hxKer : H1 *ᵥ (pullU v *ᵥ y) = 0 := by
        rw [Matrix.mulVec_mulVec, hEq, ← Matrix.mulVec_mulVec, hyKer, Matrix.mulVec_zero]
      have hd := hd1 (pullU v *ᵥ y) hxKer hyNe
      have hw := weight_mulVec_le_weightProd (pullU v) y
      rw [hammingWeight_eq_weightProd v]
      omega

end HGPDistance

/-! ## Generic `Valid` Syndrome-Extraction Circuit with Constant Ancilla Overhead -/

section SyndromeCirc

private def cssDataQ {n mx mz : ℕ} (j : Fin n) : Fin (n + mx + mz) :=
  ⟨j.val, by omega⟩

private def cssXQ {n mx mz : ℕ} (i : Fin mx) : Fin (n + mx + mz) :=
  ⟨n + i.val, by omega⟩

private def cssZQ {n mx mz : ℕ} (i : Fin mz) : Fin (n + mx + mz) :=
  ⟨n + mx + i.val, by omega⟩

private lemma cssDataQ_inj {n mx mz : ℕ} : Function.Injective (@cssDataQ n mx mz) :=
  fun _ _ h => Fin.ext (by simpa [cssDataQ] using congrArg Fin.val h)

private lemma cssXQ_inj {n mx mz : ℕ} : Function.Injective (@cssXQ n mx mz) :=
  fun _ _ h => Fin.ext (by have hv := congrArg Fin.val h; simp [cssXQ] at hv; omega)

private lemma cssZQ_inj {n mx mz : ℕ} : Function.Injective (@cssZQ n mx mz) :=
  fun _ _ h => Fin.ext (by have hv := congrArg Fin.val h; simp [cssZQ] at hv; omega)

private def xCheckTicks {n mx mz : ℕ} (C : CSSCode n mx mz) (i : Fin mx) :
    List (List (OpH (n + mx + mz))) :=
  [[.prepX (cssXQ i)]] ++
    ((List.finRange n).filter fun j => decide (C.hx i j ≠ 0)).map
      (fun j => [.cx (cssXQ i) (cssDataQ j)]) ++
    [[.measX (cssXQ i)]]

private def zCheckTicks {n mx mz : ℕ} (C : CSSCode n mx mz) (i : Fin mz) :
    List (List (OpH (n + mx + mz))) :=
  [[.prepZ (cssZQ i)]] ++
    ((List.finRange n).filter fun j => decide (C.hz i j ≠ 0)).map
      (fun j => [.cx (cssDataQ j) (cssZQ i)]) ++
    [[.measZ (cssZQ i)]]

/-- Sequential ancilla-retiring syndrome-extraction circuit for any `CSSCode n mx mz`. -/
def cssSyndromeCirc {n mx mz : ℕ} (C : CSSCode n mx mz) : CircuitH (n + mx + mz) where
  ticks :=
    [(List.finRange n).map fun j => .prepZ (cssDataQ j)] ++
      ((List.finRange mx).flatMap (xCheckTicks C) ++
       (List.finRange mz).flatMap (zCheckTicks C) ++
       [(List.finRange n).map fun j => .measZ (cssDataQ j)])

lemma cssSyndromeCirc_cxok {n mx mz : ℕ} (C : CSSCode n mx mz) :
    CXOkH (cssSyndromeCirc C) := by
  intro op hop c t hce
  subst hce
  simp only [CircuitH.locs, List.mem_flatten, List.mem_map, Prod.exists] at hop
  rcases hop with ⟨l, ⟨tk, k, hmem, rfl⟩, hop⟩
  simp only [List.mem_append] at hop
  rcases hop with hop | hop
  · have hzip := List.mem_zipIdx hmem
    have htk : tk ∈ (cssSyndromeCirc C).ticks := by
      simpa [hzip.2.2] using List.getElem_mem (by omega : k - 0 < (cssSyndromeCirc C).ticks.length)
    simp only [cssSyndromeCirc, List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
      List.mem_flatMap, List.mem_finRange, List.not_mem_nil, or_false, true_and] at htk
    rcases htk with rfl | ((⟨i, hti⟩ | ⟨i, hti⟩) | rfl)
    · simp only [List.mem_map] at hop; rcases hop with ⟨j, _, h⟩; cases h
    · simp only [xCheckTicks, List.mem_append, List.mem_singleton, List.mem_map] at hti
      rcases hti with (rfl | ⟨j, _, rfl⟩) | rfl
      · simp at hop
      · simp only [List.mem_singleton, OpH.cx.injEq] at hop
        rcases hop with ⟨rfl, rfl⟩
        intro he; have hv := congrArg Fin.val he; simp [cssXQ, cssDataQ] at hv; omega
      · simp at hop
    · simp only [zCheckTicks, List.mem_append, List.mem_singleton, List.mem_map] at hti
      rcases hti with (rfl | ⟨j, _, rfl⟩) | rfl
      · simp at hop
      · simp only [List.mem_singleton, OpH.cx.injEq] at hop
        rcases hop with ⟨rfl, rfl⟩
        intro he; have hv := congrArg Fin.val he; simp [cssZQ, cssDataQ] at hv; omega
      · simp at hop
    · simp only [List.mem_map] at hop; rcases hop with ⟨j, _, h⟩; cases h
  · simp only [CircuitH.idles, List.mem_map] at hop
    rcases hop with ⟨q, _, h⟩; cases h

private lemma xCheckTicks_preps {n mx mz : ℕ} (C : CSSCode n mx mz) (i : Fin mx) :
    (((xCheckTicks C i).flatten.filter OpH.isPrep).flatMap OpH.qubits) = [cssXQ i] := by
  simp [xCheckTicks, List.flatMap_map, List.map_map, Function.comp_def, OpH.isPrep, OpH.qubits]

private lemma zCheckTicks_preps {n mx mz : ℕ} (C : CSSCode n mx mz) (i : Fin mz) :
    (((zCheckTicks C i).flatten.filter OpH.isPrep).flatMap OpH.qubits) = [cssZQ i] := by
  simp [zCheckTicks, List.flatMap_map, List.map_map, Function.comp_def, OpH.isPrep, OpH.qubits]

private lemma xCheckTicks_meas {n mx mz : ℕ} (C : CSSCode n mx mz) (i : Fin mx) :
    (((xCheckTicks C i).flatten.filter OpH.isMeas).flatMap OpH.qubits) = [cssXQ i] := by
  simp [xCheckTicks, List.flatMap_map, List.map_map, Function.comp_def, OpH.isMeas, OpH.qubits]

private lemma zCheckTicks_meas {n mx mz : ℕ} (C : CSSCode n mx mz) (i : Fin mz) :
    (((zCheckTicks C i).flatten.filter OpH.isMeas).flatMap OpH.qubits) = [cssZQ i] := by
  simp [zCheckTicks, List.flatMap_map, List.map_map, Function.comp_def, OpH.isMeas, OpH.qubits]

private lemma perm_finRange_of_nodup {tot : ℕ} {l : List (Fin tot)}
    (hn : l.Nodup) (hm : ∀ q : Fin tot, q ∈ l) : l.Perm (List.finRange tot) :=
  (List.perm_ext_iff_of_nodup hn (List.nodup_finRange tot)).mpr fun q => by
    simp [hm q]

/-- A contiguous ancilla block `[prep a] ++ cxs ++ [meas a]` and its valid/live properties. -/
private structure AncBlock (n tot : ℕ) where
  anc : Fin tot
  hanc : n ≤ anc.val
  pre : OpH tot
  hpreP : pre.isPrep = true
  hpreM : pre.isMeas = false
  hpreQ : pre.qubits = [anc]
  cxs : List (List (OpH tot))
  hcxs : ∀ tk ∈ cxs, ∃ j : Fin n, ∃ op ∈ [OpH.cx anc ⟨j.val, by omega⟩,
      OpH.cx ⟨j.val, by omega⟩ anc], tk = [op]
  post : OpH tot
  hpostM : post.isMeas = true
  hpostP : post.isPrep = false
  hpostQ : post.qubits = [anc]

private def AncBlock.ticks {n tot : ℕ} (b : AncBlock n tot) : List (List (OpH tot)) :=
  [[b.pre]] ++ b.cxs ++ [[b.post]]

private def cssBlocks {n mx mz : ℕ} (C : CSSCode n mx mz) : List (AncBlock n (n + mx + mz)) :=
  (List.finRange mx).map (fun i =>
    { anc := cssXQ i
      hanc := by simp [cssXQ]
      pre := .prepX (cssXQ i)
      hpreP := rfl
      hpreM := rfl
      hpreQ := rfl
      cxs := ((List.finRange n).filter fun j => decide (C.hx i j ≠ 0)).map
        fun j => [.cx (cssXQ i) (cssDataQ j)]
      hcxs := by
        intro tk htk
        simp only [List.mem_map] at htk
        rcases htk with ⟨j, _, rfl⟩
        exact ⟨j, .cx (cssXQ i) (cssDataQ j), by simp [cssDataQ], rfl⟩
      post := .measX (cssXQ i)
      hpostM := rfl
      hpostP := rfl
      hpostQ := rfl }) ++
  (List.finRange mz).map (fun i =>
    { anc := cssZQ i
      hanc := by simp [cssZQ]; omega
      pre := .prepZ (cssZQ i)
      hpreP := rfl
      hpreM := rfl
      hpreQ := rfl
      cxs := ((List.finRange n).filter fun j => decide (C.hz i j ≠ 0)).map
        fun j => [.cx (cssDataQ j) (cssZQ i)]
      hcxs := by
        intro tk htk
        simp only [List.mem_map] at htk
        rcases htk with ⟨j, _, rfl⟩
        exact ⟨j, .cx (cssDataQ j) (cssZQ i), by simp [cssDataQ], rfl⟩
      post := .measZ (cssZQ i)
      hpostM := rfl
      hpostP := rfl
      hpostQ := rfl })

private lemma cssSyndromeCirc_ticks_eq {n mx mz : ℕ} (C : CSSCode n mx mz) :
    (cssSyndromeCirc C).ticks =
      [(List.finRange n).map fun j => .prepZ (cssDataQ j)] ++
        ((cssBlocks C).flatMap AncBlock.ticks ++
         [(List.finRange n).map fun j => .measZ (cssDataQ j)]) := by
  unfold cssSyndromeCirc cssBlocks AncBlock.ticks xCheckTicks zCheckTicks
  simp [List.flatMap_append, List.flatMap_map, Function.comp_def,
    List.cons_append, List.nil_append]

private lemma ancBlock_preps_subset {n tot : ℕ} (b : AncBlock n tot) {k : ℕ} :
    ∀ q ∈ (((b.ticks.take k).flatten.filter OpH.isPrep).flatMap OpH.qubits), q = b.anc := by
  intro q hq
  simp only [List.mem_flatMap, List.mem_filter, List.mem_flatten] at hq
  rcases hq with ⟨op, ⟨⟨tk, htk, hop⟩, hprep⟩, hqop⟩
  have htk' : tk ∈ b.ticks := List.mem_of_mem_take htk
  simp only [AncBlock.ticks, List.mem_append, List.mem_singleton] at htk'
  rcases htk' with (rfl | hcx) | rfl
  · simp only [List.mem_singleton] at hop; subst hop; rw [b.hpreQ] at hqop
    exact List.mem_singleton.mp hqop
  · rcases b.hcxs tk hcx with ⟨j, op', hmem', rfl⟩
    simp only [List.mem_singleton] at hop; subst hop
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem'
    rcases hmem' with rfl | rfl <;> simp [OpH.isPrep] at hprep
  · simp only [List.mem_singleton] at hop; subst hop
    rw [b.hpostP] at hprep
    cases hprep

private lemma ancBlock_meas_subset {n tot : ℕ} (b : AncBlock n tot) {k : ℕ} :
    ∀ q ∈ (((b.ticks.take k).flatten.filter OpH.isMeas).flatMap OpH.qubits), q = b.anc := by
  intro q hq
  simp only [List.mem_flatMap, List.mem_filter, List.mem_flatten] at hq
  rcases hq with ⟨op, ⟨⟨tk, htk, hop⟩, hmeas⟩, hqop⟩
  have htk' : tk ∈ b.ticks := List.mem_of_mem_take htk
  simp only [AncBlock.ticks, List.mem_append, List.mem_singleton] at htk'
  rcases htk' with (rfl | hcx) | rfl
  · simp only [List.mem_singleton] at hop; subst hop
    rw [b.hpreM] at hmeas
    cases hmeas
  · rcases b.hcxs tk hcx with ⟨j, op', hmem', rfl⟩
    simp only [List.mem_singleton] at hop; subst hop
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem'
    rcases hmem' with rfl | rfl <;> simp [OpH.isMeas] at hmeas
  · simp only [List.mem_singleton] at hop; subst hop; rw [b.hpostQ] at hqop
    exact List.mem_singleton.mp hqop

private lemma ancBlock_post_in_full_meas {n tot : ℕ} (b : AncBlock n tot) :
    b.anc ∈ ((b.ticks.flatten.filter OpH.isMeas).flatMap OpH.qubits) := by
  simp only [List.mem_flatMap, List.mem_filter, List.mem_flatten]
  exact ⟨b.post, ⟨⟨[b.post], by simp [AncBlock.ticks], by simp⟩, b.hpostM⟩, by simp [b.hpostQ]⟩

private lemma ancBlocks_at_most_one_live {n tot : ℕ} (bs : List (AncBlock n tot)) (k : ℕ) :
    ∃ opt : Option (Fin tot), ∀ q : Fin tot,
      q ∈ (((bs.flatMap AncBlock.ticks).take k).flatten.filter OpH.isPrep).flatMap OpH.qubits →
      q ∉ (((bs.flatMap AncBlock.ticks).take k).flatten.filter OpH.isMeas).flatMap OpH.qubits →
      opt = some q := by
  induction bs generalizing k with
  | nil => exact ⟨none, fun _ h => by simp at h⟩
  | cons b rest ih =>
    simp only [List.flatMap_cons]
    by_cases hk : k ≤ b.ticks.length
    · refine ⟨some b.anc, fun q hqp _ => ?_⟩
      rw [List.take_append_of_le_length hk] at hqp
      rw [ancBlock_preps_subset b q hqp]
    · have hlt : b.ticks.length ≤ k := Nat.le_of_not_le hk
      obtain ⟨opt, hopt⟩ := ih (k - b.ticks.length)
      refine ⟨opt, fun q hqp hqm => ?_⟩
      rw [List.take_append] at hqp hqm
      have hfull : b.ticks.take k = b.ticks := List.take_of_length_le hlt
      rw [hfull] at hqp hqm
      simp only [List.flatten_append, List.filter_append, List.flatMap_append, List.mem_append,
        not_or] at hqp hqm
      rcases hqp with hqpL | hqpR
      · have heq : q = b.anc := ancBlock_preps_subset (k := b.ticks.length) b q
          (by rw [List.take_length]; exact hqpL)
        subst heq
        exact absurd (ancBlock_post_in_full_meas b) hqm.1
      · exact hopt q hqpR hqm.2

private lemma ancBlocks_meas_in_list {n tot : ℕ} (bs : List (AncBlock n tot)) (k : ℕ) (q : Fin tot)
    (hq : q ∈ (((bs.flatMap AncBlock.ticks).take k).flatten.filter OpH.isMeas).flatMap OpH.qubits) :
    q ∈ bs.map AncBlock.anc := by
  induction bs generalizing k with
  | nil => simp at hq
  | cons b rest ih =>
    simp only [List.flatMap_cons, List.take_append, List.flatten_append, List.filter_append,
      List.flatMap_append, List.mem_append, List.map_cons, List.mem_cons] at hq ⊢
    rcases hq with hqL | hqR
    · left; exact ancBlock_meas_subset b q hqL
    · right; exact ih _ hqR

private lemma ancBlocks_causal {n tot : ℕ} (bs : List (AncBlock n tot))
    (hn : (bs.map AncBlock.anc).Nodup) :
    ∀ p ∈ (bs.flatMap AncBlock.ticks).zipIdx, ∀ op ∈ p.1, ∀ q ∈ op.qubits,
      (op.isPrep = false →
        q.val < n ∨ q ∈ (((bs.flatMap AncBlock.ticks).take p.2).flatten.filter OpH.isPrep).flatMap OpH.qubits) ∧
      q ∉ (((bs.flatMap AncBlock.ticks).take p.2).flatten.filter OpH.isMeas).flatMap OpH.qubits := by
  induction bs with
  | nil => intro p hp; simp at hp
  | cons b rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases hn with ⟨hnotMem, hnodupRest⟩
    intro ⟨tk, k⟩ hmem op hop q hqop
    simp only [List.flatMap_cons] at hmem ⊢
    rw [List.zipIdx_append] at hmem
    simp only [List.mem_append] at hmem
    rcases hmem with hleft | hright
    · have hzip := List.mem_zipIdx hleft
      have hklt : k < b.ticks.length := by omega
      have htake : (b.ticks ++ rest.flatMap AncBlock.ticks).take k = b.ticks.take k :=
        List.take_append_of_le_length hklt.le
      rw [htake]
      have htk_eq : tk = b.ticks[k] := by simpa using hzip.2.2
      rcases k with _ | k'
      · have htk0 : tk = [b.pre] := by simp [AncBlock.ticks] at htk_eq; exact htk_eq
        subst htk0; simp only [List.mem_singleton] at hop; subst hop
        simp [b.hpreP]
      · simp only [AncBlock.ticks, List.cons_append, List.nil_append, List.length_append,
          List.length_cons, List.length_nil] at hklt
        by_cases hk1 : k' < b.cxs.length
        · have htkcx : tk = b.cxs[k'] := by
            rw [htk_eq]
            simp [AncBlock.ticks, List.getElem_append_left hk1]
          have htk_in : tk ∈ b.cxs := htkcx ▸ List.getElem_mem hk1
          rcases b.hcxs tk htk_in with ⟨j, op', hmem', rfl⟩
          simp only [List.mem_singleton] at hop; subst hop
          have hpre_in : b.anc ∈ ((b.ticks.take (k' + 1)).flatten.filter OpH.isPrep).flatMap OpH.qubits := by
            simp only [List.mem_flatMap, List.mem_filter, List.mem_flatten]
            refine ⟨b.pre, ⟨⟨[b.pre], ?_, by simp⟩, b.hpreP⟩, by simp [b.hpreQ]⟩
            simp [AncBlock.ticks]
          have hnot_meas : ∀ q', q' ∉ ((b.ticks.take (k' + 1)).flatten.filter OpH.isMeas).flatMap OpH.qubits := by
            intro q' hqm
            simp only [List.mem_flatMap, List.mem_filter, List.mem_flatten] at hqm
            rcases hqm with ⟨op'', ⟨⟨tk'', htk'', hop''⟩, hm''⟩, _⟩
            have htake1 : b.ticks.take (k' + 1) = ([b.pre] :: b.cxs).take (k' + 1) := by
              have hbt : b.ticks = ([b.pre] :: b.cxs) ++ [[b.post]] := by simp [AncBlock.ticks]
              rw [hbt, List.take_append_of_le_length (by simp; omega)]
            rw [htake1] at htk''
            have htk_mem := List.mem_of_mem_take htk''
            simp only [List.mem_cons] at htk_mem
            rcases htk_mem with rfl | hcx''
            · simp only [List.mem_singleton] at hop''; subst hop''
              rw [b.hpreM] at hm''; cases hm''
            · rcases b.hcxs tk'' hcx'' with ⟨_, op''', hmem''', rfl⟩
              simp only [List.mem_singleton] at hop''; subst hop''
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem'''
              rcases hmem''' with rfl | rfl <;> simp [OpH.isMeas] at hm''
          refine ⟨fun _ => ?_, hnot_meas q⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem'
          rcases hmem' with rfl | rfl
          · simp only [OpH.qubits, List.mem_cons, List.not_mem_nil, or_false] at hqop
            rcases hqop with rfl | rfl
            · exact Or.inr hpre_in
            · exact Or.inl j.isLt
          · simp only [OpH.qubits, List.mem_cons, List.not_mem_nil, or_false] at hqop
            rcases hqop with rfl | rfl
            · exact Or.inl j.isLt
            · exact Or.inr hpre_in
        · have hkpost : k' = b.cxs.length := by omega
          subst hkpost
          have htkpost : tk = [b.post] := by
            rw [htk_eq]
            simp [AncBlock.ticks]
          subst htkpost
          simp only [List.mem_singleton] at hop; subst hop
          rw [b.hpostQ] at hqop
          have hqeq : q = b.anc := List.mem_singleton.mp hqop
          subst hqeq
          constructor
          · intro _
            right
            simp only [List.mem_flatMap, List.mem_filter, List.mem_flatten]
            refine ⟨b.pre, ⟨⟨[b.pre], ?_, by simp⟩, b.hpreP⟩, by simp [b.hpreQ]⟩
            simp [AncBlock.ticks]
          · intro hqm
            simp only [List.mem_flatMap, List.mem_filter, List.mem_flatten] at hqm
            rcases hqm with ⟨op'', ⟨⟨tk'', htk'', hop''⟩, hm''⟩, _⟩
            have htake' : b.ticks.take (b.cxs.length + 1) = [b.pre] :: b.cxs := by
              have hbt : b.ticks = ([b.pre] :: b.cxs) ++ [[b.post]] := by simp [AncBlock.ticks]
              rw [hbt, List.take_append_of_le_length (by simp),
                show b.cxs.length + 1 = ([b.pre] :: b.cxs).length from rfl, List.take_length]
            rw [htake'] at htk''
            rcases List.mem_cons.mp htk'' with rfl | hcx''
            · simp only [List.mem_singleton] at hop''; subst hop''
              rw [b.hpreM] at hm''; cases hm''
            · rcases b.hcxs tk'' hcx'' with ⟨_, op''', hmem''', rfl⟩
              simp only [List.mem_singleton] at hop''; subst hop''
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem'''
              rcases hmem''' with rfl | rfl <;> simp [OpH.isMeas] at hm''
    · have hzipR := List.mem_zipIdx hright
      simp only [Nat.zero_add, Nat.sub_zero] at hzipR
      have htake : (b.ticks ++ rest.flatMap AncBlock.ticks).take k =
          b.ticks ++ (rest.flatMap AncBlock.ticks).take (k - b.ticks.length) := by
        rw [List.take_append, List.take_of_length_le hzipR.1]
      have hmem' : (tk, k - b.ticks.length) ∈ (rest.flatMap AncBlock.ticks).zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?]
        have hlt' : k - b.ticks.length < (rest.flatMap AncBlock.ticks).length := by omega
        simp [List.getElem?_eq_getElem hlt', hzipR.2.2]
      have hih := ih hnodupRest (tk, k - b.ticks.length) hmem' op hop q hqop
      rw [htake, List.flatten_append, List.filter_append, List.filter_append,
        List.flatMap_append, List.flatMap_append, List.mem_append, List.mem_append]
      refine ⟨fun hnp => ?_, fun hqm => ?_⟩
      · rcases hih.1 hnp with hlt | hmemP
        · exact Or.inl hlt
        · exact Or.inr (Or.inr hmemP)
      · rcases hqm with hqmL | hqmR
        · have hqanc : q = b.anc := ancBlock_meas_subset (k := b.ticks.length) b q
            (by rw [List.take_length]; exact hqmL)
          subst hqanc
          have htk_in : tk ∈ rest.flatMap AncBlock.ticks := by
            rw [hzipR.2.2]
            exact List.getElem_mem (by omega)
          simp only [List.mem_flatMap] at htk_in
          rcases htk_in with ⟨b', hb', htkb'⟩
          simp only [AncBlock.ticks, List.mem_append, List.mem_singleton] at htkb'
          rcases htkb' with (rfl | hcx) | rfl
          · simp only [List.mem_singleton] at hop; subst hop; rw [b'.hpreQ] at hqop
            have heq := List.mem_singleton.mp hqop; exact hnotMem (heq ▸ List.mem_map_of_mem hb')
          · rcases b'.hcxs tk hcx with ⟨j, op', hmem'', rfl⟩
            simp only [List.mem_singleton] at hop; subst hop
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem''
            rcases hmem'' with rfl | rfl
            · simp only [OpH.qubits, List.mem_cons, List.not_mem_nil, or_false] at hqop
              rcases hqop with heq | heq
              · exact hnotMem (heq ▸ List.mem_map_of_mem hb')
              · have hv : b.anc.val = j.val := congrArg Fin.val heq
                have := b.hanc; have := j.isLt; omega
            · simp only [OpH.qubits, List.mem_cons, List.not_mem_nil, or_false] at hqop
              rcases hqop with heq | heq
              · have hv : b.anc.val = j.val := congrArg Fin.val heq
                have := b.hanc; have := j.isLt; omega
              · exact hnotMem (heq ▸ List.mem_map_of_mem hb')
          · simp only [List.mem_singleton] at hop; subst hop; rw [b'.hpostQ] at hqop
            have heq := List.mem_singleton.mp hqop; exact hnotMem (heq ▸ List.mem_map_of_mem hb')
        · exact hih.2 hqmR

private lemma cssBlocks_nodup {n mx mz : ℕ} (C : CSSCode n mx mz) :
    ((cssBlocks C).map AncBlock.anc).Nodup := by
  have h1 : ((List.finRange mx).map (cssXQ (n := n) (mx := mx) (mz := mz))).Nodup :=
    (List.nodup_finRange mx).map cssXQ_inj
  have h2 : ((List.finRange mz).map (cssZQ (n := n) (mx := mx) (mz := mz))).Nodup :=
    (List.nodup_finRange mz).map cssZQ_inj
  have hdisj : ∀ a ∈ (List.finRange mx).map (cssXQ (n := n) (mx := mx) (mz := mz)),
      ∀ b ∈ (List.finRange mz).map (cssZQ (n := n) (mx := mx) (mz := mz)), a ≠ b := by
    intro a ha b hb heq
    simp only [List.mem_map, List.mem_finRange, true_and] at ha hb
    rcases ha with ⟨i1, rfl⟩; rcases hb with ⟨i2, rfl⟩
    have hv := congrArg Fin.val heq; simp [cssXQ, cssZQ] at hv; omega
  simpa [cssBlocks, List.map_append, List.map_map, Function.comp_def] using
    List.nodup_append.mpr ⟨h1, h2, hdisj⟩

private lemma mem_map_finRange_three {n mx mz : ℕ} (q : Fin (n + mx + mz)) :
    q ∈ (List.finRange n).map (cssDataQ (mx := mx) (mz := mz)) ++
        (List.finRange mx).map (cssXQ (n := n) (mz := mz)) ++
        (List.finRange mz).map (cssZQ (n := n) (mx := mx)) := by
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
  by_cases h1 : q.val < n
  · left; left; exact ⟨⟨q.val, h1⟩, Fin.ext rfl⟩
  · by_cases h2 : q.val < n + mx
    · left; right; exact ⟨⟨q.val - n, by omega⟩, Fin.ext (by simp [cssXQ]; omega)⟩
    · right; exact ⟨⟨q.val - n - mx, by omega⟩, Fin.ext (by simp [cssZQ]; omega)⟩

private lemma nodup_finRange_three {n mx mz : ℕ} :
    ((List.finRange n).map (cssDataQ (mx := mx) (mz := mz)) ++
     (List.finRange mx).map (cssXQ (n := n) (mz := mz)) ++
     (List.finRange mz).map (cssZQ (n := n) (mx := mx))).Nodup := by
  have hd : ((List.finRange n).map (cssDataQ (mx := mx) (mz := mz))).Nodup :=
    (List.nodup_finRange n).map cssDataQ_inj
  have hx : ((List.finRange mx).map (cssXQ (n := n) (mz := mz))).Nodup :=
    (List.nodup_finRange mx).map cssXQ_inj
  have hz : ((List.finRange mz).map (cssZQ (n := n) (mx := mx))).Nodup :=
    (List.nodup_finRange mz).map cssZQ_inj
  have hdx : ∀ a ∈ (List.finRange n).map (cssDataQ (mx := mx) (mz := mz)),
      ∀ b ∈ (List.finRange mx).map (cssXQ (n := n) (mz := mz)), a ≠ b := by
    intro a ha b hb heq
    simp only [List.mem_map, List.mem_finRange, true_and] at ha hb
    rcases ha with ⟨j, rfl⟩; rcases hb with ⟨i, rfl⟩
    have hv := congrArg Fin.val heq; simp [cssDataQ, cssXQ] at hv; omega
  have hdxz : ∀ a ∈ (List.finRange n).map (cssDataQ (mx := mx) (mz := mz)) ++
      (List.finRange mx).map (cssXQ (n := n) (mz := mz)),
      ∀ b ∈ (List.finRange mz).map (cssZQ (n := n) (mx := mx)), a ≠ b := by
    intro a ha b hb heq
    simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at ha hb
    rcases hb with ⟨i2, rfl⟩
    rcases ha with ⟨j, rfl⟩ | ⟨i1, rfl⟩
    · have hv := congrArg Fin.val heq; simp [cssDataQ, cssZQ] at hv; omega
    · have hv := congrArg Fin.val heq; simp [cssXQ, cssZQ] at hv; omega
  exact List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hd, hx, hdx⟩, hz, hdxz⟩

private lemma flatMap_xCheckTicks_prep {n mx mz : ℕ} (C : CSSCode n mx mz) (l : List (Fin mx)) :
    (((l.flatMap (xCheckTicks C)).flatten.filter OpH.isPrep).flatMap OpH.qubits) =
      l.map (cssXQ (n := n) (mz := mz)) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.flatten_append, List.filter_append, List.flatMap_append,
      List.map_cons, ih]
    simp [xCheckTicks, OpH.isPrep, OpH.qubits]

private lemma flatMap_zCheckTicks_prep {n mx mz : ℕ} (C : CSSCode n mx mz) (l : List (Fin mz)) :
    (((l.flatMap (zCheckTicks C)).flatten.filter OpH.isPrep).flatMap OpH.qubits) =
      l.map (cssZQ (n := n) (mx := mx)) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.flatten_append, List.filter_append, List.flatMap_append,
      List.map_cons, ih]
    simp [zCheckTicks, OpH.isPrep, OpH.qubits]

private lemma flatMap_xCheckTicks_meas {n mx mz : ℕ} (C : CSSCode n mx mz) (l : List (Fin mx)) :
    (((l.flatMap (xCheckTicks C)).flatten.filter OpH.isMeas).flatMap OpH.qubits) =
      l.map (cssXQ (n := n) (mz := mz)) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.flatten_append, List.filter_append, List.flatMap_append,
      List.map_cons, ih]
    simp [xCheckTicks, OpH.isMeas, OpH.qubits]

private lemma flatMap_zCheckTicks_meas {n mx mz : ℕ} (C : CSSCode n mx mz) (l : List (Fin mz)) :
    (((l.flatMap (zCheckTicks C)).flatten.filter OpH.isMeas).flatMap OpH.qubits) =
      l.map (cssZQ (n := n) (mx := mx)) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.flatten_append, List.filter_append, List.flatMap_append,
      List.map_cons, ih]
    simp [zCheckTicks, OpH.isMeas, OpH.qubits]

private lemma flatMap_singleton_eq_map {α β : Type*} (f : α → β) (l : List α) :
    l.flatMap (fun x => [f x]) = l.map f := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih]

lemma cssSyndromeCirc_valid {n mx mz : ℕ} (C : CSSCode n mx mz) :
    (cssSyndromeCirc C).Valid := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro tk htk
    simp only [cssSyndromeCirc, List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
      List.mem_flatMap, List.mem_finRange, List.not_mem_nil, or_false, true_and] at htk
    rcases htk with rfl | ((⟨i, hti⟩ | ⟨i, hti⟩) | rfl)
    · have ht : CircuitH.touched ((List.finRange n).map fun j =>
          OpH.prepZ (cssDataQ (mx := mx) (mz := mz) j)) =
          (List.finRange n).map (cssDataQ (mx := mx) (mz := mz)) := by
        simp [CircuitH.touched, List.flatMap_map, OpH.qubits, flatMap_singleton_eq_map]
      rw [ht]
      exact (List.nodup_finRange n).map cssDataQ_inj
    · simp only [xCheckTicks, List.mem_append, List.mem_singleton, List.mem_map] at hti
      rcases hti with (rfl | ⟨j, _, rfl⟩) | rfl
      · simp [CircuitH.touched, OpH.qubits]
      · simp only [CircuitH.touched, List.flatMap_singleton, OpH.qubits, List.nodup_cons,
          List.mem_singleton, List.nodup_nil, List.not_mem_nil, not_false_eq_true, and_true]
        intro he; have hv := congrArg Fin.val he; simp [cssXQ, cssDataQ] at hv; omega
      · simp [CircuitH.touched, OpH.qubits]
    · simp only [zCheckTicks, List.mem_append, List.mem_singleton, List.mem_map] at hti
      rcases hti with (rfl | ⟨j, _, rfl⟩) | rfl
      · simp [CircuitH.touched, OpH.qubits]
      · simp only [CircuitH.touched, List.flatMap_singleton, OpH.qubits, List.nodup_cons,
          List.mem_singleton, List.nodup_nil, List.not_mem_nil, not_false_eq_true, and_true]
        intro he; have hv := congrArg Fin.val he; simp [cssDataQ, cssZQ] at hv; omega
      · simp [CircuitH.touched, OpH.qubits]
    · have ht : CircuitH.touched ((List.finRange n).map fun j =>
          OpH.measZ (cssDataQ (mx := mx) (mz := mz) j)) =
          (List.finRange n).map (cssDataQ (mx := mx) (mz := mz)) := by
        simp [CircuitH.touched, List.flatMap_map, OpH.qubits, flatMap_singleton_eq_map]
      rw [ht]
      exact (List.nodup_finRange n).map cssDataQ_inj
  · have hpreps : (((cssSyndromeCirc C).ticks.flatten.filter OpH.isPrep).flatMap OpH.qubits) =
        (List.finRange n).map (cssDataQ (mx := mx) (mz := mz)) ++
        (List.finRange mx).map (cssXQ (n := n) (mz := mz)) ++
        (List.finRange mz).map (cssZQ (n := n) (mx := mx)) := by
      simp only [cssSyndromeCirc, List.flatten_append, List.filter_append, List.flatMap_append,
        List.flatten_singleton, flatMap_xCheckTicks_prep, flatMap_zCheckTicks_prep]
      simp [List.filter_map, List.flatMap_map, OpH.isPrep, OpH.qubits, Function.comp_def,
        flatMap_singleton_eq_map, List.append_assoc]
    rw [hpreps]
    exact perm_finRange_of_nodup nodup_finRange_three mem_map_finRange_three
  · have hmeas : (((cssSyndromeCirc C).ticks.flatten.filter OpH.isMeas).flatMap OpH.qubits) =
        ((List.finRange mx).map (cssXQ (n := n) (mz := mz)) ++
         (List.finRange mz).map (cssZQ (n := n) (mx := mx))) ++
        (List.finRange n).map (cssDataQ (mx := mx) (mz := mz)) := by
      simp only [cssSyndromeCirc, List.flatten_append, List.filter_append, List.flatMap_append,
        List.flatten_singleton, flatMap_xCheckTicks_meas, flatMap_zCheckTicks_meas]
      simp [List.filter_map, List.flatMap_map, OpH.isMeas, OpH.qubits, Function.comp_def,
        flatMap_singleton_eq_map, List.append_assoc]
    rw [hmeas]
    refine List.Perm.trans List.perm_append_comm ?_
    simpa [List.append_assoc] using perm_finRange_of_nodup nodup_finRange_three mem_map_finRange_three
  · intro ⟨tk, k⟩ hmem op hop q hqop
    rw [cssSyndromeCirc_ticks_eq] at hmem
    set initTk := (List.finRange n).map fun j => OpH.prepZ (cssDataQ (mx := mx) (mz := mz) j)
    set finalTk := (List.finRange n).map fun j => OpH.measZ (cssDataQ (mx := mx) (mz := mz) j)
    set mid := (cssBlocks C).flatMap AncBlock.ticks
    have hcausal := ancBlocks_causal (cssBlocks C) (cssBlocks_nodup C)
    have hzip := List.mem_zipIdx hmem
    simp only [Nat.zero_add, Nat.sub_zero, List.cons_append, List.nil_append, List.length_cons,
      List.length_append, List.length_nil] at hzip
    rcases k with _ | k'
    · have htkeq : tk = initTk := by simpa using hzip.2.2
      rw [htkeq] at hop
      simp only [initTk, List.mem_map, List.mem_finRange, true_and] at hop
      rcases hop with ⟨j, rfl⟩
      exact ⟨fun h => by simp [OpH.isPrep] at h, fun h => by simp [CircuitH.measuredBefore] at h⟩
    · by_cases hk'lt : k' < mid.length
      · have htk_eq : tk = mid[k'] := by
          simpa [List.getElem_cons_succ, List.getElem_append_left hk'lt] using hzip.2.2
        have hmk' : (tk, k') ∈ mid.zipIdx := by
          rw [List.mem_zipIdx_iff_getElem?]
          simp [List.getElem?_eq_getElem hk'lt, htk_eq]
        have htake : (cssSyndromeCirc C).ticks.take (k' + 1) = initTk :: mid.take k' := by
          rw [cssSyndromeCirc_ticks_eq]
          change ([initTk] ++ (mid ++ [finalTk])).take (k' + 1) = _
          simp only [List.cons_append, List.nil_append, List.take_succ_cons]
          rw [List.take_append_of_le_length hk'lt.le]
        rcases hcausal (tk, k') hmk' op hop q hqop with ⟨hpre, hmeas⟩
        simp only [CircuitH.preppedBefore, CircuitH.measuredBefore, htake, List.flatten_cons,
          List.filter_append, List.flatMap_append, List.mem_append]
        constructor
        · intro hnp
          rcases hpre hnp with hlt | hmemP
          · left
            simp only [initTk, List.mem_flatMap, List.mem_filter, List.mem_map,
              List.mem_finRange, true_and]
            exact ⟨OpH.prepZ (cssDataQ (mx := mx) (mz := mz) ⟨q.val, hlt⟩),
              ⟨⟨⟨q.val, hlt⟩, rfl⟩, rfl⟩, by simp [OpH.qubits, cssDataQ]⟩
          · exact Or.inr hmemP
        · simp only [not_or]
          refine ⟨?_, hmeas⟩
          intro hcon
          simp only [initTk, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_finRange,
            true_and] at hcon
          rcases hcon with ⟨_, ⟨⟨_, rfl⟩, hm⟩, _⟩
          simp [OpH.isMeas] at hm
      · have hk'eq : k' = mid.length := by omega
        subst hk'eq
        have htkeq : tk = finalTk := by
          simpa [List.getElem_cons_succ, List.getElem_append_right (Nat.le_refl _)] using hzip.2.2
        rw [htkeq] at hop
        simp only [finalTk, List.mem_map, List.mem_finRange, true_and] at hop
        rcases hop with ⟨j, rfl⟩
        simp only [OpH.qubits, List.mem_singleton] at hqop; subst hqop
        have htake : (cssSyndromeCirc C).ticks.take (mid.length + 1) = initTk :: mid := by
          rw [cssSyndromeCirc_ticks_eq]
          change ([initTk] ++ (mid ++ [finalTk])).take (mid.length + 1) = _
          simp only [List.cons_append, List.nil_append, List.take_succ_cons]
          rw [List.take_append_of_le_length le_rfl, List.take_length]
        simp only [CircuitH.preppedBefore, CircuitH.measuredBefore, htake, List.flatten_cons,
          List.filter_append, List.flatMap_append, List.mem_append]
        constructor
        · intro _
          left
          simp only [initTk, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_finRange,
            true_and]
          exact ⟨OpH.prepZ (cssDataQ (mx := mx) (mz := mz) j), ⟨⟨j, rfl⟩, rfl⟩,
            by simp [OpH.qubits]⟩
        · simp only [not_or]
          constructor
          · intro hcon
            simp only [initTk, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_finRange,
              true_and] at hcon
            rcases hcon with ⟨_, ⟨⟨_, rfl⟩, hm⟩, _⟩
            simp [OpH.isMeas] at hm
          · intro hcon
            rw [← List.take_length (l := mid)] at hcon
            have hanc := ancBlocks_meas_in_list (cssBlocks C) mid.length (cssDataQ j) hcon
            simp only [List.mem_map] at hanc
            rcases hanc with ⟨b, _, hb⟩
            have hv := congrArg Fin.val hb
            have := b.hanc; have := j.isLt; simp [cssDataQ] at hv; omega

lemma cssSyndromeCirc_peakLive_le {n mx mz : ℕ} (C : CSSCode n mx mz) :
    (cssSyndromeCirc C).peakLiveQubits ≤ n + 1 := by
  unfold CircuitH.peakLiveQubits
  suffices hstep : ∀ k ≤ (cssSyndromeCirc C).ticks.length,
      ((cssSyndromeCirc C).liveQubitsAt k).card ≤ n + 1 by
    have hfold : ∀ (l : List ℕ) (acc : ℕ), acc ≤ n + 1 →
        (∀ x ∈ l, ((cssSyndromeCirc C).liveQubitsAt x).card ≤ n + 1) →
        l.foldl (fun m k => max m ((cssSyndromeCirc C).liveQubitsAt k).card) acc ≤ n + 1 := by
      intro l
      induction l with
      | nil => intro acc hacc _; exact hacc
      | cons x xs ih =>
        intro acc hacc hall
        exact ih _ (max_le hacc (hall x (by simp))) (fun y hy => hall y (by simp [hy]))
    exact hfold _ 0 (Nat.zero_le _) (fun k hk => hstep k (by simp at hk; omega))
  intro k hk
  rcases k with _ | k'
  · have h0 : (cssSyndromeCirc C).liveQubitsAt 0 = ∅ := by
      ext q; simp [CircuitH.liveQubitsAt, CircuitH.preppedBefore]
    rw [h0, Finset.card_empty]; omega
  · set mid := (cssBlocks C).flatMap AncBlock.ticks
    have hlen : (cssSyndromeCirc C).ticks.length = mid.length + 2 := by
      rw [cssSyndromeCirc_ticks_eq]
      simp [mid]
    have hlt_len : k' ≤ mid.length + 1 := by
      rw [hlen] at hk; omega
    by_cases hfull : mid.length + 1 ≤ k'
    · have heq : k' = mid.length + 1 := by omega
      subst heq
      have hsub : (cssSyndromeCirc C).liveQubitsAt (mid.length + 1 + 1) = ∅ := by
        ext q
        simp only [CircuitH.liveQubitsAt, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_and, not_not]
        intro hqp
        have hfull_meas : ((cssSyndromeCirc C).ticks.take (mid.length + 2)) =
            (cssSyndromeCirc C).ticks := List.take_of_length_le hlen.le
        have hperm := (cssSyndromeCirc_valid C).2.2.1
        simp only [CircuitH.measuredBefore, show mid.length + 1 + 1 = mid.length + 2 by omega,
          hfull_meas]
        exact hperm.mem_iff.mpr (List.mem_finRange q)
      rw [hsub, Finset.card_empty]; omega
    · have hkmid : k' ≤ mid.length := by omega
      have htake : (cssSyndromeCirc C).ticks.take (k' + 1) =
          [(List.finRange n).map fun j => OpH.prepZ (cssDataQ (mx := mx) (mz := mz) j)] ++
          mid.take k' := by
        rw [cssSyndromeCirc_ticks_eq]
        change ([(List.finRange n).map _] ++ (mid ++ [_])).take (k' + 1) = _
        simp only [List.cons_append, List.nil_append, List.take_succ_cons]
        rw [List.take_append_of_le_length hkmid]
      obtain ⟨opt, hopt⟩ := ancBlocks_at_most_one_live (cssBlocks C) k'
      let dataFin : Finset (Fin (n + mx + mz)) :=
        (Finset.univ : Finset (Fin n)).image (cssDataQ (mx := mx) (mz := mz))
      let extraFin : Finset (Fin (n + mx + mz)) := opt.toFinset
      have hsub : (cssSyndromeCirc C).liveQubitsAt (k' + 1) ⊆ dataFin ∪ extraFin := by
        intro q hq
        simp only [CircuitH.liveQubitsAt, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        by_cases hqlt : q.val < n
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨⟨q.val, hqlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        · have hqp' : q ∈ ((mid.take k').flatten.filter OpH.isPrep).flatMap OpH.qubits := by
            have h1 := hq.1
            simp only [CircuitH.preppedBefore, htake, List.flatten_append, List.filter_append,
              List.flatMap_append, List.mem_append] at h1
            rcases h1 with hinit | hmidP
            · exfalso
              simp only [List.flatten_singleton, List.mem_flatMap, List.mem_filter,
                List.mem_map, List.mem_finRange, true_and] at hinit
              rcases hinit with ⟨_, ⟨⟨j, rfl⟩, _⟩, hq'⟩
              simp [OpH.qubits] at hq'
              subst hq'
              exact hqlt j.isLt
            · exact hmidP
          have hqm' : q ∉ ((mid.take k').flatten.filter OpH.isMeas).flatMap OpH.qubits := by
            intro hcon
            apply hq.2
            simp only [CircuitH.measuredBefore, htake, List.flatten_append, List.filter_append,
              List.flatMap_append, List.mem_append]
            exact Or.inr hcon
          have hsome := hopt q hqp' hqm'
          exact Finset.mem_union_right _ (by simp [extraFin, hsome])
      have hcd : dataFin.card ≤ n := (Finset.card_image_le).trans (by simp)
      have hce : extraFin.card ≤ 1 := by
        cases opt <;> simp [extraFin]
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

/-- Concrete `[7, 4, 3]` binary Hamming parity-check matrix `hamming7`. -/
def hamming7 : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  ![![0, 0, 0, 1, 1, 1, 1],
    ![0, 1, 1, 0, 0, 1, 1],
    ![1, 0, 1, 0, 1, 0, 1]]

private def checkHammingDist : Bool :=
  (List.range 128).all fun m =>
    m == 0 ||
    let okSyn := (List.finRange 3).all fun r =>
      let parity := (List.finRange 7).foldl
        (fun acc c => if m.testBit c.val && hamming7 r c == 1 then !acc else acc)
        false
      !parity
    let wt := (List.finRange 7).countP (fun c => m.testBit c.val)
    !okSyn || 3 ≤ wt

private def checkHammingTDist : Bool :=
  (List.range 8).all fun m =>
    m == 0 ||
    let okSyn := (List.finRange 7).all fun r =>
      let parity := (List.finRange 3).foldl
        (fun acc c => if m.testBit c.val && hamming7 c r == 1 then !acc else acc)
        false
      !parity
    let wt := (List.finRange 3).countP (fun c => m.testBit c.val)
    !okSyn || 3 ≤ wt

private lemma checkHammingDist_true : checkHammingDist = true := by decide +kernel
private lemma checkHammingTDist_true : checkHammingTDist = true := by decide +kernel

private def vecToMask {k : ℕ} (x : Fin k → ZMod 2) : ℕ :=
  (List.finRange k).foldl (fun acc i => if x i == 1 then acc ||| 2 ^ i.val else acc) 0

private lemma testBit_vecToMask_aux {k : ℕ} (x : Fin k → ZMod 2) (l : List (Fin k))
    (hl : l.Nodup) (acc : ℕ) (i : Fin k) :
    (l.foldl (fun a j => if x j == 1 then a ||| 2 ^ j.val else a) acc).testBit i.val =
      ((if i ∈ l then (x i == 1) else false) || acc.testBit i.val) := by
  induction l generalizing acc with
  | nil => simp
  | cons j js ih =>
    simp only [List.nodup_cons] at hl
    rw [List.foldl_cons, ih hl.2]
    simp only [List.mem_cons]
    by_cases hij : i = j
    · subst hij
      have hnin : i ∉ js := hl.1
      cases hx : x i == 1
      · simp [hx, hnin]
      · simp [hx, hnin, Nat.testBit_or, Nat.testBit_two_pow]
    · have hne : j.val ≠ i.val := fun hv => hij (Fin.ext hv.symm)
      cases hx : x j == 1
      · simp [hij, hx]
      · simp [hij, hx, Nat.testBit_or, Nat.testBit_two_pow, hne]

private lemma testBit_vecToMask {k : ℕ} (x : Fin k → ZMod 2) (i : Fin k) :
    (vecToMask x).testBit i.val = (x i == 1) := by
  have h := testBit_vecToMask_aux x (List.finRange k) (List.nodup_finRange k) 0 i
  simpa [vecToMask] using h

private lemma vecToMask_lt {k : ℕ} (x : Fin k → ZMod 2) : vecToMask x < 2 ^ k := by
  unfold vecToMask
  suffices h : ∀ (l : List (Fin k)) (acc : ℕ), acc < 2 ^ k →
      l.foldl (fun a j => if x j == 1 then a ||| 2 ^ j.val else a) acc < 2 ^ k from
    h (List.finRange k) 0 (by positivity)
  intro l
  induction l with
  | nil => intro acc hacc; exact hacc
  | cons j js ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    apply ih
    split_ifs
    · exact Nat.or_lt_two_pow hacc (Nat.pow_lt_pow_right (by omega) j.isLt)
    · exact hacc

private lemma z2_cases_eq (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

private lemma bool_z2_step (a c s : ZMod 2) (b : Bool) :
    (xor (if ((a == 1) && (c == 1)) then !b else b) (decide (s = 1))) =
      xor b (decide (c * a + s = 1)) := by
  rcases z2_cases_eq a with rfl | rfl <;>
    rcases z2_cases_eq c with rfl | rfl <;>
    rcases z2_cases_eq s with rfl | rfl <;>
    cases b <;> rfl

private lemma foldl_parity_eq_sum {k : ℕ} (f : Fin k → ZMod 2) (x : Fin k → ZMod 2) :
    ((List.finRange k).foldl
      (fun acc c => if (vecToMask x).testBit c.val && f c == 1 then !acc else acc) false) =
      decide (∑ c : Fin k, f c * x c = 1) := by
  have hgen : ∀ (l : List (Fin k)) (b : Bool),
      l.foldl (fun acc c => if (vecToMask x).testBit c.val && f c == 1 then !acc else acc) b =
      xor b (decide ((l.map (fun c => f c * x c)).sum = 1)) := by
    intro l
    induction l with
    | nil => intro b; simp
    | cons c cs ih =>
      intro b
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, testBit_vecToMask]
      exact bool_z2_step (x c) (f c) (List.map (fun c => f c * x c) cs).sum b
  have hs := hgen (List.finRange k) false
  simpa [Fin.sum_univ_def] using hs

private lemma countP_vecToMask_eq {k : ℕ} (x : Fin k → ZMod 2) :
    (List.finRange k).countP (fun c => (vecToMask x).testBit c.val) = hammingWeightZ2 x := by
  unfold hammingWeightZ2
  have h1 : (List.finRange k).countP (fun c => (vecToMask x).testBit c.val) =
      ((List.finRange k).filter (fun c => decide (x c ≠ 0))).length := by
    rw [List.countP_eq_length_filter]
    congr 1
    refine List.filter_congr fun c _ => ?_
    rw [testBit_vecToMask]
    rcases z2_cases_eq (x c) with h | h <;> simp [h]
  rw [h1, ← List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _)]
  congr 1
  ext c; simp

lemma hamming7_minDist : ClassicalMinDist hamming7 3 := by
  intro x hx hne
  have hchk := checkHammingDist_true
  unfold checkHammingDist at hchk
  rw [List.all_eq_true] at hchk
  have hmem := hchk (vecToMask x) (List.mem_range.mpr (vecToMask_lt x))
  have hm0 : vecToMask x ≠ 0 := by
    intro hz
    apply hne; funext i
    have tb : (vecToMask x).testBit i.val = (0 : ℕ).testBit i.val := by rw [hz]
    rw [testBit_vecToMask] at tb
    rcases z2_cases_eq (x i) with h | h
    · exact h
    · simp [h] at tb
  have hsyn : ((List.finRange 3).all fun r =>
      !(List.finRange 7).foldl
        (fun acc c => if (vecToMask x).testBit c.val && hamming7 r c == 1 then !acc else acc)
        false) = true := by
    rw [List.all_eq_true]
    intro r _
    rw [Bool.not_eq_true']
    have hr := congrFun hx r
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hr
    rw [foldl_parity_eq_sum (fun c => hamming7 r c) x]
    simp [hr]
  simp only [Bool.or_eq_true, beq_iff_eq, hm0, false_or, Bool.not_true,
    hsyn, decide_eq_true_eq] at hmem
  rcases hmem with hcon | hwt
  · simp at hcon
  · rwa [← countP_vecToMask_eq x]

lemma hamming7_T_minDist : ClassicalMinDist hamming7.transpose 3 := by
  intro x hx hne
  have hchk := checkHammingTDist_true
  unfold checkHammingTDist at hchk
  rw [List.all_eq_true] at hchk
  have hmem := hchk (vecToMask x) (List.mem_range.mpr (vecToMask_lt x))
  have hm0 : vecToMask x ≠ 0 := by
    intro hz
    apply hne; funext i
    have tb : (vecToMask x).testBit i.val = (0 : ℕ).testBit i.val := by rw [hz]
    rw [testBit_vecToMask] at tb
    rcases z2_cases_eq (x i) with h | h
    · exact h
    · simp [h] at tb
  have hsyn : ((List.finRange 7).all fun r =>
      !(List.finRange 3).foldl
        (fun acc c => if (vecToMask x).testBit c.val && hamming7 c r == 1 then !acc else acc)
        false) = true := by
    rw [List.all_eq_true]
    intro r _
    rw [Bool.not_eq_true']
    have hr := congrFun hx r
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.zero_apply] at hr
    rw [foldl_parity_eq_sum (fun c => hamming7 c r) x]
    simp [hr]
  simp only [Bool.or_eq_true, beq_iff_eq, hm0, false_or, Bool.not_true,
    hsyn, decide_eq_true_eq] at hmem
  rcases hmem with hcon | hwt
  · simp at hcon
  · rwa [← countP_vecToMask_eq x]

/-- Kernel-certified `[[58, 16, 3]]` HGP LDPC code `hgpCSS hamming7 hamming7`. -/
def hgpHamming58 : CSSCode 58 21 21 :=
  hgpCSS hamming7 hamming7

lemma hgpHamming58_logicalDim : 16 ≤ hgpHamming58.logicalDim := by
  simpa using hgp_logicalDim_ge hamming7 hamming7 (by omega) (by omega)

lemma hgpHamming58_rate : (16 : ℝ) / 58 ≤ hgpHamming58.rate := by
  have hr := (hgp_self_rate_ge hamming7 (by omega)).2
  norm_num at hr
  simpa [show (16 : ℝ) / 58 = 8 / 29 by norm_num, hgpHamming58] using hr

lemma hgpHamming58_dist : HasCSSDistance hgpHamming58 3 :=
  hgp_distance_ge hamming7 hamming7 hamming7_minDist hamming7_minDist
    hamming7_T_minDist hamming7_T_minDist

lemma hgpHamming58_isLDPC : hgpHamming58.IsLDPC 7 4 := by
  have hr : ∀ i : Fin 3, rowWeight hamming7 i ≤ 4 := by
    intro i; fin_cases i <;> decide +kernel
  have hc : ∀ j : Fin 7, colWeight hamming7 j ≤ 3 := by
    intro j; fin_cases j <;> decide +kernel
  simpa using hgp_isLDPC hamming7 hamming7 hr hc hr hc

lemma hgpHamming58_circ_valid : (cssSyndromeCirc hgpHamming58).Valid :=
  cssSyndromeCirc_valid hgpHamming58

lemma hgpHamming58_circ_peakLive : (cssSyndromeCirc hgpHamming58).peakLiveQubits ≤ 59 :=
  cssSyndromeCirc_peakLive_le hgpHamming58

end SyndromeCirc

end HR
end FTQC
