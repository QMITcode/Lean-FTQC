/-
Stretch goal L6: mode algebra (i) and the scaling fact.
-/
import Mathlib

namespace FTQC

open Finset

namespace ModeAlgebra

/-- Scaling fact: `(w/c) (c q)^m ≥ w q^m` for `c ≥ 1`, `m ≥ 1`. -/
theorem scaling {w q c : ℝ} {m : ℕ} (hw : 0 ≤ w) (hq : 0 ≤ q) (hc : 1 ≤ c) (hm : 1 ≤ m) :
    w * q ^ m ≤ (w / c) * (c * q) ^ m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hc0 : c ≠ 0 := by linarith
  have e : (w / c) * (c * q) ^ (n + 1) = w * q ^ (n + 1) * c ^ n := by
    rw [mul_pow, pow_succ c n, div_mul_eq_mul_div, div_eq_iff hc0]
    ring
  rw [e]
  exact le_mul_of_one_le_right (mul_nonneg hw (pow_nonneg hq _)) (one_le_pow₀ hc)

/-- Mode algebra (i). `mu1`, `mu2` are the moment functions of two dirt processes with
mixture bounds; `hmu` is the convolution bound for the union (which is what L3 gives when
sources at different coordinates are disjoint).  Conclusion: the union has the mixture bound
with rates `q i + q' j` and weights `w i * w' j`. -/
theorem mode_union {C I J : Type*} [DecidableEq C] [Fintype I] [Fintype J]
    (mu1 mu2 mu : Finset C → ℝ) (w q : I → ℝ) (w' q' : J → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hq : ∀ i, 0 ≤ q i)
    (h2nn : ∀ A, 0 ≤ mu2 A)
    (h1 : ∀ A, mu1 A ≤ ∑ i, w i * q i ^ A.card)
    (h2 : ∀ A, mu2 A ≤ ∑ j, w' j * q' j ^ A.card)
    (hmu : ∀ A, mu A ≤ ∑ A' ∈ A.powerset, mu1 A' * mu2 (A \ A')) :
    ∀ A, mu A ≤ ∑ i, ∑ j, w i * w' j * (q i + q' j) ^ A.card := by
  intro A
  refine (hmu A).trans ?_
  calc ∑ A' ∈ A.powerset, mu1 A' * mu2 (A \ A')
      ≤ ∑ A' ∈ A.powerset, (∑ i, w i * q i ^ A'.card)
          * (∑ j, w' j * q' j ^ (A.card - A'.card)) := by
        apply Finset.sum_le_sum
        intro A' hA'
        have hc : (A \ A').card = A.card - A'.card :=
          Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hA')
        rw [← hc]
        exact mul_le_mul (h1 A') (h2 _) (h2nn _)
          (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (pow_nonneg (hq i) _))
    _ = ∑ A' ∈ A.powerset, ∑ i, ∑ j,
          w i * w' j * (q i ^ A'.card * q' j ^ (A.card - A'.card)) := by
        apply Finset.sum_congr rfl
        intro A' _
        rw [Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = ∑ i, ∑ j, ∑ A' ∈ A.powerset,
          w i * w' j * (q i ^ A'.card * q' j ^ (A.card - A'.card)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
    _ = ∑ i, ∑ j, w i * w' j * (q i + q' j) ^ A.card := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow]

end ModeAlgebra

#print axioms ModeAlgebra.scaling
#print axioms ModeAlgebra.mode_union

end FTQC
