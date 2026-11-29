/-
Doubly exponential contraction of a renormalization map.

`Φ` sends a vector of failure bounds, one per gadget role, at one level of concatenation to
the bounds at the next level. If `Φ` is monotone, scales at least quadratically along a vector
`u` (`Φ (α • u) ≤ α² • Φ u` for `0 ≤ α ≤ 1`) and does not increase `u`, then starting below
`η • u` with `0 ≤ η ≤ 1` the `k`-th iterate is below `η ^ (2 ^ k) • u`.

The hypotheses on `Φ` are assumptions here. For a concrete gadget set they are finite rational
inequalities, which the `renormalize` study of BootLoops `ftqc_compose` checks on an instance.
-/
import Mathlib

namespace FTQC

namespace ExRec

variable {ι : Type*}

theorem doubly_exponential_contraction (Φ : (ι → ℝ) → (ι → ℝ)) (u p : ι → ℝ) (η : ℝ)
    (h0 : 0 ≤ η) (h1 : η ≤ 1) (hmono : Monotone Φ)
    (hquad : ∀ α : ℝ, 0 ≤ α → α ≤ 1 → Φ (α • u) ≤ α ^ 2 • Φ u)
    (hcone : Φ u ≤ u) (hinit : p ≤ η • u) :
    ∀ k : ℕ, Φ^[k] p ≤ η ^ (2 ^ k) • u := by
  intro k
  induction k with
  | zero => simpa using hinit
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have ha0 : 0 ≤ η ^ (2 ^ k) := pow_nonneg h0 _
    have ha1 : η ^ (2 ^ k) ≤ 1 := pow_le_one₀ h0 h1
    have e : (η ^ (2 ^ k)) ^ 2 = η ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ]
    calc Φ (Φ^[k] p) ≤ Φ (η ^ (2 ^ k) • u) := hmono ih
      _ ≤ (η ^ (2 ^ k)) ^ 2 • Φ u := hquad _ ha0 ha1
      _ ≤ (η ^ (2 ^ k)) ^ 2 • u := smul_le_smul_of_nonneg_left hcone (sq_nonneg _)
      _ = η ^ (2 ^ (k + 1)) • u := by rw [e]

/-- With `η < 1` the bound at role `i` tends to zero: `η ^ (2 ^ k) ≤ η ^ (k + 1)`. -/
theorem contraction_le_geometric (Φ : (ι → ℝ) → (ι → ℝ)) (u p : ι → ℝ) (η : ℝ)
    (h0 : 0 ≤ η) (h1 : η ≤ 1) (hu : 0 ≤ u) (hmono : Monotone Φ)
    (hquad : ∀ α : ℝ, 0 ≤ α → α ≤ 1 → Φ (α • u) ≤ α ^ 2 • Φ u)
    (hcone : Φ u ≤ u) (hinit : p ≤ η • u) (k : ℕ) (i : ι) :
    Φ^[k] p i ≤ η ^ (k + 1) * u i := by
  have h := doubly_exponential_contraction Φ u p η h0 h1 hmono hquad hcone hinit k i
  have hk : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  have hp : η ^ (2 ^ k) ≤ η ^ (k + 1) := pow_le_pow_of_le_one h0 h1 hk
  calc Φ^[k] p i ≤ η ^ (2 ^ k) * u i := by simpa using h
    _ ≤ η ^ (k + 1) * u i := mul_le_mul_of_nonneg_right hp (hu i)

end ExRec

end FTQC

#print axioms FTQC.ExRec.doubly_exponential_contraction
#print axioms FTQC.ExRec.contraction_le_geometric
