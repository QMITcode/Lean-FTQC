/- Non-vacuity check for CoverAlgebra: the hypotheses `IsLaw` and `LS` are jointly
satisfiable (point mass on the empty fault pattern, any weights in [0,1]).
Self-contained copy of the three definitions used (same text as CoverAlgebra.lean). -/
import Mathlib

namespace FTQC

open Finset

namespace CoverAlgebraSanity

variable {S : Type*} [DecidableEq S]

def wpow (w : S → ℝ) (G : Finset S) : ℝ := ∏ s ∈ G, w s
def Pr (P : Finset S → ℝ) (E : Finset (Finset S)) : ℝ := ∑ F ∈ E, P F
def LS [Fintype S] (P : Finset S → ℝ) (w : S → ℝ) : Prop :=
  ∀ G : Finset S, Pr P (univ.filter (fun F => G ⊆ F)) ≤ wpow w G

example [Fintype S] (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) :
    (∑ F : Finset S, (if F = ∅ then (1 : ℝ) else 0)) = 1 ∧
    LS (fun F : Finset S => if F = ∅ then (1 : ℝ) else 0) w := by
  refine ⟨by simp, ?_⟩
  intro G
  unfold Pr wpow
  by_cases hG : G = ∅
  · subst hG
    simp
  · have : ∑ F ∈ univ.filter (fun F => G ⊆ F), (if F = ∅ then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro F hF
      have hGF : G ⊆ F := (Finset.mem_filter.mp hF).2
      have : F ≠ ∅ := by
        rintro rfl
        exact hG (Finset.subset_empty.mp hGF)
      simp [this]
    rw [this]
    exact Finset.prod_nonneg fun s _ => hw s

end CoverAlgebraSanity

end FTQC
