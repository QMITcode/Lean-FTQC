/-
Non-vacuity check for FilterCalculus: the hypothesis bundle `CheckData.Valid` is
satisfiable by a model with genuinely nonzero dirt.

Model: sources `C × Fin 3`; source `(c, 0)` dirties coordinate `c` of A, `(c, 1)` dirties
coordinate `c` of B, `(c, 2)` is the step location at `c` and causes BOTH the step dirt
`Mc c` and the fresh dirt `f c` (same source at the same coordinate: allowed, since
locality is only required across different coordinates). No junk.
-/
import Mathlib
import FTQC.Cover.CoverAlgebra
import FTQC.Cover.FilterCalculus

namespace FTQC

open Finset CoverAlgebra FilterCalculus

namespace FilterSanity

variable {C : Type*} [DecidableEq C] [Fintype C]

def tier (i : Fin 3) : Finset (C × Fin 3) := univ.filter (fun s => s.2 = i)

def col (i : Fin 3) (A : Finset C) : Finset (C × Fin 3) := A.image (fun c => (c, i))

def dirty (i : Fin 3) (c : C) : Finset (Finset (C × Fin 3)) :=
  univ.filter (fun F => (c, i) ∈ F)

omit [DecidableEq C] in
lemma tier_disj {i j : Fin 3} (h : i ≠ j) : Disjoint (tier (C := C) i) (tier j) := by
  rw [Finset.disjoint_left]
  intro x hi hj
  exact h ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)

lemma col_sub_tier (i : Fin 3) (A : Finset C) : col i A ⊆ tier i := by
  intro x hx
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩

lemma dirty_cov (i : Fin 3) (N : Finset (Finset (C × Fin 3))) (A : Finset C) :
    Covered (momEv N (dirty i) A) {col i A} := by
  intro F hF
  refine ⟨col i A, Finset.mem_singleton_self _, ?_⟩
  intro x hx
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
  exact (Finset.mem_filter.mp ((mem_momEv.mp hF).2 c hc)).2

omit [Fintype C] in
lemma weight_col (w : C × Fin 3 → ℝ) (i : Fin 3) (A : Finset C) :
    weight w {col i A} = ∏ c ∈ A, w (c, i) := by
  unfold weight wpow col
  rw [Finset.sum_singleton, Finset.prod_image (fun x _ y _ h => (Prod.mk.inj h).1)]

def model (w : C × Fin 3 → ℝ) (q : ℝ) : CheckData (C × Fin 3) C where
  SA := tier 0
  SB := tier 1
  St := tier 2
  Src := fun c => {(c, 2)}
  JA := ∅
  JB := ∅
  DA := dirty 0
  DB := dirty 1
  Mc := dirty 2
  f := dirty 2
  EJA := ∅
  EJB := ∅
  EA := fun A => {col 0 A}
  EB := fun A => {col 1 A}
  EM := fun A => {col 2 A}
  Ef := fun A => {col 2 A}
  piA := 0
  piB := 0
  qm := q
  qg := q
  muA := fun A => ∏ c ∈ A, w (c, 0)
  muB := fun A => ∏ c ∈ A, w (c, 1)

omit [Fintype C] in
lemma step_sub (A : Finset C) :
    col 2 A ⊆ A.biUnion (fun c => ({(c, 2)} : Finset (C × Fin 3))) := by
  intro x hx
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_singleton_self _⟩

omit [Fintype C] in
lemma step_wt (w : C × Fin 3 → ℝ) (q : ℝ) (hw : ∀ s, 0 ≤ w s) (hq : ∀ s, w s ≤ q)
    (A : Finset C) : weight w {col 2 A} ≤ q ^ A.card := by
  rw [weight_col]
  calc ∏ c ∈ A, w (c, 2) ≤ ∏ _c ∈ A, q :=
        Finset.prod_le_prod (fun c _ => hw _) (fun c _ => hq _)
    _ = q ^ A.card := by simp

/-- The hypotheses of the filter calculus hold in the model, for any weights
`0 ≤ w s ≤ q`. -/
theorem model_valid (w : C × Fin 3 → ℝ) (q : ℝ) (hw : ∀ s, 0 ≤ w s) (hq : ∀ s, w s ≤ q) :
    (model (C := C) w q).Valid w where
  disjAB := tier_disj (by decide)
  disjAt := tier_disj (by decide)
  disjBt := tier_disj (by decide)
  src_sub := fun c => by
    intro x hx
    have hx' : x ∈ ({(c, 2)} : Finset (C × Fin 3)) := hx
    rw [Finset.mem_singleton.mp hx']
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  src_disj := fun c c' h => by
    show Disjoint ({(c, 2)} : Finset (C × Fin 3)) {(c', 2)}
    rw [Finset.disjoint_singleton]
    exact fun e => h (Prod.mk.inj e).1
  JA_cov := fun F hF => by simp [model] at hF
  JA_sub := fun G hG => by simp [model] at hG
  JA_wt := by simp [model, weight]
  JB_cov := fun F hF => by simp [model] at hF
  JB_sub := fun G hG => by simp [model] at hG
  JB_wt := by simp [model, weight]
  DA_cov := fun A _ => dirty_cov 0 _ A
  DA_sub := fun A _ G hG => by
    have hG' : G ∈ ({col 0 A} : Finset (Finset (C × Fin 3))) := hG
    rw [Finset.mem_singleton.mp hG']
    exact col_sub_tier 0 A
  DA_wt := fun A _ => (weight_col w 0 A).le
  DB_cov := fun A _ => dirty_cov 1 _ A
  DB_sub := fun A _ G hG => by
    have hG' : G ∈ ({col 1 A} : Finset (Finset (C × Fin 3))) := hG
    rw [Finset.mem_singleton.mp hG']
    exact col_sub_tier 1 A
  DB_wt := fun A _ => (weight_col w 1 A).le
  M_cov := fun A _ => dirty_cov 2 _ A
  M_sub := fun A _ G hG => by
    have hG' : G ∈ ({col 2 A} : Finset (Finset (C × Fin 3))) := hG
    rw [Finset.mem_singleton.mp hG']
    exact step_sub A
  M_wt := fun A _ => step_wt w q hw hq A
  f_cov := fun A _ => dirty_cov 2 _ A
  f_sub := fun A _ G hG => by
    have hG' : G ∈ ({col 2 A} : Finset (Finset (C × Fin 3))) := hG
    rw [Finset.mem_singleton.mp hG']
    exact step_sub A
  f_wt := fun A _ => step_wt w q hw hq A

/-- So M2 and M3 apply to the model (instances with `C = Fin n`). -/
example (n : ℕ) (P : Finset (Fin n × Fin 3) → ℝ) (w : Fin n × Fin 3 → ℝ) (q : ℝ)
    (hP : ∀ F, 0 ≤ P F) (hLS : LS P w) (hw : ∀ s, 0 ≤ w s) (hq : ∀ s, w s ≤ q)
    (wmin : ℕ) (A0 : Finset (Fin n)) :
    Pr P ((model w q).Jout wmin) ≤ (model w q).junkBound wmin ∧
    Pr P (momEv ((model w q).Jout wmin) (model w q).Dout A0) ≤ (model w q).dirtBound A0 :=
  ⟨(L1_cover_bound hP hLS (M2_covered (model_valid w q hw hq) wmin)).trans
      (M2_weight hw (model_valid w q hw hq) wmin),
   (L1_cover_bound hP hLS (M3_covered (model_valid w q hw hq) wmin A0)).trans
      (M3_weight hw (model_valid w q hw hq) A0)⟩

end FilterSanity

#print axioms FilterSanity.model_valid

end FTQC
