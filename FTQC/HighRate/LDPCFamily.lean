/-
# General CSS Codes, LDPC Conditions, Rate Bounds, and Distance

Defines finite-field (`ZMod 2`) parity-check representations of CSS codes (`CSSCode`),
bounded-degree LDPC conditions (`CSSCode.IsLDPC`), logical dimension via the homology
quotient `ker(Hz) / im(Hxᵀ)`, rank-nullity dimension and rate lower bounds
(`css_logicalDim_ge`, `css_rate_ge`), and minimum distance predicates (`ClassicalMinDist`,
`HasCSSDistance`).
-/
import Mathlib

namespace FTQC
namespace HR

open scoped Matrix

/-! ## Hamming weight over `ZMod 2` -/

/-- Hamming weight of a binary vector `v : Fin n → ZMod 2`. -/
def hammingWeightZ2 {n : ℕ} (v : Fin n → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card

@[simp] lemma hammingWeightZ2_zero (n : ℕ) : hammingWeightZ2 (0 : Fin n → ZMod 2) = 0 := by
  simp [hammingWeightZ2]

lemma hammingWeightZ2_eq_zero_iff {n : ℕ} {v : Fin n → ZMod 2} :
    hammingWeightZ2 v = 0 ↔ v = 0 := by
  unfold hammingWeightZ2
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; funext i
    by_contra hne
    exact h (Finset.mem_univ i) hne
  · intro hv i _; simp [hv]

lemma hammingWeightZ2_add_le {n : ℕ} (u v : Fin n → ZMod 2) :
    hammingWeightZ2 (u + v) ≤ hammingWeightZ2 u + hammingWeightZ2 v := by
  unfold hammingWeightZ2
  have hsub : (Finset.univ.filter fun i => (u + v) i ≠ 0) ⊆
      (Finset.univ.filter fun i => u i ≠ 0) ∪ (Finset.univ.filter fun i => v i ≠ 0) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Finset.mem_union] at hi ⊢
    by_contra hboth
    push Not at hboth
    exact hi (by simp [hboth.1, hboth.2])
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

lemma hammingWeightZ2_ne_zero_of_pos {n : ℕ} {v : Fin n → ZMod 2} (h : v ≠ 0) :
    0 < hammingWeightZ2 v := by
  rw [Nat.pos_iff_ne_zero, ne_eq, hammingWeightZ2_eq_zero_iff]
  exact h

/-- Row Hamming weight of a `ZMod 2` parity-check matrix. -/
def rowWeight {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (i : Fin m) : ℕ :=
  hammingWeightZ2 (fun j => H i j)

/-- Column Hamming weight of a `ZMod 2` parity-check matrix. -/
def colWeight {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (j : Fin n) : ℕ :=
  hammingWeightZ2 (fun i => H i j)

/-! ## General CSS codes, LDPC degree bounds, and rate -/

/-- A `CSSCode n mx mz` with `mx` X-checks, `mz` Z-checks, and `Hx * Hzᵀ = 0` over `ZMod 2`. -/
structure CSSCode (n mx mz : ℕ) where
  hx : Matrix (Fin mx) (Fin n) (ZMod 2)
  hz : Matrix (Fin mz) (Fin n) (ZMod 2)
  ortho : hx * hz.transpose = 0

namespace CSSCode

/-- Bounded check weight `≤ r` and qubit degree `≤ c` on both `Hx` and `Hz`. -/
def IsLDPC {n mx mz : ℕ} (C : CSSCode n mx mz) (r c : ℕ) : Prop :=
  (∀ i, rowWeight C.hx i ≤ r) ∧ (∀ j, colWeight C.hx j ≤ c) ∧
  (∀ i, rowWeight C.hz i ≤ r) ∧ (∀ j, colWeight C.hz j ≤ c)

/-- Z-type cycles: vectors commuting with all `Hz` checks. -/
noncomputable def kerZ {n mx mz : ℕ} (C : CSSCode n mx mz) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  LinearMap.ker C.hz.mulVecLin

/-- X-type stabilizers: image of `Hxᵀ`. -/
noncomputable def imX {n mx mz : ℕ} (C : CSSCode n mx mz) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  LinearMap.range C.hx.transpose.mulVecLin

/-- X-type cycles: vectors commuting with all `Hx` checks. -/
noncomputable def kerX {n mx mz : ℕ} (C : CSSCode n mx mz) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  LinearMap.ker C.hx.mulVecLin

/-- Z-type stabilizers: image of `Hzᵀ`. -/
noncomputable def imZ {n mx mz : ℕ} (C : CSSCode n mx mz) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  LinearMap.range C.hz.transpose.mulVecLin

lemma imX_le_kerZ {n mx mz : ℕ} (C : CSSCode n mx mz) : C.imX ≤ C.kerZ := by
  rintro v ⟨u, rfl⟩
  rw [kerZ, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
  have hmul : C.hz * C.hx.transpose = 0 := by
    have ht := congrArg Matrix.transpose C.ortho
    simpa [Matrix.transpose_mul] using ht
  simp [hmul]

lemma imZ_le_kerX {n mx mz : ℕ} (C : CSSCode n mx mz) : C.imZ ≤ C.kerX := by
  rintro v ⟨u, rfl⟩
  rw [kerX, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
  simp [C.ortho]

/-- Number of encoded logical qubits `dim(ker(Hz) / im(Hxᵀ))`. -/
noncomputable def logicalDim {n mx mz : ℕ} (C : CSSCode n mx mz) : ℕ :=
  Module.finrank (ZMod 2) (C.kerZ ⧸ C.imX.comap C.kerZ.subtype)

/-- Coding rate `k / n` as a real number. -/
noncomputable def rate {n mx mz : ℕ} (C : CSSCode n mx mz) : ℝ :=
  (C.logicalDim : ℝ) / (n : ℝ)

lemma css_logicalDim_ge {n mx mz : ℕ} (C : CSSCode n mx mz) :
    n ≤ C.logicalDim + mx + mz := by
  have hrkZ := LinearMap.finrank_range_add_finrank_ker C.hz.mulVecLin
  rw [Module.finrank_fin_fun (R := ZMod 2)] at hrkZ
  have hrangeZ : Module.finrank (ZMod 2) (LinearMap.range C.hz.mulVecLin) ≤ mz := by
    have h := Submodule.finrank_le (LinearMap.range C.hz.mulVecLin)
    rwa [Module.finrank_fin_fun (R := ZMod 2)] at h
  have hkerZ : n ≤ Module.finrank (ZMod 2) C.kerZ + mz := by
    change n ≤ Module.finrank (ZMod 2) (LinearMap.ker C.hz.mulVecLin) + mz
    omega
  have hquot := Submodule.finrank_quotient_add_finrank (C.imX.comap C.kerZ.subtype)
  change C.logicalDim + Module.finrank (ZMod 2) (C.imX.comap C.kerZ.subtype) =
    Module.finrank (ZMod 2) C.kerZ at hquot
  have himX_comap : Module.finrank (ZMod 2) (C.imX.comap C.kerZ.subtype) ≤
      Module.finrank (ZMod 2) C.imX := by
    have hle : ((C.imX.comap C.kerZ.subtype).map C.kerZ.subtype) ≤ C.imX :=
      Submodule.map_comap_le C.kerZ.subtype C.imX
    have hmap := LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective C.kerZ.subtype Subtype.val_injective
        (C.imX.comap C.kerZ.subtype))
    rw [hmap]
    exact Submodule.finrank_mono hle
  have himX_le : Module.finrank (ZMod 2) C.imX ≤ mx := by
    have hr := LinearMap.finrank_range_add_finrank_ker C.hx.transpose.mulVecLin
    rw [Module.finrank_fin_fun (R := ZMod 2)] at hr
    change Module.finrank (ZMod 2) C.imX + _ = mx at hr
    omega
  omega

lemma css_rate_ge {n mx mz : ℕ} (C : CSSCode n mx mz) (hn : 0 < n) :
    ((n : ℝ) - (mx : ℝ) - (mz : ℝ)) / (n : ℝ) ≤ C.rate := by
  unfold rate
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hdim : (n : ℝ) ≤ (C.logicalDim : ℝ) + (mx : ℝ) + (mz : ℝ) := by
    exact_mod_cast C.css_logicalDim_ge
  linarith

end CSSCode

/-! ## Classical & CSS minimum distance predicates -/

/-- Minimum distance `≥ d` of a classical binary linear code `ker(H)`. -/
def ClassicalMinDist {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (d : ℕ) : Prop :=
  ∀ x : Fin n → ZMod 2, H.mulVec x = 0 → x ≠ 0 → d ≤ hammingWeightZ2 x

/-- Minimum CSS distance `≥ d` (every non-trivial X- and Z-logical representative has weight `≥ d`). -/
def HasCSSDistance {n mx mz : ℕ} (C : CSSCode n mx mz) (d : ℕ) : Prop :=
  (∀ v ∈ C.kerZ, v ∉ C.imX → d ≤ hammingWeightZ2 v) ∧
  (∀ v ∈ C.kerX, v ∉ C.imZ → d ≤ hammingWeightZ2 v)

end HR
end FTQC
