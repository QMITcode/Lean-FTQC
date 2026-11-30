/-
# Extended Pauli phases (`ZMod 4`) and universal Clifford + `|T⟩` gate actions

Extends `FTQC.Quantum.Pauli` with:
* `iPow (c : ZMod 4) : ℂ` (`i^c`), satisfying `iPow_add` and `‖iPow c‖ = 1`.
* `sPhase`, `sdgPhase`, `tPhase`, `tPhaseInv`, `xOp`, `zOp`, and `hadamard_inv`.
* Exact Pauli conjugation lemmas (`sPhase_pop`, `sdgPhase_pop`, `xOp_pop`, `zOp_pop`,
  `tPhase_pop_of_unocc`) against `pop a b` from `FTQC.Quantum.Pauli`.
-/
import Mathlib
import FTQC.Quantum.DP

namespace FTQC
namespace HR

open Q Finset
open scoped ComplexConjugate

set_option linter.unusedSectionVars false

variable {n : ℕ} {E : Type*}

/-! ## `ZMod 4` phase character `i^c` -/

lemma z4_cases (a : ZMod 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  revert a; decide

/-- `i^c` for `c : ZMod 4`. -/
def iPow : ZMod 4 → ℂ
  | 0 => 1
  | 1 => Complex.I
  | 2 => -1
  | 3 => -Complex.I

@[simp] lemma iPow_zero : iPow 0 = 1 := rfl
@[simp] lemma iPow_one : iPow 1 = Complex.I := rfl
@[simp] lemma iPow_two : iPow 2 = -1 := rfl
@[simp] lemma iPow_three : iPow 3 = -Complex.I := rfl

private lemma z4_mul_cases :
    iPow (1 + 1) = Complex.I * Complex.I ∧
    iPow (1 + 2) = Complex.I * -1 ∧
    iPow (1 + 3) = Complex.I * -Complex.I ∧
    iPow (2 + 1) = -1 * Complex.I ∧
    iPow (2 + 2) = (-1 : ℂ) * -1 ∧
    iPow (2 + 3) = -1 * -Complex.I ∧
    iPow (3 + 1) = -Complex.I * Complex.I ∧
    iPow (3 + 2) = -Complex.I * -1 ∧
    iPow (3 + 3) = -Complex.I * -Complex.I := by
  rw [show (1 : ZMod 4) + 1 = 2 by decide, show (1 : ZMod 4) + 2 = 3 by decide,
    show (1 : ZMod 4) + 3 = 0 by decide, show (2 : ZMod 4) + 1 = 3 by decide,
    show (2 : ZMod 4) + 2 = 0 by decide, show (2 : ZMod 4) + 3 = 1 by decide,
    show (3 : ZMod 4) + 1 = 0 by decide, show (3 : ZMod 4) + 2 = 1 by decide,
    show (3 : ZMod 4) + 3 = 2 by decide]
  exact ⟨by simp [iPow, Complex.I_mul_I],
         by simp [iPow],
         by simp [iPow, Complex.I_mul_I],
         by simp [iPow],
         by simp [iPow],
         by simp [iPow],
         by simp [iPow, Complex.I_mul_I],
         by simp [iPow],
         by simp [iPow, Complex.I_mul_I]⟩

lemma iPow_add (a b : ZMod 4) : iPow (a + b) = iPow a * iPow b := by
  have ⟨h11, h12, h13, h21, h22, h23, h31, h32, h33⟩ := z4_mul_cases
  rcases z4_cases a with rfl | rfl | rfl | rfl <;>
  rcases z4_cases b with rfl | rfl | rfl | rfl <;>
  simp only [zero_add, add_zero, iPow_zero, one_mul, mul_one,
    iPow_one, iPow_two, iPow_three, h11, h12, h13, h21, h22, h23, h31, h32, h33]

lemma iPow_ne_zero (a : ZMod 4) : iPow a ≠ 0 := by
  rcases z4_cases a with rfl | rfl | rfl | rfl <;> simp [iPow, Complex.I_ne_zero]

lemma norm_iPow (a : ZMod 4) : ‖iPow a‖ = 1 := by
  rcases z4_cases a with rfl | rfl | rfl | rfl <;> simp [iPow]

/-- Embed `ZMod 2` as `{0, 2}` in `ZMod 4` so `(-1)^b = i^(2b)`. -/
def z2To4 (b : ZMod 2) : ZMod 4 := if b = 0 then 0 else 2

@[simp] lemma z2To4_zero : z2To4 0 = 0 := rfl
@[simp] lemma z2To4_one : z2To4 1 = 2 := rfl

lemma z2To4_add (a b : ZMod 2) : z2To4 (a + b) = z2To4 a + z2To4 b := by
  rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl <;> decide

lemma iPow_z2To4 (b : ZMod 2) : iPow (z2To4 b) = sgn b := by
  rcases z2_cases b with rfl | rfl <;> simp [z2To4, sgn, iPow]

lemma iPow_eq_one_iff (a : ZMod 4) : iPow a = 1 ↔ a = 0 := by
  rcases z4_cases a with rfl | rfl | rfl | rfl
  · simp
  · constructor <;> [intro h; decide]
    have hre := congrArg Complex.re h
    simp at hre
  · constructor <;> [intro h; decide]
    have hre := congrArg Complex.re h
    simp at hre
    norm_num at hre
  · constructor <;> [intro h; decide]
    have hre := congrArg Complex.re h
    simp at hre

/-! ## Algebraic eighth root of unity `ω8` for `|T⟩ = T |+⟩` -/

/-- `e^{iπ/4} = (1 + i) / √2`. -/
noncomputable def ω8 : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)

/-- `e^{-iπ/4} = (1 - i) / √2`. -/
noncomputable def ω8Inv : ℂ := (1 - Complex.I) / (Real.sqrt 2 : ℂ)

lemma sqrt2_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'

lemma sqrt2_sq_complex : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

lemma ω8_mul_ω8Inv : ω8 * ω8Inv = 1 := by
  unfold ω8 ω8Inv
  have hs := sqrt2_ne_zero
  have hs2 := sqrt2_sq_complex
  calc
    ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) * ((1 - Complex.I) / (Real.sqrt 2 : ℂ))
        = (1 - Complex.I ^ 2) / (Real.sqrt 2 : ℂ) ^ 2 := by ring
    _ = 1 := by rw [Complex.I_sq, hs2]; norm_num

lemma ω8Inv_mul_ω8 : ω8Inv * ω8 = 1 := by
  rw [mul_comm, ω8_mul_ω8Inv]

lemma ω8_sq : ω8 * ω8 = Complex.I := by
  unfold ω8
  have hs2 := sqrt2_sq_complex
  calc
    ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) * ((1 + Complex.I) / (Real.sqrt 2 : ℂ))
        = (1 + 2 * Complex.I + Complex.I ^ 2) / (Real.sqrt 2 : ℂ) ^ 2 := by ring
    _ = Complex.I := by rw [Complex.I_sq, hs2]; ring

lemma norm_sq_ω8 : ‖ω8‖ ^ 2 = 1 := by
  unfold ω8
  rw [norm_div, div_pow, Complex.sq_norm]
  have h1 : Complex.normSq (1 + Complex.I) = 2 := by
    simp [Complex.normSq_apply]; norm_num
  have h2 : ‖(Real.sqrt 2 : ℂ)‖ ^ 2 = 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (by norm_num)),
      Real.sq_sqrt (by norm_num)]
  rw [h1, h2]; norm_num

lemma norm_sq_ω8Inv : ‖ω8Inv‖ ^ 2 = 1 := by
  unfold ω8Inv
  rw [norm_div, div_pow, Complex.sq_norm]
  have h1 : Complex.normSq (1 - Complex.I) = 2 := by
    simp [Complex.normSq_apply]; norm_num
  have h2 : ‖(Real.sqrt 2 : ℂ)‖ ^ 2 = 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (by norm_num)),
      Real.sq_sqrt (by norm_num)]
  rw [h1, h2]; norm_num

/-! ## Elementary gate actions on `Vec n E` -/

/-- Phase gate `S` on qubit `q`: `|0⟩ ↦ |0⟩`, `|1⟩ ↦ i|1⟩`. -/
def sPhase (q : Fin n) (ψ : Vec n E) : Vec n E :=
  fun x e => (if x q = 0 then (1 : ℂ) else Complex.I) * ψ x e

/-- Adjoint phase gate `S†` on qubit `q`: `|0⟩ ↦ |0⟩`, `|1⟩ ↦ -i|1⟩`. -/
def sdgPhase (q : Fin n) (ψ : Vec n E) : Vec n E :=
  fun x e => (if x q = 0 then (1 : ℂ) else -Complex.I) * ψ x e

/-- Diagonal `T` phase on qubit `q`: `|0⟩ ↦ |0⟩`, `|1⟩ ↦ ω8 |1⟩`. -/
noncomputable def tPhase (q : Fin n) (ψ : Vec n E) : Vec n E :=
  fun x e => (if x q = 0 then (1 : ℂ) else ω8) * ψ x e

/-- Diagonal `T†` phase on qubit `q`: `|0⟩ ↦ |0⟩`, `|1⟩ ↦ ω8⁻¹ |1⟩`. -/
noncomputable def tPhaseInv (q : Fin n) (ψ : Vec n E) : Vec n E :=
  fun x e => (if x q = 0 then (1 : ℂ) else ω8Inv) * ψ x e

/-- Pauli `X` gate on qubit `q`. -/
def xOp (q : Fin n) (ψ : Vec n E) : Vec n E :=
  fun x e => ψ (x + single q) e

/-- Pauli `Z` gate on qubit `q`. -/
def zOp (q : Fin n) (ψ : Vec n E) : Vec n E :=
  fun x e => sgn (x q) * ψ x e

/-! ## Linearity, unitarity (`nsq` preservation), and explicit two-sided inverses -/

lemma sPhase_sdgPhase (q : Fin n) (ψ : Vec n E) : sPhase q (sdgPhase q ψ) = ψ := by
  funext x e
  simp only [sPhase, sdgPhase]
  split_ifs
  · simp
  · linear_combination -ψ x e * Complex.I_sq

lemma sdgPhase_sPhase (q : Fin n) (ψ : Vec n E) : sdgPhase q (sPhase q ψ) = ψ := by
  funext x e
  simp only [sPhase, sdgPhase]
  split_ifs
  · simp
  · linear_combination -ψ x e * Complex.I_sq

lemma tPhase_tPhaseInv (q : Fin n) (ψ : Vec n E) : tPhase q (tPhaseInv q ψ) = ψ := by
  funext x e
  simp only [tPhase, tPhaseInv]
  split_ifs
  · simp
  · rw [← mul_assoc, ω8_mul_ω8Inv, one_mul]

lemma tPhaseInv_tPhase (q : Fin n) (ψ : Vec n E) : tPhaseInv q (tPhase q ψ) = ψ := by
  funext x e
  simp only [tPhase, tPhaseInv]
  split_ifs
  · simp
  · rw [← mul_assoc, ω8Inv_mul_ω8, one_mul]

lemma xOp_xOp (q : Fin n) (ψ : Vec n E) : xOp q (xOp q ψ) = ψ := by
  funext x e
  simp only [xOp, add_assoc, pat_add_self, add_zero]

lemma zOp_zOp (q : Fin n) (ψ : Vec n E) : zOp q (zOp q ψ) = ψ := by
  funext x e
  simp only [zOp]
  rw [← mul_assoc, sgn_mul_self, one_mul]

lemma hadamard_inv (q : Fin n) (ψ : Vec n E) : hadamard q (hadamard q ψ) = ψ := by
  funext x e
  simp only [hadamard]
  have u00 : Function.update (Function.update x q 0) q 0 = Function.update x q 0 :=
    Function.update_idem _ _ _
  have u01 : Function.update (Function.update x q 0) q 1 = Function.update x q 1 :=
    Function.update_idem _ _ _
  have u10 : Function.update (Function.update x q 1) q 0 = Function.update x q 0 :=
    Function.update_idem _ _ _
  have u11 : Function.update (Function.update x q 1) q 1 = Function.update x q 1 :=
    Function.update_idem _ _ _
  have hupd0 : (Function.update x q (0 : ZMod 2)) q = 0 := Function.update_self _ _ _
  have hupd1 : (Function.update x q (1 : ZMod 2)) q = 1 := Function.update_self _ _ _
  have hs2 : (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) = 1 / 2 := by
    have hsq := sqrt2_sq_complex
    calc
      (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ))
          = 1 / (Real.sqrt 2 : ℂ) ^ 2 := by ring
      _ = 1 / 2 := by rw [hsq]
  rw [u00, u01, u10, u11, hupd0, hupd1, sgn_zero, sgn_one, one_mul]
  rcases z2_cases (x q) with hq | hq
  · have hfx : Function.update x q 0 = x := by
      funext i; by_cases hi : i = q
      · subst hi; simp [hq]
      · simp [Function.update_of_ne hi]
    rw [hq, sgn_zero, one_mul, hfx]
    calc
      (1 / (Real.sqrt 2 : ℂ)) * ((1 / (Real.sqrt 2 : ℂ)) * (ψ x e + ψ (Function.update x q 1) e) +
          (1 / (Real.sqrt 2 : ℂ)) * (ψ x e + -1 * ψ (Function.update x q 1) e))
          = ((1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ))) * (2 * ψ x e) := by ring
      _ = ψ x e := by rw [hs2]; ring
  · have hfx : Function.update x q 1 = x := by
      funext i; by_cases hi : i = q
      · subst hi; simp [hq]
      · simp [Function.update_of_ne hi]
    rw [hq, sgn_one, hfx]
    calc
      (1 / (Real.sqrt 2 : ℂ)) * ((1 / (Real.sqrt 2 : ℂ)) * (ψ (Function.update x q 0) e + ψ x e) +
          -1 * ((1 / (Real.sqrt 2 : ℂ)) * (ψ (Function.update x q 0) e + -1 * ψ x e)))
          = ((1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ))) * (2 * ψ x e) := by ring
      _ = ψ x e := by rw [hs2]; ring

section Nsq
variable [Fintype E]

lemma nsq_sPhase (q : Fin n) (ψ : Vec n E) : nsq (sPhase q ψ) = nsq ψ := by
  unfold nsq sPhase
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e _ => ?_
  rw [norm_mul, mul_pow]
  split_ifs <;> simp

lemma nsq_sdgPhase (q : Fin n) (ψ : Vec n E) : nsq (sdgPhase q ψ) = nsq ψ := by
  unfold nsq sdgPhase
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e _ => ?_
  rw [norm_mul, mul_pow]
  split_ifs <;> simp

lemma nsq_tPhase (q : Fin n) (ψ : Vec n E) : nsq (tPhase q ψ) = nsq ψ := by
  unfold nsq tPhase
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e _ => ?_
  rw [norm_mul, mul_pow]
  split_ifs
  · simp
  · rw [norm_sq_ω8, one_mul]

lemma nsq_tPhaseInv (q : Fin n) (ψ : Vec n E) : nsq (tPhaseInv q ψ) = nsq ψ := by
  unfold nsq tPhaseInv
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e _ => ?_
  rw [norm_mul, mul_pow]
  split_ifs
  · simp
  · rw [norm_sq_ω8Inv, one_mul]

lemma nsq_xOp (q : Fin n) (ψ : Vec n E) : nsq (xOp q ψ) = nsq ψ := by
  unfold nsq xOp
  exact Fintype.sum_equiv (Equiv.addRight (single q)) _ _ (fun _ => rfl)

lemma nsq_zOp (q : Fin n) (ψ : Vec n E) : nsq (zOp q ψ) = nsq ψ := by
  unfold nsq zOp
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e _ => ?_
  rw [norm_mul, mul_pow]
  rcases z2_cases (x q) with h | h <;> simp [h]

end Nsq

/-! ## Pauli conjugation rules -/

lemma sPhase_pop (q : Fin n) (a b : Pat n) (ψ : Vec n E) :
    sPhase q (pop a b ψ) =
      iPow (if a q = 0 then 0 else 1) • pop a (b + a q • single q) (sPhase q ψ) := by
  funext x e
  simp only [sPhase, pop, Pi.smul_apply, smul_eq_mul]
  rw [dot_add_left, dot_smul_left, dot_single_left, sgn_add]
  dsimp only [Pi.add_apply]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases z2_cases (a q) with ha | ha <;> rcases z2_cases (x q) with hx | hx <;>
    simp [ha, hx, iPow] <;> (try rw [h11]; simp) <;>
    (ring_nf; try rw [Complex.I_sq]; ring)

lemma sdgPhase_pop (q : Fin n) (a b : Pat n) (ψ : Vec n E) :
    sdgPhase q (pop a b ψ) =
      iPow (if a q = 0 then 0 else 3) • pop a (b + a q • single q) (sdgPhase q ψ) := by
  funext x e
  simp only [sdgPhase, pop, Pi.smul_apply, smul_eq_mul]
  rw [dot_add_left, dot_smul_left, dot_single_left, sgn_add]
  dsimp only [Pi.add_apply]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases z2_cases (a q) with ha | ha <;> rcases z2_cases (x q) with hx | hx <;>
    simp [ha, hx, iPow] <;> (try rw [h11]; simp) <;>
    (ring_nf; try rw [Complex.I_sq]; ring)

lemma xOp_pop (q : Fin n) (a b : Pat n) (ψ : Vec n E) :
    xOp q (pop a b ψ) = iPow (z2To4 (b q)) • pop a b (xOp q ψ) := by
  funext x e
  simp only [xOp, pop, Pi.smul_apply, smul_eq_mul]
  rw [iPow_z2To4, show x + single q + a = x + a + single q by abel, dot_add_right,
    dot_single_right, sgn_add]
  ring

lemma zOp_pop (q : Fin n) (a b : Pat n) (ψ : Vec n E) :
    zOp q (pop a b ψ) = iPow (z2To4 (a q)) • pop a b (zOp q ψ) := by
  funext x e
  simp only [zOp, pop, Pi.smul_apply, smul_eq_mul]
  rw [iPow_z2To4]
  dsimp only [Pi.add_apply]
  rw [sgn_add]
  have hsq : sgn (a q) * sgn (a q) = 1 := sgn_mul_self (a q)
  linear_combination -(sgn (x q) * sgn (dot b (x + a)) * ψ (x + a) e) * hsq

lemma tPhase_pop_of_unocc (q : Fin n) (a b : Pat n) (ha : a q = 0) (ψ : Vec n E) :
    tPhase q (pop a b ψ) = pop a b (tPhase q ψ) := by
  funext x e
  simp only [tPhase, pop]
  have hxqa : (x + a) q = x q := by simp [Pi.add_apply, ha]
  rw [hxqa]
  ring

lemma hadamard_pop_of_unocc (q : Fin n) (a b : Pat n) (ha : a q = 0) (hb : b q = 0) (ψ : Vec n E) :
    hadamard q (pop a b ψ) = pop a b (hadamard q ψ) := by
  have h := hadamard_pop q a b ψ
  rw [ha, hb, mul_zero, sgn_zero, one_smul] at h
  have ua : Function.update a q 0 = a := by
    funext i; by_cases hi : i = q
    · subst hi; simp [ha]
    · simp [Function.update_of_ne hi]
  have ub : Function.update b q 0 = b := by
    funext i; by_cases hi : i = q
    · subst hi; simp [hb]
    · simp [Function.update_of_ne hi]
  simpa [ua, ub] using h

lemma prepT_pop_of_unocc (q : Fin n) (a b : Pat n) (ha : a q = 0) (hb : b q = 0) (ψ : Vec n E) :
    tPhase q (hadamard q (pop a b ψ)) = pop a b (tPhase q (hadamard q ψ)) := by
  rw [hadamard_pop_of_unocc q a b ha hb ψ, tPhase_pop_of_unocc q a b ha]

end HR
end FTQC
