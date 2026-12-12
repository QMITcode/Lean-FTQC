/-
Stage 3, part S4: closed (mode) forms of the one-check numbers, from mixture bounds of the
input moments (Lemma lem:modes, Theorem thm:filter of the monograph).

Inputs: survivor modes `(w i, q i)`, partner modes `(w' j, q' j)`, in the PRIMED form
`prime μ A ≤ ∑ w q^|A|` for every `A` (at `A = ∅` this says the weights sum to at least 1,
i.e. the paper's "completed by a zero mode").
-/
import Mathlib
import FTQC.Cover.ModeAlgebra
import FTQC.Cover.FilterCalculus
import FTQC.Tree.SectorsRetry

namespace FTQC

open Finset

namespace Stage3

open FilterCalculus ModeAlgebra

variable {C : Type*} [DecidableEq C] {I J : Type*} [Fintype I] [Fintype J]

/-- Partner side `Y = D_B ∪ M`: modes `(y_j, r_j) = (w'_j, q'_j + q_m)`. Also the other
sector's `D_B ∪ f` with `q_g` in place of `q_m`. -/
theorem muYn_modes {mu : Finset C → ℝ} {q : ℝ} (w' q' : J → ℝ) (hw' : ∀ j, 0 ≤ w' j)
    (hq' : ∀ j, 0 ≤ q' j) (hq : 0 ≤ q) (h : ∀ A, prime mu A ≤ ∑ j, w' j * q' j ^ A.card)
    (A : Finset C) : muYn mu q A ≤ ∑ j, w' j * (q' j + q) ^ A.card := by
  have := mode_union (prime mu) (fun A => q ^ A.card) (muYn mu q) w' q'
    (fun _ : Unit => (1 : ℝ)) (fun _ => q) hw' hq' (fun A => pow_nonneg hq _) h
    (fun A => by simp) (fun A => le_rfl) A
  simpa using this

/-- Checked sector, junk: `junkN ≤ π_A π_B + C(n, w_min) ∑_{i,j} w_i y_j (q_i + r_j)^{w_min}`
with `n = |C|`, `y_j = w'_j`, `r_j = q'_j + q_m`. -/
theorem junkN_modes [Fintype C] {piA piB : ℝ} {muA muB : Finset C → ℝ} {qm : ℝ} (wmin : ℕ)
    (w q : I → ℝ) (w' q' : J → ℝ) (hw : ∀ i, 0 ≤ w i) (hq : ∀ i, 0 ≤ q i)
    (hw' : ∀ j, 0 ≤ w' j) (hq' : ∀ j, 0 ≤ q' j) (hqm : 0 ≤ qm) (hB0 : ∀ A, 0 ≤ muB A)
    (hA : ∀ A, prime muA A ≤ ∑ i, w i * q i ^ A.card)
    (hB : ∀ A, prime muB A ≤ ∑ j, w' j * q' j ^ A.card) :
    junkN piA piB muA muB qm wmin ≤ piA * piB + ((Fintype.card C).choose wmin : ℝ) *
      ∑ i, ∑ j, w i * w' j * (q i + (q' j + qm)) ^ wmin := by
  unfold junkN
  rw [add_le_add_iff_left]
  calc ∑ A0 ∈ powersetCard wmin (univ : Finset C),
        ∑ A2 ∈ A0.powerset, prime muA A2 * muYn muB qm (A0 \ A2)
      ≤ ∑ A0 ∈ powersetCard wmin (univ : Finset C),
          ∑ i, ∑ j, w i * w' j * (q i + (q' j + qm)) ^ A0.card :=
        Finset.sum_le_sum fun A0 _ =>
          mode_union (prime muA) (muYn muB qm)
            (fun A0 => ∑ A2 ∈ A0.powerset, prime muA A2 * muYn muB qm (A0 \ A2))
            w q w' (fun j => q' j + qm) hw hq (muYn_nonneg hB0 hqm) hA
            (muYn_modes w' q' hw' hq' hqm hB) (fun A => le_rfl) A0
    _ = ∑ _A0 ∈ powersetCard wmin (univ : Finset C),
          ∑ i, ∑ j, w i * w' j * (q i + (q' j + qm)) ^ wmin :=
        Finset.sum_congr rfl fun A0 hA0 => by rw [(Finset.mem_powersetCard.mp hA0).2]
    _ = _ := by rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]

/-- Other sector, dirt: modes `(w_i w'_j, q_i + q'_j + q_g)`. -/
theorem dirtON_modes {muA muB : Finset C → ℝ} {qg : ℝ}
    (w q : I → ℝ) (w' q' : J → ℝ) (hw : ∀ i, 0 ≤ w i) (hq : ∀ i, 0 ≤ q i)
    (hw' : ∀ j, 0 ≤ w' j) (hq' : ∀ j, 0 ≤ q' j) (hqg : 0 ≤ qg) (hB0 : ∀ A, 0 ≤ muB A)
    (hA : ∀ A, prime muA A ≤ ∑ i, w i * q i ^ A.card)
    (hB : ∀ A, prime muB A ≤ ∑ j, w' j * q' j ^ A.card) (A : Finset C) :
    dirtON muA muB qg A ≤ ∑ i, ∑ j, w i * w' j * (q i + q' j + qg) ^ A.card := by
  have := mode_union (prime muA) (muYn muB qg) (dirtON muA muB qg) w q w'
    (fun j => q' j + qg) hw hq (muYn_nonneg hB0 hqg) hA (muYn_modes w' q' hw' hq' hqg hB)
    (fun A => le_rfl) A
  simpa only [add_assoc] using this

/-- Weights of the inherited modes, completed by the mode `(1, 0)` (index `none`):
`(w_i y_j, q_i r_j)`, `(π_B w_i, q_i)`, `(π_A y_j, r_j)`. -/
def inhW (piA piB : ℝ) (w : I → ℝ) (y : J → ℝ) : Option ((I × J) ⊕ (I ⊕ J)) → ℝ
  | none => 1
  | some (.inl ij) => w ij.1 * y ij.2
  | some (.inr (.inl i)) => piB * w i
  | some (.inr (.inr j)) => piA * y j

/-- Rates of the inherited modes (completion mode has rate 0). -/
def inhQ (q : I → ℝ) (r : J → ℝ) : Option ((I × J) ⊕ (I ⊕ J)) → ℝ
  | none => 0
  | some (.inl ij) => q ij.1 * r ij.2
  | some (.inr (.inl i)) => q i
  | some (.inr (.inr j)) => r j

lemma inh_sum (piA piB : ℝ) (w q : I → ℝ) (y r : J → ℝ) (m : ℕ) :
    ∑ o, inhW piA piB w y o * inhQ q r o ^ m =
      (0 : ℝ) ^ m + ∑ i, ∑ j, w i * y j * (q i * r j) ^ m + ∑ i, piB * w i * q i ^ m +
        ∑ j, piA * y j * r j ^ m := by
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type, inhW, inhQ,
    one_mul]
  ring

/-- The inherited process: `prime inh A1` is bounded by the inherited modes completed by
`(1, 0)`, for every `A1` (including `∅`). -/
theorem inh_modes {piA piB : ℝ} {muA muB : Finset C → ℝ} {qm : ℝ}
    (w q : I → ℝ) (w' q' : J → ℝ) (hw : ∀ i, 0 ≤ w i) (hq : ∀ i, 0 ≤ q i)
    (hw' : ∀ j, 0 ≤ w' j) (hq' : ∀ j, 0 ≤ q' j) (hqm : 0 ≤ qm)
    (hpA : 0 ≤ piA) (hpB : 0 ≤ piB) (hB0 : ∀ A, 0 ≤ muB A)
    (hA : ∀ A, prime muA A ≤ ∑ i, w i * q i ^ A.card)
    (hB : ∀ A, prime muB A ≤ ∑ j, w' j * q' j ^ A.card) (A1 : Finset C) :
    prime (inhN piA piB muA muB qm) A1 ≤
      ∑ o, inhW piA piB w w' o * inhQ q (fun j => q' j + qm) o ^ A1.card := by
  rw [inh_sum]
  have hr : ∀ j, 0 ≤ q' j + qm := fun j => add_nonneg (hq' j) hqm
  have s1 : 0 ≤ ∑ i, ∑ j, w i * w' j * (q i * (q' j + qm)) ^ A1.card :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hw i) (hw' j)) (pow_nonneg (mul_nonneg (hq i) (hr j)) _)
  have s2 : 0 ≤ ∑ i, piB * w i * q i ^ A1.card :=
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg hpB (hw i)) (pow_nonneg (hq i) _)
  have s3 : 0 ≤ ∑ j, piA * w' j * (q' j + qm) ^ A1.card :=
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg hpA (hw' j)) (pow_nonneg (hr j) _)
  by_cases h0 : A1 = ∅
  · subst h0
    simp only [Finset.card_empty, pow_zero] at s1 s2 s3
    simp only [prime, if_true, Finset.card_empty, pow_zero]
    linarith
  · have hcard : A1.card ≠ 0 := fun h => h0 (Finset.card_eq_zero.mp h)
    simp only [prime, h0, if_false, zero_pow hcard, zero_add]
    have bA : muA A1 ≤ ∑ i, w i * q i ^ A1.card := by
      have := hA A1; simp only [prime, h0, if_false] at this; exact this
    have bY := muYn_modes (mu := muB) w' q' hw' hq' hqm hB A1
    have nA : 0 ≤ ∑ i, w i * q i ^ A1.card :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (pow_nonneg (hq i) _)
    have nY := muYn_nonneg hB0 hqm A1
    have e1 : (∑ i, w i * q i ^ A1.card) * (∑ j, w' j * (q' j + qm) ^ A1.card) =
        ∑ i, ∑ j, w i * w' j * (q i * (q' j + qm)) ^ A1.card := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow]; ring
    have e2 : piB * ∑ i, w i * q i ^ A1.card = ∑ i, piB * w i * q i ^ A1.card := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have e3 : piA * ∑ j, w' j * (q' j + qm) ^ A1.card =
        ∑ j, piA * w' j * (q' j + qm) ^ A1.card := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    unfold inhN
    have p1 : muA A1 * muYn muB qm A1 ≤
        (∑ i, w i * q i ^ A1.card) * (∑ j, w' j * (q' j + qm) ^ A1.card) :=
      mul_le_mul bA bY nY nA
    have p2 : piB * muA A1 ≤ piB * ∑ i, w i * q i ^ A1.card := mul_le_mul_of_nonneg_left bA hpB
    have p3 : piA * muYn muB qm A1 ≤ piA * ∑ j, w' j * (q' j + qm) ^ A1.card :=
      mul_le_mul_of_nonneg_left bY hpA
    linarith

/-- Checked sector, dirt (survivor modes): fresh dirt `(1, q_g)` united with the inherited
modes, i.e. `dirtN(A0) ≤ q_g^{|A0|} + ∑_{i,j} w_i y_j (q_i r_j + q_g)^{|A0|}
+ ∑_i π_B w_i (q_i + q_g)^{|A0|} + ∑_j π_A y_j (r_j + q_g)^{|A0|}`, `y = w'`,
`r_j = q'_j + q_m`. (No renormalization; see REPORT3.) -/
theorem dirtN_modes {piA piB : ℝ} {muA muB : Finset C → ℝ} {qm qg : ℝ}
    (w q : I → ℝ) (w' q' : J → ℝ) (hw : ∀ i, 0 ≤ w i) (hq : ∀ i, 0 ≤ q i)
    (hw' : ∀ j, 0 ≤ w' j) (hq' : ∀ j, 0 ≤ q' j) (hqm : 0 ≤ qm) (hqg : 0 ≤ qg)
    (hpA : 0 ≤ piA) (hpB : 0 ≤ piB) (hB0 : ∀ A, 0 ≤ muB A)
    (hA : ∀ A, prime muA A ≤ ∑ i, w i * q i ^ A.card)
    (hB : ∀ A, prime muB A ≤ ∑ j, w' j * q' j ^ A.card) (A0 : Finset C) :
    dirtN piA piB muA muB qm qg A0 ≤ qg ^ A0.card +
      ∑ i, ∑ j, w i * w' j * (q i * (q' j + qm) + qg) ^ A0.card +
      ∑ i, piB * w i * (q i + qg) ^ A0.card + ∑ j, piA * w' j * (q' j + qm + qg) ^ A0.card := by
  have hr : ∀ j, 0 ≤ q' j + qm := fun j => add_nonneg (hq' j) hqm
  have hW : ∀ o, 0 ≤ inhW piA piB w w' o := by
    rintro (_ | (ij | i | j))
    · exact zero_le_one
    · exact mul_nonneg (hw _) (hw' _)
    · exact mul_nonneg hpB (hw i)
    · exact mul_nonneg hpA (hw' j)
  have hQ : ∀ o, 0 ≤ inhQ q (fun j => q' j + qm) o := by
    rintro (_ | (ij | i | j))
    · exact le_rfl
    · exact mul_nonneg (hq _) (hr _)
    · exact hq i
    · exact hr j
  have := mode_union (prime (inhN piA piB muA muB qm)) (fun A => qg ^ A.card)
    (dirtN piA piB muA muB qm qg) (inhW piA piB w w') (inhQ q fun j => q' j + qm)
    (fun _ : Unit => (1 : ℝ)) (fun _ => qg) hW hQ (fun A => pow_nonneg hqg _)
    (inh_modes w q w' q' hw hq hw' hq' hqm hpA hpB hB0 hA hB)
    (fun A => by simp)
    (fun A => le_of_eq (Finset.sum_congr rfl fun _ _ => mul_comm _ _)) A0
  refine this.trans (le_of_eq ?_)
  simp only [Finset.univ_unique, Finset.sum_singleton, mul_one, Fintype.sum_option,
    Fintype.sum_sum_type, Fintype.sum_prod_type, inhW, inhQ, one_mul, zero_add, add_assoc]

/-- The delivered survivor moment of one check: the mode bound divided by `1 - ρ`. -/
theorem delivered_dirt_modes {piA piB : ℝ} {muA muB : Finset C → ℝ} {qm qg rho : ℝ}
    (hrho : rho < 1)
    (w q : I → ℝ) (w' q' : J → ℝ) (hw : ∀ i, 0 ≤ w i) (hq : ∀ i, 0 ≤ q i)
    (hw' : ∀ j, 0 ≤ w' j) (hq' : ∀ j, 0 ≤ q' j) (hqm : 0 ≤ qm) (hqg : 0 ≤ qg)
    (hpA : 0 ≤ piA) (hpB : 0 ≤ piB) (hB0 : ∀ A, 0 ≤ muB A)
    (hA : ∀ A, prime muA A ≤ ∑ i, w i * q i ^ A.card)
    (hB : ∀ A, prime muB A ≤ ∑ j, w' j * q' j ^ A.card) (A0 : Finset C) :
    dirtN piA piB muA muB qm qg A0 / (1 - rho) ≤ (qg ^ A0.card +
      ∑ i, ∑ j, w i * w' j * (q i * (q' j + qm) + qg) ^ A0.card +
      ∑ i, piB * w i * (q i + qg) ^ A0.card +
      ∑ j, piA * w' j * (q' j + qm + qg) ^ A0.card) / (1 - rho) :=
  div_le_div_of_nonneg_right
    (dirtN_modes w q w' q' hw hq hw' hq' hqm hqg hpA hpB hB0 hA hB A0) (by linarith)

/-- Rejection: `ρ ≤ ν_A + ν_B + ρ_step` with `ν_X = π_X + n ∑_k w_k q_k`, `n = |C|`. -/
theorem rhoN_modes [Fintype C] {piA piB rhoStep : ℝ} {muA muB : Finset C → ℝ}
    (w q : I → ℝ) (w' q' : J → ℝ)
    (hA : ∀ A, prime muA A ≤ ∑ i, w i * q i ^ A.card)
    (hB : ∀ A, prime muB A ≤ ∑ j, w' j * q' j ^ A.card) :
    rhoN piA piB muA muB rhoStep ≤ piA + piB + (Fintype.card C : ℝ) * ∑ i, w i * q i +
      (Fintype.card C : ℝ) * ∑ j, w' j * q' j + rhoStep := by
  have h1 : ∑ c, muA {c} ≤ (Fintype.card C : ℝ) * ∑ i, w i * q i := by
    calc ∑ c, muA {c} ≤ ∑ _c : C, ∑ i, w i * q i := Finset.sum_le_sum fun c _ => by
          have := hA {c}
          simpa [prime] using this
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : ∑ c, muB {c} ≤ (Fintype.card C : ℝ) * ∑ j, w' j * q' j := by
    calc ∑ c, muB {c} ≤ ∑ _c : C, ∑ j, w' j * q' j := Finset.sum_le_sum fun c _ => by
          have := hB {c}
          simpa [prime] using this
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold rhoN
  linarith

end Stage3

#print axioms Stage3.muYn_modes
#print axioms Stage3.junkN_modes
#print axioms Stage3.dirtON_modes
#print axioms Stage3.inh_modes
#print axioms Stage3.dirtN_modes
#print axioms Stage3.delivered_dirt_modes
#print axioms Stage3.rhoN_modes

end FTQC
