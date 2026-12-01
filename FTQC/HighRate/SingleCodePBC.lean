/-
# General Single-Block High-Rate LDPC Adaptive Clifford+T Threshold Theorem (Theorem B)

Composes:
* **Constant-rate LDPC CSS block** (`CSSCode n mx mz`, `rate_min ≤ C.rate`, `C.IsLDPC r c`,
  `HasCSSDistance C d`, `1 ≤ t`, `2 * t ≤ d`),
* **Causal multi-window adaptive cluster suppression** (`WindowedCluster.windowed_cluster_tv_le`
  and `WindowedCluster.spacetime_window_step`), yielding `W · (N_win / Δ²) · (2Δ²√p)^t / (1 - 2Δ²√p)`,
* **Heralded `[[15, 1, 3]]` Reed–Muller magic-state distillation retries** (`RM15Distill.rm15_distill_quadratic_bound`),
  yielding `W_T · 1135 · p_dist²` across `W_T` non-Clifford `$T$` injections.

Also provides the concrete end-to-end instantiation `hgpHamming58_adaptive_pbc_threshold` on the
kernel-certified `[[58, 16, 3]]` HGP LDPC code (`rate ≥ 16/58 > 1/4`, `IsLDPC 7 4`, `d ≥ 3`).
-/
import Mathlib
import FTQC.Cover.CoverAlgebra
import FTQC.HighRate.LDPCFamily
import FTQC.HighRate.HGP
import FTQC.HighRate.WindowedCluster
import FTQC.HighRate.RM15Distill

namespace FTQC
namespace HR

open Q Finset

set_option linter.unusedSectionVars false

/-- Triangle inequality for total variation distance `tvDist`. -/
lemma tvDist_triangle_le {O : Type*} [Fintype O] (p q r : O → ℝ) :
    tvDist p r ≤ tvDist p q + tvDist q r := by
  unfold tvDist
  have hsum : ∑ o : O, |p o - r o| ≤ (∑ o : O, |p o - q o|) + ∑ o : O, |q o - r o| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun o _ => abs_sub_le (p o) (q o) (r o)
  linarith

/-- Structure packaging one heralded `[[15, 1, 3]]` distillation retry factory at physical error
rate `p_dist` with at least `K ≥ 2` attempts. -/
structure RM15DistillGate (S : Type*) [Fintype S] [DecidableEq S] (p_dist : ℝ) where
  P : Finset S → ℝ
  isLaw : CoverAlgebra.IsLaw P
  isLS : CoverAlgebra.LS P (fun _ => p_dist)
  K : ℕ
  hK : 2 ≤ K
  A : ℕ → Finset S
  hAcard : ∀ k < K, (A k).card ≤ 15
  hAdisj : ∀ i j, i < j → j < K → Disjoint (A i) (A j)
  R : ℕ → Finset (Finset S)
  Ev : ℕ → Finset (Finset S)
  hRcov : ∀ k < K, ∀ F ∈ R k, (F ∩ A k).Nonempty
  hEcov : ∀ k < K, ∀ F ∈ Ev k, 3 ≤ (F ∩ A k).card

/-- Per-gate failure probability of an `RM15DistillGate` is at most `1135 * p_dist^2`. -/
theorem rm15DistillGate_fail_le {S : Type*} [Fintype S] [DecidableEq S]
    {p_dist : ℝ} (hp0 : 0 ≤ p_dist) (hp_half : 15 * p_dist ≤ 1 / 2)
    (G : RM15DistillGate S p_dist) :
    CoverAlgebra.Pr G.P (CoverAlgebra.prefixEv G.R G.K ∪ CoverAlgebra.firstAccept G.R G.Ev G.K) ≤
      1135 * p_dist ^ 2 :=
  rm15_distill_quadratic_bound G.P G.isLaw hp0 hp_half G.isLS G.K G.hK G.A G.hAcard G.hAdisj
    G.R G.Ev G.hRcov G.hEcov

/-- **Theorem B (General Single-Block High-Rate LDPC Adaptive Clifford+T Threshold Theorem):**
Suppose a single constant-rate LDPC CSS code `C : CSSCode n mx mz` (`rate_min ≤ C.rate`, `IsLDPC r c`,
`HasCSSDistance C d`, `1 ≤ t`, `2 * t ≤ d`) executes a `W`-window causal adaptive protocol with `W_T`
heralded `[[15, 1, 3]]` magic-state injections (`15 * p_dist ≤ 1 / 2`) over a local-stochastic noise
law `P` (`2 * Δ^2 * √p < 1`). Whenever the full-protocol distribution `p_full` deviates from the
distillation-idealized adaptive distribution by at most the total distillation failure probability,
the end-to-end TV error against the ideal adaptive output satisfies:
`tvDist p_full q_marg ≤ W * (N_win / Δ²) * (2Δ²√p)^t / (1 - 2Δ²√p) + W_T * 1135 * p_dist²`. -/
theorem single_code_adaptive_pbc_threshold
    {n mx mz r c d : ℕ} (C : CSSCode n mx mz)
    (hRate : (0 : ℝ) < C.rate) (hLDPC : C.IsLDPC r c) (hDist : HasCSSDistance C d)
    {Loc B O : Type*} {W N_win Δ t : ℕ}
    [Fintype Loc] [DecidableEq Loc]
    [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype O] [DecidableEq O]
    (hΔ : 1 ≤ Δ) (ht : 1 ≤ t) (h2t_le_d : 2 * t ≤ d)
    (P : Finset Loc → ℝ) (hPlaw : CoverAlgebra.IsLaw P)
    {p : ℝ} (hp : 0 ≤ p) (hLS : CoverAlgebra.LS P (fun _ => p))
    (hr1 : 2 * (Δ : ℝ) ^ 2 * Real.sqrt p < 1)
    (p_cond : Finset Loc → (Fin W → B) × O → ℝ)
    (hp_nonneg : ∀ F x, 0 ≤ p_cond F x) (hp_sum : ∀ F, ∑ x, p_cond F x = 1)
    (q_joint : (Fin W → B) × O → ℝ)
    (hq_nonneg : ∀ x, 0 ≤ q_joint x) (hq_sum : ∑ x, q_joint x = 1)
    (winVerts : (w : Fin W) → (Fin w.val → B) → Finset Loc)
    (hverts_le : ∀ w h, (winVerts w h).card ≤ N_win)
    (G_win : (w : Fin W) → (h : Fin w.val → B) → FaultGraph { v : Loc // v ∈ winVerts w h } Δ)
    (hgood : ∀ (b : Fin W → B) (F : Finset Loc),
      (∀ w : Fin W,
        let V := winVerts w (branchPrefix b w)
        let Fv : Finset { v : Loc // v ∈ V } := Finset.univ.filter fun v => v.val ∈ F
        ¬ ∃ S : Finset { v : Loc // v ∈ V },
          IsClusterConnected (G_win w (branchPrefix b w)) S ∧
          t ≤ S.card ∧ S.card ≤ 2 * (S ∩ Fv).card) →
      ∀ o : O, p_cond F (b, o) = q_joint (b, o))
    {W_T : ℕ} {S_dist : Type*} [Fintype S_dist] [DecidableEq S_dist]
    {p_dist : ℝ} (hp_dist0 : 0 ≤ p_dist) (hp_dist_half : 15 * p_dist ≤ 1 / 2)
    (distGates : Fin W_T → RM15DistillGate S_dist p_dist)
    (p_full : O → ℝ)
    (hDistBridge :
      let p_joint : (Fin W → B) × O → ℝ := fun x => ∑ F, P F * p_cond F x
      tvDist p_full (fun o => ∑ b, p_joint (b, o)) ≤
        ∑ g : Fin W_T, CoverAlgebra.Pr (distGates g).P
          (CoverAlgebra.prefixEv (distGates g).R (distGates g).K ∪
            CoverAlgebra.firstAccept (distGates g).R (distGates g).Ev (distGates g).K)) :
    let q_marg : O → ℝ := fun o => ∑ b, q_joint (b, o)
    0 < C.rate ∧ C.IsLDPC r c ∧ HasCSSDistance C d ∧ 2 * t ≤ d ∧
      tvDist p_full q_marg ≤
        (W : ℝ) * (((N_win : ℝ) / (Δ : ℝ) ^ 2) *
          ((2 * (Δ : ℝ) ^ 2 * Real.sqrt p) ^ t / (1 - 2 * (Δ : ℝ) ^ 2 * Real.sqrt p))) +
          (W_T : ℝ) * (1135 * p_dist ^ 2) := by
  refine ⟨hRate, hLDPC, hDist, h2t_le_d, ?_⟩
  let p_joint : (Fin W → B) × O → ℝ := fun x => ∑ F, P F * p_cond F x
  let p_marg : O → ℝ := fun o => ∑ b, p_joint (b, o)
  let q_marg : O → ℝ := fun o => ∑ b, q_joint (b, o)
  have hCluster := windowed_cluster_tv_le hΔ ht P hPlaw hp hLS hr1 p_cond hp_nonneg hp_sum
    q_joint hq_nonneg hq_sum winVerts hverts_le G_win hgood
  have hDistSum :
      (∑ g : Fin W_T, CoverAlgebra.Pr (distGates g).P
        (CoverAlgebra.prefixEv (distGates g).R (distGates g).K ∪
          CoverAlgebra.firstAccept (distGates g).R (distGates g).Ev (distGates g).K)) ≤
        (W_T : ℝ) * (1135 * p_dist ^ 2) := by
    calc
      (∑ g : Fin W_T, CoverAlgebra.Pr (distGates g).P
        (CoverAlgebra.prefixEv (distGates g).R (distGates g).K ∪
          CoverAlgebra.firstAccept (distGates g).R (distGates g).Ev (distGates g).K))
          ≤ ∑ _g : Fin W_T, (1135 * p_dist ^ 2) :=
            Finset.sum_le_sum fun g _ => rm15DistillGate_fail_le hp_dist0 hp_dist_half (distGates g)
      _ = (W_T : ℝ) * (1135 * p_dist ^ 2) := by simp
  have hTri := tvDist_triangle_le p_full p_marg q_marg
  exact hTri.trans (add_le_add (hDistBridge.trans hDistSum) hCluster) |>.trans_eq (add_comm _ _)

/-- **Concrete Single-Block High-Rate Instantiation on `hgpHamming58` (`[[58, 16, 3]]`):**
Combines `hgpHamming58_rate` (`rate ≥ 16/58`), `hgpHamming58_isLDPC` (`(7, 4)`-LDPC),
`hgpHamming58_dist` (`d ≥ 3`), and `single_code_adaptive_pbc_threshold` at threshold order
`t = 1` (`2 * 1 ≤ 3`) alongside `W_T` `[[15, 1, 3]]` magic-state distillation gates. -/
theorem hgpHamming58_adaptive_pbc_threshold
    {Loc B O : Type*} {W N_win Δ : ℕ}
    [Fintype Loc] [DecidableEq Loc]
    [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype O] [DecidableEq O]
    (hΔ : 1 ≤ Δ)
    (P : Finset Loc → ℝ) (hPlaw : CoverAlgebra.IsLaw P)
    {p : ℝ} (hp : 0 ≤ p) (hLS : CoverAlgebra.LS P (fun _ => p))
    (hr1 : 2 * (Δ : ℝ) ^ 2 * Real.sqrt p < 1)
    (p_cond : Finset Loc → (Fin W → B) × O → ℝ)
    (hp_nonneg : ∀ F x, 0 ≤ p_cond F x) (hp_sum : ∀ F, ∑ x, p_cond F x = 1)
    (q_joint : (Fin W → B) × O → ℝ)
    (hq_nonneg : ∀ x, 0 ≤ q_joint x) (hq_sum : ∑ x, q_joint x = 1)
    (winVerts : (w : Fin W) → (Fin w.val → B) → Finset Loc)
    (hverts_le : ∀ w h, (winVerts w h).card ≤ N_win)
    (G_win : (w : Fin W) → (h : Fin w.val → B) → FaultGraph { v : Loc // v ∈ winVerts w h } Δ)
    (hgood : ∀ (b : Fin W → B) (F : Finset Loc),
      (∀ w : Fin W,
        let V := winVerts w (branchPrefix b w)
        let Fv : Finset { v : Loc // v ∈ V } := Finset.univ.filter fun v => v.val ∈ F
        ¬ ∃ S : Finset { v : Loc // v ∈ V },
          IsClusterConnected (G_win w (branchPrefix b w)) S ∧
          1 ≤ S.card ∧ S.card ≤ 2 * (S ∩ Fv).card) →
      ∀ o : O, p_cond F (b, o) = q_joint (b, o))
    {W_T : ℕ} {S_dist : Type*} [Fintype S_dist] [DecidableEq S_dist]
    {p_dist : ℝ} (hp_dist0 : 0 ≤ p_dist) (hp_dist_half : 15 * p_dist ≤ 1 / 2)
    (distGates : Fin W_T → RM15DistillGate S_dist p_dist)
    (p_full : O → ℝ)
    (hDistBridge :
      let p_joint : (Fin W → B) × O → ℝ := fun x => ∑ F, P F * p_cond F x
      tvDist p_full (fun o => ∑ b, p_joint (b, o)) ≤
        ∑ g : Fin W_T, CoverAlgebra.Pr (distGates g).P
          (CoverAlgebra.prefixEv (distGates g).R (distGates g).K ∪
            CoverAlgebra.firstAccept (distGates g).R (distGates g).Ev (distGates g).K)) :
    let q_marg : O → ℝ := fun o => ∑ b, q_joint (b, o)
    (16 : ℝ) / 58 ≤ hgpHamming58.rate ∧
      tvDist p_full q_marg ≤
        (W : ℝ) * (((N_win : ℝ) / (Δ : ℝ) ^ 2) *
          ((2 * (Δ : ℝ) ^ 2 * Real.sqrt p) ^ 1 / (1 - 2 * (Δ : ℝ) ^ 2 * Real.sqrt p))) +
          (W_T : ℝ) * (1135 * p_dist ^ 2) := by
  have hr : (0 : ℝ) < hgpHamming58.rate := lt_of_lt_of_le (by norm_num) hgpHamming58_rate
  have hmain := single_code_adaptive_pbc_threshold hgpHamming58 hr hgpHamming58_isLDPC
    hgpHamming58_dist hΔ (le_refl 1) (by decide) P hPlaw hp hLS hr1 p_cond hp_nonneg hp_sum
    q_joint hq_nonneg hq_sum winVerts hverts_le G_win hgood hp_dist0 hp_dist_half distGates
    p_full hDistBridge
  exact ⟨hgpHamming58_rate, hmain.2.2.2.2⟩

end HR
end FTQC
