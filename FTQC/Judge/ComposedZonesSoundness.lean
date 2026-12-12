/-
# Soundness of `composed-zones` and `E1`–`E3` FTQL Judge Bounds (`E4`)

Formalizes the judge's core composition and retry-soundness invariants on top of
`FTQC.Cover.CoverAlgebra` (local-stochastic noise law `LS P w` and cover bounds `L1`–`L3`):

1. `composed_zones_union_soundness`: finite union bound across zones, bridges, factories,
   and retry tails under `LS P w`, including `min 1 (∑ eps)` when `IsLaw P`.
2. `window_floor_monotonicity` (`S1` / `P-FTQL-1`): certificate-derived window duration floors
   guarantee `D* ≤ D_ticks` and `Q* * D* ≤ Q_peak * D_ticks`.
3. `knill_endpoint_closed_partition_soundness` (`S3` / `P-FTQL-3`): per-block active/memory/barrier
   epoch containment bounds zone failure probability by the sum of epoch & barrier bounds.
4. `placed_factory_stage2_bayes_soundness` (`E3` / `P-FTQL-4`): Stage-2+ Bayesian conditional
   error upper bound `num / den ∈ [0, 1]` and monotonicity w.r.t. good/bad accept bounds.
5. `placed_factory_retry_exhaustion_soundness` (`E3` / `P-FTQL-4`): fault-aware retry
   exhaustion bound `≤ n_del * (1 - p_acc_eff)^R` over disjoint attempt fault supports.
6. `placed_factory_T1_exact` (`P-FTQL-4` `T1`): exact `ℚ` check of the Stage-1 + Stage-2 test instance.
-/
import Mathlib
import FTQC.Cover.CoverAlgebra

namespace FTQC

open Finset

namespace JudgeSoundness

open CoverAlgebra

section UnionAndPartition

variable {S : Type*} [DecidableEq S] [Fintype S]

omit [Fintype S] in
private lemma covered_biUnion {ι : Type*} [DecidableEq ι] (I : Finset ι)
    {Ev GG : ι → Finset (Finset S)} (h : ∀ i ∈ I, Covered (Ev i) (GG i)) :
    Covered (I.biUnion Ev) (I.biUnion GG) := by
  intro F hF
  obtain ⟨i, hi, hFi⟩ := Finset.mem_biUnion.mp hF
  obtain ⟨G, hGi, hGF⟩ := h i hi F hFi
  exact ⟨G, Finset.mem_biUnion.mpr ⟨i, hi, hGi⟩, hGF⟩

omit [Fintype S] in
private lemma weight_biUnion_le {w : S → ℝ} (hw : ∀ s, 0 ≤ w s)
    {ι : Type*} [DecidableEq ι] (I : Finset ι) (GG : ι → Finset (Finset S)) :
    weight w (I.biUnion GG) ≤ ∑ i ∈ I, weight w (GG i) := by
  induction I using Finset.induction_on with
  | empty => simp [weight]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    calc weight w (GG a ∪ s.biUnion GG)
        ≤ weight w (GG a) + weight w (s.biUnion GG) := L2_weight_union hw _ _
      _ ≤ weight w (GG a) + ∑ i ∈ s, weight w (GG i) := add_le_add le_rfl ih

/-- **Theorem (`composed_zones_union_soundness`).** Under a nonnegative local-stochastic noise
law (`P ≥ 0`, `LS P w`), any finite family of events `Ev i` (`i ∈ I`) individually covered inside
`GG i` with `weight w (GG i) ≤ eps i` satisfies `Pr[⋃_{i ∈ I} Ev i] ≤ ∑_{i ∈ I} eps i`; if
further `IsLaw P` (`∑_F P F = 1`), then `Pr[⋃_{i ∈ I} Ev i] ≤ min 1 (∑_{i ∈ I} eps i)`. -/
theorem composed_zones_union_soundness {P : Finset S → ℝ} {w : S → ℝ}
    (hP : ∀ F, 0 ≤ P F) (hLS : LS P w) (hw : ∀ s, 0 ≤ w s)
    {ι : Type*} [DecidableEq ι] (I : Finset ι)
    {Ev GG : ι → Finset (Finset S)} {eps : ι → ℝ}
    (hc : ∀ i ∈ I, Covered (Ev i) (GG i))
    (heps : ∀ i ∈ I, weight w (GG i) ≤ eps i) :
    Pr P (I.biUnion Ev) ≤ ∑ i ∈ I, eps i := by
  calc Pr P (I.biUnion Ev)
      ≤ weight w (I.biUnion GG) := L1_cover_bound hP hLS (covered_biUnion I hc)
    _ ≤ ∑ i ∈ I, weight w (GG i) := weight_biUnion_le hw I GG
    _ ≤ ∑ i ∈ I, eps i := Finset.sum_le_sum (fun i hi => heps i hi)

theorem composed_zones_union_soundness_clamped {P : Finset S → ℝ} {w : S → ℝ}
    (hLaw : IsLaw P) (hLS : LS P w) (hw : ∀ s, 0 ≤ w s)
    {ι : Type*} [DecidableEq ι] (I : Finset ι)
    {Ev GG : ι → Finset (Finset S)} {eps : ι → ℝ}
    (hc : ∀ i ∈ I, Covered (Ev i) (GG i))
    (heps : ∀ i ∈ I, weight w (GG i) ≤ eps i) :
    Pr P (I.biUnion Ev) ≤ min 1 (∑ i ∈ I, eps i) := by
  refine le_min ?_ (composed_zones_union_soundness hLaw.nonneg hLS hw I hc heps)
  calc Pr P (I.biUnion Ev) = ∑ F ∈ I.biUnion Ev, P F := rfl
    _ ≤ ∑ F : Finset S, P F :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hLaw.nonneg _)
    _ = 1 := hLaw.sum_one

/-- **Theorem (`knill_endpoint_closed_partition_soundness`, `S3` / `P-FTQL-3`).**
If a zone's fault event `Z` is contained in the union over blocks `B` of per-block active window
events `E_act` and barrier-closed memory epoch events `E_mem`, plus placed Knill barrier events
`E_bar` over barriers `K`, then `Pr[Z]` is bounded by the sum of their individual oracle bounds. -/
theorem knill_endpoint_closed_partition_soundness {P : Finset S → ℝ} {w : S → ℝ}
    (hP : ∀ F, 0 ≤ P F) (hLS : LS P w) (hw : ∀ s, 0 ≤ w s)
    {β κ : Type*} [DecidableEq β] [DecidableEq κ]
    (B : Finset β) (K : Finset κ) (Z : Finset (Finset S))
    (E_act E_mem : β → Finset (Finset S)) (E_bar : κ → Finset (Finset S))
    (GG_act GG_mem : β → Finset (Finset S)) (GG_bar : κ → Finset (Finset S))
    (eps_act eps_mem : β → ℝ) (eps_bar : κ → ℝ)
    (hsub : Z ⊆ (B.biUnion E_act) ∪ (B.biUnion E_mem) ∪ (K.biUnion E_bar))
    (hc_act : ∀ b ∈ B, Covered (E_act b) (GG_act b))
    (hc_mem : ∀ b ∈ B, Covered (E_mem b) (GG_mem b))
    (hc_bar : ∀ k ∈ K, Covered (E_bar k) (GG_bar k))
    (hw_act : ∀ b ∈ B, weight w (GG_act b) ≤ eps_act b)
    (hw_mem : ∀ b ∈ B, weight w (GG_mem b) ≤ eps_mem b)
    (hw_bar : ∀ k ∈ K, weight w (GG_bar k) ≤ eps_bar k) :
    Pr P Z ≤ (∑ b ∈ B, eps_act b) + (∑ b ∈ B, eps_mem b) + (∑ k ∈ K, eps_bar k) := by
  have hZ : Pr P Z ≤ Pr P ((B.biUnion E_act) ∪ (B.biUnion E_mem) ∪ (K.biUnion E_bar)) := by
    unfold Pr
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hP _)
  have hcov :
      Covered ((B.biUnion E_act) ∪ (B.biUnion E_mem) ∪ (K.biUnion E_bar))
        ((B.biUnion GG_act) ∪ (B.biUnion GG_mem) ∪ (K.biUnion GG_bar)) :=
    L2_cover_union (L2_cover_union (covered_biUnion B hc_act) (covered_biUnion B hc_mem))
      (covered_biUnion K hc_bar)
  calc Pr P Z
      ≤ Pr P ((B.biUnion E_act) ∪ (B.biUnion E_mem) ∪ (K.biUnion E_bar)) := hZ
    _ ≤ weight w ((B.biUnion GG_act) ∪ (B.biUnion GG_mem) ∪ (K.biUnion GG_bar)) :=
        L1_cover_bound hP hLS hcov
    _ ≤ weight w ((B.biUnion GG_act) ∪ (B.biUnion GG_mem)) + weight w (K.biUnion GG_bar) :=
        L2_weight_union hw _ _
    _ ≤ (weight w (B.biUnion GG_act) + weight w (B.biUnion GG_mem)) + weight w (K.biUnion GG_bar) :=
        add_le_add (L2_weight_union hw _ _) le_rfl
    _ ≤ (∑ b ∈ B, weight w (GG_act b)) + (∑ b ∈ B, weight w (GG_mem b)) + (∑ k ∈ K, weight w (GG_bar k)) :=
        add_le_add (add_le_add (weight_biUnion_le hw B GG_act) (weight_biUnion_le hw B GG_mem))
          (weight_biUnion_le hw K GG_bar)
    _ ≤ (∑ b ∈ B, eps_act b) + (∑ b ∈ B, eps_mem b) + (∑ k ∈ K, eps_bar k) :=
        add_le_add
          (add_le_add (Finset.sum_le_sum (fun b hb => hw_act b hb))
            (Finset.sum_le_sum (fun b hb => hw_mem b hb)))
          (Finset.sum_le_sum (fun k hk => hw_bar k hk))

/-- **Theorem (`placed_factory_retry_exhaustion_soundness`, `E3` / `P-FTQL-4`).**
For `n_del` deliveries each retried up to `R` attempts whose fault supports `A i k` are
pairwise disjoint across `k < R` and whose rejection events `Rej i k` are covered with weight
`≤ 1 - p_acc_eff`, the probability that any delivery exhausts all `R` attempts is at most
`n_del * (1 - p_acc_eff)^R`. -/
theorem placed_factory_retry_exhaustion_soundness {P : Finset S → ℝ} {w : S → ℝ}
    (hP : ∀ F, 0 ≤ P F) (hLS : LS P w) (hw : ∀ s, 0 ≤ w s)
    (n_del R : ℕ) (Rej : Fin n_del → ℕ → Finset (Finset S))
    (RR : Fin n_del → ℕ → Finset (Finset S)) (A : Fin n_del → ℕ → Finset S)
    {p_acc_eff : ℝ} (_hp0 : 0 ≤ 1 - p_acc_eff)
    (hRc : ∀ i k, k < R → Covered (Rej i k) (RR i k))
    (hRsub : ∀ i k, k < R → ∀ G ∈ RR i k, G ⊆ A i k)
    (hdis : ∀ i a b, a < b → b < R → Disjoint (A i a) (A i b))
    (hRw : ∀ i k, k < R → weight w (RR i k) ≤ 1 - p_acc_eff) :
    Pr P (Finset.univ.biUnion fun i => prefixEv (Rej i) R) ≤ (n_del : ℝ) * (1 - p_acc_eff) ^ R := by
  have hsingle : ∀ i ∈ (Finset.univ : Finset (Fin n_del)),
      weight w (prefixFam (RR i) R) ≤ (1 - p_acc_eff) ^ R := by
    intro i _
    rw [weight_prefixFam R (fun k hk => hRsub i k hk) (fun a b hab hb => hdis i a b hab hb)]
    calc ∏ k ∈ Finset.range R, weight w (RR i k)
        ≤ ∏ _k ∈ Finset.range R, (1 - p_acc_eff) :=
          Finset.prod_le_prod (fun k _ => weight_nonneg hw _)
            (fun k hk => hRw i k (Finset.mem_range.mp hk))
      _ = (1 - p_acc_eff) ^ R := by simp
  have hsum :=
    composed_zones_union_soundness hP hLS hw (Finset.univ : Finset (Fin n_del))
      (Ev := fun i => prefixEv (Rej i) R) (GG := fun i => prefixFam (RR i) R)
      (eps := fun _ => (1 - p_acc_eff) ^ R)
      (fun i _ => prefix_covered R (fun k hk => hRc i k hk)) hsingle
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum

end UnionAndPartition

section ScheduleAndBayes

/-- **Theorem (`window_floor_monotonicity`, `S1` / `P-FTQL-1`).**
Enforcing certificate-derived window duration floors `ell i ≤ wt i` on every window ensures
critical-path schedule duration and spacetime volume cannot drop below `(Q*, D*)`. -/
theorem window_floor_monotonicity {m : ℕ} (wt ell : Fin m → ℕ)
    (paths : Finset (List (Fin m))) (p_crit : List (Fin m)) (hp : p_crit ∈ paths)
    (prep tail cp_wt Q_star D_star Q_peak D_ticks : ℕ)
    (hwt : ∀ i, ell i ≤ wt i)
    (hcp_wt : ∀ q ∈ paths, (q.map wt).sum ≤ cp_wt)
    (hDstar : D_star ≤ (p_crit.map ell).sum + prep + tail)
    (hDticks : cp_wt + prep + tail ≤ D_ticks)
    (hQ : Q_star ≤ Q_peak) :
    D_star ≤ D_ticks ∧ Q_star * D_star ≤ Q_peak * D_ticks := by
  have hlist : ∀ l : List (Fin m), (l.map ell).sum ≤ (l.map wt).sum := fun l => by
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (hwt a) ih
  have hpath : (p_crit.map ell).sum ≤ (p_crit.map wt).sum := hlist p_crit
  have hD : D_star ≤ D_ticks := by
    calc D_star ≤ (p_crit.map ell).sum + prep + tail := hDstar
      _ ≤ (p_crit.map wt).sum + prep + tail := by omega
      _ ≤ cp_wt + prep + tail := by have := hcp_wt p_crit hp; omega
      _ ≤ D_ticks := hDticks
  exact ⟨hD, Nat.mul_le_mul hQ hD⟩

/-- **Theorem (`placed_factory_stage2_bayes_soundness`, `E3` / `P-FTQL-4`).**
For any downstream Stage-2+ factory with pre-error bound `0 ≤ eps_pre ≤ 1`, Clifford failure bound
`0 ≤ eps_cliff ≤ 1`, noiseless conditional infidelity `0 ≤ eps_dist ≤ 1`, and noiseless acceptance
`0 < p_acc ≤ 1`:
1. The Bayes conditional bound `num / den` satisfies `0 ≤ num / den ≤ 1`.
2. Any true conditional error `p_bad / (p_good + p_bad)` with `0 ≤ p_bad ≤ num` and
   `g_min ≤ p_good` (where `g_min = (1 - eps_pre)*(1 - eps_cliff)*p_acc*(1 - eps_dist) = den - num`)
   is bounded above by `num / den`. -/
theorem placed_factory_stage2_bayes_soundness
    {eps_pre eps_cliff eps_dist p_acc p_bad p_good : ℝ}
    (hpre0 : 0 ≤ eps_pre) (hpre1 : eps_pre ≤ 1)
    (hcl0 : 0 ≤ eps_cliff) (hcl1 : eps_cliff ≤ 1)
    (hdist0 : 0 ≤ eps_dist) (hdist1 : eps_dist ≤ 1)
    (hacc0 : 0 ≤ p_acc) (hacc1 : p_acc ≤ 1)
    (hden_pos : 0 < eps_pre + (1 - eps_pre) * ((1 - eps_cliff) * p_acc + eps_cliff))
    (hb0 : 0 ≤ p_bad)
    (hb_ub : p_bad ≤ eps_pre + (1 - eps_pre) * ((1 - eps_cliff) * p_acc * eps_dist + eps_cliff))
    (hg_lb : (1 - eps_pre) * (1 - eps_cliff) * p_acc * (1 - eps_dist) ≤ p_good)
    (htot_pos : 0 < p_good + p_bad) :
    let num := eps_pre + (1 - eps_pre) * ((1 - eps_cliff) * p_acc * eps_dist + eps_cliff)
    let den := eps_pre + (1 - eps_pre) * ((1 - eps_cliff) * p_acc + eps_cliff)
    0 ≤ num / den ∧ num / den ≤ 1 ∧ p_bad / (p_good + p_bad) ≤ num / den := by
  intro num den
  have h1pre : 0 ≤ 1 - eps_pre := by linarith
  have h1cl : 0 ≤ 1 - eps_cliff := by linarith
  have h1dist : 0 ≤ 1 - eps_dist := by linarith
  have hgmin0 : 0 ≤ (1 - eps_pre) * (1 - eps_cliff) * p_acc * (1 - eps_dist) := by positivity
  have hnum0 : 0 ≤ num := by positivity
  have hden_eq : den = (1 - eps_pre) * (1 - eps_cliff) * p_acc * (1 - eps_dist) + num := by
    dsimp [num, den]; ring
  have hnum_le : num ≤ den := by linarith
  have hdiv0 : 0 ≤ num / den := div_nonneg hnum0 hden_pos.le
  have hdiv1 : num / den ≤ 1 := (div_le_one hden_pos).mpr hnum_le
  have hden_unfold :
      eps_pre + (1 - eps_pre) * ((1 - eps_cliff) * p_acc + eps_cliff) =
        (1 - eps_pre) * (1 - eps_cliff) * p_acc * (1 - eps_dist) + num := by
    dsimp [num]; ring
  have hmono : p_bad / (p_good + p_bad) ≤ num / den := by
    rw [div_le_div_iff₀ htot_pos hden_pos]
    rw [hden_unfold]
    have hmul : p_bad * ((1 - eps_pre) * (1 - eps_cliff) * p_acc * (1 - eps_dist)) ≤ num * p_good := by
      calc p_bad * ((1 - eps_pre) * (1 - eps_cliff) * p_acc * (1 - eps_dist))
          ≤ num * ((1 - eps_pre) * (1 - eps_cliff) * p_acc * (1 - eps_dist)) :=
            mul_le_mul_of_nonneg_right hb_ub hgmin0
        _ ≤ num * p_good := mul_le_mul_of_nonneg_left hg_lb hnum0
    linarith
  exact ⟨hdiv0, hdiv1, hmono⟩

/-- **Theorem (`placed_factory_T1_exact`, `P-FTQL-4` `T1`).**
Exact rational verification over `ℚ` of every numerical bound in test instance `T1`. -/
theorem placed_factory_T1_exact :
    let eps_pre : ℚ := 2 * ((1 : ℚ) / 10000 + 1 / 200000 + 1 / 50000)
    let eps_dist_2 : ℚ := 1 / 100000
    let eps_S2_cliff : ℚ := 1 / 10000
    let p_acc_2 : ℚ := 1 / 2
    let p_acc_1_eff : ℚ := 9 / 10
    let bayes_num : ℚ := eps_pre + (1 - eps_pre) * ((1 - eps_S2_cliff) * p_acc_2 * eps_dist_2 + eps_S2_cliff)
    let bayes_den : ℚ := eps_pre + (1 - eps_pre) * ((1 - eps_S2_cliff) * p_acc_2 + eps_S2_cliff)
    let p_acc_2_eff : ℚ := (1 - eps_pre) * (1 - eps_S2_cliff) * p_acc_2
    eps_pre = 1 / 4000 ∧
    bayes_num / bayes_den = 2839786001 / 4001399900000 ∧
    (8 : ℚ) * (1 - p_acc_1_eff) ^ 3 = 1 / 125 ∧
    p_acc_2_eff = 39986001 / 80000000 ∧
    (1 - p_acc_2_eff) ^ 4 =
      2563585625770193931745015944001 / 40960000000000000000000000000000 := by
  norm_num

end ScheduleAndBayes

end JudgeSoundness

end FTQC
