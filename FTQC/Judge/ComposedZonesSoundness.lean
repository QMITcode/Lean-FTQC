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


/-- **Theorem (`knill_endpoint_closed_partition_multi_epoch_soundness`, `S3` / `P-FTQL-3'`).**
Generalizes `knill_endpoint_closed_partition_soundness` to multi-epoch active windows
`A_idx b` (each covered by `n_act b a` unit events `E_act b a u`) and barrier-closed memory
epochs `E_idx b` (each covered by `n_mem b e` unit events `E_mem b e u`), plus placed
Knill barriers `K`, under arbitrary correlated `LS P w`. -/
theorem knill_endpoint_closed_partition_multi_epoch_soundness {P : Finset S → ℝ} {w : S → ℝ}
    (hP : ∀ F, 0 ≤ P F) (hLS : LS P w) (hw : ∀ s, 0 ≤ w s)
    {β α ε κ : Type*} [DecidableEq β] [DecidableEq α] [DecidableEq ε] [DecidableEq κ]
    (B : Finset β) (A_idx : β → Finset α) (E_idx : β → Finset ε) (K : Finset κ)
    (n_act : β → α → ℕ) (n_mem : β → ε → ℕ)
    (Z : Finset (Finset S))
    (E_act : ∀ b a, Fin (n_act b a) → Finset (Finset S))
    (E_mem : ∀ b e, Fin (n_mem b e) → Finset (Finset S))
    (E_bar : κ → Finset (Finset S))
    (GG_act : ∀ b a, Fin (n_act b a) → Finset (Finset S))
    (GG_mem : ∀ b e, Fin (n_mem b e) → Finset (Finset S))
    (GG_bar : κ → Finset (Finset S))
    (eps_act : β → α → ℝ) (eps_mem : β → ℝ) (eps_bar : κ → ℝ)
    (hsub : Z ⊆
      (B.biUnion fun b => (A_idx b).biUnion fun a => Finset.univ.biUnion fun u => E_act b a u) ∪
      (B.biUnion fun b => (E_idx b).biUnion fun e => Finset.univ.biUnion fun u => E_mem b e u) ∪
      (K.biUnion E_bar))
    (hc_act : ∀ b ∈ B, ∀ a ∈ A_idx b, ∀ u : Fin (n_act b a), Covered (E_act b a u) (GG_act b a u))
    (hc_mem : ∀ b ∈ B, ∀ e ∈ E_idx b, ∀ u : Fin (n_mem b e), Covered (E_mem b e u) (GG_mem b e u))
    (hc_bar : ∀ k ∈ K, Covered (E_bar k) (GG_bar k))
    (hw_act : ∀ b ∈ B, ∀ a ∈ A_idx b, ∀ u : Fin (n_act b a), weight w (GG_act b a u) ≤ eps_act b a)
    (hw_mem : ∀ b ∈ B, ∀ e ∈ E_idx b, ∀ u : Fin (n_mem b e), weight w (GG_mem b e u) ≤ eps_mem b)
    (hw_bar : ∀ k ∈ K, weight w (GG_bar k) ≤ eps_bar k) :
    Pr P Z ≤
      (∑ b ∈ B, ∑ a ∈ A_idx b, (n_act b a : ℝ) * eps_act b a) +
      (∑ b ∈ B, ∑ e ∈ E_idx b, (n_mem b e : ℝ) * eps_mem b) +
      (∑ k ∈ K, eps_bar k) := by
  let EvA : β → Finset (Finset S) := fun b =>
    (A_idx b).biUnion fun a => Finset.univ.biUnion fun u => E_act b a u
  let GGA : β → Finset (Finset S) := fun b =>
    (A_idx b).biUnion fun a => Finset.univ.biUnion fun u => GG_act b a u
  let EvM : β → Finset (Finset S) := fun b =>
    (E_idx b).biUnion fun e => Finset.univ.biUnion fun u => E_mem b e u
  let GGM : β → Finset (Finset S) := fun b =>
    (E_idx b).biUnion fun e => Finset.univ.biUnion fun u => GG_mem b e u
  have hZ : Pr P Z ≤ Pr P ((B.biUnion EvA) ∪ (B.biUnion EvM) ∪ (K.biUnion E_bar)) := by
    unfold Pr
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hP _)
  have hcA : ∀ b ∈ B, Covered (EvA b) (GGA b) := fun b hb =>
    covered_biUnion (A_idx b) fun a ha =>
      covered_biUnion Finset.univ fun u _ => hc_act b hb a ha u
  have hcM : ∀ b ∈ B, Covered (EvM b) (GGM b) := fun b hb =>
    covered_biUnion (E_idx b) fun e he =>
      covered_biUnion Finset.univ fun u _ => hc_mem b hb e he u
  have hcov :
      Covered ((B.biUnion EvA) ∪ (B.biUnion EvM) ∪ (K.biUnion E_bar))
        ((B.biUnion GGA) ∪ (B.biUnion GGM) ∪ (K.biUnion GG_bar)) :=
    L2_cover_union (L2_cover_union (covered_biUnion B hcA) (covered_biUnion B hcM))
      (covered_biUnion K hc_bar)
  have hwa : ∀ b ∈ B, weight w (GGA b) ≤ ∑ a ∈ A_idx b, (n_act b a : ℝ) * eps_act b a := by
    intro b hb
    calc weight w (GGA b)
        ≤ ∑ a ∈ A_idx b, weight w (Finset.univ.biUnion fun u : Fin (n_act b a) => GG_act b a u) :=
          weight_biUnion_le hw (A_idx b) _
      _ ≤ ∑ a ∈ A_idx b, ∑ u : Fin (n_act b a), weight w (GG_act b a u) := by
          apply Finset.sum_le_sum
          intro a _
          exact weight_biUnion_le hw Finset.univ _
      _ ≤ ∑ a ∈ A_idx b, ∑ _u : Fin (n_act b a), eps_act b a := by
          apply Finset.sum_le_sum
          intro a ha
          exact Finset.sum_le_sum fun u _ => hw_act b hb a ha u
      _ = ∑ a ∈ A_idx b, (n_act b a : ℝ) * eps_act b a := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hwm : ∀ b ∈ B, weight w (GGM b) ≤ ∑ e ∈ E_idx b, (n_mem b e : ℝ) * eps_mem b := by
    intro b hb
    calc weight w (GGM b)
        ≤ ∑ e ∈ E_idx b, weight w (Finset.univ.biUnion fun u : Fin (n_mem b e) => GG_mem b e u) :=
          weight_biUnion_le hw (E_idx b) _
      _ ≤ ∑ e ∈ E_idx b, ∑ u : Fin (n_mem b e), weight w (GG_mem b e u) := by
          apply Finset.sum_le_sum
          intro e _
          exact weight_biUnion_le hw Finset.univ _
      _ ≤ ∑ e ∈ E_idx b, ∑ _u : Fin (n_mem b e), eps_mem b := by
          apply Finset.sum_le_sum
          intro e he
          exact Finset.sum_le_sum fun u _ => hw_mem b hb e he u
      _ = ∑ e ∈ E_idx b, (n_mem b e : ℝ) * eps_mem b := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc Pr P Z
      ≤ Pr P ((B.biUnion EvA) ∪ (B.biUnion EvM) ∪ (K.biUnion E_bar)) := hZ
    _ ≤ weight w ((B.biUnion GGA) ∪ (B.biUnion GGM) ∪ (K.biUnion GG_bar)) :=
        L1_cover_bound hP hLS hcov
    _ ≤ weight w ((B.biUnion GGA) ∪ (B.biUnion GGM)) + weight w (K.biUnion GG_bar) :=
        L2_weight_union hw _ _
    _ ≤ (weight w (B.biUnion GGA) + weight w (B.biUnion GGM)) + weight w (K.biUnion GG_bar) :=
        add_le_add (L2_weight_union hw _ _) le_rfl
    _ ≤ (∑ b ∈ B, weight w (GGA b)) + (∑ b ∈ B, weight w (GGM b)) + (∑ k ∈ K, weight w (GG_bar k)) :=
        add_le_add (add_le_add (weight_biUnion_le hw B GGA) (weight_biUnion_le hw B GGM))
          (weight_biUnion_le hw K GG_bar)
    _ ≤ (∑ b ∈ B, ∑ a ∈ A_idx b, (n_act b a : ℝ) * eps_act b a) +
        (∑ b ∈ B, ∑ e ∈ E_idx b, (n_mem b e : ℝ) * eps_mem b) +
        (∑ k ∈ K, eps_bar k) :=
        add_le_add (add_le_add (Finset.sum_le_sum hwa) (Finset.sum_le_sum hwm))
          (Finset.sum_le_sum hw_bar)

/-- Prefix local-stochastic invariant (`Route B`, avoids `Finset.powerset`). -/
structure PrefixLS (μ : Finset S → ℝ) (w : S → ℝ) (A : ℕ → Finset S) (R : ℕ) (c : ℝ) : Prop where
  nonneg : ∀ F, 0 ≤ μ F
  mass_le : ∑ F : Finset S, μ F ≤ c
  ls_prefix : ∀ H : Finset S, H ⊆ (Finset.range R).biUnion A →
    (∑ F ∈ Finset.univ.filter (fun F => H ⊆ F), μ F) ≤ c * wpow w H

private lemma PrefixLS.mono {μ : Finset S → ℝ} {w : S → ℝ} {A : ℕ → Finset S}
    {R : ℕ} {c : ℝ} (h : PrefixLS μ w A (R + 1) c) : PrefixLS μ w A R c where
  nonneg := h.nonneg
  mass_le := h.mass_le
  ls_prefix H hH := by
    apply h.ls_prefix H
    exact Finset.Subset.trans hH
      (Finset.biUnion_subset_biUnion_of_subset_left A (Finset.range_mono (Nat.le_succ R)))

private lemma PrefixLS.of_LS {P : Finset S → ℝ} {w : S → ℝ} (hP : IsLaw P) (hLS : LS P w)
    (A : ℕ → Finset S) (R : ℕ) : PrefixLS P w A R 1 where
  nonneg := hP.nonneg
  mass_le := le_of_eq hP.sum_one
  ls_prefix H _ := by
    simpa [Pr] using hLS H

private lemma PrefixLS.restrict {μ : Finset S → ℝ} {w : S → ℝ} {A : ℕ → Finset S}
    {R : ℕ} {c : ℝ} (_hw : ∀ s, 0 ≤ w s) (h : PrefixLS μ w A (R + 1) c)
    {G : Finset S} (hGA : G ⊆ A R) (hdisj : ∀ k < R, Disjoint (A k) (A R)) :
    PrefixLS (fun F => if G ⊆ F then μ F else 0) w A R (c * wpow w G) where
  nonneg F := by
    split_ifs
    · exact h.nonneg F
    · exact le_rfl
  mass_le := by
    have hGsub : G ⊆ (Finset.range (R + 1)).biUnion A :=
      Finset.Subset.trans hGA (Finset.subset_biUnion_of_mem A (Finset.mem_range.mpr (Nat.lt_succ_self R)))
    rw [← Finset.sum_filter (p := fun F => G ⊆ F)]
    exact h.ls_prefix G hGsub
  ls_prefix H hH := by
    have hGsub : G ⊆ (Finset.range (R + 1)).biUnion A :=
      Finset.Subset.trans hGA (Finset.subset_biUnion_of_mem A (Finset.mem_range.mpr (Nat.lt_succ_self R)))
    have hHsub : H ⊆ (Finset.range (R + 1)).biUnion A :=
      Finset.Subset.trans hH
        (Finset.biUnion_subset_biUnion_of_subset_left A (Finset.range_mono (Nat.le_succ R)))
    have hHG_disj : Disjoint H G := by
      rw [Finset.disjoint_left]
      intro x hxH hxG
      have hx1 : x ∈ (Finset.range R).biUnion A := hH hxH
      obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp hx1
      exact (Finset.disjoint_left.mp (hdisj k (Finset.mem_range.mp hk))) hxk (hGA hxG)
    have hsum_eq :
        (∑ F ∈ Finset.univ.filter (fun F => H ⊆ F), (if G ⊆ F then μ F else 0)) =
        (∑ F ∈ Finset.univ.filter (fun F => H ∪ G ⊆ F), μ F) := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun F _ => ?_
      by_cases h1 : H ⊆ F <;> by_cases h2 : G ⊆ F <;> simp [Finset.union_subset_iff, h1, h2]
    rw [hsum_eq]
    calc (∑ F ∈ Finset.univ.filter (fun F => H ∪ G ⊆ F), μ F)
        ≤ c * wpow w (H ∪ G) := h.ls_prefix (H ∪ G) (Finset.union_subset hHsub hGsub)
      _ = c * (wpow w H * wpow w G) := by
          unfold wpow
          rw [Finset.prod_union hHG_disj]
      _ = (c * wpow w G) * wpow w H := by ring

/-- Independent Bernoulli acceptance coin product measure over `Fin R → Bool`. -/
def coinProb (p_acc : ℝ) : ∀ {R : ℕ}, (Fin R → Bool) → ℝ
  | _ => fun c => ∏ k, if c k then p_acc else (1 - p_acc)

/-- Physical fault rejection polynomial `Q_R(F) = ∏_{k < R} ((1 - p_acc) + p_acc * 1_{F ∈ Fail k})`. -/
def Q_fail (Fail : ℕ → Finset (Finset S)) (p_acc : ℝ) (R : ℕ) (F : Finset S) : ℝ :=
  ∏ k ∈ Finset.range R, ((1 - p_acc) + p_acc * (if F ∈ Fail k then 1 else 0))

private lemma coinProb_nonneg {p_acc : ℝ} (hp0 : 0 ≤ p_acc) (hp1 : p_acc ≤ 1)
    {R : ℕ} (c : Fin R → Bool) : 0 ≤ coinProb p_acc c := by
  unfold coinProb
  refine Finset.prod_nonneg fun k _ => ?_
  split_ifs <;> linarith

private lemma sum_coinProb_eq_one (p_acc : ℝ) (R : ℕ) :
    (∑ c : Fin R → Bool, coinProb p_acc c) = 1 := by
  unfold coinProb
  have hfun :
      (∑ c : Fin R → Bool, ∏ k : Fin R, (if c k then p_acc else (1 - p_acc))) =
      ∏ k : Fin R, ∑ b : Bool, (if b then p_acc else (1 - p_acc)) := by
    simpa using (Fintype.prod_sum (fun (_ : Fin R) (b : Bool) => if b then p_acc else (1 - p_acc))).symm
  rw [hfun]
  simp

private lemma Q_fail_nonneg {Fail : ℕ → Finset (Finset S)} {p_acc : ℝ}
    (_hp0 : 0 ≤ p_acc) (hp1 : p_acc ≤ 1) (R : ℕ) (F : Finset S) :
    0 ≤ Q_fail Fail p_acc R F := by
  unfold Q_fail
  refine Finset.prod_nonneg fun k _ => ?_
  split_ifs <;> nlinarith

private lemma sum_coin_indicator_eq_Q_fail (Fail : ℕ → Finset (Finset S))
    (p_acc : ℝ) (R : ℕ) (F : Finset S) :
    (∑ c : Fin R → Bool,
      coinProb p_acc c * (if ∀ k : Fin R, c k = false ∨ F ∈ Fail k.val then (1 : ℝ) else 0)) =
    Q_fail Fail p_acc R F := by
  unfold coinProb Q_fail
  have hfactor :
      (∑ c : Fin R → Bool,
        (∏ k : Fin R, if c k then p_acc else (1 - p_acc)) *
          (if ∀ k : Fin R, c k = false ∨ F ∈ Fail k.val then (1 : ℝ) else 0)) =
      ∑ c : Fin R → Bool, ∏ k : Fin R,
        (if c k then p_acc else (1 - p_acc)) *
          (if c k = false ∨ F ∈ Fail k.val then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hcond : ∀ k : Fin R, c k = false ∨ F ∈ Fail k.val
    · have hprod1 : (∏ k : Fin R, (if c k = false ∨ F ∈ Fail k.val then (1 : ℝ) else 0)) = 1 :=
        Finset.prod_eq_one fun k _ => if_pos (hcond k)
      rw [if_pos hcond, mul_one, Finset.prod_mul_distrib, hprod1, mul_one]
    · obtain ⟨k0, hk0⟩ := not_forall.mp hcond
      have hprod0 : (∏ k : Fin R, (if c k = false ∨ F ∈ Fail k.val then (1 : ℝ) else 0)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k0) (if_neg hk0)
      rw [if_neg hcond, mul_zero, Finset.prod_mul_distrib, hprod0, mul_zero]
  rw [hfactor]
  have hswap :
      (∑ c : Fin R → Bool, ∏ k : Fin R,
        (if c k then p_acc else (1 - p_acc)) *
          (if c k = false ∨ F ∈ Fail k.val then (1 : ℝ) else 0)) =
      ∏ k : Fin R, ∑ b : Bool,
        (if b then p_acc else (1 - p_acc)) *
          (if b = false ∨ F ∈ Fail k.val then (1 : ℝ) else 0) := by
    simpa using (Fintype.prod_sum
      (fun (k : Fin R) (b : Bool) =>
        (if b then p_acc else (1 - p_acc)) *
          (if b = false ∨ F ∈ Fail k.val then (1 : ℝ) else 0))).symm
  rw [hswap]
  rw [← Fin.prod_univ_eq_prod_range
    (fun k => (1 - p_acc) + p_acc * (if F ∈ Fail k then (1 : ℝ) else 0)) R]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Fintype.sum_bool]
  by_cases hF : F ∈ Fail k.val <;> simp [hF, add_comm]

private lemma prefixLS_Q_fail_bound {w : S → ℝ} (hw : ∀ s, 0 ≤ w s)
    (A : ℕ → Finset S) (Fail : ℕ → Finset (Finset S)) (RR : ℕ → Finset (Finset S))
    (e' : ℕ → ℝ) (p_acc : ℝ) (hp0 : 0 ≤ p_acc) (hp1 : p_acc ≤ 1) :
    ∀ R : ℕ, ∀ {μ : Finset S → ℝ} {c : ℝ},
      0 ≤ c →
      PrefixLS μ w A R c →
      (∀ a b, a < b → b < R → Disjoint (A a) (A b)) →
      (∀ k < R, Covered (Fail k) (RR k)) →
      (∀ k < R, ∀ G ∈ RR k, G ⊆ A k) →
      (∀ k < R, weight w (RR k) ≤ e' k) →
      (∑ F : Finset S, μ F * Q_fail Fail p_acc R F) ≤
        c * ∏ k ∈ Finset.range R, (1 - p_acc * (1 - min 1 (e' k)))
  | 0, μ, c, _hc0, hPLS, _hdis, _hcov, _hsub, _hwgt => by
      simpa [Q_fail] using hPLS.mass_le
  | R + 1, μ, c, hc0, hPLS, hdis, hcov, hsub, hwgt => by
      have hstep : ∀ F : Finset S,
          μ F * Q_fail Fail p_acc (R + 1) F =
          (1 - p_acc) * (μ F * Q_fail Fail p_acc R F) +
          p_acc * ((if F ∈ Fail R then (1 : ℝ) else 0) * (μ F * Q_fail Fail p_acc R F)) := by
        intro F
        unfold Q_fail
        rw [Finset.prod_range_succ]
        ring
      have hsum_split :
          (∑ F : Finset S, μ F * Q_fail Fail p_acc (R + 1) F) =
          (1 - p_acc) * (∑ F : Finset S, μ F * Q_fail Fail p_acc R F) +
          p_acc * (∑ F : Finset S, (if F ∈ Fail R then (1 : ℝ) else 0) * (μ F * Q_fail Fail p_acc R F)) := by
        calc (∑ F : Finset S, μ F * Q_fail Fail p_acc (R + 1) F)
            = ∑ F : Finset S,
                ((1 - p_acc) * (μ F * Q_fail Fail p_acc R F) +
                 p_acc * ((if F ∈ Fail R then (1 : ℝ) else 0) * (μ F * Q_fail Fail p_acc R F))) :=
              Finset.sum_congr rfl fun F _ => hstep F
          _ = (∑ F : Finset S, (1 - p_acc) * (μ F * Q_fail Fail p_acc R F)) +
              (∑ F : Finset S, p_acc * ((if F ∈ Fail R then (1 : ℝ) else 0) * (μ F * Q_fail Fail p_acc R F))) :=
              Finset.sum_add_distrib
          _ = _ := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
      have hdisR : ∀ a b, a < b → b < R → Disjoint (A a) (A b) :=
        fun a b hab hb => hdis a b hab (Nat.lt_succ_of_lt hb)
      have hcovR : ∀ k < R, Covered (Fail k) (RR k) :=
        fun k hk => hcov k (Nat.lt_succ_of_lt hk)
      have hsubR : ∀ k < R, ∀ G ∈ RR k, G ⊆ A k :=
        fun k hk => hsub k (Nat.lt_succ_of_lt hk)
      have hwgtR : ∀ k < R, weight w (RR k) ≤ e' k :=
        fun k hk => hwgt k (Nat.lt_succ_of_lt hk)
      have hIH_main :
          (∑ F : Finset S, μ F * Q_fail Fail p_acc R F) ≤
          c * ∏ k ∈ Finset.range R, (1 - p_acc * (1 - min 1 (e' k))) :=
        prefixLS_Q_fail_bound hw A Fail RR e' p_acc hp0 hp1 R hc0 hPLS.mono hdisR hcovR hsubR hwgtR
      have hterm2 :
          (∑ F : Finset S, (if F ∈ Fail R then (1 : ℝ) else 0) * (μ F * Q_fail Fail p_acc R F)) ≤
          min 1 (e' R) * (c * ∏ k ∈ Finset.range R, (1 - p_acc * (1 - min 1 (e' k)))) := by
        by_cases hle : e' R ≤ 1
        · rw [min_eq_right hle]
          have hcov_R := hcov R (Nat.lt_succ_self R)
          have hpw : ∀ F : Finset S,
              (if F ∈ Fail R then (1 : ℝ) else 0) * (μ F * Q_fail Fail p_acc R F) ≤
              ∑ G ∈ RR R, (if G ⊆ F then μ F else 0) * Q_fail Fail p_acc R F := by
            intro F
            have hmq0 : 0 ≤ μ F * Q_fail Fail p_acc R F :=
              mul_nonneg (hPLS.nonneg F) (Q_fail_nonneg hp0 hp1 R F)
            by_cases hF : F ∈ Fail R
            · obtain ⟨G, hGR, hGF⟩ := hcov_R F hF
              calc (if F ∈ Fail R then (1 : ℝ) else 0) * (μ F * Q_fail Fail p_acc R F)
                  = (if G ⊆ F then μ F else 0) * Q_fail Fail p_acc R F := by simp [hF, hGF]
                _ ≤ ∑ G' ∈ RR R, (if G' ⊆ F then μ F else 0) * Q_fail Fail p_acc R F :=
                    Finset.single_le_sum
                      (f := fun G' => (if G' ⊆ F then μ F else 0) * Q_fail Fail p_acc R F)
                      (fun G' _ => mul_nonneg (by split_ifs <;> [exact hPLS.nonneg F; exact le_rfl])
                        (Q_fail_nonneg hp0 hp1 R F))
                      hGR
            · rw [if_neg hF, zero_mul]
              exact Finset.sum_nonneg fun G' _ =>
                mul_nonneg (by split_ifs <;> [exact hPLS.nonneg F; exact le_rfl])
                  (Q_fail_nonneg hp0 hp1 R F)
          calc (∑ F : Finset S, (if F ∈ Fail R then (1 : ℝ) else 0) * (μ F * Q_fail Fail p_acc R F))
              ≤ ∑ F : Finset S, ∑ G ∈ RR R, (if G ⊆ F then μ F else 0) * Q_fail Fail p_acc R F :=
                Finset.sum_le_sum fun F _ => hpw F
            _ = ∑ G ∈ RR R, ∑ F : Finset S, (if G ⊆ F then μ F else 0) * Q_fail Fail p_acc R F :=
                Finset.sum_comm
            _ ≤ ∑ G ∈ RR R, (c * wpow w G) * ∏ k ∈ Finset.range R, (1 - p_acc * (1 - min 1 (e' k))) := by
                apply Finset.sum_le_sum
                intro G hGR
                have hGA := hsub R (Nat.lt_succ_self R) G hGR
                have hcG0 : 0 ≤ c * wpow w G := mul_nonneg hc0 (wpow_nonneg hw G)
                have hrest := hPLS.restrict hw hGA (fun k hk => hdis k R hk (Nat.lt_succ_self R))
                exact prefixLS_Q_fail_bound hw A Fail RR e' p_acc hp0 hp1 R hcG0 hrest hdisR hcovR hsubR hwgtR
            _ = (c * weight w (RR R)) * ∏ k ∈ Finset.range R, (1 - p_acc * (1 - min 1 (e' k))) := by
                unfold weight
                rw [← Finset.sum_mul, ← Finset.mul_sum]
            _ ≤ (c * e' R) * ∏ k ∈ Finset.range R, (1 - p_acc * (1 - min 1 (e' k))) := by
                have hprod0 : 0 ≤ ∏ k ∈ Finset.range R, (1 - p_acc * (1 - min 1 (e' k))) := by
                  refine Finset.prod_nonneg fun k hk => ?_
                  have hek0 : 0 ≤ e' k :=
                    le_trans (weight_nonneg hw (RR k)) (hwgt k (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
                  have hm0 : 0 ≤ min 1 (e' k) := le_min zero_le_one hek0
                  have hm1 : min 1 (e' k) ≤ 1 := min_le_left _ _
                  nlinarith
                have hce := mul_le_mul_of_nonneg_left (hwgt R (Nat.lt_succ_self R)) hc0
                exact mul_le_mul_of_nonneg_right hce hprod0
            _ = e' R * (c * ∏ k ∈ Finset.range R, (1 - p_acc * (1 - min 1 (e' k)))) := by ring
        · have hmin1 : min 1 (e' R) = 1 := min_eq_left (le_of_not_ge hle)
          rw [hmin1, one_mul]
          calc (∑ F : Finset S, (if F ∈ Fail R then (1 : ℝ) else 0) * (μ F * Q_fail Fail p_acc R F))
              ≤ ∑ F : Finset S, μ F * Q_fail Fail p_acc R F := by
                apply Finset.sum_le_sum
                intro F _
                have hmq0 : 0 ≤ μ F * Q_fail Fail p_acc R F :=
                  mul_nonneg (hPLS.nonneg F) (Q_fail_nonneg hp0 hp1 R F)
                by_cases hF : F ∈ Fail R <;> simp [hF, hmq0]
            _ ≤ c * ∏ k ∈ Finset.range R, (1 - p_acc * (1 - min 1 (e' k))) := hIH_main
      rw [hsum_split]
      have hp_comp0 : 0 ≤ 1 - p_acc := by linarith
      calc (1 - p_acc) * (∑ F : Finset S, μ F * Q_fail Fail p_acc R F) +
           p_acc * (∑ F : Finset S, (if F ∈ Fail R then (1 : ℝ) else 0) * (μ F * Q_fail Fail p_acc R F))
          ≤ (1 - p_acc) * (c * ∏ k ∈ Finset.range R, (1 - p_acc * (1 - min 1 (e' k)))) +
            p_acc * (min 1 (e' R) * (c * ∏ k ∈ Finset.range R, (1 - p_acc * (1 - min 1 (e' k))))) :=
            add_le_add (mul_le_mul_of_nonneg_left hIH_main hp_comp0)
              (mul_le_mul_of_nonneg_left hterm2 hp0)
        _ = c * ((∏ k ∈ Finset.range R, (1 - p_acc * (1 - min 1 (e' k)))) *
              (1 - p_acc * (1 - min 1 (e' R)))) := by ring
        _ = c * ∏ k ∈ Finset.range (R + 1), (1 - p_acc * (1 - min 1 (e' k))) := by
            rw [Finset.prod_range_succ]

/-- **Theorem (`placed_factory_retry_exhaustion_coin_LS_soundness`, `Q1` / `P-FTQL-4'` Part B).**
For `n_del` deliveries each retried up to `R` attempts under physical law `P` (`IsLaw P`,
`LS P w`, `w ≥ 0`) paired with mutually independent Bernoulli acceptance coins
`(C_{i,k})_{k < R} ∼ Bernoulli(p_acc)` (`0 ≤ p_acc ≤ 1`), where attempt `(i, k)` rejects only
when `C_{i,k} = false` or `F ∈ Fail i k`, intra-delivery fault supports `A i k` are pairwise
disjoint in `k`, and `Fail i k` is covered by `RR i k` on `A i k` with weight `≤ e' i k` (NO
cross-delivery disjointness across `i ≠ j` required):
`P × Coin [∃ i, ∀ k < R, attempt (i, k) rejects] ≤ ∑ i, ∏ k < R, (1 - p_acc * (1 - min 1 (e' i k)))`. -/
theorem placed_factory_retry_exhaustion_coin_LS_soundness {P : Finset S → ℝ} {w : S → ℝ}
    (hP : IsLaw P) (hLS : LS P w) (hw : ∀ s, 0 ≤ w s)
    (n_del R : ℕ) (p_acc : ℝ) (hp0 : 0 ≤ p_acc) (hp1 : p_acc ≤ 1)
    (Rej : Fin n_del → (Fin n_del → Fin R → Bool) → Finset (Finset S))
    (Fail : Fin n_del → ℕ → Finset (Finset S))
    (RR : Fin n_del → ℕ → Finset (Finset S))
    (A : Fin n_del → ℕ → Finset S)
    (e' : Fin n_del → ℕ → ℝ)
    (hRej : ∀ i c F, F ∈ Rej i c → ∀ k : Fin R, c i k = false ∨ F ∈ Fail i k.val)
    (hRc : ∀ i k, k < R → Covered (Fail i k) (RR i k))
    (hRsub : ∀ i k, k < R → ∀ G ∈ RR i k, G ⊆ A i k)
    (hdis : ∀ i a b, a < b → b < R → Disjoint (A i a) (A i b))
    (hRw : ∀ i k, k < R → weight w (RR i k) ≤ e' i k) :
    (∑ F : Finset S, ∑ c : Fin n_del → Fin R → Bool,
      P F * (∏ j : Fin n_del, coinProb p_acc (c j)) *
        (if ∃ i : Fin n_del, F ∈ Rej i c then (1 : ℝ) else 0)) ≤
      ∑ i : Fin n_del, ∏ k ∈ Finset.range R, (1 - p_acc * (1 - min 1 (e' i k))) := by
  have hpoint : ∀ F : Finset S, ∀ c : Fin n_del → Fin R → Bool,
      P F * (∏ j : Fin n_del, coinProb p_acc (c j)) *
        (if ∃ i : Fin n_del, F ∈ Rej i c then (1 : ℝ) else 0) ≤
      ∑ i : Fin n_del,
        P F * (∏ j : Fin n_del, coinProb p_acc (c j)) *
          (if ∀ k : Fin R, c i k = false ∨ F ∈ Fail i k.val then (1 : ℝ) else 0) := by
    intro F c
    have hcoeff0 : 0 ≤ P F * (∏ j : Fin n_del, coinProb p_acc (c j)) :=
      mul_nonneg (hP.nonneg F) (Finset.prod_nonneg fun j _ => coinProb_nonneg hp0 hp1 (c j))
    by_cases hex : ∃ i : Fin n_del, F ∈ Rej i c
    · obtain ⟨i0, hi0⟩ := hex
      have hfail0 : ∀ k : Fin R, c i0 k = false ∨ F ∈ Fail i0 k.val := hRej i0 c F hi0
      calc P F * (∏ j : Fin n_del, coinProb p_acc (c j)) *
             (if ∃ i : Fin n_del, F ∈ Rej i c then (1 : ℝ) else 0)
          = P F * (∏ j : Fin n_del, coinProb p_acc (c j)) *
              (if ∀ k : Fin R, c i0 k = false ∨ F ∈ Fail i0 k.val then (1 : ℝ) else 0) := by
            rw [if_pos ⟨i0, hi0⟩, if_pos hfail0]
        _ ≤ ∑ i : Fin n_del,
              P F * (∏ j : Fin n_del, coinProb p_acc (c j)) *
                (if ∀ k : Fin R, c i k = false ∨ F ∈ Fail i k.val then (1 : ℝ) else 0) := by
            have hle :=
              Finset.single_le_sum (s := (Finset.univ : Finset (Fin n_del)))
                (f := fun i : Fin n_del =>
                  P F * (∏ j : Fin n_del, coinProb p_acc (c j)) *
                    (if ∀ k : Fin R, c i k = false ∨ F ∈ Fail i k.val then (1 : ℝ) else 0))
                (fun i _ => mul_nonneg hcoeff0 (by split_ifs <;> norm_num))
                (Finset.mem_univ i0)
            simpa using hle
    · rw [if_neg hex, mul_zero]
      exact Finset.sum_nonneg fun i _ => mul_nonneg hcoeff0 (by split_ifs <;> norm_num)
  calc (∑ F : Finset S, ∑ c : Fin n_del → Fin R → Bool,
          P F * (∏ j : Fin n_del, coinProb p_acc (c j)) *
            (if ∃ i : Fin n_del, F ∈ Rej i c then (1 : ℝ) else 0))
      ≤ ∑ F : Finset S, ∑ c : Fin n_del → Fin R → Bool, ∑ i : Fin n_del,
          P F * (∏ j : Fin n_del, coinProb p_acc (c j)) *
            (if ∀ k : Fin R, c i k = false ∨ F ∈ Fail i k.val then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun F _ => Finset.sum_le_sum fun c _ => hpoint F c
    _ = ∑ F : Finset S, ∑ i : Fin n_del, ∑ c : Fin n_del → Fin R → Bool,
          P F * ((∏ j : Fin n_del, coinProb p_acc (c j)) *
            (if ∀ k : Fin R, c i k = false ∨ F ∈ Fail i k.val then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun F _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun c _ => by ring
    _ = ∑ i : Fin n_del, ∑ F : Finset S, P F *
          (∑ c : Fin n_del → Fin R → Bool,
            (∏ j : Fin n_del, coinProb p_acc (c j)) *
              (if ∀ k : Fin R, c i k = false ∨ F ∈ Fail i k.val then (1 : ℝ) else 0)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun F _ => by rw [Finset.mul_sum]
    _ = ∑ i : Fin n_del, ∑ F : Finset S, P F * Q_fail (Fail i) p_acc R F := by
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun F _ => ?_
        congr 1
        have hfactor_j :
            (∑ c : Fin n_del → Fin R → Bool,
              (∏ j : Fin n_del, coinProb p_acc (c j)) *
                (if ∀ k : Fin R, c i k = false ∨ F ∈ Fail i k.val then (1 : ℝ) else 0)) =
            ∑ c : Fin n_del → Fin R → Bool, ∏ j : Fin n_del,
              (if j = i then
                coinProb p_acc (c j) * (if ∀ k : Fin R, c j k = false ∨ F ∈ Fail i k.val then (1 : ℝ) else 0)
               else coinProb p_acc (c j)) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          have hpi :
              (∏ j : Fin n_del,
                if j = i then
                  coinProb p_acc (c j) * (if ∀ k : Fin R, c j k = false ∨ F ∈ Fail i k.val then (1 : ℝ) else 0)
                else coinProb p_acc (c j)) =
              (if ∀ k : Fin R, c i k = false ∨ F ∈ Fail i k.val then (1 : ℝ) else 0) *
                ∏ j : Fin n_del, coinProb p_acc (c j) := by
            rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin n_del))
              (fun j => if j = i then
                coinProb p_acc (c j) * (if ∀ k : Fin R, c j k = false ∨ F ∈ Fail i k.val then (1 : ℝ) else 0)
              else coinProb p_acc (c j)) (Finset.mem_univ i)]
            simp only [ite_true]
            have hrest_eq :
                (∏ j ∈ Finset.univ.erase i,
                  if j = i then
                    coinProb p_acc (c j) * (if ∀ k : Fin R, c j k = false ∨ F ∈ Fail i k.val then (1 : ℝ) else 0)
                  else coinProb p_acc (c j)) =
                ∏ j ∈ Finset.univ.erase i, coinProb p_acc (c j) := by
              refine Finset.prod_congr rfl fun j hj => ?_
              have hne : j ≠ i := (Finset.mem_erase.mp hj).1
              simp [hne]
            rw [hrest_eq]
            rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin n_del))
              (fun j => coinProb p_acc (c j)) (Finset.mem_univ i)]
            ring
          rw [hpi]
          ring
        rw [hfactor_j]
        have hswap_j :
            (∑ c : Fin n_del → Fin R → Bool, ∏ j : Fin n_del,
              if j = i then
                coinProb p_acc (c j) * (if ∀ k : Fin R, c j k = false ∨ F ∈ Fail i k.val then (1 : ℝ) else 0)
              else coinProb p_acc (c j)) =
            ∏ j : Fin n_del, ∑ cj : Fin R → Bool,
              if j = i then
                coinProb p_acc cj * (if ∀ k : Fin R, cj k = false ∨ F ∈ Fail i k.val then (1 : ℝ) else 0)
              else coinProb p_acc cj := by
          simpa using (Fintype.prod_sum
            (fun (j : Fin n_del) (cj : Fin R → Bool) =>
              if j = i then
                coinProb p_acc cj * (if ∀ k : Fin R, cj k = false ∨ F ∈ Fail i k.val then (1 : ℝ) else 0)
              else coinProb p_acc cj)).symm
        rw [hswap_j]
        rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin n_del)) _ (Finset.mem_univ i)]
        have hi_eq :
            (∑ cj : Fin R → Bool,
              if i = i then
                coinProb p_acc cj * (if ∀ k : Fin R, cj k = false ∨ F ∈ Fail i k.val then (1 : ℝ) else 0)
              else coinProb p_acc cj) =
            Q_fail (Fail i) p_acc R F := by
          simp only [ite_true]
          exact sum_coin_indicator_eq_Q_fail (Fail i) p_acc R F
        have hother_eq :
            (∏ j ∈ Finset.univ.erase i, ∑ cj : Fin R → Bool,
              if j = i then
                coinProb p_acc cj * (if ∀ k : Fin R, cj k = false ∨ F ∈ Fail i k.val then (1 : ℝ) else 0)
              else coinProb p_acc cj) = 1 := by
          refine Finset.prod_eq_one fun j hj => ?_
          have hne : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [hne, sum_coinProb_eq_one]
        rw [hi_eq, hother_eq, mul_one]
    _ ≤ ∑ i : Fin n_del, ∏ k ∈ Finset.range R, (1 - p_acc * (1 - min 1 (e' i k))) := by
        apply Finset.sum_le_sum
        intro i _
        have hbase : PrefixLS P w (A i) R 1 := PrefixLS.of_LS hP hLS (A i) R
        have hbd := prefixLS_Q_fail_bound hw (A i) (Fail i) (RR i) (e' i) p_acc hp0 hp1 R
          zero_le_one hbase (hdis i) (hRc i) (hRsub i) (hRw i)
        simpa using hbd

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


/-- **Theorem (`placed_factory_stage2_bayes_LS_soundness`, `Q1` / `P-FTQL-4'` Part A).**
Under arbitrary general local-stochastic faults (`IsLaw P`) with clean event `Clean = ¬(Pre ∪ Cl)`,
pre-stage error `≤ eps_pre`, full Clifford failure `≤ eps_cl`, and additive clean-event floor
`e = min 1 (eps_pre + eps_cl) < 1`, the conditional infidelity `p_bad / (p_good + p_bad)` satisfies
`≤ num / den ∈ [0, 1]` where `num = e + (1 - e) * p_acc * eps_dist`, `den = e + (1 - e) * p_acc`. -/
theorem placed_factory_stage2_bayes_LS_soundness
    (eps_pre eps_cl p_acc eps_dist p_good p_bad : ℝ)
    (_h_pre0 : 0 ≤ eps_pre) (_h_cl0 : 0 ≤ eps_cl)
    (hp0 : 0 < p_acc) (_hp1 : p_acc ≤ 1)
    (hd0 : 0 ≤ eps_dist) (hd1 : eps_dist ≤ 1)
    (h_e_lt : min 1 (eps_pre + eps_cl) < 1)
    (_hb0 : 0 ≤ p_bad)
    (hg_lb : (1 - min 1 (eps_pre + eps_cl)) * p_acc * (1 - eps_dist) ≤ p_good)
    (hb_ub : p_bad ≤ min 1 (eps_pre + eps_cl) + (1 - min 1 (eps_pre + eps_cl)) * p_acc * eps_dist)
    (hpos : 0 < p_good + p_bad) :
    let e := min 1 (eps_pre + eps_cl)
    let num := e + (1 - e) * p_acc * eps_dist
    let den := e + (1 - e) * p_acc
    0 ≤ num / den ∧ num / den ≤ 1 ∧ p_bad / (p_good + p_bad) ≤ num / den := by
  intro e num den
  have he0 : 0 ≤ e := le_min zero_le_one (add_nonneg _h_pre0 _h_cl0)
  have he_comp0 : 0 < 1 - e := sub_pos.mpr h_e_lt
  have hclean0 : 0 < (1 - e) * p_acc := mul_pos he_comp0 hp0
  have hden0 : 0 < den := by dsimp [den]; linarith
  have hnum0 : 0 ≤ num := by
    dsimp [num]
    exact add_nonneg he0 (mul_nonneg hclean0.le hd0)
  have hnum_le_den : num ≤ den := by
    dsimp [num, den]
    nlinarith
  have hdiv0 : 0 ≤ num / den := div_nonneg hnum0 hden0.le
  have hdiv1 : num / den ≤ 1 := (div_le_one hden0).mpr hnum_le_den
  have hmono : p_bad / (p_good + p_bad) ≤ num / den := by
    rw [div_le_div_iff₀ hpos hden0]
    let g_min := (1 - e) * p_acc * (1 - eps_dist)
    have hg_min0 : 0 ≤ g_min := by
      dsimp [g_min]
      exact mul_nonneg hclean0.le (sub_nonneg.mpr hd1)
    have hden_eq : den = num + g_min := by
      dsimp [den, num, g_min]
      ring
    have hcross : p_bad * g_min ≤ num * p_good := by
      calc p_bad * g_min
          ≤ num * g_min := mul_le_mul_of_nonneg_right hb_ub hg_min0
        _ ≤ num * p_good := mul_le_mul_of_nonneg_left hg_lb hnum0
    rw [hden_eq]
    linarith
  exact ⟨hdiv0, hdiv1, hmono⟩

/-- **Theorem (`placed_factory_T1_LS_exact`, `Q1` / `P-FTQL-4'` `T1_LS`).**
Exact rational verification over `ℚ` of every numerical bound in Stage-1 + Stage-2 `LS` instance `T1_LS`. -/
theorem placed_factory_T1_LS_exact :
    let eps_pre : ℚ := 1 / 4000
    let eps_cl : ℚ := 1 / 10000
    let e : ℚ := min 1 (eps_pre + eps_cl)
    let eps_dist_2 : ℚ := 1 / 100000
    let p_acc_2 : ℚ := 1 / 2
    let p_acc_1_eff : ℚ := 9 / 10
    let bayes_num : ℚ := e + (1 - e) * p_acc_2 * eps_dist_2
    let bayes_den : ℚ := e + (1 - e) * p_acc_2
    let p_acc_2_eff : ℚ := (1 - e) * p_acc_2
    e = 7 / 20000 ∧
    bayes_num / bayes_den = 157777 / 222300000 ∧
    (8 : ℚ) * (1 - p_acc_1_eff) ^ 3 = 1 / 125 ∧
    p_acc_2_eff = 19993 / 40000 ∧
    (1 - p_acc_2_eff) ^ 4 =
      160224117627442401 / 2560000000000000000 := by
  norm_num

end ScheduleAndBayes

end JudgeSoundness

end FTQC
