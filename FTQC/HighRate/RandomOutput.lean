/-
# Random outputs, Born-rule total-variation distance, and linear syndrome decoders (Theorem 6.1)

Proves that any valid Clifford + initial-`|T⟩` circuit with a decoder `D : Pat n → O`
achieves noisy-to-ideal total-variation distance at most `Pr_P[Bad]` whenever all Pauli
insertions supported on `F ∉ Bad` preserve `D` on the ideal support.
-/
import Mathlib
import FTQC.HighRate.QuantumExt

namespace FTQC
namespace HR

open Q Finset

set_option linter.unusedSectionVars false

/-! ## Total-variation distance on finite output alphabets -/

/-- Total-variation distance `(1/2) ∑ o |p o - q o|`. -/
noncomputable def tvDist {O : Type*} [Fintype O] (p q : O → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ o, |p o - q o|

lemma abs_sub_eq_two_max_sub (a b : ℝ) : |a - b| = 2 * max 0 (b - a) + (a - b) := by
  by_cases h : a ≤ b
  · have h1 : a - b ≤ 0 := sub_nonpos.mpr h
    have h2 : 0 ≤ b - a := sub_nonneg.mpr h
    rw [abs_of_nonpos h1, max_eq_right h2]
    ring
  · have hlt : b < a := lt_of_not_ge h
    have h1 : 0 ≤ a - b := sub_nonneg.mpr hlt.le
    have h2 : b - a ≤ 0 := sub_nonpos.mpr hlt.le
    rw [abs_of_nonneg h1, max_eq_left h2]
    ring

theorem tvDist_eq_sum_pos {O : Type*} [Fintype O] (p q : O → ℝ)
    (hp : ∑ o, p o = 1) (hq : ∑ o, q o = 1) :
    tvDist p q = ∑ o, max 0 (q o - p o) := by
  unfold tvDist
  have hsum : ∑ o, |p o - q o| = ∑ o, (2 * max 0 (q o - p o) + (p o - q o)) :=
    Finset.sum_congr rfl fun o _ => abs_sub_eq_two_max_sub (p o) (q o)
  rw [hsum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp, hq]
  ring

/-! ## Noisy and ideal output distributions -/

variable {n : ℕ}

/-- Ideal final system state vector. -/
noncomputable def irunFinalH (C : CircuitH n) : Vec n Unit :=
  irunH C (init0 : Vec n Unit) C.locs.length

/-- Conditional Born distribution over `D r` given fault set `F`. -/
noncomputable def condOutDist (C : CircuitH n) {E O : Type*} [Fintype E] [DecidableEq O]
    (adv : AdversaryH C E) (F : Finset (LocH C)) (e0 : E → ℂ) (D : Pat n → O) (o : O) : ℝ :=
  ∑ r, if D r = o then recProbH C adv F e0 r else 0

/-- Overall noisy distribution of `D r` under law `P`. -/
noncomputable def outDistH (C : CircuitH n) {E O : Type*} [Fintype E] [DecidableEq O]
    (P : Finset (LocH C) → ℝ) (adv : AdversaryH C E) (env0 : Finset (LocH C) → E → ℂ)
    (D : Pat n → O) (o : O) : ℝ :=
  ∑ F, P F * condOutDist C adv F (env0 F) D o

/-- Ideal Born distribution of `D r`. -/
noncomputable def idealDistH (C : CircuitH n) {O : Type*} [DecidableEq O] (D : Pat n → O)
    (o : O) : ℝ :=
  ∑ r, if D r = o then ‖irunFinalH C r ()‖ ^ 2 else 0

lemma condOutDist_nonneg (C : CircuitH n) {E O : Type*} [Fintype E] [DecidableEq O]
    (adv : AdversaryH C E) (F : Finset (LocH C)) (e0 : E → ℂ) (D : Pat n → O) (o : O) :
    0 ≤ condOutDist C adv F e0 D o := by
  unfold condOutDist recProbH
  refine Finset.sum_nonneg fun r _ => ?_
  split_ifs
  · exact Finset.sum_nonneg fun e _ => by positivity
  · exact le_rfl

lemma idealDistH_nonneg (C : CircuitH n) {O : Type*} [DecidableEq O] (D : Pat n → O) (o : O) :
    0 ≤ idealDistH C D o := by
  unfold idealDistH
  refine Finset.sum_nonneg fun r _ => ?_
  split_ifs <;> positivity

lemma recProbH_sum (C : CircuitH n) (hC : CXOkH C) {E : Type*} [Fintype E]
    (adv : AdversaryH C E) (hadv : adv.Valid) (F : Finset (LocH C)) (e0 : E → ℂ)
    (he0 : ∑ e, ‖e0 e‖ ^ 2 = 1) :
    ∑ r, recProbH C adv F e0 r = 1 := by
  show nsq (finalH C adv F e0) = 1
  unfold finalH
  rw [nsq_runKH C hC adv hadv, nsq_init, he0]

lemma condOutDist_sum_one (C : CircuitH n) (hC : CXOkH C) {E O : Type*} [Fintype E]
    [Fintype O] [DecidableEq O] (adv : AdversaryH C E) (hadv : adv.Valid) (F : Finset (LocH C))
    (e0 : E → ℂ) (he0 : ∑ e, ‖e0 e‖ ^ 2 = 1) (D : Pat n → O) :
    ∑ o, condOutDist C adv F e0 D o = 1 := by
  unfold condOutDist
  rw [Finset.sum_comm]
  calc
    ∑ r : Pat n, ∑ o : O, (if D r = o then recProbH C adv F e0 r else 0)
        = ∑ r : Pat n, ∑ o : O, (if o = D r then recProbH C adv F e0 r else 0) := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun o _ => ?_
          simp only [eq_comm]
    _ = ∑ r : Pat n, recProbH C adv F e0 r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          simp [Finset.sum_ite_eq']
    _ = 1 := recProbH_sum C hC adv hadv F e0 he0

lemma outDistH_sum_one (C : CircuitH n) (hC : CXOkH C) {E O : Type*} [Fintype E]
    [Fintype O] [DecidableEq O] (P : Finset (LocH C) → ℝ) (hPsum : ∑ F, P F = 1)
    (adv : AdversaryH C E) (hadv : adv.Valid) (env0 : Finset (LocH C) → E → ℂ)
    (henv : EnvNormalizedH env0) (D : Pat n → O) :
    ∑ o, outDistH C P adv env0 D o = 1 := by
  unfold outDistH
  rw [Finset.sum_comm]
  calc
    ∑ F, ∑ o, P F * condOutDist C adv F (env0 F) D o
        = ∑ F, P F * ∑ o, condOutDist C adv F (env0 F) D o := by
          refine Finset.sum_congr rfl fun F _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ F, P F * 1 := by
          refine Finset.sum_congr rfl fun F _ => ?_
          rw [condOutDist_sum_one C hC adv hadv F (env0 F) (henv F) D]
    _ = 1 := by simpa using hPsum

lemma nsq_irunH (C : CircuitH n) (hC : CXOkH C) (ψ0 : Vec n Unit) (k : ℕ) :
    nsq (irunH C ψ0 k) = nsq ψ0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [irunH_succ, ← ih]
    split_ifs with h
    · exact (C.locs.get ⟨k, h⟩).nsq_act (fun c t hct => hC _ (List.get_mem _ _) c t hct) _
    · rfl

lemma nsq_irunFinalH (C : CircuitH n) (hC : CXOkH C) : nsq (irunFinalH C) = 1 := by
  unfold irunFinalH
  rw [nsq_irunH C hC, init0, nsq_init]
  simp

lemma idealDistH_sum_one (C : CircuitH n) (hC : CXOkH C) {O : Type*} [Fintype O] [DecidableEq O]
    (D : Pat n → O) : ∑ o, idealDistH C D o = 1 := by
  unfold idealDistH
  rw [Finset.sum_comm]
  calc
    ∑ r : Pat n, ∑ o : O, (if D r = o then ‖irunFinalH C r ()‖ ^ 2 else 0)
        = ∑ r : Pat n, ∑ o : O, (if o = D r then ‖irunFinalH C r ()‖ ^ 2 else 0) := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun o _ => ?_
          simp only [eq_comm]
    _ = ∑ r : Pat n, ‖irunFinalH C r ()‖ ^ 2 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          simp [Finset.sum_ite_eq']
    _ = nsq (irunFinalH C) := by unfold nsq; simp
    _ = 1 := nsq_irunFinalH C hC

/-! ## Theorem 6.1 (`random_tv_le`): Random outputs via relative isometry `K` -/

private noncomputable def projVec {O : Type*} (p : O → Prop) [DecidablePred p]
    (D : Pat n → O) (ψ : Vec n Unit) : Vec n Unit :=
  fun r e => if p (D r) then ψ r e else 0

private lemma irunFinal_split {O : Type*} (D : Pat n → O) [DecidableEq O] (o : O)
    (ψ : Vec n Unit) :
    ψ = projVec (fun y => y = o) D ψ + projVec (fun y => y ≠ o) D ψ := by
  funext r e
  simp only [Pi.add_apply, projVec]
  by_cases h : D r = o <;> simp [h]

private lemma eval_vanish_of_mem_span (C : CircuitH n) (hC : CXOkH C)
    (hord : prepTOrderOK C.locs = true) {E O : Type*} [Fintype E] [DecidableEq O]
    (adv : AdversaryH C E) (hadv : adv.Valid) (F : Finset (LocH C))
    (s0 : Vec n Unit) (φ0 : E → ℂ) (D : Pat n → O)
    (hpreserve : ∀ σ, AllowedH C F σ → ∀ r0, irunFinalH C r0 () ≠ 0 →
      D (r0 + (frameH C σ 0 C.locs.length).1) = D r0)
    {p q : O → Prop} [DecidablePred p] [DecidablePred q]
    (hpq : ∀ x, p x → ¬ q x)
    (hs0_sub : ∀ r, s0 r () ≠ 0 → p (D r) ∧ irunFinalH C r () ≠ 0) :
    ∀ r e, q (D r) →
      runKH C adv F (Q.lift (irunInvH C s0 C.locs.length) φ0) C.locs.length r e = 0 := by
  intro r e hqr
  have hmem := runKH_mem_span C adv hadv F (irunInvH C s0 C.locs.length) φ0 C.locs.length
  let ev : Vec n E →ₗ[ℂ] ℂ :=
    { toFun := fun ψ => ψ r e, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hsub : gensH C F (irunInvH C s0 C.locs.length) C.locs.length ⊆
      (((⊥ : Submodule ℂ ℂ).comap ev : Submodule ℂ _) : Set (Vec n E)) := by
    rintro v ⟨σ, hσ, φ, rfl⟩
    show Q.lift (prunH C σ (irunInvH C s0 C.locs.length) C.locs.length) φ r e = 0
    have hguard : PrepTGuard C σ 0 :=
      prepT_unocc_before_of_guard C (prepTOrderOK_sound C hord) hσ (fun _ _ _ _ => ⟨rfl, rfl⟩)
    have hsh := shiftH C hC σ 0 hguard (irunInvH C s0 C.locs.length) C.locs.length
    rw [show pop (0 : Pat n × Pat n).1 (0 : Pat n × Pat n).2 (irunInvH C s0 C.locs.length) =
      irunInvH C s0 C.locs.length from pop_zero _, irunH_irunInvH C hC] at hsh
    simp only [Q.lift]
    set U := (frameH C σ 0 C.locs.length).1
    have hs_zero : prunH C σ (irunInvH C s0 C.locs.length) C.locs.length r () = 0 := by
      rw [hsh]
      simp only [Pi.smul_apply, smul_eq_mul, pop]
      suffices s0 (r + U) () = 0 by simp [this]
      by_contra hsne
      obtain ⟨hpr, hir⟩ := hs0_sub (r + U) hsne
      have hdeq := hpreserve σ hσ (r + U) hir
      rw [add_assoc, pat_add_self, add_zero] at hdeq
      rw [← hdeq] at hpr
      exact hpq (D r) hpr hqr
    simp [hs_zero]
  have hbot := Submodule.span_le.mpr hsub hmem
  simpa [ev] using hbot

theorem condOutDist_eq_ideal_of_good (C : CircuitH n) (hC : CXOkH C)
    (hord : prepTOrderOK C.locs = true) {E O : Type*} [Fintype E] [DecidableEq O]
    (adv : AdversaryH C E) (hadv : adv.Valid) (F : Finset (LocH C))
    (e0 : E → ℂ) (he0 : ∑ e, ‖e0 e‖ ^ 2 = 1) (D : Pat n → O)
    (hgood : ∀ σ, AllowedH C F σ → ∀ r0, irunFinalH C r0 () ≠ 0 →
      D (r0 + (frameH C σ 0 C.locs.length).1) = D r0) :
    ∀ o : O, condOutDist C adv F e0 D o = idealDistH C D o := by
  intro o
  set L := C.locs.length
  set ψ0 := irunFinalH C
  set ψ_in := projVec (fun y => y = o) D ψ0
  set ψ_out := projVec (fun y => y ≠ o) D ψ0
  have hsplit := irunFinal_split D o ψ0
  have hfin_eq : finalH C adv F e0 =
      runKH C adv F (Q.lift (irunInvH C ψ_in L) e0) L +
      runKH C adv F (Q.lift (irunInvH C ψ_out L) e0) L := by
    unfold finalH
    rw [init_eq_lift, ← irunInvH_irunH C hC (init0 : Vec n Unit) L]
    show runKH C adv F (Q.lift (irunInvH C ψ0 L) e0) L = _
    rw [hsplit, irunInvH_add, lift_add, runKH_add]
  have h_in_vanish : ∀ r e, D r ≠ o →
      runKH C adv F (Q.lift (irunInvH C ψ_in L) e0) L r e = 0 :=
    eval_vanish_of_mem_span C hC hord adv hadv F ψ_in e0 D hgood
      (p := fun y => y = o) (q := fun y => y ≠ o)
      (fun x hx hnx => absurd hx hnx)
      (fun r hr => by
        simp only [ψ_in, projVec] at hr
        split_ifs at hr with h
        · exact ⟨h, hr⟩
        · exact absurd rfl hr)
  have h_out_vanish : ∀ r e, D r = o →
      runKH C adv F (Q.lift (irunInvH C ψ_out L) e0) L r e = 0 :=
    eval_vanish_of_mem_span C hC hord adv hadv F ψ_out e0 D hgood
      (p := fun y => y ≠ o) (q := fun y => y = o)
      (fun x hnx hx => absurd hx hnx)
      (fun r hr => by
        simp only [ψ_out, projVec] at hr
        split_ifs at hr with h
        · exact ⟨h, hr⟩
        · exact absurd rfl hr)
  have hsum_in : condOutDist C adv F e0 D o =
      nsq (runKH C adv F (Q.lift (irunInvH C ψ_in L) e0) L) := by
    unfold condOutDist recProbH nsq
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hdr : D r = o
    · simp only [hdr, ↓reduceIte]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hfin_eq, Pi.add_apply, Pi.add_apply, h_out_vanish r e hdr, add_zero]
    · simp only [hdr, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [h_in_vanish r e hdr]; simp
  rw [hsum_in, nsq_runKH C hC adv hadv, ← irunInvH_lift, nsq_irunInvH C hC]
  unfold nsq idealDistH
  calc
    ∑ r, ∑ e, ‖Q.lift ψ_in e0 r e‖ ^ 2
        = ∑ r, (‖ψ_in r ()‖ ^ 2 * ∑ e, ‖e0 e‖ ^ 2) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          simp only [Q.lift, norm_mul, mul_pow]
    _ = ∑ r, ‖ψ_in r ()‖ ^ 2 := by simp [he0]
    _ = ∑ r, (if D r = o then ‖ψ0 r ()‖ ^ 2 else 0) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [ψ_in, projVec]
          split_ifs <;> simp

/-- **Random outputs bound (Theorem 6.1).** Under any normalized local-stochastic noise law `P`
and arbitrary adversary, the total-variation distance between the noisy decoded distribution and the
ideal Born distribution is at most `Pr_P[Bad]`. -/
theorem random_tv_le (C : CircuitH n) (hC : CXOkH C) (hord : prepTOrderOK C.locs = true)
    {E O : Type*} [Fintype E] [Fintype O] [DecidableEq O]
    (P : Finset (LocH C) → ℝ) (hPlaw : CoverAlgebra.IsLaw P)
    (adv : AdversaryH C E) (hadv : adv.Valid) (env0 : Finset (LocH C) → E → ℂ)
    (henv : EnvNormalizedH env0) (D : Pat n → O) (Bad : Finset (Finset (LocH C)))
    (hgood : ∀ F, F ∉ Bad → ∀ σ, AllowedH C F σ → ∀ r0, irunFinalH C r0 () ≠ 0 →
      D (r0 + (frameH C σ 0 C.locs.length).1) = D r0) :
    tvDist (outDistH C P adv env0 D) (idealDistH C D) ≤ CoverAlgebra.Pr P Bad := by
  rw [tvDist_eq_sum_pos _ _
    (outDistH_sum_one C hC P hPlaw.sum_one adv hadv env0 henv D)
    (idealDistH_sum_one C hC D)]
  have hterm : ∀ o : O,
      max 0 (idealDistH C D o - outDistH C P adv env0 D o) ≤
        ∑ F ∈ Bad, P F * idealDistH C D o := by
    intro o
    have hdiff : idealDistH C D o - outDistH C P adv env0 D o =
        ∑ F ∈ Bad, P F * (idealDistH C D o - condOutDist C adv F (env0 F) D o) := by
      have h1 : idealDistH C D o = ∑ F, P F * idealDistH C D o := by
        rw [← Finset.sum_mul, hPlaw.sum_one, one_mul]
      conv_lhs => rw [h1]
      unfold outDistH
      rw [← Finset.sum_sub_distrib]
      have hsub : ∀ F, P F * idealDistH C D o - P F * condOutDist C adv F (env0 F) D o =
          P F * (idealDistH C D o - condOutDist C adv F (env0 F) D o) := fun F => by ring
      rw [Finset.sum_congr rfl (fun F _ => hsub F)]
      symm
      exact Finset.sum_subset (Finset.subset_univ Bad) fun F _ hFn => by
        rw [condOutDist_eq_ideal_of_good C hC hord adv hadv F (env0 F) (henv F) D (hgood F hFn) o,
          sub_self, mul_zero]
    rw [hdiff]
    refine max_le ?_ ?_
    · exact Finset.sum_nonneg fun F _ => mul_nonneg (hPlaw.nonneg F) (idealDistH_nonneg C D o)
    · refine Finset.sum_le_sum fun F _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (hPlaw.nonneg F)
      have hc := condOutDist_nonneg C adv F (env0 F) D o
      linarith
  calc
    ∑ o : O, max 0 (idealDistH C D o - outDistH C P adv env0 D o)
        ≤ ∑ o : O, ∑ F ∈ Bad, P F * idealDistH C D o :=
          Finset.sum_le_sum fun o _ => hterm o
    _ = ∑ F ∈ Bad, ∑ o : O, P F * idealDistH C D o := Finset.sum_comm
    _ = ∑ F ∈ Bad, P F * ∑ o : O, idealDistH C D o := by
          refine Finset.sum_congr rfl fun F _ => (Finset.mul_sum _ _ _).symm
    _ = CoverAlgebra.Pr P Bad := by
          rw [idealDistH_sum_one C hC D]
          simp [CoverAlgebra.Pr]

/-- Fail probability against a deterministic target `ans` equals `1 - outDistH ans`, bounded by `tvDist`
whenever `idealDistH C D ans = 1`. -/
lemma failProb_le_tvDist_of_det (C : CircuitH n) (hC : CXOkH C) {E O : Type*} [Fintype E]
    [Fintype O] [DecidableEq O] (P : Finset (LocH C) → ℝ) (hPsum : ∑ F, P F = 1)
    (adv : AdversaryH C E) (hadv : adv.Valid) (env0 : Finset (LocH C) → E → ℂ)
    (henv : EnvNormalizedH env0) (D : Pat n → O) (ans : O)
    (hideal : idealDistH C D ans = 1) :
    (1 - outDistH C P adv env0 D ans) ≤ tvDist (outDistH C P adv env0 D) (idealDistH C D) := by
  rw [tvDist_eq_sum_pos _ _
    (outDistH_sum_one C hC P hPsum adv hadv env0 henv D)
    (idealDistH_sum_one C hC D)]
  calc
    1 - outDistH C P adv env0 D ans
        = idealDistH C D ans - outDistH C P adv env0 D ans := by rw [hideal]
    _ ≤ max (0 : ℝ) (idealDistH C D ans - outDistH C P adv env0 D ans) := le_max_right _ _
    _ ≤ ∑ o : O, max (0 : ℝ) (idealDistH C D o - outDistH C P adv env0 D o) :=
        Finset.single_le_sum (f := fun o : O => max (0 : ℝ) (idealDistH C D o - outDistH C P adv env0 D o))
          (fun o _ => le_max_left (0 : ℝ) _) (Finset.mem_univ ans)

end HR
end FTQC
