/-
# Level one: non-vacuity of the end-to-end theorem

* `nv_law`: the independent law `bern p` is a law and satisfies the noise hypothesis.
* `nv_normalized`: for every admissible adversary and fault set, the record distribution sums
  to one (so the semantics is not degenerate).
* `nv_noiseless`: without faults (`p = 0`) the decoded answer is right with certainty.
* `nv_twoFaults`: two X faults on block C (qubits 22 and 23, at their measurements, locations
  813 and 815) make the decoded answer wrong with positive probability under `bern p` for every
  `0 < p < 1`; so the bound is not vacuous and the failure event is reachable at order two.
-/
import FTQC.Quantum.Bell1

namespace FTQC

namespace Q

namespace Bell1

theorem nv_law (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    CoverAlgebra.IsLaw (bern p : Finset (Loc circ) → ℝ) ∧ NoiseLS circ (bern p) p :=
  ⟨⟨bern_nonneg h0 h1, bern_sum p⟩, bern_nonneg h0 h1, bern_LS p⟩

theorem nv_normalized {E : Type} [Fintype E] [DecidableEq E] (adv : Adversary circ E)
    (hadv : adv.Valid) (F : Finset (Loc circ)) (e0 : E → ℂ) (he0 : ∑ e, ‖e0 e‖ ^ 2 = 1) :
    ∑ r, recProb circ adv F e0 r = 1 :=
  recProb_sum circ cxok adv hadv F e0 he0

theorem nv_noiseless {E : Type} [Fintype E] [DecidableEq E] (env0 : Finset (Loc circ) → E → ℂ)
    (adv : Adversary circ E) (P : Finset (Loc circ) → ℝ) (henv : EnvNormalized env0)
    (hadv : adv.Valid) (hP : NoiseLS circ P 0) : failProb circ P adv env0 D 0 = 0 := by
  have h := faultTolerant.2 E env0 adv P 0 le_rfl henv hadv hP
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h
  refine le_antisymm h ?_
  unfold failProb
  refine Finset.sum_nonneg fun F _ => mul_nonneg (hP.1 F) (Finset.sum_nonneg fun r _ => ?_)
  split_ifs
  · exact Finset.sum_nonneg fun e _ => sq_nonneg _
  · exact le_rfl

lemma len_gt : 815 < circ.locs.length := lt_of_lt_of_eq (by norm_num) nLocs_eq.symm

def ℓa : Loc circ := ⟨813, by have := len_gt; omega⟩
def ℓb : Loc circ := ⟨815, len_gt⟩

/-- the two faulty locations -/
def F0 : Finset (Loc circ) := {ℓa, ℓb}

/-- X on qubit 22 at location 813, X on qubit 23 at location 815 -/
def τ : Loc circ → Pat 77 × Pat 77 := fun ℓ =>
  if ℓ = ℓa then (Q.single (fq 22), 0) else if ℓ = ℓb then (Q.single (fq 23), 0) else 0

lemma get_a : circ.locs.get ℓa = Op.measZ (fq 22) := by
  have h813 : locsLit[813]? = some (Op.measZ (fq 22)) := by decide +kernel
  have : ∀ (L : List (Op 77)) (h : 813 < L.length), L = locsLit →
      L.get ⟨813, h⟩ = Op.measZ (fq 22) := by
    intro L h e; subst e
    rw [List.getElem?_eq_getElem h] at h813
    simpa using h813
  exact this _ _ locs_eq

lemma get_b : circ.locs.get ℓb = Op.measZ (fq 23) := by
  have h815 : locsLit[815]? = some (Op.measZ (fq 23)) := by decide +kernel
  have : ∀ (L : List (Op 77)) (h : 815 < L.length), L = locsLit →
      L.get ⟨815, h⟩ = Op.measZ (fq 23) := by
    intro L h e; subst e
    rw [List.getElem?_eq_getElem h] at h815
    simpa using h815
  exact this _ _ locs_eq

lemma ℓb_ne : ℓb ≠ ℓa := by simp [ℓa, ℓb]

lemma pair_supp {n : ℕ} {A : Finset (Fin n)} {q : Fin n} (hq : q ∈ A) :
    ((Q.single q, (0 : Pat n)) : Pat n × Pat n).1 ∈ supported A ∧
      ((Q.single q, (0 : Pat n)) : Pat n × Pat n).2 ∈ supported A :=
  ⟨single_supported hq, zero_supported A⟩

lemma zero_supp {n : ℕ} (A : Finset (Fin n)) :
    (0 : Pat n × Pat n).1 ∈ supported A ∧ (0 : Pat n × Pat n).2 ∈ supported A :=
  ⟨zero_supported A, zero_supported A⟩

lemma hτ : ∀ ℓ, (τ ℓ).1 ∈ supported (circ.locs.get ℓ).qubits.toFinset ∧
    (τ ℓ).2 ∈ supported (circ.locs.get ℓ).qubits.toFinset := by
  intro ℓ
  by_cases ha : ℓ = ℓa
  · subst ha
    have : τ ℓa = (Q.single (fq 22), 0) := by unfold τ; exact if_pos rfl
    rw [this, get_a]
    exact pair_supp (List.mem_toFinset.mpr (List.mem_singleton_self _))
  · by_cases hb : ℓ = ℓb
    · subst hb
      have : τ ℓb = (Q.single (fq 23), 0) := by unfold τ; rw [if_neg ℓb_ne]; exact if_pos rfl
      rw [this, get_b]
      exact pair_supp (List.mem_toFinset.mpr (List.mem_singleton_self _))
    · have : τ ℓ = 0 := by unfold τ; rw [if_neg ha, if_neg hb]
      rw [this]
      exact zero_supp _

lemma ins_eq : insOf circ F0 τ = (fun j => if j = 813 then (toPat 77 (2 ^ (fq 22).val), toPat 77 0) else 0) +
    (fun j => if j = 815 then (toPat 77 (2 ^ (fq 23).val), toPat 77 0) else 0) := by
  funext j
  have e22 : toPat 77 (2 ^ (fq 22).val) = Q.single (fq 22) := toPat_pow (fq 22)
  have e23 : toPat 77 (2 ^ (fq 23).val) = Q.single (fq 23) := toPat_pow (fq 23)
  simp only [insOf, Pi.add_apply, toPat_zero, e22, e23]
  by_cases hj : j < circ.locs.length
  · rw [dif_pos hj]
    by_cases h1 : j = 813
    · subst h1
      have : (⟨813, hj⟩ : Loc circ) = ℓa := rfl
      simp [this, F0, τ]
    · by_cases h2 : j = 815
      · subst h2
        have : (⟨815, hj⟩ : Loc circ) = ℓb := rfl
        simp [this, F0, τ, ℓb_ne]
      · have hn : (⟨j, hj⟩ : Loc circ) ∉ F0 := by
          simp only [F0, Finset.mem_insert, Finset.mem_singleton, ℓa, ℓb, Fin.mk.injEq]
          omega
        simp [hn, h1, h2]
  · rw [dif_neg hj]
    have h1 : j ≠ 813 := by have := len_gt; omega
    have h2 : j ≠ 815 := by have := len_gt; omega
    simp [h1, h2]

theorem nv_twoFaults (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    (pauliAdv circ Unit F0 τ).Valid ∧ NoiseLS circ (bern p) p ∧
    0 < failProb circ (bern p) (pauliAdv circ Unit F0 τ) (fun _ _ => 1) D 0 := by
  refine ⟨pauliAdv_valid circ Unit F0 τ hτ, (nv_law p hp0.le hp1.le).2, ?_⟩
  apply failProb_pos circ cxok rows certs (runDec steps outs) 0 dets F0 τ hτ _ p hp0 hp1
  have hf := frame_add circ (fun j => if j = 813 then (toPat 77 (2 ^ (fq 22).val), toPat 77 0) else 0)
    (fun j => if j = 815 then (toPat 77 (2 ^ (fq 23).val), toPat 77 0) else 0) 0 0 circ.locs.length
  rw [show (0 : Pat 77 × Pat 77) + 0 = 0 from add_zero 0] at hf
  rw [ins_eq, hf]
  have ha := propFrom_eq circ 813 (by have := len_gt; omega) (2 ^ (fq 22).val) 0
  have hb := propFrom_eq circ 815 len_gt (2 ^ (fq 23).val) 0
  unfold propFrom at ha hb
  rw [ha, hb]
  simp only [toPP, Prod.fst_add]
  rw [← toPat_xor, detBits_toPat, locs_eq]
  decide +kernel

end Bell1

end Q

end FTQC
