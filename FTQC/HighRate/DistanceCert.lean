/-
# Distance-based fault tolerance (Proposition 7.1), $t=1$ linear backward DP, and orbit refutation certificates

* `ft_of_distance_linear` & `ft_of_circuit_distance`: Proposition 7.1 for circuits of
  circuit-level distance `≥ 2*t + 1`, with TV bound `C(N, t+1) p^(t+1)` under `NoiseLSH`.
* `chkFHLUT` & `ft_of_checksH_t1`: single-pass backward bitmask DP certifying arbitrary
  linear random-output circuits at `t = 1`.
* `RefTree`, `OrbitSpec`, `verifyDistCert`, `orbitRefCert_sound`: compact kernel-checked
  Okada–Kasai symmetry-orbit refutation certificates for CSS code distance `d`
  (pure kernel reduction, zero `Lean.ofReduceBool`).
-/
import Mathlib
import FTQC.HighRate.RandomOutput

namespace FTQC
namespace HR

open Q Finset

set_option linter.unusedSectionVars false

/-! ## Proposition 7.1: Circuit distance gives TV bound `C(N, t+1) p^(t+1)` -/

section DistanceFT

variable {n mS mO : ℕ}

lemma AllowedH_add (C : CircuitH n) {F F' : Finset (LocH C)} {σ τ : ℕ → Pat n × Pat n}
    (hσ : AllowedH C F σ) (hτ : AllowedH C F' τ) : AllowedH C (F ∪ F') (σ + τ) := by
  intro k
  refine ⟨fun hk hnot => ?_, fun hle => ?_, fun hk => ?_⟩
  · have h1 : (⟨k, hk⟩ : LocH C) ∉ F := fun h => hnot (Finset.mem_union_left _ h)
    have h2 : (⟨k, hk⟩ : LocH C) ∉ F' := fun h => hnot (Finset.mem_union_right _ h)
    simp [(hσ k).1 hk h1, (hτ k).1 hk h2]
  · simp [(hσ k).2.1 hle, (hτ k).2.1 hle]
  · exact ⟨add_supported ((hσ k).2.2 hk).1 ((hτ k).2.2 hk).1,
           add_supported ((hσ k).2.2 hk).2 ((hτ k).2.2 hk).2⟩

lemma frameH_congr (C : CircuitH n) (σ τ : ℕ → Pat n × Pat n) (f0 : Pat n × Pat n) (k : ℕ)
    (h : ∀ j < k, σ j = τ j) : frameH C σ f0 k = frameH C τ f0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [frameH]
    split_ifs with hlt
    · rw [ih (fun j hj => h j (by omega)), h k (by omega)]
    · exact ih (fun j hj => h j (by omega))

/-- Abstract Proposition 7.1 for any linear syndrome/readout maps over `Pat mS`, `Pat mO`
with an explicit decoder `dec : Pat mS → Pat mO` returning a weight-`≤ t` matching insertion. -/
theorem ft_of_distance_linear (C : CircuitH n) (hC : CXOkH C)
    (hord : prepTOrderOK C.locs = true)
    (syn : Pat n → Pat mS) (hsyn : ∀ u v, syn (u + v) = syn u + syn v)
    (hsyn_ideal : ∀ r0, irunFinalH C r0 () ≠ 0 → syn r0 = 0)
    (out : Pat n → Pat mO) (hout : ∀ u v, out (u + v) = out u + out v)
    (dec : Pat mS → Pat mO) (t : ℕ)
    (hdist : ∀ F : Finset (LocH C), F.card ≤ 2 * t → ∀ σ, AllowedH C F σ →
      syn (frameH C σ 0 C.locs.length).1 = 0 → out (frameH C σ 0 C.locs.length).1 = 0)
    (hdec : ∀ F : Finset (LocH C), F.card ≤ t → ∀ σ, AllowedH C F σ →
      ∃ F' : Finset (LocH C), F'.card ≤ t ∧ ∃ τ, AllowedH C F' τ ∧
        syn (frameH C τ 0 C.locs.length).1 = syn (frameH C σ 0 C.locs.length).1 ∧
        dec (syn (frameH C σ 0 C.locs.length).1) = out (frameH C τ 0 C.locs.length).1)
    {E : Type*} [Fintype E]
    (P : Finset (LocH C) → ℝ) (hPlaw : CoverAlgebra.IsLaw P)
    (hLS : CoverAlgebra.LS P (fun _ => p))
    (adv : AdversaryH C E) (hadv : adv.Valid)
    (env0 : Finset (LocH C) → E → ℂ) (henv : EnvNormalizedH env0) :
    let D : Pat n → Pat mO := fun r => out r + dec (syn r)
    tvDist (outDistH C P adv env0 D) (idealDistH C D) ≤
      (C.locs.length.choose (t + 1) : ℝ) * p ^ (t + 1) := by
  intro D
  set Bad : Finset (Finset (LocH C)) := Finset.univ.filter fun F => t + 1 ≤ F.card
  have h1 : tvDist (outDistH C P adv env0 D) (idealDistH C D) ≤ CoverAlgebra.Pr P Bad := by
    apply random_tv_le C hC hord P hPlaw adv hadv env0 henv D Bad
    intro F hF σ hσ r0 hr0
    have hFt : F.card ≤ t := by
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hF
      omega
    obtain ⟨F', hF', τ, hτ, hsyneq, hdeceq⟩ := hdec F hFt σ hσ
    have hFF' : (F ∪ F').card ≤ 2 * t := by
      calc (F ∪ F').card ≤ F.card + F'.card := Finset.card_union_le F F'
        _ ≤ t + t := Nat.add_le_add hFt hF'
        _ = 2 * t := by omega
    have hsum_ins := AllowedH_add C hσ hτ
    have hfr_add := frameH_add C σ τ 0 0 C.locs.length
    simp only [add_zero] at hfr_add
    have hsyn0 : syn (frameH C (σ + τ) 0 C.locs.length).1 = 0 := by
      rw [hfr_add, Prod.fst_add, hsyn, hsyneq, pat_add_self]
    have hout0 : out (frameH C (σ + τ) 0 C.locs.length).1 = 0 := hdist (F ∪ F') hFF' (σ + τ) hsum_ins hsyn0
    rw [hfr_add, Prod.fst_add, hout] at hout0
    have houteq : out (frameH C σ 0 C.locs.length).1 = out (frameH C τ 0 C.locs.length).1 := by
      have := congrArg (· + out (frameH C τ 0 C.locs.length).1) hout0
      simpa [add_assoc, pat_add_self] using this
    have hall0 : AllowedH C ∅ (0 : ℕ → Pat n × Pat n) := by
      intro k
      refine ⟨fun _ _ => rfl, fun _ => rfl, fun _ => ⟨?_, ?_⟩⟩ <;>
        simp [supported]
    have hsyn0_pt : syn 0 = 0 := by
      have h00 := hsyn 0 0
      rw [add_zero] at h00
      have hz := congrArg (· + syn 0) h00
      simpa [pat_add_self] using hz.symm
    have hout0_pt : out 0 = 0 := by
      have h00 := hout 0 0
      rw [add_zero] at h00
      have hz := congrArg (· + out 0) h00
      simpa [pat_add_self] using hz.symm
    have hdec0 : dec 0 = 0 := by
      obtain ⟨F0, hF0, τ0, hτ0, hsynτ0, hdecτ0⟩ := hdec ∅ (Nat.zero_le t) 0 hall0
      have hfr0 : frameH C (0 : ℕ → Pat n × Pat n) 0 C.locs.length = 0 := frameH_zero_zero C C.locs.length
      rw [hfr0, Prod.fst_zero, hsyn0_pt] at hsynτ0 hdecτ0
      rw [hdecτ0]
      exact hdist F0 (by omega) τ0 hτ0 hsynτ0
    dsimp only [D]
    rw [hsyn, hout, hsyn_ideal r0 hr0, zero_add, hdeceq, ← houteq, hdec0]
    simp [add_assoc, pat_add_self]
  refine h1.trans ?_
  have hcov : CoverAlgebra.Covered Bad (Finset.univ.powersetCard (t + 1)) := by
    intro F hF
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hF
    obtain ⟨G, hG, hGc⟩ := Finset.exists_subset_card_eq hF
    exact ⟨G, by simp [Finset.mem_powersetCard, hGc], hG⟩
  refine (CoverAlgebra.L1_cover_bound hPlaw.nonneg hLS hcov).trans (le_of_eq ?_)
  unfold CoverAlgebra.weight CoverAlgebra.wpow
  rw [Finset.sum_congr rfl (fun G hG => by
    rw [Finset.prod_const, (Finset.mem_powersetCard.mp hG).2])]
  simp [Finset.card_powersetCard]

private noncomputable def minWtCands (C : CircuitH n) (syn : Pat n → Pat mS) (s : Pat mS) :
    Finset (Finset (LocH C) × (LocH C → Pat n × Pat n)) :=
  open Classical in
  Finset.univ.filter fun p =>
    (∀ ℓ : LocH C, (ℓ ∉ p.1 → p.2 ℓ = 0) ∧
      (p.2 ℓ).1 ∈ supported (C.locs.get ℓ).qubits.toFinset ∧
      (p.2 ℓ).2 ∈ supported (C.locs.get ℓ).qubits.toFinset) ∧
    syn (frameH C (fun k => if h : k < C.locs.length then p.2 ⟨k, h⟩ else 0) 0 C.locs.length).1 = s

/-- Concrete canonical minimum-weight insertion decoder for Proposition 7.1. -/
noncomputable def minWtDec (C : CircuitH n) (syn : Pat n → Pat mS) (out : Pat n → Pat mO)
    (s : Pat mS) : Pat mO :=
  open Classical in
  if hne : (minWtCands C syn s).Nonempty then
    let best := Classical.choose ((minWtCands C syn s).exists_min_image (fun p => p.1.card) hne)
    out (frameH C (fun k => if h : k < C.locs.length then best.2 ⟨k, h⟩ else 0) 0 C.locs.length).1
  else 0

theorem ft_of_circuit_distance (C : CircuitH n) (hC : CXOkH C)
    (hord : prepTOrderOK C.locs = true)
    (syn : Pat n → Pat mS) (hsyn : ∀ u v, syn (u + v) = syn u + syn v)
    (hsyn_ideal : ∀ r0, irunFinalH C r0 () ≠ 0 → syn r0 = 0)
    (out : Pat n → Pat mO) (hout : ∀ u v, out (u + v) = out u + out v)
    (t : ℕ)
    (hdist : ∀ F : Finset (LocH C), F.card ≤ 2 * t → ∀ σ, AllowedH C F σ →
      syn (frameH C σ 0 C.locs.length).1 = 0 → out (frameH C σ 0 C.locs.length).1 = 0)
    {E : Type*} [Fintype E]
    (P : Finset (LocH C) → ℝ) (hPlaw : CoverAlgebra.IsLaw P)
    (hLS : CoverAlgebra.LS P (fun _ => p))
    (adv : AdversaryH C E) (hadv : adv.Valid)
    (env0 : Finset (LocH C) → E → ℂ) (henv : EnvNormalizedH env0) :
    let dec := minWtDec C syn out
    let D : Pat n → Pat mO := fun r => out r + dec (syn r)
    tvDist (outDistH C P adv env0 D) (idealDistH C D) ≤
      (C.locs.length.choose (t + 1) : ℝ) * p ^ (t + 1) := by
  classical
  refine ft_of_distance_linear C hC hord syn hsyn hsyn_ideal out hout (minWtDec C syn out) t hdist ?_
    P hPlaw hLS adv hadv env0 henv
  intro F hFt σ hσ
  set s := syn (frameH C σ 0 C.locs.length).1
  set p0 : Finset (LocH C) × (LocH C → Pat n × Pat n) := (F, fun ℓ => σ ℓ.val)
  have hfr_p0 : frameH C (fun k => if h : k < C.locs.length then p0.2 ⟨k, h⟩ else 0) 0 C.locs.length =
      frameH C σ 0 C.locs.length :=
    frameH_congr C _ σ 0 C.locs.length (fun j hj => by simp [p0, hj])
  have hp0_mem : p0 ∈ minWtCands C syn s := by
    simp only [minWtCands, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ℓ => ⟨(hσ ℓ.val).1 ℓ.isLt, (hσ ℓ.val).2.2 ℓ.isLt⟩, ?_⟩
    rw [hfr_p0]
  have hne : (minWtCands C syn s).Nonempty := ⟨p0, hp0_mem⟩
  set best := Classical.choose ((minWtCands C syn s).exists_min_image (fun p => p.1.card) hne)
  have hbest_spec := Classical.choose_spec ((minWtCands C syn s).exists_min_image (fun p => p.1.card) hne)
  have hbest_mem : best ∈ minWtCands C syn s := hbest_spec.1
  have hbest_le : best.1.card ≤ p0.1.card := hbest_spec.2 p0 hp0_mem
  simp only [minWtCands, Finset.mem_filter, Finset.mem_univ, true_and] at hbest_mem
  let τ : ℕ → Pat n × Pat n := fun k => if h : k < C.locs.length then best.2 ⟨k, h⟩ else 0
  refine ⟨best.1, hbest_le.trans hFt, τ, ?_, hbest_mem.2, ?_⟩
  · intro k
    refine ⟨fun hk hnot => ?_, fun hle => ?_, fun hk => ?_⟩
    · simp only [τ, hk, dif_pos]
      exact (hbest_mem.1 ⟨k, hk⟩).1 hnot
    · simp only [τ, dif_neg (by omega : ¬ k < C.locs.length)]
    · simp only [τ, hk, dif_pos]
      exact (hbest_mem.1 ⟨k, hk⟩).2
  · simp only [minWtDec, hne, dif_pos]
    rfl

end DistanceFT

/-! ## Single-pass linear backward bitmask DP (`chkFHLUT`) for `t = 1` circuits -/

section LinearDP

variable {n : ℕ}

/-- Backward step of syndrome/output effect table across `op : OpH n`. -/
def dpStepH (op : OpH n) (st : DSt) : DSt :=
  match op with
  | .cx c t => (st.1.set c.val (gd st.1 c.val ^^^ gd st.1 t.val),
                st.2.set t.val (gd st.2 t.val ^^^ gd st.2 c.val))
  | .prepX q | .hGate q | .measX q =>
    (st.1.set q.val (gd st.2 q.val), st.2.set q.val (gd st.1 q.val))
  | .sGate q | .sdgGate q =>
    (st.1.set q.val (gd st.1 q.val ^^^ gd st.2 q.val), st.2)
  | _ => st

/-- All pairs `(synBits, outBits)` over Paulis supported on `qs`. -/
def effPairList (stS stO : DSt) : List (Fin n) → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | q :: qs => (effPairList stS stO qs).flatMap fun p =>
      [(p.1, p.2),
       (p.1 ^^^ gd stS.1 q.val, p.2 ^^^ gd stO.1 q.val),
       (p.1 ^^^ gd stS.2 q.val, p.2 ^^^ gd stO.2 q.val),
       (p.1 ^^^ gd stS.1 q.val ^^^ gd stS.2 q.val, p.2 ^^^ gd stO.1 q.val ^^^ gd stO.2 q.val)]

/-- Single-pass backward DP checking `dec eSyn == eOut` on every single-location Pauli fault. -/
def chkFHLUT (n : ℕ) (synRows outRows : List ℕ) (dec : ℕ → ℕ) :
    List (OpH n) → Bool × DSt × DSt
  | [] => (true, dpInit n synRows, dpInit n outRows)
  | op :: rest =>
    let r := chkFHLUT n synRows outRows dec rest
    (r.1 && (effPairList r.2.1 r.2.2 op.qubits).all (fun p => dec p.1 == p.2),
      dpStepH op r.2.1, dpStepH op r.2.2)

def InvH (rows : List ℕ) (ops : List (OpH n)) (st : DSt) : Prop :=
  st.1.length = n ∧ st.2.length = n ∧ ∀ q : Fin n,
    gd st.1 q.val = detBits rows (propPatH ops (single q, 0)).1 ∧
    gd st.2 q.val = detBits rows (propPatH ops (0, single q)).1

lemma invH_init (rows : List ℕ) : InvH rows ([] : List (OpH n)) (dpInit n rows) := by
  refine ⟨by simp [dpInit], by simp [dpInit], fun q => ⟨?_, ?_⟩⟩
  · simp only [dpInit, gd, propPatH, List.foldl_nil]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range q.isLt]
    simp [colN_eq]
  · simp only [dpInit, gd, propPatH, List.foldl_nil]
    rw [detBits_zero, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl

lemma propPatH_cons (op : OpH n) (ops : List (OpH n)) (v : Pat n × Pat n) :
    propPatH (op :: ops) v = propPatH ops (op.fwd v) := rfl

private lemma fwdH_H_X (q r : Fin n) :
    (OpH.hGate r).fwd (single q, 0) = if q = r then (0, single r) else (single q, 0) := by
  simp only [OpH.fwd, OpH.fx, OpH.fz]
  split_ifs with h
  · subst h
    refine Prod.ext ?_ ?_ <;> funext i <;> by_cases hi : i = q
    · subst hi; simp
    · simp [Function.update_of_ne hi, single_ne (Ne.symm hi)]
    · subst hi; simp [single]
    · simp [Function.update_of_ne hi, single_ne (Ne.symm hi)]
  · refine Prod.ext ?_ ?_ <;> funext i <;> by_cases hi : i = r
    · subst hi; simp [single_ne h]
    · simp [Function.update_of_ne hi]
    · subst hi; simp [single_ne h]
    · simp [Function.update_of_ne hi]

private lemma fwdH_H_Z (q r : Fin n) :
    (OpH.hGate r).fwd (0, single q) = if q = r then (single r, 0) else (0, single q) := by
  simp only [OpH.fwd, OpH.fx, OpH.fz]
  split_ifs with h
  · subst h
    refine Prod.ext ?_ ?_ <;> funext i <;> by_cases hi : i = q
    · subst hi; simp [single]
    · simp [Function.update_of_ne hi, single_ne (Ne.symm hi)]
    · subst hi; simp
    · simp [Function.update_of_ne hi, single_ne (Ne.symm hi)]
  · refine Prod.ext ?_ ?_ <;> funext i <;> by_cases hi : i = r
    · subst hi; simp [single_ne h]
    · simp [Function.update_of_ne hi]
    · subst hi; simp [single_ne h]
    · simp [Function.update_of_ne hi]

lemma invH_step (rows : List ℕ) (op : OpH n) (hop : ∀ c t, op = .cx c t → c ≠ t)
    (ops : List (OpH n)) (st : DSt) (h : InvH rows ops st) :
    InvH rows (op :: ops) (dpStepH op st) := by
  obtain ⟨h1, h2, h3⟩ := h
  cases op with
  | cx c t =>
    have hct := hop c t rfl
    refine ⟨by simp [dpStepH, h1], by simp [dpStepH, h2], fun q => ⟨?_, ?_⟩⟩
    · simp only [dpStepH]
      rw [gd_set _ _ _ _ (by rw [h1]; exact c.isLt), propPatH_cons]
      simp only [OpH.fwd, OpH.fx, OpH.fz]
      by_cases hq : c.val = q.val
      · have hq' : c = q := Fin.ext hq
        subst hq'
        rw [if_pos rfl]
        simp only [single, Pi.single_eq_same, one_smul, add_zero, Pi.zero_apply, zero_smul]
        rw [show ((Pi.single c 1 + Pi.single t 1 : Pat n), (0 : Pat n)) =
          ((Pi.single c 1, 0) : Pat n × Pat n) + (Pi.single t 1, 0) by simp]
        rw [propPatH_add, Prod.fst_add, detBits_add, (h3 c).1, (h3 t).1]; rfl
      · rw [if_neg hq]
        have : (single q : Pat n) c = 0 := single_ne (fun h => hq (by rw [h]))
        rw [this, zero_smul, add_zero, Pi.zero_apply, zero_smul, add_zero]
        exact (h3 q).1
    · simp only [dpStepH]
      rw [gd_set _ _ _ _ (by rw [h2]; exact t.isLt), propPatH_cons]
      simp only [OpH.fwd, OpH.fx, OpH.fz]
      by_cases hq : t.val = q.val
      · have hq' : t = q := Fin.ext hq
        subst hq'
        rw [if_pos rfl]
        simp only [single, Pi.single_eq_same, one_smul, add_zero, Pi.zero_apply, zero_smul]
        rw [show ((0 : Pat n), (Pi.single t 1 + Pi.single c 1 : Pat n)) =
          ((0, Pi.single t 1) : Pat n × Pat n) + (0, Pi.single c 1) by simp]
        rw [propPatH_add, Prod.fst_add, detBits_add, (h3 t).2, (h3 c).2]; rfl
      · rw [if_neg hq]
        have : (single q : Pat n) t = 0 := single_ne (fun h => hq (by rw [h]))
        rw [this, zero_smul, add_zero, Pi.zero_apply, zero_smul, add_zero]
        exact (h3 q).2
  | prepX r | hGate r | measX r =>
    refine ⟨by simp [dpStepH, h1], by simp [dpStepH, h2], fun q => ⟨?_, ?_⟩⟩
    · simp only [dpStepH]
      rw [gd_set _ _ _ _ (by rw [h1]; exact r.isLt), propPatH_cons]
      have hx : ∀ op : OpH n, (op = .prepX r ∨ op = .hGate r ∨ op = .measX r) →
          op.fwd (single q, 0) = if q = r then (0, single r) else (single q, 0) := by
        intro op hop'
        rcases hop' with rfl | rfl | rfl <;>
          simpa [OpH.fwd, OpH.fx, OpH.fz] using fwdH_H_X q r
      rw [hx _ (by tauto)]
      by_cases hq : r = q
      · subst hq; simp [(h3 r).2]
      · rw [if_neg (fun h => hq (Fin.ext h)), if_neg (Ne.symm hq)]; exact (h3 q).1
    · simp only [dpStepH]
      rw [gd_set _ _ _ _ (by rw [h2]; exact r.isLt), propPatH_cons]
      have hz : ∀ op : OpH n, (op = .prepX r ∨ op = .hGate r ∨ op = .measX r) →
          op.fwd (0, single q) = if q = r then (single r, 0) else (0, single q) := by
        intro op hop'
        rcases hop' with rfl | rfl | rfl <;>
          simpa [OpH.fwd, OpH.fx, OpH.fz] using fwdH_H_Z q r
      rw [hz _ (by tauto)]
      by_cases hq : r = q
      · subst hq; simp [(h3 r).1]
      · rw [if_neg (fun h => hq (Fin.ext h)), if_neg (Ne.symm hq)]; exact (h3 q).2
  | sGate r | sdgGate r =>
    refine ⟨by simp [dpStepH, h1], by simp [dpStepH, h2], fun q => ⟨?_, ?_⟩⟩
    · simp only [dpStepH]
      rw [gd_set _ _ _ _ (by rw [h1]; exact r.isLt), propPatH_cons]
      have hs : ∀ op : OpH n, (op = .sGate r ∨ op = .sdgGate r) →
          op.fwd (single q, 0) = (single q, 0 + (single q) r • single r) := by
        intro op hop'
        rcases hop' with rfl | rfl <;> simp [OpH.fwd, OpH.fx, OpH.fz]
      rw [hs _ (by tauto)]
      by_cases hq : r.val = q.val
      · have hq' : r = q := Fin.ext hq
        subst hq'
        rw [if_pos rfl]
        simp only [single, Pi.single_eq_same, one_smul, zero_add]
        rw [show ((Pi.single r 1, Pi.single r 1) : Pat n × Pat n) =
          ((Pi.single r 1, 0) : Pat n × Pat n) + (0, Pi.single r 1) by simp]
        rw [propPatH_add, Prod.fst_add, detBits_add, (h3 r).1, (h3 r).2]; rfl
      · rw [if_neg hq]
        have : (single q : Pat n) r = 0 := single_ne (fun h => hq (by rw [h]))
        rw [this, zero_smul, zero_add]
        exact (h3 q).1
    · simp only [dpStepH, propPatH_cons]
      have hs0 : ∀ op : OpH n, (op = .sGate r ∨ op = .sdgGate r) →
          op.fwd (0, single q) = (0, single q) := by
        intro op hop'
        rcases hop' with rfl | rfl <;> simp [OpH.fwd, OpH.fx, OpH.fz]
      rw [hs0 _ (by tauto)]
      exact (h3 q).2
  | prepZ _ | prepT _ | xGate _ | zGate _ | idle _ | measZ _ =>
    exact ⟨h1, h2, fun q => h3 q⟩

lemma invH_chkFHLUT (synRows outRows : List ℕ) (dec : ℕ → ℕ) (ops : List (OpH n))
    (hops : ∀ op ∈ ops, ∀ c t, op = .cx c t → c ≠ t) :
    InvH synRows ops (chkFHLUT n synRows outRows dec ops).2.1 ∧
    InvH outRows ops (chkFHLUT n synRows outRows dec ops).2.2 := by
  induction ops with
  | nil => exact ⟨invH_init synRows, invH_init outRows⟩
  | cons op ops ih =>
    have ⟨ihS, ihO⟩ := ih (fun op' h' => hops op' (by simp [h']))
    exact ⟨invH_step synRows op (hops op (by simp)) ops _ ihS,
           invH_step outRows op (hops op (by simp)) ops _ ihO⟩

lemma effPairList_complete (synRows outRows : List ℕ) (ops : List (OpH n))
    (stS stO : DSt) (hIS : InvH synRows ops stS) (hIO : InvH outRows ops stO)
    (qs : List (Fin n)) (a b : Pat n) (ha : ∀ i, i ∉ qs → a i = 0)
    (hb : ∀ i, i ∉ qs → b i = 0) :
    (detBits synRows (propPatH ops (a, b)).1, detBits outRows (propPatH ops (a, b)).1) ∈
      effPairList stS stO qs := by
  induction qs generalizing a b with
  | nil =>
    have : a = 0 := funext fun i => ha i (by simp)
    have : b = 0 := funext fun i => hb i (by simp)
    subst a b
    simp only [effPairList, List.mem_singleton]
    have h0 : propPatH ops 0 = 0 := by
      have haa := propPatH_add ops 0 0
      simp only [add_zero] at haa
      have h2 : propPatH ops 0 + propPatH ops 0 = 0 := by ext i <;> simp [z2_add_self]
      rw [← haa] at h2; exact h2
    rw [show ((0 : Pat n), (0 : Pat n)) = (0 : Pat n × Pat n) from rfl, h0]
    simp [detBits_zero]
  | cons q qs ih =>
    set a' := Function.update a q 0
    set b' := Function.update b q 0
    have ha' : ∀ i, i ∉ qs → a' i = 0 := by
      intro i hi; by_cases hiq : i = q
      · subst hiq; simp [a']
      · simp only [a', Function.update_of_ne hiq]; exact ha i (by simp [hiq, hi])
    have hb' : ∀ i, i ∉ qs → b' i = 0 := by
      intro i hi; by_cases hiq : i = q
      · subst hiq; simp [b']
      · simp only [b', Function.update_of_ne hiq]; exact hb i (by simp [hiq, hi])
    have hrest := ih a' b' ha' hb'
    have hsplit : ((a, b) : Pat n × Pat n) =
        (a', b') + ((a q • single q, 0) + (0, b q • single q)) := by
      ext i
      · by_cases hi : i = q
        · subst hi; simp [a', single]
        · simp [a', single, hi]
      · by_cases hi : i = q
        · subst hi; simp [b', single]
        · simp [b', single, hi]
    rw [hsplit, propPatH_add, propPatH_add, Prod.fst_add, Prod.fst_add, detBits_add, detBits_add,
      detBits_add, detBits_add]
    have hprop0 : propPatH ops 0 = 0 := by
      have haa := propPatH_add ops 0 0
      simp only [add_zero] at haa
      have h2 : propPatH ops 0 + propPatH ops 0 = 0 := by ext i <;> simp [z2_add_self]
      rw [← haa] at h2; exact h2
    have hsingle : ∀ (rows : List ℕ) (st : DSt), InvH rows ops st →
        detBits rows (propPatH ops (a q • single q, 0)).1 = (if a q = 1 then gd st.1 q.val else 0) ∧
        detBits rows (propPatH ops (0, b q • single q)).1 = (if b q = 1 then gd st.2 q.val else 0) := by
      intro rows st ⟨_, _, h3⟩
      refine ⟨?_, ?_⟩
      · rcases z2_cases (a q) with h | h <;> rw [h]
        · rw [if_neg (by decide), zero_smul]
          change detBits rows (propPatH ops 0).1 = 0
          rw [hprop0, Prod.fst_zero, detBits_zero]
        · simp [(h3 q).1]
      · rcases z2_cases (b q) with h | h <;> rw [h]
        · rw [if_neg (by decide), zero_smul]
          change detBits rows (propPatH ops 0).1 = 0
          rw [hprop0, Prod.fst_zero, detBits_zero]
        · simp [(h3 q).2]
    obtain ⟨hxS, hzS⟩ := hsingle synRows stS hIS
    obtain ⟨hxO, hzO⟩ := hsingle outRows stO hIO
    rw [hxS, hzS, hxO, hzO]
    simp only [effPairList, List.mem_flatMap]
    refine ⟨_, hrest, ?_⟩
    rcases z2_cases (a q) with h1 | h1 <;> rcases z2_cases (b q) with h2 | h2 <;>
      simp [h1, h2, Nat.xor_assoc]

theorem chkFHLUT_sound (synRows outRows : List ℕ) (dec : ℕ → ℕ) (ops : List (OpH n))
    (hops : ∀ op ∈ ops, ∀ c t, op = .cx c t → c ≠ t)
    (h : (chkFHLUT n synRows outRows dec ops).1 = true)
    (i : ℕ) (hi : i < ops.length) (a b : Pat n)
    (ha : ∀ j, j ∉ (ops.get ⟨i, hi⟩).qubits → a j = 0)
    (hb : ∀ j, j ∉ (ops.get ⟨i, hi⟩).qubits → b j = 0) :
    dec (detBits synRows (propPatH (ops.drop (i + 1)) (a, b)).1) =
      detBits outRows (propPatH (ops.drop (i + 1)) (a, b)).1 := by
  induction ops generalizing i with
  | nil => simp at hi
  | cons op ops ih =>
    simp only [chkFHLUT, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    cases i with
    | zero =>
      have hin := invH_chkFHLUT synRows outRows dec ops (fun op' h' => hops op' (by simp [h']))
      exact h2 _ (effPairList_complete synRows outRows ops _ _ hin.1 hin.2 op.qubits a b ha hb)
    | succ i =>
      exact ih (fun op' h' => hops op' (by simp [h'])) h1 i (by simpa using hi) ha hb

/-- Linear bitmask decoder returning `toPat outRows.length (detBits outRows r ^^^ dec (detBits synRows r))`. -/
def linearDec (synRows outRows : List ℕ) (dec : ℕ → ℕ) : Pat n → Pat outRows.length :=
  fun r => toPat outRows.length (detBits outRows r ^^^ dec (detBits synRows r))

/-- **End-to-end random-output `t = 1` theorem from kernel DP checks.** -/
theorem ft_of_checksH_t1 (C : CircuitH n) (hC : CXOkH C) (hord : prepTOrderOK C.locs = true)
    (synRows outRows certs : List ℕ) (dec : ℕ → ℕ)
    (hdet : detsOKH C.locs synRows certs = true)
    (hdp : (chkFHLUT n synRows outRows dec C.locs).1 = true)
    (h0 : dec 0 = 0)
    {E : Type*} [Fintype E]
    (P : Finset (LocH C) → ℝ) (hPlaw : CoverAlgebra.IsLaw P)
    (hLS : CoverAlgebra.LS P (fun _ => p))
    (adv : AdversaryH C E) (hadv : adv.Valid)
    (env0 : Finset (LocH C) → E → ℂ) (henv : EnvNormalizedH env0) :
    tvDist (outDistH C P adv env0 (linearDec synRows outRows dec))
      (idealDistH C (linearDec synRows outRows dec)) ≤
      (C.locs.length.choose 2 : ℝ) * p ^ 2 := by
  set Bad : Finset (Finset (LocH C)) := Finset.univ.filter fun F => 2 ≤ F.card
  have h1 : tvDist (outDistH C P adv env0 (linearDec synRows outRows dec))
      (idealDistH C (linearDec synRows outRows dec)) ≤ CoverAlgebra.Pr P Bad := by
    apply random_tv_le C hC hord P hPlaw adv hadv env0 henv (linearDec synRows outRows dec) Bad
    intro F hF σ hσ r0 hr0
    have hF1 : F.card ≤ 1 := by
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hF
      omega
    set U := (frameH C σ 0 C.locs.length).1
    have hsyn_r0 : detBits synRows r0 = 0 := by
      rw [detBits_congr synRows r0 0 (fun w hw => by
        rw [dot_zero_right]
        exact detsOKH_sound C hC synRows certs hdet w hw r0 hr0), detBits_zero]
    have hsyn_U : detBits synRows (r0 + U) = detBits synRows U := by
      rw [detBits_add, hsyn_r0, Nat.zero_xor]
    have hdec_eq : dec (detBits synRows U) = detBits outRows U := by
      by_cases hFe : F = ∅
      · have hσ0 : σ = fun _ => 0 := by
          funext j
          by_cases hjl : j < C.locs.length
          · exact (hσ j).1 hjl (by simp [hFe])
          · exact (hσ j).2.1 (by omega)
        have hU : U = 0 := by simp only [U]; rw [hσ0, frameH_zero_zero]; rfl
        rw [hU, detBits_zero, detBits_zero, h0]
      · obtain ⟨ℓ, hℓF⟩ := Finset.nonempty_iff_ne_empty.mpr hFe
        have hℓ : F ⊆ {ℓ} := fun x hx => by
          rw [Finset.mem_singleton]; exact Finset.card_le_one.mp hF1 x hx ℓ hℓF
        obtain ⟨k, hk⟩ := ℓ
        have hσeq : σ = fun j => if j = k then σ k else 0 := by
          funext j
          by_cases hj : j = k
          · simp [hj]
          · rw [if_neg hj]
            by_cases hjl : j < C.locs.length
            · apply (hσ j).1 hjl
              intro hmem
              have := hℓ hmem
              simp only [Finset.mem_singleton, Fin.mk.injEq] at this
              exact hj this
            · exact (hσ j).2.1 (by omega)
        obtain ⟨hs1, hs2⟩ := (hσ k).2.2 hk
        have hU : U = (propPatH (C.locs.drop (k + 1)) (σ k)).1 := by
          simp only [U]
          rw [hσeq]
          have := propFromH_eq_pat C k hk (σ k)
          unfold propFromH at this
          rw [this]; simp
        rw [hU]
        exact chkFHLUT_sound synRows outRows dec C.locs hC hdp k hk (σ k).1 (σ k).2
          (fun j hj => by
            simp only [supported, mem_filter, mem_univ, true_and] at hs1
            exact hs1 j (by simpa using hj))
          (fun j hj => by
            simp only [supported, mem_filter, mem_univ, true_and] at hs2
            exact hs2 j (by simpa using hj))
    unfold linearDec
    congr 1
    rw [hsyn_r0, h0, Nat.xor_zero, detBits_add, hsyn_U, hdec_eq, Nat.xor_assoc, Nat.xor_self,
      Nat.xor_zero]
  refine h1.trans ?_
  have hcov : CoverAlgebra.Covered Bad (Finset.univ.powersetCard 2) := by
    intro F hF
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hF
    obtain ⟨G, hG, hGc⟩ := Finset.exists_subset_card_eq hF
    exact ⟨G, by simp [Finset.mem_powersetCard, hGc], hG⟩
  refine (CoverAlgebra.L1_cover_bound hPlaw.nonneg hLS hcov).trans (le_of_eq ?_)
  unfold CoverAlgebra.weight CoverAlgebra.wpow
  rw [Finset.sum_congr rfl (fun G hG => by
    rw [Finset.prod_const, (Finset.mem_powersetCard.mp hG).2])]
  simp [Finset.card_powersetCard]

end LinearDP

/-! ## Compact kernel-checked Okada–Kasai symmetry-orbit CSS distance verifier -/

section OrbitRefutation

/-- Inductive branch-and-bound refutation tree for excluding minimal weight-`< d` codewords. -/
inductive RefTree where
  | leafStab (coeffs : List ℕ)
  | leafDeadCheck (c : ℕ)
  | leafDisjoint (cs : List ℕ)
  | branch (c : ℕ) (children : List RefTree)

/-- Generator entry with explicit inverse permutation and stabilizer/check preservation witnesses. -/
structure AutGen where
  perm : List ℕ
  inv : List ℕ
  stabWits : List (List ℕ)
  checkWits : List (List ℕ)
  deriving DecidableEq, Repr

/-- Orbit partition entry: `root`, orbit `members`, and `(member, generator word)` paths to `root`. -/
structure OrbitEntry where
  root : ℕ
  members : List ℕ
  wordsToRoot : List (List ℕ)
  deriving DecidableEq, Repr

/-- Complete kernel-replayable CSS minimum distance certificate (`d_x` or `d_z`). -/
structure OrbitDistCert where
  n : ℕ
  sameStabs : List ℕ
  checks : List ℕ
  gens : List AutGen
  orbits : List OrbitEntry
  d : ℕ
  trees : List RefTree

/-- Support set in `Fin n` corresponding to bitmask `m : ℕ`. -/
def maskSet (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun q => m.testBit q.val

/-- Bitmask representation of `x : Pat n`. -/
def patMask {n : ℕ} (x : Pat n) : ℕ :=
  (List.finRange n).foldr (fun q acc => if x q = 1 then acc ||| 2 ^ q.val else acc) 0

/-- Hamming weight of `x : Pat n`. -/
def wtPat {n : ℕ} (x : Pat n) : ℕ :=
  (Finset.univ.filter fun q : Fin n => x q = 1).card

/-- `x : Pat n` lies in the `ZMod 2` rowspace of bitmasks `rows`. -/
def inSpan {n : ℕ} (rows : List ℕ) (x : Pat n) : Prop :=
  ∃ cs : Fin rows.length → ZMod 2, x = ∑ i, cs i • toPat n (rows.get i)

/-- Every nontrivial codeword in `ker(checks) \ span(sameStabs)` has Hamming weight `≥ d`. -/
def IsCSSMinDistance (n : ℕ) (sameStabs checks : List ℕ) (d : ℕ) : Prop :=
  ∀ x : Pat n, (∀ c ∈ checks, dot (toPat n c) x = 0) → ¬ inSpan sameStabs x → d ≤ wtPat x

/-- XOR of a list of row indices in `rows`. -/
def xorRows (rows : List ℕ) (idxs : List ℕ) : ℕ :=
  idxs.foldl (fun acc i => acc ^^^ rows.getD i 0) 0

lemma inSpan_zero {n : ℕ} (rows : List ℕ) : inSpan rows (0 : Pat n) :=
  ⟨0, by simp⟩

lemma inSpan_add {n : ℕ} (rows : List ℕ) {x y : Pat n}
    (hx : inSpan rows x) (hy : inSpan rows y) : inSpan rows (x + y) := by
  obtain ⟨cx, rfl⟩ := hx
  obtain ⟨cy, rfl⟩ := hy
  refine ⟨cx + cy, ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [add_smul]

lemma inSpan_row {n : ℕ} (rows : List ℕ) (i : ℕ) :
    inSpan rows (toPat n (rows.getD i 0)) := by
  by_cases hi : i < rows.length
  · refine ⟨fun j => if j.val = i then 1 else 0, ?_⟩
    have hgi : rows.getD i 0 = rows.get ⟨i, hi⟩ := by
      simp [List.getD_eq_getElem?_getD, hi]
    rw [hgi]
    simp only [ite_smul, one_smul, zero_smul]
    rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp
    · intro j _ hj
      have hne : j.val ≠ i := fun h => hj (Fin.ext h)
      simp [hne]
    · intro hmem; simp at hmem
  · have h0 : rows.getD i 0 = 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : rows.length ≤ i),
        Option.getD_none]
    rw [h0, toPat_zero]
    exact inSpan_zero rows

lemma toPat_xorRows_inSpan {n : ℕ} (rows idxs : List ℕ) :
    inSpan rows (toPat n (xorRows rows idxs)) := by
  unfold xorRows
  suffices h : ∀ (init : ℕ) (xs : List ℕ), inSpan rows (toPat n init) →
      inSpan rows (toPat n (xs.foldl (fun acc i => acc ^^^ rows.getD i 0) init)) by
    exact h 0 idxs (by rw [toPat_zero]; exact inSpan_zero rows)
  intro init xs hinit
  induction xs generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [toPat_xor]
    exact inSpan_add rows hinit (inSpan_row rows x)

/-- Permute bitmask `m` forward under bijection `g` (`g[q]` receives bit `q`). -/
def permMask (n : ℕ) (g : List ℕ) (m : ℕ) : ℕ :=
  (List.finRange n).foldl (fun acc q => if m.testBit q.val then acc ||| 2 ^ (g.getD q.val 0) else acc) 0

def applyWord (gens : List AutGen) (q : ℕ) (w : List ℕ) : ℕ :=
  w.foldl (fun cur gi => (gens.getD gi ⟨[], [], [], []⟩).perm.getD cur 0) q

def autGenOK (n : ℕ) (sameStabs checks : List ℕ) (g : AutGen) : Bool :=
  g.perm.length == n && g.inv.length == n &&
  (List.finRange n).all (fun q =>
    let p := g.perm.getD q.val n
    let v := g.inv.getD q.val n
    p < n && v < n && g.inv.getD p n == q.val && g.perm.getD v n == q.val) &&
  g.stabWits.length == sameStabs.length &&
  (sameStabs.zip g.stabWits).all (fun (row, wit) => permMask n g.inv row == xorRows sameStabs wit) &&
  g.checkWits.length == checks.length &&
  (checks.zip g.checkWits).all (fun (row, wit) => permMask n g.inv row == xorRows checks wit)

def orbitEntryOK (n : ℕ) (gens : List AutGen) (o : OrbitEntry) : Bool :=
  o.members.length == o.wordsToRoot.length &&
  o.root < n && o.root ∈ o.members &&
  (o.members.zip o.wordsToRoot).all (fun (q, w) =>
    q < n && w.all (fun gi => gi < gens.length) && applyWord gens q w == o.root) &&
  gens.all (fun g => o.members.all (fun q => g.perm.getD q n ∈ o.members))

def orbitsCoverOK (n : ℕ) (gens : List AutGen) (orbits : List OrbitEntry) : Bool :=
  orbits.all (orbitEntryOK n gens) &&
  (List.range n).all (fun q => orbits.any (fun o => q ∈ o.members))

/-- Qubits in `(checks.getD c 0)` not yet in forbidden mask `f_mask`. -/
def availQubits (n : ℕ) (chk f_mask : ℕ) : List (Fin n) :=
  (List.finRange n).filter fun q => chk.testBit q.val && !(f_mask.testBit q.val)

/-- Parity of `a &&& b` over the first `n` bits (`Bool`). -/
def maskDot (n a b : ℕ) : Bool := parN n (a &&& b)

/-- Verify disjointness of unforbidden supports across `cs`. -/
def checkDisjointChecks (n f_mask : ℕ) : List ℕ → List ℕ → List (Fin n) → Bool
  | _, [], _ => true
  | checks, c :: rest, seen =>
    let av := availQubits n (checks.getD c 0) f_mask
    av.all (fun q => !seen.contains q) && checkDisjointChecks n f_mask checks rest (seen ++ av)

/-- Verify children along branch qubits `qs`. -/
def verifyTree (n : ℕ) (sameStabs checks : List ℕ) (w_cap s_mask wt_s f_mask : ℕ) :
    RefTree → Bool
  | .leafStab coeffs =>
    (s_mask != 0) && (s_mask < 2 ^ n) &&
    checks.all (fun chk => !maskDot n chk s_mask) &&
    (xorRows sameStabs coeffs == s_mask)
  | .leafDeadCheck c =>
    c < checks.length &&
    maskDot n (checks.getD c 0) s_mask &&
    (availQubits n (checks.getD c 0) f_mask).isEmpty
  | .leafDisjoint cs =>
    (w_cap < wt_s + cs.length) &&
    cs.all (fun c => c < checks.length && maskDot n (checks.getD c 0) s_mask) &&
    checkDisjointChecks n f_mask checks cs []
  | .branch c children =>
    c < checks.length &&
    maskDot n (checks.getD c 0) s_mask &&
    let qs := availQubits n (checks.getD c 0) f_mask
    let rec checkKids : List (Fin n) → List RefTree → ℕ → ℕ → Bool
      | [], [], _, _ => true
      | q :: qs', tr :: trs', cur_s, cur_f =>
        let f' := cur_f ||| (2 ^ q.val)
        !(cur_f.testBit q.val) &&
        verifyTree n sameStabs checks w_cap (cur_s ||| 2 ^ q.val) (wt_s + 1) f' tr &&
        checkKids qs' trs' cur_s f'
      | _, _, _, _ => false
    checkKids qs children s_mask f_mask

def verifyTreesSequential (cert : OrbitDistCert) : Bool :=
  let rec go : List OrbitEntry → List RefTree → ℕ → Bool
    | [], [], _ => true
    | o :: os, tr :: trs, forb =>
      o.root < cert.n &&
      !(forb.testBit o.root) &&
      let s0 := 2 ^ o.root
      let f0 := forb ||| s0
      verifyTree cert.n cert.sameStabs cert.checks (cert.d - 1) s0 1 f0 tr &&
      let forb' := o.members.foldl (fun acc q => acc ||| 2 ^ q) forb
      go os trs forb'
    | _, _, _ => false
  go cert.orbits cert.trees 0

/-- Master kernel-checked CSS minimum distance verifier. -/
def verifyDistCert (cert : OrbitDistCert) : Bool :=
  (1 ≤ cert.d) &&
  cert.gens.all (autGenOK cert.n cert.sameStabs cert.checks) &&
  orbitsCoverOK cert.n cert.gens cert.orbits &&
  verifyTreesSequential cert

private def permFun (n : ℕ) (p : List ℕ) (q : Fin n) : Fin n :=
  if h : p.getD q.val n < n then ⟨p.getD q.val n, h⟩ else q

private lemma wtPat_perm {n : ℕ} (e : Equiv.Perm (Fin n)) (x : Pat n) :
    wtPat (fun q => x (e.symm q)) = wtPat x := by
  unfold wtPat
  refine Finset.card_bij (fun q _ => e.symm q) (fun q hq => ?_)
    (fun q1 _ q2 _ h => e.symm.injective h) (fun q hq => ⟨e q, ?_, by simp⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; simpa using hq

private lemma dot_perm_adj {n : ℕ} (e : Equiv.Perm (Fin n)) (u v : Pat n) :
    dot u (fun q => v (e.symm q)) = dot (fun q => u (e q)) v := by
  unfold dot
  exact Fintype.sum_equiv e.symm _ _ (fun q => by simp)

private lemma maskDot_eq_one_iff {n : ℕ} (c s : ℕ) :
    maskDot n c s = true ↔ dot (toPat n c) (toPat n s) = 1 := by
  rw [maskDot, dot_toPat]
  cases parN n (c &&& s) <;> simp [zb]

private lemma exists_testBit_of_ne_zero_lt {n s : ℕ} (hne : s ≠ 0) (hlt : s < 2 ^ n) :
    ∃ q : Fin n, s.testBit q.val = true := by
  by_contra h
  push Not at h
  apply hne
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.zero_testBit]
  by_cases hk : k < n
  · exact Bool.eq_false_iff.mpr (by simpa using h ⟨k, hk⟩)
  · exact Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))

private lemma dot_eq_one_exists_diff {n f_mask : ℕ} (chk s_mask : ℕ) (x : Pat n)
    (hx_ker : dot (toPat n chk) x = 0)
    (hs_one : dot (toPat n chk) (toPat n s_mask) = 1)
    (hs_sub : ∀ q : Fin n, s_mask.testBit q.val = true → x q = 1)
    (hf_sub : ∀ q : Fin n, f_mask.testBit q.val = true → s_mask.testBit q.val = false → x q = 0) :
    ∃ q : Fin n, chk.testBit q.val = true ∧ f_mask.testBit q.val = false ∧
      s_mask.testBit q.val = false ∧ x q = 1 := by
  have hdiff : dot (toPat n chk) (x + toPat n s_mask) = 1 := by
    rw [dot_add_right, hx_ker, hs_one, zero_add]
  have hex : ∃ q : Fin n, toPat n chk q * (x + toPat n s_mask) q ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : dot (toPat n chk) (x + toPat n s_mask) = 0 := Finset.sum_eq_zero fun q _ => hall q
    rw [h0] at hdiff
    exact absurd hdiff (by decide)
  obtain ⟨q, hq⟩ := hex
  have hchkq : chk.testBit q.val = true := by
    by_contra h0
    have hf : chk.testBit q.val = false := Bool.eq_false_iff.mpr h0
    simp [toPat, hf] at hq
  have hs0 : s_mask.testBit q.val = false := by
    by_contra h1
    have ht : s_mask.testBit q.val = true := by simpa using h1
    have hxq : x q = 1 := hs_sub q ht
    have hsq : toPat n s_mask q = 1 := by simp [toPat, ht]
    have hxplus : (x + toPat n s_mask) q = 0 := by
      simp [Pi.add_apply, hxq, hsq]; decide
    simp [hxplus] at hq
  have hxq1 : x q = 1 := by
    have hsq : toPat n s_mask q = 0 := by simp [toPat, hs0]
    rcases z2_cases (x q) with h | h
    · have : (x + toPat n s_mask) q = 0 := by simp [Pi.add_apply, h, hsq]
      simp [this] at hq
    · exact h
  have hfq0 : f_mask.testBit q.val = false := by
    by_contra h1
    have ht : f_mask.testBit q.val = true := by simpa using h1
    have := hf_sub q ht hs0
    rw [hxq1] at this
    exact absurd this (by decide)
  exact ⟨q, hchkq, hfq0, hs0, hxq1⟩

private lemma exists_subset_witness_of_disjoint {n f_mask : ℕ} {x_pred : Fin n → Prop}
    (checks cs : List ℕ) (seen : List (Fin n)) (S : Finset (Fin n))
    (hS : ∀ q ∈ S, q ∈ seen)
    (hdisj : checkDisjointChecks n f_mask checks cs seen = true)
    (hwitness : ∀ c ∈ cs, ∃ q ∈ availQubits n (checks.getD c 0) f_mask, x_pred q) :
    ∃ T : Finset (Fin n), Disjoint S T ∧ T.card = cs.length ∧ ∀ q ∈ T, x_pred q := by
  induction cs generalizing seen S with
  | nil => exact ⟨∅, Finset.disjoint_empty_right _, rfl, fun q hq => by simp at hq⟩
  | cons c rest ih =>
    simp only [checkDisjointChecks, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hdisj
    obtain ⟨hno, hrest⟩ := hdisj
    obtain ⟨qc, hqc_mem, hqc_p⟩ := hwitness c (by simp)
    have hnot_seen : ¬ seen.contains qc := by simpa using hno qc hqc_mem
    have hqc_notin_S : qc ∉ S := fun h => hnot_seen (by simpa using hS qc h)
    have hS' : ∀ q ∈ insert qc S, q ∈ seen ++ availQubits n (checks.getD c 0) f_mask := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hqS
      · exact List.mem_append_right _ hqc_mem
      · exact List.mem_append_left _ (hS q hqS)
    obtain ⟨T', hdisjT', hcardT', hpT'⟩ :=
      ih (seen ++ availQubits n (checks.getD c 0) f_mask) (insert qc S) hS' hrest
        (fun c' hc' => hwitness c' (by simp [hc']))
    have hqc_notin_T' : qc ∉ T' :=
      Finset.disjoint_left.mp hdisjT' (Finset.mem_insert_self qc S)
    refine ⟨insert qc T', Finset.disjoint_insert_right.mpr ⟨hqc_notin_S,
      Finset.disjoint_of_subset_left (Finset.subset_insert qc S) hdisjT'⟩,
      by simp [Finset.card_insert_of_notMem hqc_notin_T', hcardT'], fun q hq => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqT'
    · exact hqc_p
    · exact hpT' q hqT'

private theorem verifyTree_sound (n : ℕ) (sameStabs checks : List ℕ) (w_cap : ℕ)
    (tr : RefTree) (s_mask wt_s f_mask : ℕ)
    (hv : verifyTree n sameStabs checks w_cap s_mask wt_s f_mask tr = true)
    (hs_f : ∀ q : Fin n, s_mask.testBit q.val = true → f_mask.testBit q.val = true)
    (hcard : (Finset.univ.filter fun q : Fin n => s_mask.testBit q.val = true).card = wt_s)
    (x : Pat n)
    (hker : ∀ c ∈ checks, dot (toPat n c) x = 0)
    (hwt : wtPat x ≤ w_cap)
    (hns : ¬ inSpan sameStabs x)
    (hmin : ∀ y : Pat n, (∀ q : Fin n, y q = 1 → x q = 1) →
      (∀ c ∈ checks, dot (toPat n c) y = 0) → y = 0 ∨ y = x)
    (hs_sub : ∀ q : Fin n, s_mask.testBit q.val = true → x q = 1)
    (hf_sub : ∀ q : Fin n, f_mask.testBit q.val = true → s_mask.testBit q.val = false → x q = 0) :
    False := by
  match tr with
  | .leafStab coeffs =>
    simp only [verifyTree, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
      List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hv
    obtain ⟨⟨⟨hsne, hslt⟩, hsyn0⟩, hxor⟩ := hv
    have hsp : inSpan sameStabs (toPat n s_mask) := by
      rw [← hxor]; exact toPat_xorRows_inSpan sameStabs coeffs
    have hy_sub : ∀ q : Fin n, toPat n s_mask q = 1 → x q = 1 := by
      intro q hq
      simp only [toPat] at hq
      split_ifs at hq with hb
      · exact hs_sub q hb
      · exact absurd hq (by decide)
    have hy_ker : ∀ c ∈ checks, dot (toPat n c) (toPat n s_mask) = 0 := by
      intro c hc
      have hmd := hsyn0 c hc
      rw [maskDot] at hmd
      rw [dot_toPat]
      simp [hmd, zb]
    rcases hmin (toPat n s_mask) hy_sub hy_ker with h0 | heq
    · obtain ⟨q, hq⟩ := exists_testBit_of_ne_zero_lt hsne hslt
      have := congrFun h0 q
      simp [toPat, hq] at this
    · rw [← heq] at hns
      exact hns hsp
  | .leafDeadCheck c =>
    simp only [verifyTree, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hv
    obtain ⟨⟨hc, hdot⟩, hempty⟩ := hv
    have hcmem : checks.getD c 0 ∈ checks := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
      exact List.getElem_mem hc
    obtain ⟨q, hchkq, hfq0, _, _⟩ := dot_eq_one_exists_diff (checks.getD c 0) s_mask x
      (hker _ hcmem) ((maskDot_eq_one_iff _ _).mp hdot) hs_sub hf_sub
    have hqmem : q ∈ availQubits n (checks.getD c 0) f_mask := by
      simp only [availQubits, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
        Bool.not_eq_true']
      exact ⟨hchkq, hfq0⟩
    rw [hempty] at hqmem
    simp at hqmem
  | .leafDisjoint cs =>
    simp only [verifyTree, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
    obtain ⟨⟨hwlt, hcs⟩, hdisj⟩ := hv
    let S : Finset (Fin n) := Finset.univ.filter fun q : Fin n => s_mask.testBit q.val = true
    have hw_item : ∀ c ∈ cs, ∃ q ∈ availQubits n (checks.getD c 0) f_mask,
        s_mask.testBit q.val = false ∧ x q = 1 := by
      intro c hc
      obtain ⟨hclt, hdot⟩ := hcs c hc
      have hcmem : checks.getD c 0 ∈ checks := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hclt, Option.getD_some]
        exact List.getElem_mem hclt
      obtain ⟨q, hchkq, hfq0, hsq0, hxq1⟩ := dot_eq_one_exists_diff (checks.getD c 0) s_mask x
        (hker _ hcmem) ((maskDot_eq_one_iff _ _).mp hdot) hs_sub hf_sub
      refine ⟨q, ?_, hsq0, hxq1⟩
      simp only [availQubits, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
        Bool.not_eq_true']
      exact ⟨hchkq, hfq0⟩
    obtain ⟨T, _, hcardT, hpT⟩ :=
      exists_subset_witness_of_disjoint (n := n) (f_mask := f_mask) checks cs [] ∅
        (fun q hq => by simp at hq) hdisj
        (x_pred := fun q => s_mask.testBit q.val = false ∧ x q = 1) hw_item
    have hST_disj : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro q hqS hqT
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hqS
      exact absurd hqS (by simp [(hpT q hqT).1])
    have hsub_wt : S ∪ T ⊆ Finset.univ.filter fun q : Fin n => x q = 1 := by
      intro q hq
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rcases hq with hS | hT
      · exact hs_sub q (Finset.mem_filter.mp hS).2
      · exact (hpT q hT).2
    have hwt_ge : wt_s + cs.length ≤ wtPat x := by
      unfold wtPat
      calc
        wt_s + cs.length = S.card + T.card := by rw [hcard, hcardT]
        _ = (S ∪ T).card := (Finset.card_union_of_disjoint hST_disj).symm
        _ ≤ (Finset.univ.filter fun q : Fin n => x q = 1).card := Finset.card_le_card hsub_wt
    omega
  | .branch c children =>
    simp only [verifyTree, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨hc, hdot⟩, hkids⟩ := hv
    have hcmem : checks.getD c 0 ∈ checks := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
      exact List.getElem_mem hc
    obtain ⟨q_hit, hchkq, hfq0, _, hxq_hit⟩ := dot_eq_one_exists_diff (checks.getD c 0) s_mask x
      (hker _ hcmem) ((maskDot_eq_one_iff _ _).mp hdot) hs_sub hf_sub
    have hhit_mem : q_hit ∈ availQubits n (checks.getD c 0) f_mask := by
      simp only [availQubits, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
        Bool.not_eq_true']
      exact ⟨hchkq, hfq0⟩
    suffices hgo : ∀ (qs : List (Fin n)) (trs : List RefTree) (cur_f : ℕ),
        (verifyTree.checkKids n sameStabs checks w_cap wt_s qs trs s_mask cur_f = true) →
        (∀ tr ∈ trs, ∀ a b c',
          verifyTree n sameStabs checks w_cap a b c' tr = true →
          (∀ q : Fin n, a.testBit q.val = true → c'.testBit q.val = true) →
          (Finset.univ.filter fun q : Fin n => a.testBit q.val = true).card = b →
          (∀ q : Fin n, a.testBit q.val = true → x q = 1) →
          (∀ q : Fin n, c'.testBit q.val = true → a.testBit q.val = false → x q = 0) →
          False) →
        (∀ q : Fin n, s_mask.testBit q.val = true → cur_f.testBit q.val = true) →
        (∀ q : Fin n, cur_f.testBit q.val = true → s_mask.testBit q.val = false → x q = 0) →
        (∃ q ∈ qs, x q = 1) → False by
      exact hgo (availQubits n (checks.getD c 0) f_mask) children f_mask hkids
        (fun trChild hmem a b c' hvt hs' hc' hsa hfa =>
          verifyTree_sound n sameStabs checks w_cap trChild a b c' hvt hs' hc' x hker hwt hns hmin hsa hfa)
        hs_f hf_sub ⟨q_hit, hhit_mem, hxq_hit⟩
    intro qs trs cur_f hck hih hsf_cur hff_cur ⟨q0, hq0, hxq0⟩
    induction qs generalizing trs cur_f with
    | nil => simp at hq0
    | cons q qs' ihqs =>
      cases trs with
      | nil => simp [verifyTree.checkKids] at hck
      | cons tr trs' =>
        simp only [verifyTree.checkKids, Bool.and_eq_true, Bool.not_eq_true'] at hck
        obtain ⟨⟨hq_fresh, htr_ok⟩, hrest_ok⟩ := hck
        have hsq_false : s_mask.testBit q.val = false := by
          by_contra h1
          have ht : s_mask.testBit q.val = true := by simpa using h1
          have := hsf_cur q ht
          rw [hq_fresh] at this
          exact absurd this (by decide)
        by_cases hxq1 : x q = 1
        · have hs'_f : ∀ i : Fin n, (s_mask ||| 2 ^ q.val).testBit i.val = true →
              (cur_f ||| 2 ^ q.val).testBit i.val = true := by
            intro i hi
            rw [Nat.testBit_or, Bool.or_eq_true] at hi ⊢
            rcases hi with h | h
            · exact Or.inl (hsf_cur i h)
            · exact Or.inr h
          have hcard' : (Finset.univ.filter fun i : Fin n =>
              (s_mask ||| 2 ^ q.val).testBit i.val = true).card = wt_s + 1 := by
            have heq : (Finset.univ.filter fun i : Fin n =>
                (s_mask ||| 2 ^ q.val).testBit i.val = true) =
                insert q (Finset.univ.filter fun i : Fin n => s_mask.testBit i.val = true) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
              constructor
              · rintro (h | h)
                · exact Or.inr h
                · exact Or.inl (Fin.ext h.symm)
              · rintro (rfl | h)
                · exact Or.inr rfl
                · exact Or.inl h
            rw [heq, Finset.card_insert_of_notMem (by simp [hsq_false]), hcard]
          have hs'_sub : ∀ i : Fin n, (s_mask ||| 2 ^ q.val).testBit i.val = true → x i = 1 := by
            intro i hi
            rw [Nat.testBit_or, Bool.or_eq_true] at hi
            rcases hi with h | h
            · exact hs_sub i h
            · have hiq : i = q := by
                by_contra hne
                have hne' : q.val ≠ i.val := fun e => hne (Fin.ext e.symm)
                simp [hne'] at h
              subst hiq; exact hxq1
          have hf'_sub : ∀ i : Fin n, (cur_f ||| 2 ^ q.val).testBit i.val = true →
              (s_mask ||| 2 ^ q.val).testBit i.val = false → x i = 0 := by
            intro i hi hsi
            simp only [Nat.testBit_or, Bool.or_eq_false_iff] at hsi
            rw [Nat.testBit_or, Bool.or_eq_true] at hi
            rcases hi with hf | hq2
            · exact hff_cur i hf hsi.1
            · exfalso
              have := hsi.2
              rw [hq2] at this
              exact absurd this (by decide)
          exact hih tr (by simp) _ _ _ htr_ok hs'_f hcard' hs'_sub hf'_sub
        · have hxq0_q : x q = 0 := by
            rcases z2_cases (x q) with h | h
            · exact h
            · exact absurd h hxq1
          have hq0_tail : q0 ∈ qs' := by
            rcases List.mem_cons.mp hq0 with rfl | ht
            · exact absurd hxq0 hxq1
            · exact ht
          have hsf' : ∀ i : Fin n, s_mask.testBit i.val = true →
              (cur_f ||| 2 ^ q.val).testBit i.val = true := by
            intro i hi; rw [Nat.testBit_or, Bool.or_eq_true]; exact Or.inl (hsf_cur i hi)
          have hff' : ∀ i : Fin n, (cur_f ||| 2 ^ q.val).testBit i.val = true →
              s_mask.testBit i.val = false → x i = 0 := by
            intro i hi hsi
            rw [Nat.testBit_or, Bool.or_eq_true] at hi
            rcases hi with hf | hq2
            · exact hff_cur i hf hsi
            · have hiq : i = q := by
                by_contra hne
                have hne' : q.val ≠ i.val := fun e => hne (Fin.ext e.symm)
                simp [hne'] at hq2
              subst hiq; exact hxq0_q
          exact ihqs trs' (cur_f ||| 2 ^ q.val) hrest_ok
            (fun tr' htr' => hih tr' (by simp [htr'])) hsf' hff' hq0_tail
termination_by sizeOf tr

private lemma autGen_permEquiv {n : ℕ} {sameStabs checks : List ℕ} {g : AutGen}
    (hg : autGenOK n sameStabs checks g = true) :
    ∃ e : Equiv.Perm (Fin n),
      (∀ q : Fin n, (e q).val = g.perm.getD q.val n) ∧
      (∀ q : Fin n, (e.symm q).val = g.inv.getD q.val n) := by
  simp only [autGenOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hg
  have hmap := hg.1.1.1.1.2
  refine ⟨⟨permFun n g.perm, permFun n g.inv, fun q => ?_, fun q => ?_⟩, fun q => ?_, fun q => ?_⟩
  · have hq := hmap q (List.mem_finRange q)
    simp only [decide_eq_true_eq] at hq
    obtain ⟨⟨⟨hp, _⟩, hinvp⟩, _⟩ := hq
    dsimp only [permFun]
    rw [dif_pos hp]
    dsimp only
    rw [dif_pos (by rw [hinvp]; exact q.isLt)]
    exact Fin.ext hinvp
  · have hq := hmap q (List.mem_finRange q)
    simp only [decide_eq_true_eq] at hq
    obtain ⟨⟨⟨_, hv⟩, _⟩, hpinv⟩ := hq
    dsimp only [permFun]
    rw [dif_pos hv]
    dsimp only
    rw [dif_pos (by rw [hpinv]; exact q.isLt)]
    exact Fin.ext hpinv
  · have hq := hmap q (List.mem_finRange q)
    simp only [decide_eq_true_eq] at hq
    dsimp only [Equiv.coe_fn_mk, permFun]
    rw [dif_pos hq.1.1.1]
  · have hq := hmap q (List.mem_finRange q)
    simp only [decide_eq_true_eq] at hq
    dsimp only [Equiv.coe_fn_mk, Equiv.symm_mk, permFun]
    rw [dif_pos hq.1.1.2]

private lemma permMask_toPat {n : ℕ} {g : List ℕ} (e : Equiv.Perm (Fin n))
    (he : ∀ q : Fin n, (e q).val = g.getD q.val n)
    (hlen : g.length = n) (m : ℕ) :
    toPat n (permMask n g m) = fun q => toPat n m (e.symm q) := by
  unfold permMask
  have hfold : ∀ (l : List (Fin n)) (hl : l.Nodup) (acc : ℕ),
      (∀ i : Fin n, acc.testBit i.val = true → i ∉ l.map e) →
      ∀ i : Fin n,
        (l.foldl (fun a q => if m.testBit q.val then a ||| 2 ^ (g.getD q.val 0) else a) acc).testBit i.val =
          (acc.testBit i.val || (e.symm i ∈ l && m.testBit (e.symm i).val)) := by
    intro l hl acc hacc i
    induction l generalizing acc with
    | nil => simp
    | cons q qs ih =>
      simp only [List.foldl_cons]
      have hqnodup : qs.Nodup := (List.nodup_cons.mp hl).2
      have hqn : q ∉ qs := (List.nodup_cons.mp hl).1
      have hget : g.getD q.val 0 = (e q).val := by
        have hlt : q.val < g.length := hlen ▸ q.isLt
        have := he q
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at this ⊢
        exact this.symm
      rw [ih hqnodup]
      · simp only [List.mem_cons]
        by_cases hmq : m.testBit q.val = true
        · simp only [hmq, ↓reduceIte, hget, Nat.testBit_or, Nat.testBit_two_pow]
          by_cases hieq : e.symm i = q
          · subst hieq; simp [hmq]
          · have hneq : (e q).val ≠ i.val := fun h => hieq (e.symm_apply_eq.mpr (Fin.ext h).symm)
            simp [hieq, hneq]
        · have hmqf : m.testBit q.val = false := Bool.eq_false_iff.mpr hmq
          simp only [hmqf, Bool.false_eq_true, ↓reduceIte]
          by_cases hieq : e.symm i = q
          · subst hieq; simp [hmqf]
          · simp [hieq]
      · intro i' hi' hmem
        simp only [List.mem_map] at hmem
        obtain ⟨q', hq's, hqe⟩ := hmem
        by_cases hmq : m.testBit q.val = true
        · simp only [hmq, ↓reduceIte, hget, Nat.testBit_or, Nat.testBit_two_pow,
            Bool.or_eq_true, decide_eq_true_eq] at hi'
          rcases hi' with hacc' | heq
          · exact hacc i' hacc' (List.mem_map.mpr ⟨q', List.mem_cons_of_mem q hq's, hqe⟩)
          · have hqq' : q = q' := e.injective (Fin.ext (by rw [heq, hqe]))
            exact hqn (hqq' ▸ hq's)
        · exact hacc i' (by simpa [hmq] using hi') (List.mem_map.mpr ⟨q', List.mem_cons_of_mem q hq's, hqe⟩)
  funext q
  simp only [toPat]
  rw [hfold (List.finRange n) (List.nodup_finRange n) 0 (by simp)]
  simp [List.mem_finRange]

private lemma perm_mem_iff_of_maps {n : ℕ} (members : List ℕ) (e : Equiv.Perm (Fin n))
    (hmaps : ∀ q : Fin n, q.val ∈ members → (e q).val ∈ members) :
    ∀ q : Fin n, q.val ∈ members → (e.symm q).val ∈ members := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun q : Fin n => q.val ∈ members
  have himg_sub : S.image e ⊆ S := by
    intro r hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmaps q (Finset.mem_filter.mp hq).2⟩
  have himg_eq : S.image e = S :=
    Finset.eq_of_subset_of_card_le himg_sub
      (by rw [Finset.card_image_of_injective S e.injective])
  intro q hqm
  have hmem : q ∈ S.image e := by
    rw [himg_eq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqm⟩
  obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp hmem
  rw [← hreq, e.symm_apply_apply]
  exact (Finset.mem_filter.mp hr).2

private lemma dot_inSpan_zero {n : ℕ} (rows : List ℕ) (z y : Pat n)
    (hz : inSpan rows z) (hy : ∀ c ∈ rows, dot (toPat n c) y = 0) :
    dot z y = 0 := by
  obtain ⟨cs, rfl⟩ := hz
  unfold dot
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 : dot (toPat n (rows.get i)) y = 0 := hy _ (List.get_mem _ _)
  unfold dot at h0
  calc
    ∑ x, cs i * toPat n (rows.get i) x * y x
        = cs i * ∑ x, toPat n (rows.get i) x * y x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    _ = cs i * 0 := by rw [h0]
    _ = 0 := mul_zero _

/-- **Master Okada–Kasai distance theorem.** Every CSS distance certificate passing `verifyDistCert`
certifies `IsCSSMinDistance cert.n cert.sameStabs cert.checks cert.d`. -/
theorem orbitRefCert_sound (cert : OrbitDistCert) (hv : verifyDistCert cert = true) :
    IsCSSMinDistance cert.n cert.sameStabs cert.checks cert.d := by
  classical
  intro x0 hx0_ker hx0_ns
  by_contra hlt
  push Not at hlt
  let badSet : Finset (Pat cert.n) := Finset.univ.filter fun y =>
    (∀ c ∈ cert.checks, dot (toPat cert.n c) y = 0) ∧ ¬ inSpan cert.sameStabs y
  have hx0_mem : x0 ∈ badSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0_ker, hx0_ns⟩
  obtain ⟨x, hx_mem, hx_min⟩ := badSet.exists_min_image wtPat ⟨x0, hx0_mem⟩
  obtain ⟨hx_ker, hx_ns⟩ := (Finset.mem_filter.mp hx_mem).2
  have hwt_x : wtPat x ≤ cert.d - 1 := by
    have : wtPat x ≤ wtPat x0 := hx_min x0 hx0_mem
    omega
  have hx_minimal : ∀ y : Pat cert.n, (∀ q : Fin cert.n, y q = 1 → x q = 1) →
      (∀ c ∈ cert.checks, dot (toPat cert.n c) y = 0) → y = 0 ∨ y = x := by
    intro y hy_sub hy_ker
    by_cases hy0 : y = 0
    · exact Or.inl hy0
    · by_cases hyx : y = x
      · exact Or.inr hyx
      · exfalso
        have hlt_wt : wtPat y < wtPat x := by
          unfold wtPat
          refine Finset.card_lt_card ⟨fun q hq => ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hy_sub q hq
          · intro hsub
            apply hyx
            funext q
            rcases z2_cases (x q) with h0 | h1
            · by_contra hne
              have hy1 : y q = 1 := by rcases z2_cases (y q) with h | h <;> simp_all
              have := hy_sub q hy1; rw [h0] at this; exact absurd this (by decide)
            · have := hsub (a := q) (by simp [h1])
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
              rw [h1, this]
        by_cases hysp : inSpan cert.sameStabs y
        · have hxy_ker : ∀ c ∈ cert.checks, dot (toPat cert.n c) (x + y) = 0 := by
            intro c hc; rw [dot_add_right, hx_ker c hc, hy_ker c hc, add_zero]
          have hxy_ns : ¬ inSpan cert.sameStabs (x + y) := by
            intro hsp
            apply hx_ns
            have : x = (x + y) + y := by rw [add_assoc, pat_add_self, add_zero]
            rw [this]; exact inSpan_add cert.sameStabs hsp hysp
          have hxy_mem : x + y ∈ badSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy_ker, hxy_ns⟩
          have hsub_xy : (Finset.univ.filter fun q : Fin cert.n => (x + y) q = 1) ⊂
              (Finset.univ.filter fun q : Fin cert.n => x q = 1) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun q hq => ?_, fun heq => ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply] at hq ⊢
              rcases z2_cases (x q) with h0 | h1
              · rcases z2_cases (y q) with hy0' | hy1'
                · simp [h0, hy0'] at hq
                · have := hy_sub q hy1'; rw [h0] at this; exact absurd this (by decide)
              · exact h1
            · obtain ⟨q, hq⟩ : ∃ q, y q ≠ 0 := by
                by_contra h; push Not at h; exact hy0 (funext h)
              have hy1 : y q = 1 := by rcases z2_cases (y q) with h | h <;> simp_all
              have hxq1 : x q = 1 := hy_sub q hy1
              have hmem : q ∈ Finset.univ.filter fun q : Fin cert.n => (x + y) q = 1 := by
                rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxq1⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, hxq1, hy1] at hmem
              exact absurd hmem (by decide)
          exact absurd (hx_min (x + y) hxy_mem) (not_le_of_gt (Finset.card_lt_card hsub_xy))
        · have hy_mem : y ∈ badSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_ker, hysp⟩
          exact absurd (hx_min y hy_mem) (not_le_of_gt hlt_wt)
  simp only [verifyDistCert, Bool.and_eq_true, List.all_eq_true] at hv
  obtain ⟨⟨⟨hd1, hgens⟩, horbs⟩, hseq⟩ := hv
  simp only [orbitsCoverOK, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at horbs
  obtain ⟨horb_each, horb_cov⟩ := horbs
  have hgen_ok : ∀ g ∈ cert.gens, ∃ e : Equiv.Perm (Fin cert.n),
      (∀ q : Fin cert.n, (e q).val = g.perm.getD q.val cert.n) ∧
      (∀ y : Pat cert.n,
        (∀ c ∈ cert.checks, dot (toPat cert.n c) y = 0) →
        (∀ c ∈ cert.checks, dot (toPat cert.n c) (fun q => y (e.symm q)) = 0)) ∧
      (∀ y : Pat cert.n, inSpan cert.sameStabs y →
        inSpan cert.sameStabs (fun q => y (e q))) := by
    intro g hg
    have hgok := hgens g hg
    obtain ⟨e, he_p, he_v⟩ := autGen_permEquiv hgok
    simp only [autGenOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hgok
    have hvlen := hgok.1.1.1.1.1.2
    have hslen := hgok.1.1.1.2
    have hswits := hgok.1.1.2
    have hclen := hgok.1.2
    have hcwits := hgok.2
    refine ⟨e, he_p, ?_, ?_⟩
    · intro y hy c hc
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      have hcw_mem : (cert.checks[i], g.checkWits[i]'(hclen.symm ▸ hi)) ∈ cert.checks.zip g.checkWits := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp [hi, hclen], by simp⟩
      have hcw := hcwits _ hcw_mem
      have hto : toPat cert.n (permMask cert.n g.inv cert.checks[i]) =
          fun q => toPat cert.n cert.checks[i] (e q) := by
        simpa using permMask_toPat e.symm he_v hvlen cert.checks[i]
      rw [dot_perm_adj e, ← hto, hcw]
      exact dot_inSpan_zero cert.checks _ y (toPat_xorRows_inSpan cert.checks _) hy
    · intro y ⟨cs, hcs⟩
      have hrow_sp : ∀ i : Fin cert.sameStabs.length,
          inSpan cert.sameStabs (fun q => toPat cert.n (cert.sameStabs.get i) (e q)) := by
        intro i
        have hsw_mem : (cert.sameStabs[i.val], g.stabWits[i.val]'(hslen.symm ▸ i.isLt)) ∈
            cert.sameStabs.zip g.stabWits := by
          rw [List.mem_iff_getElem]
          exact ⟨i.val, by simp [i.isLt, hslen], by simp⟩
        have hsw := hswits _ hsw_mem
        have hto : toPat cert.n (permMask cert.n g.inv cert.sameStabs[i.val]) =
            fun q => toPat cert.n (cert.sameStabs.get i) (e q) := by
          simpa using permMask_toPat e.symm he_v hvlen cert.sameStabs[i.val]
        rw [← hto, hsw]
        exact toPat_xorRows_inSpan cert.sameStabs _
      rw [hcs]
      induction (Finset.univ : Finset (Fin cert.sameStabs.length)) using Finset.induction_on with
      | empty => exact inSpan_zero _
      | @insert a S ha ihS =>
        have hsplit : (fun q => (∑ i ∈ insert a S, cs i • toPat cert.n (cert.sameStabs.get i)) (e q)) =
            (fun q => (cs a • toPat cert.n (cert.sameStabs.get a)) (e q)) +
            (fun q => (∑ i ∈ S, cs i • toPat cert.n (cert.sameStabs.get i)) (e q)) := by
          funext q; simp [Finset.sum_insert ha]
        rw [hsplit]
        refine inSpan_add _ ?_ ihS
        rcases z2_cases (cs a) with h0 | h1
        · simp [h0]; exact inSpan_zero _
        · simpa [h1] using hrow_sp a
  have hword_ok : ∀ (q0 : Fin cert.n) (w : List ℕ), w.all (fun gi => gi < cert.gens.length) = true →
      ∃ e : Equiv.Perm (Fin cert.n),
        (e q0).val = applyWord cert.gens q0.val w ∧
        (∀ y : Pat cert.n, (∀ c ∈ cert.checks, dot (toPat cert.n c) y = 0) →
          ∀ c ∈ cert.checks, dot (toPat cert.n c) (fun q => y (e.symm q)) = 0) ∧
        (∀ y : Pat cert.n, inSpan cert.sameStabs y → inSpan cert.sameStabs (fun q => y (e q))) ∧
        (∀ o ∈ cert.orbits, ∀ q : Fin cert.n, q.val ∈ o.members → (e.symm q).val ∈ o.members) := by
    intro q0 w hw
    induction w generalizing q0 with
    | nil =>
      refine ⟨Equiv.refl _, rfl, fun _ hy => hy, fun _ hy => hy, fun _ _ _ hq => hq⟩
    | cons gi ws ih =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain ⟨hgi, hws⟩ := hw
      have hg_mem : cert.gens.getD gi ⟨[], [], [], []⟩ ∈ cert.gens := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgi, Option.getD_some]
        exact List.getElem_mem hgi
      obtain ⟨e1, he1_p, he1_ker, he1_sp⟩ := hgen_ok _ hg_mem
      obtain ⟨e2, he2_p, he2_ker, he2_sp, he2_orb⟩ := ih (e1 q0) hws
      have hperm1_orb : ∀ o ∈ cert.orbits, ∀ q : Fin cert.n,
          q.val ∈ o.members → (e1.symm q).val ∈ o.members := by
        intro o ho q hqm
        refine perm_mem_iff_of_maps o.members e1 (fun r hr => ?_) q hqm
        have ho_ok := horb_each o ho
        simp only [orbitEntryOK, Bool.and_eq_true, List.all_eq_true] at ho_ok
        have hgm := ho_ok.2 _ hg_mem r.val hr
        rw [he1_p r]
        simpa [applyWord] using hgm
      refine ⟨e1.trans e2, ?_, ?_, ?_, ?_⟩
      · have hlen_p : (cert.gens.getD gi ⟨[], [], [], []⟩).perm.length = cert.n := by
          have hgok := hgens _ hg_mem
          simp only [autGenOK, Bool.and_eq_true, beq_iff_eq] at hgok
          exact hgok.1.1.1.1.1.1
        have hlt : q0.val < (cert.gens.getD gi ⟨[], [], [], []⟩).perm.length := by
          rw [hlen_p]; exact q0.isLt
        have hget0 : (cert.gens.getD gi ⟨[], [], [], []⟩).perm.getD q0.val cert.n =
            (cert.gens.getD gi ⟨[], [], [], []⟩).perm.getD q0.val 0 := by
          simp only [List.getD_eq_getElem?_getD]
          have hlt' : q0.val < (cert.gens[gi]?.getD ⟨[], [], [], []⟩).perm.length := by
            simpa [List.getD_eq_getElem?_getD] using hlt
          simp [hlt']
        simp only [Equiv.trans_apply, he2_p, he1_p, hget0, applyWord, List.foldl_cons]
      · intro y hy c hc
        exact he2_ker _ (he1_ker y hy) c hc
      · intro y hy
        exact he1_sp _ (he2_sp y hy)
      · intro o ho q hqm
        exact hperm1_orb o ho (e2.symm q) (he2_orb o ho q hqm)
  -- Helper: transforming `x` by `e` preserves `badSet` and minimality
  have htrans_all : ∀ (w : List ℕ) (q0 : Fin cert.n),
      w.all (fun gi => gi < cert.gens.length) = true →
      x q0 = 1 →
      ∃ x' : Pat cert.n,
        (∀ c ∈ cert.checks, dot (toPat cert.n c) x' = 0) ∧
        wtPat x' ≤ cert.d - 1 ∧
        ¬ inSpan cert.sameStabs x' ∧
        (∀ y : Pat cert.n, (∀ q : Fin cert.n, y q = 1 → x' q = 1) →
          (∀ c ∈ cert.checks, dot (toPat cert.n c) y = 0) → y = 0 ∨ y = x') ∧
        (∀ o ∈ cert.orbits, (∀ q : Fin cert.n, q.val ∈ o.members → x q = 0) →
          ∀ q : Fin cert.n, q.val ∈ o.members → x' q = 0) ∧
        (∀ r : Fin cert.n, r.val = applyWord cert.gens q0.val w → x' r = 1) := by
    intro w q0 hw hxq0
    obtain ⟨e, he_q0, he_ker, he_sp, he_orb⟩ := hword_ok q0 w hw
    refine ⟨fun q => x (e.symm q), he_ker x hx_ker, ?_, ?_, ?_, ?_, ?_⟩
    · rw [wtPat_perm]; exact hwt_x
    · intro hsp; exact hx_ns (by simpa using he_sp _ hsp)
    · intro y hy_sub hy_ker
      have hy'_sub : ∀ q : Fin cert.n, (fun r => y (e r)) q = 1 → x q = 1 := by
        intro q hq; simpa using hy_sub (e q) (by simpa using hq)
      have hy'_ker : ∀ c ∈ cert.checks, dot (toPat cert.n c) (fun r => y (e r)) = 0 := by
        let K : Finset (Pat cert.n) := Finset.univ.filter fun z : Pat cert.n =>
          ∀ c ∈ cert.checks, dot (toPat cert.n c) z = 0
        let T : Pat cert.n → Pat cert.n := fun z q => z (e.symm q)
        have hT_inj : Function.Injective T := by
          intro a b hab
          funext r
          have := congrFun hab (e r)
          simpa [T] using this
        have hT_sub : K.image T ⊆ K := by
          intro z hz
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_ker u (Finset.mem_filter.mp hu).2⟩
        have hT_eq : K.image T = K :=
          Finset.eq_of_subset_of_card_le hT_sub
            (by rw [Finset.card_image_of_injective K hT_inj])
        have hyK : y ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_ker⟩
        have hy_img : y ∈ K.image T := by rw [hT_eq]; exact hyK
        obtain ⟨z, hzK, hz_eq⟩ := Finset.mem_image.mp hy_img
        have hzeq : (fun r => y (e r)) = z := by
          funext r
          simpa [T] using (congrFun hz_eq (e r)).symm
        rw [hzeq]
        exact (Finset.mem_filter.mp hzK).2
      rcases hx_minimal (fun r => y (e r)) hy'_sub hy'_ker with h0 | hx_eq
      · left
        funext q
        simpa using congrFun h0 (e.symm q)
      · right
        funext q
        simpa using congrFun hx_eq (e.symm q)
    · intro o ho hx0 q hqm
      exact hx0 (e.symm q) (he_orb o ho q hqm)
    · intro r hr
      have : r = e q0 := Fin.ext (hr.trans he_q0.symm)
      subst this; simpa using hxq0
  -- Walk sequentially through `cert.orbits` and `cert.trees`
  have hfold_testBit : ∀ (ms : List ℕ) (acc : ℕ) (k : ℕ),
      (ms.foldl (fun a m => a ||| 2 ^ m) acc).testBit k = true ↔
        acc.testBit k = true ∨ k ∈ ms := by
    intro ms
    induction ms with
    | nil => intro acc k; simp
    | cons m ms ih =>
      intro acc k
      rw [List.foldl_cons, ih, Nat.testBit_or, Nat.testBit_two_pow,
        Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
      tauto
  have hgo_contra : ∀ (os : List OrbitEntry) (trs : List RefTree) (forb : ℕ),
      (∀ o ∈ os, o ∈ cert.orbits) →
      verifyTreesSequential.go cert os trs forb = true →
      (∀ q : Fin cert.n, forb.testBit q.val = true →
        ∃ o' ∈ cert.orbits, q.val ∈ o'.members ∧ ∀ r : Fin cert.n, r.val ∈ o'.members → x r = 0) →
      ∀ o ∈ os, ∀ q : Fin cert.n, q.val ∈ o.members → x q = 0 := by
    intro os
    induction os with
    | nil => intro trs forb _ _ _ o ho; simp at ho
    | cons o os ih =>
      intro trs forb hos_sub hgo hforb_ok
      cases trs with
      | nil => simp [verifyTreesSequential.go] at hgo
      | cons tr trs' =>
        simp only [verifyTreesSequential.go, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq] at hgo
        have hroot : o.root < cert.n := hgo.1.1
        have hvt := hgo.2.1
        have hrest := hgo.2.2
        have ho_mem : o ∈ cert.orbits := hos_sub o (by simp)
        have ho_ok := horb_each o ho_mem
        have ho_zero : ∀ q : Fin cert.n, q.val ∈ o.members → x q = 0 := by
          intro q hqm
          rcases z2_cases (x q) with hq0 | hq1
          · exact hq0
          · exfalso
            simp only [orbitEntryOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ho_ok
            have hlen := ho_ok.1.1.1.1
            have hzip := ho_ok.1.2
            obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hqm
            let w := o.wordsToRoot[i]'(hlen.symm ▸ hi_lt)
            have hzw_mem : (q.val, w) ∈ o.members.zip o.wordsToRoot := by
              rw [List.mem_iff_getElem]
              exact ⟨i, by rw [List.length_zip, hlen, min_self, ← hlen]; exact hi_lt,
                by simp [hi_eq, w]⟩
            have hzw := hzip _ hzw_mem
            have hw_all : w.all (fun gi => gi < cert.gens.length) = true :=
              List.all_eq_true.mpr (by simpa [decide_eq_true_eq] using hzw.1.2)
            have hw_root := hzw.2
            obtain ⟨x', hx'_ker, hx'_wt, hx'_ns, hx'_min, hx'_orb, hx'_root⟩ :=
              htrans_all w q hw_all hq1
            let s0 := 2 ^ o.root
            let f0 := forb ||| s0
            have hs0_f0 : ∀ r : Fin cert.n, s0.testBit r.val = true → f0.testBit r.val = true := by
              intro r hr; simp [f0, Nat.testBit_or, hr]
            have hs0_card : (Finset.univ.filter fun r : Fin cert.n => s0.testBit r.val = true).card = 1 := by
              have hset : (Finset.univ.filter fun r : Fin cert.n => s0.testBit r.val = true) =
                  {⟨o.root, hroot⟩} := by
                ext r
                simp only [s0, Finset.mem_filter, Finset.mem_univ, true_and,
                  Nat.testBit_two_pow, decide_eq_true_eq, Finset.mem_singleton, Fin.ext_iff]
                exact eq_comm
              rw [hset, Finset.card_singleton]
            have hs0_sub : ∀ r : Fin cert.n, s0.testBit r.val = true → x' r = 1 := by
              intro r hr
              simp only [s0, Nat.testBit_two_pow, decide_eq_true_eq] at hr
              exact hx'_root r (hr.symm.trans hw_root.symm)
            have hf0_sub : ∀ r : Fin cert.n,
                f0.testBit r.val = true → s0.testBit r.val = false → x' r = 0 := by
              intro r hf0 hs0_f
              simp only [f0, Nat.testBit_or, hs0_f, Bool.or_false] at hf0
              obtain ⟨o', ho'_mem, hr_mem, ho'_zero⟩ := hforb_ok r hf0
              exact hx'_orb o' ho'_mem ho'_zero r hr_mem
            exact verifyTree_sound cert.n cert.sameStabs cert.checks (cert.d - 1)
              tr s0 1 f0 hvt hs0_f0 hs0_card x' hx'_ker hx'_wt hx'_ns hx'_min hs0_sub hf0_sub
        have hforb'_ok : ∀ q : Fin cert.n,
            (o.members.foldl (fun acc q => acc ||| 2 ^ q) forb).testBit q.val = true →
            ∃ o' ∈ cert.orbits, q.val ∈ o'.members ∧ ∀ r : Fin cert.n, r.val ∈ o'.members → x r = 0 := by
          intro q hq
          rw [hfold_testBit] at hq
          rcases hq with hq_forb | hq_o
          · exact hforb_ok q hq_forb
          · exact ⟨o, ho_mem, hq_o, ho_zero⟩
        intro o' ho' q hqm
        rcases List.mem_cons.mp ho' with rfl | ho'_rest
        · exact ho_zero q hqm
        · exact ih trs' (o.members.foldl (fun acc q => acc ||| 2 ^ q) forb)
            (fun a ha => hos_sub a (List.mem_cons_of_mem _ ha)) hrest hforb'_ok o' ho'_rest q hqm
  have hx_all_zero : x = 0 := by
    funext q
    obtain ⟨o, ho_mem, hq_mem⟩ := horb_cov q.val (List.mem_range.mpr q.isLt)
    exact hgo_contra cert.orbits cert.trees 0 (fun _ h => h) hseq
      (fun q hq => by simp at hq) o ho_mem q (by simpa using hq_mem)
  apply hx_ns
  rw [hx_all_zero]
  exact inSpan_zero _

end OrbitRefutation

end HR
end FTQC
