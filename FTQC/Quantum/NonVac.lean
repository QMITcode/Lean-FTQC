/-
# Non-vacuity tools

* `bern`: the independent law (each location faulty with probability `p`); it is a law
  (`bern_sum`) and local-stochastic with weight `p` (`bern_LS`).
* `pauliOp`: the Pauli `X^a Z^b` as a local operator; it is an isometry and acts as `pop a b`.
* `pauliAdv`: the adversary that applies prescribed Paulis on a fault set `F0` and the
  identity elsewhere; on `F0` its run is the Pauli-inserted run (`runK_pauliAdv`).
* `recProb_sum`: the record distribution given `F` sums to one.
* `failProb_pos`: if some record with nonzero amplitude under the insertion decodes wrongly, the
  failure probability under `bern p`, `0 < p < 1`, is positive.
-/
import Mathlib
import FTQC.Quantum.DP

namespace FTQC

namespace Q

open Finset

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ## The independent law -/

/-- the independent law on fault sets -/
noncomputable def bern {S : Type*} [Fintype S] (p : ℝ) (F : Finset S) : ℝ :=
  p ^ F.card * (1 - p) ^ (Fintype.card S - F.card)

lemma bern_nonneg {S : Type*} [Fintype S] {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (F : Finset S) :
    0 ≤ bern p F := by
  unfold bern; have : 0 ≤ 1 - p := by linarith
  positivity

lemma bern_sum {S : Type*} [Fintype S] [DecidableEq S] (p : ℝ) : ∑ F : Finset S, bern p F = 1 := by
  unfold bern
  have := Finset.sum_pow_mul_eq_add_pow p (1 - p) (univ : Finset S)
  rw [show p + (1 - p) = 1 by ring, one_pow, Finset.powerset_univ] at this
  simpa [Finset.card_univ] using this

lemma bern_LS {S : Type*} [Fintype S] [DecidableEq S] (p : ℝ) :
    CoverAlgebra.LS (bern p) (fun _ : S => p) := by
  intro G
  apply le_of_eq
  unfold CoverAlgebra.Pr CoverAlgebra.wpow bern
  rw [Finset.prod_const]
  have himg : univ.filter (fun F => G ⊆ F) = (Gᶜ.powerset).image (fun H => G ∪ H) := by
    ext F
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_powerset]
    constructor
    · intro h
      refine ⟨F \ G, fun x hx => ?_, Finset.union_sdiff_of_subset h⟩
      simp only [mem_sdiff] at hx; simpa using hx.2
    · rintro ⟨H, _, rfl⟩; exact Finset.subset_union_left
  rw [himg, Finset.sum_image]
  · have hcard : ∀ H ∈ Gᶜ.powerset, (G ∪ H).card = G.card + H.card := by
      intro H hH
      rw [Finset.card_union_of_disjoint]
      rw [mem_powerset] at hH
      exact Finset.disjoint_of_subset_right hH disjoint_compl_right
    rw [Finset.sum_congr rfl (fun H hH => by rw [hcard H hH])]
    have hG : Fintype.card S = G.card + Gᶜ.card := by
      rw [Finset.card_compl]; have := Finset.card_le_univ G; omega
    have : ∀ H ∈ Gᶜ.powerset, p ^ (G.card + H.card) * (1 - p) ^ (Fintype.card S - (G.card + H.card))
        = p ^ G.card * (p ^ H.card * (1 - p) ^ (Gᶜ.card - H.card)) := by
      intro H _
      rw [pow_add, hG, show G.card + Gᶜ.card - (G.card + H.card) = Gᶜ.card - H.card by omega]
      ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow,
      show p + (1 - p) = 1 by ring, one_pow, mul_one]
  · intro H1 h1 H2 h2 heq
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at h1 h2
    have e1 : (G ∪ H1) \ G = H1 := by
      rw [Finset.union_sdiff_left]; exact Finset.sdiff_eq_self_of_disjoint
        (Finset.disjoint_of_subset_left h1 disjoint_compl_left)
    have e2 : (G ∪ H2) \ G = H2 := by
      rw [Finset.union_sdiff_left]; exact Finset.sdiff_eq_self_of_disjoint
        (Finset.disjoint_of_subset_left h2 disjoint_compl_left)
    simp only at heq
    rw [← e1, ← e2, heq]

/-! ## Pauli faults as local operators -/

/-- `X^a Z^b` on the qubits `A` (with `a, b` supported in `A`), trivial on the environment -/
def pauliOp {E : Type*} [DecidableEq E] (A : Finset (Fin n)) (a b : Pat n) : LocalOp n E :=
  ⟨A, fun c a' e e' => if a' = c + a ∧ e = e' then sgn (dot b (c + a)) else 0⟩

lemma proj_add_supported {A : Finset (Fin n)} {a : Pat n} (ha : a ∈ supported A) (x : Pat n) :
    proj A (x + a) = proj A x + a := by
  funext i
  simp only [supported, mem_filter, mem_univ, true_and] at ha
  by_cases hi : i ∈ A
  · simp [proj, hi]
  · simp [proj, hi, ha i hi]

lemma pauliOp_act {E : Type*} [Fintype E] [DecidableEq E] {A : Finset (Fin n)} {a b : Pat n}
    (ha : a ∈ supported A) (hb : b ∈ supported A) (ψ : Vec n E) :
    (pauliOp A a b).act ψ = pop a b ψ := by
  funext x e
  simp only [LocalOp.act, pauliOp, pop]
  rw [Finset.sum_eq_single (proj A x + a)]
  · rw [Finset.sum_eq_single e]
    · simp only [and_self, if_true]
      congr 1
      · rw [dot_supported_eq hb (x + a), proj_add_supported ha]
      · congr 1
        rw [pat_sub, show x + proj A x + (proj A x + a) = x + a + (proj A x + proj A x) by abel,
          pat_add_self, add_zero]
    · intro e' _ he'; simp [Ne.symm he']
    · simp
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun e' _ => ?_
    simp [ha']
  · intro h; exact absurd (add_supported (proj_supported A x) ha) h

lemma nsq_pop {E : Type*} [Fintype E] (a b : Pat n) (ψ : Vec n E) : nsq (pop a b ψ) = nsq ψ := by
  unfold nsq pop
  have : ∀ x, ∑ e, ‖sgn (dot b (x + a)) * ψ (x + a) e‖ ^ 2 = ∑ e, ‖ψ (x + a) e‖ ^ 2 := by
    intro x
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [norm_mul]
    rcases z2_cases (dot b (x + a)) with h | h <;> simp [h]
  rw [Finset.sum_congr rfl (fun x _ => this x)]
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

lemma pauliOp_isometric {E : Type*} [Fintype E] [DecidableEq E] {A : Finset (Fin n)}
    {a b : Pat n} (ha : a ∈ supported A) (hb : b ∈ supported A) :
    (pauliOp A a b : LocalOp n E).Isometric := by
  intro ψ; rw [pauliOp_act ha hb, nsq_pop]

/-- prescribed Paulis on the fault set `F0`, the identity elsewhere -/
noncomputable def pauliAdv (C : Circuit n) (E : Type*) [DecidableEq E] (F0 : Finset (Loc C))
    (τ : Loc C → Pat n × Pat n) : Adversary C E :=
  fun F ℓ => pauliOp (C.locs.get ℓ).qubits.toFinset (if F = F0 then (τ ℓ).1 else 0)
    (if F = F0 then (τ ℓ).2 else 0)

lemma zero_supported (A : Finset (Fin n)) : (0 : Pat n) ∈ supported A := by simp [supported]

lemma pauliAdv_valid (C : Circuit n) (E : Type*) [Fintype E] [DecidableEq E]
    (F0 : Finset (Loc C)) (τ : Loc C → Pat n × Pat n)
    (hτ : ∀ ℓ, (τ ℓ).1 ∈ supported (C.locs.get ℓ).qubits.toFinset ∧
      (τ ℓ).2 ∈ supported (C.locs.get ℓ).qubits.toFinset) :
    (pauliAdv C E F0 τ).Valid := by
  intro F ℓ
  refine ⟨rfl, ?_⟩
  unfold pauliAdv
  split_ifs
  · exact pauliOp_isometric (hτ ℓ).1 (hτ ℓ).2
  · exact pauliOp_isometric (zero_supported _) (zero_supported _)

/-- the insertion of `pauliAdv` on `F0` -/
def insOf (C : Circuit n) (F0 : Finset (Loc C)) (τ : Loc C → Pat n × Pat n) :
    ℕ → Pat n × Pat n :=
  fun k => if h : k < C.locs.length then (if (⟨k, h⟩ : Loc C) ∈ F0 then τ ⟨k, h⟩ else 0) else 0

lemma runK_pauliAdv (C : Circuit n) {E : Type*} [Fintype E] [DecidableEq E]
    (F0 : Finset (Loc C)) (τ : Loc C → Pat n × Pat n)
    (hτ : ∀ ℓ, (τ ℓ).1 ∈ supported (C.locs.get ℓ).qubits.toFinset ∧
      (τ ℓ).2 ∈ supported (C.locs.get ℓ).qubits.toFinset)
    (ψ0 : Vec n E) (k : ℕ) :
    runK C (pauliAdv C E F0 τ) F0 ψ0 k = prun C (insOf C F0 τ) ψ0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [runK_succ]
    simp only [stepK, prun]
    split_ifs with h hF
    · rw [ih]
      simp only [pauliAdv, if_true]
      rw [pauliOp_act (hτ _).1 (hτ _).2]
      simp [insOf, h, hF]
    · rw [ih]; simp [insOf, h, hF, pop_zero]
    · exact ih

/-! ## Normalization and positivity -/

lemma recProb_sum (C : Circuit n) (hC : CXOk C) {E : Type*} [Fintype E] (adv : Adversary C E)
    (hadv : adv.Valid) (F : Finset (Loc C)) (e0 : E → ℂ) (he0 : ∑ e, ‖e0 e‖ ^ 2 = 1) :
    ∑ r, recProb C adv F e0 r = 1 := by
  show nsq (final C adv F e0) = 1
  unfold final; rw [nsq_runK C hC adv hadv, nsq_init, he0]

/-- the frame of a sum of insertions -/
lemma frame_add (C : Circuit n) (σ τ : ℕ → Pat n × Pat n) (f g : Pat n × Pat n) (k : ℕ) :
    frame C (σ + τ) (f + g) k = frame C σ f k + frame C τ g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [frame]
    split_ifs
    · rw [ih, Op.fwd_add, Pi.add_apply]; abel
    · exact ih

/-- the detector bits of a bitmask record -/
def detBitsN (n : ℕ) (rows : List ℕ) (u : ℕ) : ℕ :=
  rows.foldr (fun w acc => Nat.bit (parN n (w &&& u)) acc) 0

lemma detBits_toPat (rows : List ℕ) (u : ℕ) : detBits rows (toPat n u) = detBitsN n rows u := by
  induction rows with
  | nil => rfl
  | cons w ws ih =>
    simp only [detBits, detBitsN, List.foldr_cons] at ih ⊢
    rw [ih, dot_toPat]
    cases parN n (w &&& u) <;> simp [zb]

theorem failProb_pos (C : Circuit n) (hC : CXOk C) (rows certs : List ℕ) (G : ℕ → ℕ) (ans : ℕ)
    (hdet : detsOK C.locs rows certs = true) (F0 : Finset (Loc C)) (τ : Loc C → Pat n × Pat n)
    (hτ : ∀ ℓ, (τ ℓ).1 ∈ supported (C.locs.get ℓ).qubits.toFinset ∧
      (τ ℓ).2 ∈ supported (C.locs.get ℓ).qubits.toFinset)
    (hbad : G (detBits rows (frame C (insOf C F0 τ) 0 C.locs.length).1) ≠ ans)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    0 < failProb C (bern p) (pauliAdv C Unit F0 τ) (fun _ _ => 1) (decoderB rows G) ans := by
  set σ := insOf C F0 τ
  set U := (frame C σ 0 C.locs.length).1
  -- a record of the ideal run
  have hn : nsq (irun C (init0 : Vec n Unit) C.locs.length) = 1 := by
    have := nsq_runK C hC (pauliAdv C Unit ∅ τ) (pauliAdv_valid C Unit ∅ τ hτ) ∅
      (init0 : Vec n Unit) C.locs.length
    rw [show runK C (pauliAdv C Unit ∅ τ) ∅ init0 C.locs.length = irun C init0 C.locs.length from by
      rw [runK_pauliAdv C ∅ τ hτ]
      unfold irun; congr 1; funext k; simp [insOf]] at this
    rw [this, init0, nsq_init]; simp
  obtain ⟨r0, hr0⟩ : ∃ r0, irun C (init0 : Vec n Unit) C.locs.length r0 () ≠ 0 := by
    by_contra h; push Not at h
    have : nsq (irun C (init0 : Vec n Unit) C.locs.length) = 0 := by
      unfold nsq; simp [h]
    rw [hn] at this; exact one_ne_zero this
  -- the record `r0 + U` has nonzero amplitude under the insertion and decodes wrongly
  have hsh := shift C hC σ 0 (init0 : Vec n Unit) C.locs.length
  rw [pop_zero_zero'] at hsh
  have hamp : prun C σ init0 C.locs.length (r0 + U) () ≠ 0 := by
    rw [hsh]
    simp only [pop, Pi.smul_apply, smul_eq_mul]
    rw [show r0 + U + (frame C σ 0 C.locs.length).1 = r0 by
      simp only [U]; rw [add_assoc, pat_add_self, add_zero]]
    exact mul_ne_zero (sgn_ne_zero _) (mul_ne_zero (sgn_ne_zero _) hr0)
  have hdec : decoderB rows G (r0 + U) ≠ ans := by
    unfold decoderB
    rw [detBits_congr rows (r0 + U) U (fun w hw => by
      rw [dot_add_right, detsOK_sound C hC rows certs hdet w hw r0 hr0, zero_add])]
    exact hbad
  -- the failure probability is at least the contribution of `F0` and `r0 + U`
  unfold failProb
  have hterm : 0 < bern p F0 * ∑ r, (if decoderB rows G r ≠ ans then
      recProb C (pauliAdv C Unit F0 τ) F0 ((fun _ _ => (1 : ℂ)) F0) r else 0) := by
    apply mul_pos
    · unfold bern; have : 0 < 1 - p := by linarith
      positivity
    · apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun r => if decoderB rows G r ≠ ans then
        recProb C (pauliAdv C Unit F0 τ) F0 ((fun _ _ => (1 : ℂ)) F0) r else 0)
        (fun r _ => by
          dsimp only; split_ifs
          · exact Finset.sum_nonneg fun e _ => by positivity
          · exact le_rfl) (Finset.mem_univ (r0 + U)))
      simp only [hdec, ne_eq, not_false_eq_true, if_true]
      unfold recProb final
      rw [init_eq_lift, runK_pauliAdv C F0 τ hτ]
      simp only [Fintype.univ_unit, Finset.sum_singleton]
      have : prun C σ (lift init0 (fun _ : Unit => (1 : ℂ))) C.locs.length (r0 + U) () ≠ 0 := by
        have hl : lift init0 (fun _ : Unit => (1 : ℂ)) = (init0 : Vec n Unit) := by
          funext x e; simp [lift]
        rw [hl]; exact hamp
      positivity
  refine lt_of_lt_of_le hterm ?_
  apply Finset.single_le_sum (f := fun F => bern p F * ∑ r, (if decoderB rows G r ≠ ans then
      recProb C (pauliAdv C Unit F0 τ) F ((fun _ _ => (1 : ℂ)) F) r else 0))
    _ (Finset.mem_univ F0)
  intro F _
  apply mul_nonneg (bern_nonneg hp0.le hp1.le F)
  refine Finset.sum_nonneg fun r _ => ?_
  split_ifs
  · exact Finset.sum_nonneg fun e _ => by positivity
  · exact le_rfl

end Q

end FTQC
