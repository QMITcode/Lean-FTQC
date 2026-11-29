/-
# From Pauli insertions to arbitrary faults

* `char_sum`: `∑_{b supported in A} (-1)^{b·y}` vanishes unless `y` vanishes on `A`.
* `localOp_lift`: a local operator applied to `s ⊗ φ` is a sum of `(X^d Z^b s) ⊗ φ_{d,b}` with
  `d, b` supported in `A` (the Pauli expansion of an operator on `A ⊗ E`).
* `runK_mem_span`: the noisy run with faults `F` lies in the span of the vectors
  `(Pauli-inserted run) ⊗ φ` over insertions supported on `F`.
* `nsq_final`: the noisy run preserves the norm (ideal operations and faults are isometries).
* `failProb_le`: if, for every fault set outside `Bad` and every Pauli insertion supported on it,
  every record with nonzero amplitude decodes to `ans`, then `failProb ≤ Pr[Bad]`.
-/
import Mathlib
import FTQC.Quantum.Shift

namespace FTQC

namespace Q

open Finset

set_option linter.unusedSectionVars false

variable {n : ℕ} {E : Type*}

/-! ## Tensor products with the environment -/

/-- `s ⊗ φ` for a system vector `s` (environment `Unit`) -/
def lift (s : Vec n Unit) (φ : E → ℂ) : Vec n E := fun x e => s x () * φ e

lemma act_lift (op : Op n) (s : Vec n Unit) (φ : E → ℂ) :
    op.act (lift s φ) = lift (op.act s) φ := by
  cases op <;> funext x e <;> simp [Op.act, lift, hadamard] <;> ring

lemma pop_lift (a b : Pat n) (s : Vec n Unit) (φ : E → ℂ) :
    pop a b (lift s φ) = lift (pop a b s) φ := by
  funext x e; simp [pop, lift]; ring

/-! ## Character sums -/

lemma single_supported {A : Finset (Fin n)} {i : Fin n} (hi : i ∈ A) : single i ∈ supported A := by
  simp only [supported, mem_filter, mem_univ, true_and]
  intro j hj
  have : j ≠ i := fun h => hj (h ▸ hi)
  simp [single, Pi.single_apply, this]

lemma add_supported {A : Finset (Fin n)} {a b : Pat n} (ha : a ∈ supported A)
    (hb : b ∈ supported A) : a + b ∈ supported A := by
  simp only [supported, mem_filter, mem_univ, true_and] at *
  intro j hj; simp [ha j hj, hb j hj]

lemma proj_supported (A : Finset (Fin n)) (x : Pat n) : proj A x ∈ supported A := by
  simp only [supported, mem_filter, mem_univ, true_and]
  intro j hj; simp [proj, hj]

lemma dot_supported_eq {A : Finset (Fin n)} {b : Pat n} (hb : b ∈ supported A) (y : Pat n) :
    dot b y = dot b (proj A y) := by
  simp only [supported, mem_filter, mem_univ, true_and] at hb
  unfold dot
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ A
  · simp [proj, hi]
  · simp [hb i hi]

theorem char_sum (A : Finset (Fin n)) (y : Pat n) :
    ∑ b ∈ supported A, sgn (dot b y) =
      if proj A y = 0 then ((supported A).card : ℂ) else 0 := by
  split_ifs with hy
  · rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [dot_supported_eq hb, hy]; simp
  · obtain ⟨i, hi⟩ : ∃ i, proj A y i ≠ 0 := by
      by_contra h; push_neg at h; exact hy (funext h)
    have hiA : i ∈ A := by by_contra h; simp [proj, h] at hi
    have hyi : y i = 1 := by
      have : proj A y i = y i := by simp [proj, hiA]
      rcases z2_cases (y i) with h | h
      · rw [this, h] at hi; exact absurd rfl hi
      · exact h
    set S := ∑ b ∈ supported A, sgn (dot b y)
    have hS : S = -S := by
      have : S = ∑ b ∈ supported A, sgn (dot (b + single i) y) := by
        refine Finset.sum_nbij' (fun b => b + single i) (fun b => b + single i) ?_ ?_ ?_ ?_ ?_
        · intro b hb; exact add_supported hb (single_supported hiA)
        · intro b hb; exact add_supported hb (single_supported hiA)
        · intro b _; simp only; rw [add_assoc, pat_add_self, add_zero]
        · intro b _; simp only; rw [add_assoc, pat_add_self, add_zero]
        · intro b _; simp only; rw [add_assoc, pat_add_self, add_zero]
      calc S = ∑ b ∈ supported A, sgn (dot (b + single i) y) := this
        _ = ∑ b ∈ supported A, -sgn (dot b y) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [dot_add_left, dot_single_left, hyi, sgn_add]; simp
        _ = -S := Finset.sum_neg_distrib _
    have : (2 : ℂ) * S = 0 := by linear_combination hS
    simpa using this

lemma card_supported_ne_zero (A : Finset (Fin n)) : ((supported A).card : ℂ) ≠ 0 := by
  have : (0 : Pat n) ∈ supported A := by simp [supported]
  exact_mod_cast (Finset.card_pos.mpr ⟨_, this⟩).ne'

/-! ## The Pauli expansion of a local operator -/

variable [Fintype E]

/-- the environment vectors of the Pauli expansion -/
noncomputable def expCoef (K : LocalOp n E) (φ : E → ℂ) (d b : Pat n) : E → ℂ :=
  fun e => (1 / ((supported K.A).card : ℂ)) *
    ∑ c ∈ supported K.A, sgn (dot b (d + c)) * ∑ e', K.κ c (d + c) e e' * φ e'

theorem localOp_lift (K : LocalOp n E) (s : Vec n Unit) (φ : E → ℂ) :
    K.act (lift s φ) = ∑ d ∈ supported K.A, ∑ b ∈ supported K.A,
      lift (pop d b s) (expCoef K φ d b) := by
  funext x e
  simp only [LocalOp.act, lift, Finset.sum_apply, pop, expCoef]
  set A := K.A
  set N := ((supported A).card : ℂ)
  have hN : N ≠ 0 := card_supported_ne_zero A
  set c0 := proj A x
  have hc0 : c0 ∈ supported A := proj_supported A x
  -- left side, with `χ a := ∑ e', κ c0 a e e' φ e'`
  have hL : ∑ a ∈ supported A, ∑ e', K.κ c0 a e e' * (s (x - c0 + a) () * φ e') =
      ∑ a ∈ supported A, s (x + c0 + a) () * ∑ e', K.κ c0 a e e' * φ e' := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pat_sub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e' _ => ?_; ring
  rw [hL]
  -- right side: exchange sums, collapse the character sum
  have hR : ∑ d ∈ supported A, ∑ b ∈ supported A, sgn (dot b (x + d)) * s (x + d) () *
      ((1 / N) * ∑ c ∈ supported A, sgn (dot b (d + c)) * ∑ e', K.κ c (d + c) e e' * φ e') =
      ∑ d ∈ supported A, s (x + d) () * ∑ e', K.κ c0 (d + c0) e e' * φ e' := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have : ∀ b ∈ supported A, sgn (dot b (x + d)) * s (x + d) () *
        ((1 / N) * ∑ c ∈ supported A, sgn (dot b (d + c)) * ∑ e', K.κ c (d + c) e e' * φ e') =
        s (x + d) () * ((1 / N) * ∑ c ∈ supported A, sgn (dot b (x + c)) *
          ∑ e', K.κ c (d + c) e e' * φ e') := by
      intro b _
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have : dot b (x + c) = dot b (x + d) + dot b (d + c) := by
        rw [← dot_add_right]; congr 1
        rw [show x + d + (d + c) = x + c + (d + d) by abel, pat_add_self, add_zero]
      rw [this, sgn_add]; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    congr 1
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h2 : ∀ c ∈ supported A, ∑ b ∈ supported A, sgn (dot b (x + c)) *
        ∑ e', K.κ c (d + c) e e' * φ e' =
        (if c = c0 then N else 0) * ∑ e', K.κ c (d + c) e e' * φ e' := by
      intro c hc
      rw [← Finset.sum_mul, char_sum]
      congr 1
      have : proj A (x + c) = c0 + c := by
        funext i
        simp only [supported, mem_filter, mem_univ, true_and] at hc
        by_cases hi : i ∈ A
        · simp [proj, hi, c0]
        · simp [proj, hi, c0, hc i hi]
      rw [this]
      by_cases hcc : c = c0
      · subst hcc; simp [pat_add_self, N]
      · have : c0 + c ≠ 0 := by
          intro h; apply hcc
          have := congrArg (· + c) h
          simp only [add_assoc, pat_add_self, add_zero, zero_add] at this
          exact this.symm
        simp [this, hcc]
    rw [Finset.sum_congr rfl h2]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', hc0, if_true]
    field_simp
  rw [show (∑ d ∈ supported A, ∑ b ∈ supported A, (fun x e => sgn (dot b (x + d)) * s (x + d) () *
      ((1 / N) * ∑ c ∈ supported A, sgn (dot b (d + c)) * ∑ e', K.κ c (d + c) e e' * φ e')) x e) =
      _ from rfl]
  simp only
  rw [hR]
  -- substitute `d = a + c0`
  refine Finset.sum_nbij' (fun a => a + c0) (fun d => d + c0) ?_ ?_ ?_ ?_ ?_
  · intro a ha; exact add_supported ha hc0
  · intro d hd; exact add_supported hd hc0
  · intro a _; simp only; rw [add_assoc, pat_add_self, add_zero]
  · intro d _; simp only; rw [add_assoc, pat_add_self, add_zero]
  · intro a _
    simp only
    rw [show x + (a + c0) = x + c0 + a by abel, show a + c0 + c0 = a by
      rw [add_assoc, pat_add_self, add_zero]]

/-! ## The span of Pauli-inserted runs -/

/-- the insertions allowed by a fault set: zero outside `F`, supported on the location's qubits -/
def Allowed (C : Circuit n) (F : Finset (Loc C)) (σ : ℕ → Pat n × Pat n) : Prop :=
  ∀ k, (∀ h : k < C.locs.length, (⟨k, h⟩ : Loc C) ∉ F → σ k = 0) ∧
    (C.locs.length ≤ k → σ k = 0) ∧
    (∀ h : k < C.locs.length, (σ k).1 ∈ supported (C.locs.get ⟨k, h⟩).qubits.toFinset ∧
      (σ k).2 ∈ supported (C.locs.get ⟨k, h⟩).qubits.toFinset)

lemma prun_congr (C : Circuit n) (σ τ : ℕ → Pat n × Pat n) (ψ0 : Vec n E) (k : ℕ)
    (h : ∀ j < k, σ j = τ j) : prun C σ ψ0 k = prun C τ ψ0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [prun]
    rw [ih (fun j hj => h j (by omega)), h k (by omega)]

/-- the step of the noisy run -/
noncomputable def stepK (C : Circuit n) (adv : Adversary C E) (F : Finset (Loc C)) (k : ℕ)
    (ψ : Vec n E) : Vec n E :=
  if h : k < C.locs.length then
    if (⟨k, h⟩ : Loc C) ∈ F then (adv F ⟨k, h⟩).act ((C.locs.get ⟨k, h⟩).act ψ)
    else (C.locs.get ⟨k, h⟩).act ψ
  else ψ

lemma runK_succ (C : Circuit n) (adv : Adversary C E) (F : Finset (Loc C)) (ψ0 : Vec n E)
    (k : ℕ) : runK C adv F ψ0 (k + 1) = stepK C adv F k (runK C adv F ψ0 k) := by
  simp only [runK, stepK]

lemma act_sum (op : Op n) {ι : Type*} (s : Finset ι) (f : ι → Vec n E) :
    op.act (∑ i ∈ s, f i) = ∑ i ∈ s, op.act (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => cases op <;> funext x e <;> simp [Op.act, hadamard]
  | insert i s hi ih => rw [Finset.sum_insert hi, act_add, ih, Finset.sum_insert hi]

lemma localOp_add (K : LocalOp n E) (ψ φ : Vec n E) : K.act (ψ + φ) = K.act ψ + K.act φ := by
  funext x e; simp [LocalOp.act, mul_add, Finset.sum_add_distrib]

lemma localOp_smul (K : LocalOp n E) (c : ℂ) (ψ : Vec n E) : K.act (c • ψ) = c • K.act ψ := by
  funext x e; simp [LocalOp.act, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
  refine Finset.sum_congr rfl fun _ _ => ?_; ring

/-- the step as a linear map -/
noncomputable def stepL (C : Circuit n) (adv : Adversary C E) (F : Finset (Loc C)) (k : ℕ) :
    Vec n E →ₗ[ℂ] Vec n E where
  toFun := stepK C adv F k
  map_add' ψ φ := by
    simp only [stepK]; split_ifs <;> simp [act_add, localOp_add]
  map_smul' c ψ := by
    simp only [stepK, RingHom.id_apply]; split_ifs <;> simp [act_smul, localOp_smul]

/-- the generators: Pauli-inserted runs tensored with environment vectors -/
def gens (C : Circuit n) (F : Finset (Loc C)) (s0 : Vec n Unit) (k : ℕ) : Set (Vec n E) :=
  {v | ∃ σ, Allowed C F σ ∧ ∃ φ : E → ℂ, v = lift (prun C σ s0 k) φ}

theorem runK_mem_span (C : Circuit n) (adv : Adversary C E) (hadv : adv.Valid)
    (F : Finset (Loc C)) (s0 : Vec n Unit) (φ0 : E → ℂ) (k : ℕ) :
    runK C adv F (lift s0 φ0) k ∈ Submodule.span ℂ (gens C F s0 k) := by
  induction k with
  | zero =>
    apply Submodule.subset_span
    refine ⟨fun _ => 0, ?_, φ0, rfl⟩
    intro j; refine ⟨fun _ _ => rfl, fun _ => rfl, fun h => ?_⟩
    simp [supported]
  | succ k ih =>
    rw [runK_succ]
    have key : gens C F s0 k ⊆
        ((Submodule.span ℂ (gens C F s0 (k + 1))).comap (stepL C adv F k) : Set (Vec n E)) := by
      rintro v ⟨σ, hσ, φ, rfl⟩
      show stepK C adv F k (lift (prun C σ s0 k) φ) ∈ Submodule.span ℂ (gens C F s0 (k + 1))
      by_cases h : k < C.locs.length
      · by_cases hF : (⟨k, h⟩ : Loc C) ∈ F
        · simp only [stepK, h, dif_pos, hF, if_true]
          rw [act_lift, localOp_lift]
          refine Submodule.sum_mem _ fun d hd => Submodule.sum_mem _ fun b hb => ?_
          apply Submodule.subset_span
          refine ⟨Function.update σ k (d, b), ?_, expCoef (adv F ⟨k, h⟩) φ d b, ?_⟩
          · intro j
            by_cases hj : j = k
            · subst hj
              refine ⟨fun _ hn => absurd hF hn, fun hl => absurd h (by omega), fun _ => ?_⟩
              simp only [Function.update_self]
              rw [(hadv F ⟨j, h⟩).1] at hd hb
              exact ⟨hd, hb⟩
            · simp only [Function.update_of_ne hj]; exact hσ j
          · congr 1
            simp only [prun, h, dif_pos, Function.update_self]
            congr 1
            rw [prun_congr C (Function.update σ k (d, b)) σ s0 k
              (fun j hj => Function.update_of_ne (by omega) _ _)]
        · simp only [stepK, h, dif_pos, hF, if_false]
          rw [act_lift]
          apply Submodule.subset_span
          refine ⟨σ, hσ, φ, ?_⟩
          congr 1
          simp only [prun, h, dif_pos]
          rw [(hσ k).1 h hF]
          exact (pop_zero _).symm
      · simp only [stepK, h, dif_neg, not_false_eq_true]
        apply Submodule.subset_span
        refine ⟨σ, hσ, φ, ?_⟩
        simp [prun, h]
    have := Submodule.span_le.mpr key ih
    simpa [stepL] using this

/-! ## Norms -/

omit [Fintype E] in
lemma sum_add_single {f : Pat n → ℝ} (q : Fin n) : ∑ x, f (x + single q) = ∑ x, f x :=
  Fintype.sum_equiv (Equiv.addRight (single q)) _ _ (fun _ => rfl)

lemma nsq_cx (c t : Fin n) (hct : c ≠ t) (ψ : Vec n E) :
    nsq ((Op.cx c t).act ψ) = nsq ψ := by
  unfold nsq Op.act
  have he : Function.Involutive (cxmap c t) := cxmap_cxmap c t hct
  exact Fintype.sum_equiv he.toPerm _ _ (fun _ => rfl)

lemma update_pair (x : Pat n) (q : Fin n) (h : Pat n → ℝ) :
    h (Function.update x q 0) + h (Function.update x q 1) = h x + h (x + single q) := by
  have e0 : ∀ v, Function.update x q v = x + (v - x q) • single q := update_eq_add x q
  rcases z2_cases (x q) with hq | hq
  · rw [e0 0, e0 1, hq]; simp
  · rw [e0 0, e0 1, hq]
    simp only [sub_self, zero_smul, add_zero]
    rw [show (0 : ZMod 2) - 1 = 1 by decide, one_smul, add_comm (h x)]

lemma nsq_hadamard (q : Fin n) (ψ : Vec n E) : nsq (hadamard q ψ) = nsq ψ := by
  set h : Pat n → ℝ := fun y => ∑ e, ‖ψ y e‖ ^ 2
  have hpar : ∀ x : Pat n, (∑ e, ‖hadamard q ψ x e‖ ^ 2) +
      ∑ e, ‖hadamard q ψ (x + single q) e‖ ^ 2 =
      h (Function.update x q 0) + h (Function.update x q 1) := by
    intro x
    have u0 : Function.update (x + single q) q 0 = Function.update x q 0 := by
      funext i; by_cases hi : i = q
      · subst hi; simp
      · simp [single, hi]
    have u1 : Function.update (x + single q) q 1 = Function.update x q 1 := by
      funext i; by_cases hi : i = q
      · subst hi; simp
      · simp [single, hi]
    have hs : sgn ((x + single q) q) = - sgn (x q) := by
      simp [single, sgn_add]
    simp only [hadamard, u0, u1, hs, h, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    set a := ψ (Function.update x q 0) e
    set b := ψ (Function.update x q 1) e
    have hsg : ‖sgn (x q)‖ = 1 := by
      rcases z2_cases (x q) with h0 | h0 <;> simp [h0]
    rw [norm_mul, norm_mul, mul_pow, mul_pow]
    have h2 : ‖(1 / Real.sqrt 2 : ℂ)‖ ^ 2 = 1 / 2 := by
      rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.mpr (by norm_num)), div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [h2]
    have par := parallelogram_law_with_norm ℝ a (sgn (x q) * b)
    rw [norm_mul, hsg, one_mul] at par
    rw [show a + -sgn (x q) * b = a - sgn (x q) * b by ring]
    rw [sq, sq, sq, sq]
    linarith
  have hsum : 2 * nsq (hadamard q ψ) = 2 * nsq ψ := by
    unfold nsq
    have e1 : 2 * ∑ x, ∑ e, ‖hadamard q ψ x e‖ ^ 2 =
        ∑ x, ((∑ e, ‖hadamard q ψ x e‖ ^ 2) + ∑ e, ‖hadamard q ψ (x + single q) e‖ ^ 2) := by
      rw [Finset.sum_add_distrib,
        sum_add_single (f := fun x => ∑ e, ‖hadamard q ψ x e‖ ^ 2) q]; ring
    rw [e1, Finset.sum_congr rfl (fun x _ => hpar x),
      Finset.sum_congr rfl (fun x _ => update_pair x q h), Finset.sum_add_distrib,
      sum_add_single (f := h) q]
    simp only [h]; ring
  linarith

lemma nsq_act (op : Op n) (hop : ∀ c t, op = .cx c t → c ≠ t) (ψ : Vec n E) :
    nsq (op.act ψ) = nsq ψ := by
  cases op with
  | cx c t => exact nsq_cx c t (hop c t rfl) ψ
  | prepX q => exact nsq_hadamard q ψ
  | measX q => exact nsq_hadamard q ψ
  | _ => rfl

lemma nsq_runK (C : Circuit n) (hC : CXOk C) (adv : Adversary C E) (hadv : adv.Valid)
    (F : Finset (Loc C)) (ψ0 : Vec n E) (k : ℕ) : nsq (runK C adv F ψ0 k) = nsq ψ0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [runK_succ, ← ih]
    simp only [stepK]
    have hop : ∀ (h : k < C.locs.length), ∀ c t, C.locs.get ⟨k, h⟩ = .cx c t → c ≠ t :=
      fun h c t hct => hC _ (List.get_mem _ _) c t hct
    split_ifs with h hF
    · rw [(hadv F ⟨k, h⟩).2, nsq_act _ (hop h)]
    · rw [nsq_act _ (hop h)]
    · rfl

lemma nsq_init (e0 : E → ℂ) : nsq (init e0 : Vec n E) = ∑ e, ‖e0 e‖ ^ 2 := by
  unfold nsq init
  rw [Finset.sum_eq_single (0 : Pat n)]
  · simp
  · intro x _ hx; simp [hx]
  · simp

/-! ## The bound -/

/-- the system part of the initial vector -/
noncomputable def init0 : Vec n Unit := init (fun _ => 1)

lemma init_eq_lift (e0 : E → ℂ) : (init e0 : Vec n E) = lift init0 e0 := by
  funext x e; simp [init, init0, lift]

/-- **From Pauli insertions to arbitrary faults.** -/
theorem failProb_le (C : Circuit n) (hC : CXOk C) {O : Type*} [DecidableEq O] (D : Pat n → O)
    (ans : O) (Bad : Finset (Finset (Loc C)))
    (hgood : ∀ F, F ∉ Bad → ∀ σ, Allowed C F σ → ∀ r,
      prun C σ init0 C.locs.length r () ≠ 0 → D r = ans)
    [DecidableEq E] (P : Finset (Loc C) → ℝ) (hP : ∀ F, 0 ≤ P F) (adv : Adversary C E)
    (hadv : adv.Valid) (env0 : Finset (Loc C) → E → ℂ) (henv : EnvNormalized env0) :
    failProb C P adv env0 D ans ≤ CoverAlgebra.Pr P Bad := by
  unfold failProb CoverAlgebra.Pr
  have hz : ∀ F, F ∉ Bad → ∀ r, D r ≠ ans → recProb C adv F (env0 F) r = 0 := by
    intro F hF r hr
    unfold recProb final
    rw [init_eq_lift]
    have hmem := runK_mem_span C adv hadv F init0 (env0 F) C.locs.length
    -- evaluation at `(r, e)` vanishes on the generators
    have hev : ∀ e, runK C adv F (lift init0 (env0 F)) C.locs.length r e = 0 := by
      intro e
      let ev : Vec n E →ₗ[ℂ] ℂ :=
        { toFun := fun ψ => ψ r e, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have : gens C F init0 C.locs.length ⊆ (((⊥ : Submodule ℂ ℂ).comap ev : Submodule ℂ _) :
          Set (Vec n E)) := by
        rintro v ⟨σ, hσ, φ, rfl⟩
        show ev (lift (prun C σ init0 C.locs.length) φ) ∈ (⊥ : Submodule ℂ ℂ)
        rw [Submodule.mem_bot]
        show lift (prun C σ init0 C.locs.length) φ r e = 0
        by_cases h0 : prun C σ init0 C.locs.length r () = 0
        · simp [lift, h0]
        · exact absurd (hgood F hF σ hσ r h0) hr
      have := Submodule.span_le.mpr this hmem
      simpa [ev] using this
    simp [hev]
  have hle1 : ∀ F, (∑ r, if D r ≠ ans then recProb C adv F (env0 F) r else 0) ≤ 1 := by
    intro F
    calc (∑ r, if D r ≠ ans then recProb C adv F (env0 F) r else 0)
        ≤ ∑ r, recProb C adv F (env0 F) r := by
          refine Finset.sum_le_sum fun r _ => ?_
          split_ifs
          · exact le_rfl
          · exact Finset.sum_nonneg fun e _ => by positivity
      _ = nsq (final C adv F (env0 F)) := rfl
      _ = 1 := by unfold final; rw [nsq_runK C hC adv hadv, nsq_init, henv F]
  have hnn : ∀ F, 0 ≤ ∑ r, (if D r ≠ ans then recProb C adv F (env0 F) r else 0) := by
    intro F
    refine Finset.sum_nonneg fun r _ => ?_
    split_ifs
    · exact Finset.sum_nonneg fun e _ => by positivity
    · exact le_rfl
  calc ∑ F, P F * ∑ r, (if D r ≠ ans then recProb C adv F (env0 F) r else 0)
      ≤ ∑ F, if F ∈ Bad then P F else 0 := by
        refine Finset.sum_le_sum fun F _ => ?_
        split_ifs with hF
        · calc P F * _ ≤ P F * 1 := mul_le_mul_of_nonneg_left (hle1 F) (hP F)
            _ = P F := mul_one _
        · rw [Finset.sum_eq_zero (fun r _ => by split_ifs with hr; exact hz F hF r hr; rfl),
            mul_zero]
    _ = ∑ F ∈ Bad, P F := by rw [Finset.sum_ite_mem, Finset.univ_inter]

end Q

end FTQC
