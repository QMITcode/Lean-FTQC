/-
# Causal Multi-Window Adaptivity & Linear-in-W Total-Variation Contraction (Stage 4)

Formalizes online causal adaptivity for Pauli-based and measurement-based computation:
* `AdaptiveProtocol n W B`: a `W`-window adaptive protocol over branch alphabet `B` on an
  `n`-slot classical record space, with computable causality checker `causalOK` and predicate
  `Causal` enforcing that window `w`'s online decoder reads only classical bits already measured
  strictly before tick `winTick w`.
* `midCircuit_eq_adaptive`: on any `CircuitH.Valid` circuit, qubits already measured before
  tick `k` are never touched by any operation at ticks `≥ k`, so classical functions supported on
  retired slots are invariant under downstream faults outside those slots.
* `adaptive_eq_fixed_on_branch`: equivalence between online branch-conditioned execution and
  fixed `b`-specialized execution on every branch `b : Fin W → B`.
* `adaptive_tv_le`: **unconditioned linear-in-`W` TV bound** avoiding any `2^W` union bound or
  conditional-`LS` distortion: marginalizing the joint `(branch, output)` TV distance yields
  `tvDist p_marg q_marg ≤ ∑ w : Fin W, sup_h Pr_P[BadWin w h]`.
-/
import Mathlib
import FTQC.Cover.CoverAlgebra
import FTQC.HighRate.QuantumExt
import FTQC.HighRate.RandomOutput

namespace FTQC
namespace HR

open Q Finset

set_option linter.unusedSectionVars false

/-! ## Causal prefixes and adaptive protocol specification -/

/-- Causal prefix of a `W`-step branch transcript strictly prior to window `w`. -/
def branchPrefix {W : ℕ} {B : Type*} (b : Fin W → B) (w : Fin W) : Fin w.val → B :=
  fun i => b ⟨i.val, lt_trans i.isLt w.isLt⟩

/-- A `W`-window adaptive protocol on an `n`-qubit circuit family with per-window classical
decision alphabet `B`. Each window `w` triggers at `winTick w` and its online decoder may only
read classical measurement slots in `winReadSlots w`. -/
structure AdaptiveProtocol (n W : ℕ) (B : Type*) where
  winTick : Fin W → ℕ
  winReadSlots : Fin W → List (Fin n)
  branchCirc : (Fin W → B) → CircuitH n
  extractBranch : Pat n → (Fin W → B)

namespace AdaptiveProtocol

/-- Decidable kernel checker verifying causal ordering of every window's readout slots against
the reference measurement schedule `refCirc`. -/
def causalOK {n W : ℕ} {B : Type*} (P : AdaptiveProtocol n W B) (refCirc : CircuitH n) : Bool :=
  (List.finRange W).all fun w =>
    (P.winReadSlots w).all fun q => decide (q ∈ refCirc.measuredBefore (P.winTick w))

/-- Proposition asserting that every window `w`'s readout slots are already measured before
`P.winTick w` on `refCirc`. -/
def Causal {n W : ℕ} {B : Type*} (P : AdaptiveProtocol n W B) (refCirc : CircuitH n) : Prop :=
  ∀ w : Fin W, ∀ q ∈ P.winReadSlots w, q ∈ refCirc.measuredBefore (P.winTick w)

lemma causalOK_iff {n W : ℕ} {B : Type*} (P : AdaptiveProtocol n W B) (refCirc : CircuitH n) :
    P.causalOK refCirc = true ↔ P.Causal refCirc := by
  simp only [causalOK, Causal, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]

end AdaptiveProtocol

/-! ## Mid-circuit retirement invariance and branch specialization -/

lemma measuredBefore_mono {n : ℕ} (C : CircuitH n) {k k' : ℕ} (hk : k ≤ k')
    {q : Fin n} (hq : q ∈ C.measuredBefore k) : q ∈ C.measuredBefore k' := by
  simp only [CircuitH.measuredBefore, List.mem_flatMap, List.mem_filter, List.mem_flatten] at hq ⊢
  rcases hq with ⟨op, ⟨⟨tk, htk, hop⟩, hm⟩, hqop⟩
  have htake : tk ∈ C.ticks.take k' := by
    have hpre : C.ticks.take k = (C.ticks.take k').take k := by
      rw [List.take_take, Nat.min_eq_left hk]
    rw [hpre] at htk
    exact List.mem_of_mem_take htk
  exact ⟨op, ⟨⟨tk, htake, hop⟩, hm⟩, hqop⟩

/-- In any valid circuit `C`, once a qubit `q` is measured before tick `k`, no operation in any
tick `j ≥ k` touches `q`. -/
lemma midCircuit_future_disjoint {n : ℕ} (C : CircuitH n) (hV : C.Valid) {k : ℕ}
    (S : List (Fin n)) (hS : ∀ q ∈ S, q ∈ C.measuredBefore k)
    {tk : List (OpH n)} {j : ℕ} (htk : (tk, j) ∈ C.ticks.zipIdx) (hkj : k ≤ j)
    {op : OpH n} (hop : op ∈ tk) {q : Fin n} (hq : q ∈ op.qubits) :
    q ∉ S := by
  intro hqS
  have hnot : q ∉ C.measuredBefore j := (hV.2.2.2 (tk, j) htk op hop q hq).2
  exact hnot (measuredBefore_mono C hkj (hS q hqS))

/-- **Mid-circuit / deferred equivalence invariance:** on any valid circuit whose slots `S` are
already retired (measured) before tick `k`, any classical function `f` supported solely on `S`
takes the exact same value on a shifted record `r + δ` whenever `δ` vanishes on `S` (and no
operation at ticks `≥ k` touches `S`). -/
theorem midCircuit_eq_adaptive {n : ℕ} {α : Type*} (C : CircuitH n) (hV : C.Valid) (k : ℕ)
    (S : List (Fin n)) (hS : ∀ q ∈ S, q ∈ C.measuredBefore k)
    (f : Pat n → α) (hf : ∀ r₁ r₂, (∀ q ∈ S, r₁ q = r₂ q) → f r₁ = f r₂)
    (r δ : Pat n) (hδ : ∀ q ∈ S, δ q = 0) :
    f (r + δ) = f r ∧
      (∀ p ∈ C.ticks.zipIdx, k ≤ p.2 → ∀ op ∈ p.1, ∀ q ∈ op.qubits, q ∉ S) := by
  refine ⟨hf (r + δ) r (fun q hq => by simp [Pi.add_apply, hδ q hq]), ?_⟩
  intro ⟨tk, j⟩ htk hkj op hop q hq
  exact midCircuit_future_disjoint C hV S hS htk hkj hop hq

/-- **Branch-specialization identity:** if on branch `b` the noisy adaptive record probabilities
agree with those of the fixed `b`-specialized circuit `P.branchCirc b`, then the joint
`(branch, decodedOutput)` conditional distribution equals filtering `recProbH (P.branchCirc b)`
to records `r` with `P.extractBranch r = b` and `D b r = o`. -/
theorem adaptive_eq_fixed_on_branch {n W : ℕ} {B O E : Type*} [Fintype E]
    [DecidableEq B] [DecidableEq O]
    (P : AdaptiveProtocol n W B) (D : (Fin W → B) → Pat n → O)
    (b : Fin W → B) (recProbAdap : Pat n → ℝ)
    (adv_b : AdversaryH (P.branchCirc b) E)
    (F_b : Finset (LocH (P.branchCirc b))) (e0 : E → ℂ)
    (hagree : ∀ r, P.extractBranch r = b →
      recProbAdap r = recProbH (P.branchCirc b) adv_b F_b e0 r)
    (o : O) :
    (∑ r, if P.extractBranch r = b ∧ D b r = o then recProbAdap r else 0) =
      ∑ r, if P.extractBranch r = b ∧ D b r = o
        then recProbH (P.branchCirc b) adv_b F_b e0 r else 0 := by
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with h
  · exact hagree r h.1
  · rfl

/-! ## Marginalization contraction and linear-in-`W` adaptive TV bound -/

/-- Marginalization cannot increase total-variation distance. -/
theorem tvDist_marginal_le {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (π : X → Y) (p q : X → ℝ) :
    tvDist (fun y => ∑ x ∈ Finset.univ.filter (fun x => π x = y), p x)
           (fun y => ∑ x ∈ Finset.univ.filter (fun x => π x = y), q x) ≤
      tvDist p q := by
  unfold tvDist
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc
    ∑ y : Y, |(∑ x ∈ Finset.univ.filter (fun x => π x = y), p x) -
        ∑ x ∈ Finset.univ.filter (fun x => π x = y), q x|
        = ∑ y : Y, |∑ x ∈ Finset.univ.filter (fun x => π x = y), (p x - q x)| := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_sub_distrib]
    _ ≤ ∑ y : Y, ∑ x ∈ Finset.univ.filter (fun x => π x = y), |p x - q x| :=
          Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : X, |p x - q x| :=
          Finset.sum_fiberwise (Finset.univ : Finset X) π (fun x => |p x - q x|)

/-- Specialization of `tvDist_marginal_le` to forgetting the branch component of a product
distribution on `(Branch × O)`. -/
theorem tvDist_snd_marginal_le {Branch O : Type*} [Fintype Branch] [Fintype O] [DecidableEq O]
    (p q : Branch × O → ℝ) :
    tvDist (fun o => ∑ b : Branch, p (b, o)) (fun o => ∑ b : Branch, q (b, o)) ≤ tvDist p q := by
  have hrep : ∀ (f : Branch × O → ℝ) (o : O),
      (∑ b : Branch, f (b, o)) =
        ∑ x ∈ Finset.univ.filter (fun x : Branch × O => x.2 = o), f x := fun f o => by
    symm
    refine Finset.sum_bij (fun x _ => x.1)
      (fun _ _ => Finset.mem_univ _)
      (fun a₁ ha₁ a₂ ha₂ heq => by
        rw [Finset.mem_filter] at ha₁ ha₂
        exact Prod.ext heq (ha₁.2.trans ha₂.2.symm))
      (fun b _ => ⟨(b, o), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      (fun x hx => by
        rw [Finset.mem_filter] at hx
        exact congrArg f (Prod.ext rfl hx.2))
  have hp : (fun o => ∑ b : Branch, p (b, o)) =
      (fun o => ∑ x ∈ Finset.univ.filter (fun x : Branch × O => x.2 = o), p x) :=
    funext (hrep p)
  have hq : (fun o => ∑ b : Branch, q (b, o)) =
      (fun o => ∑ x ∈ Finset.univ.filter (fun x : Branch × O => x.2 = o), q x) :=
    funext (hrep q)
  rw [hp, hq]
  exact tvDist_marginal_le Prod.snd p q

lemma Pr_biUnion_le {S α : Type*} [Fintype S] [DecidableEq S]
    (P : Finset S → ℝ) (hP : ∀ F, 0 ≤ P F) (s : Finset α) (t : α → Finset (Finset S)) :
    CoverAlgebra.Pr P (s.biUnion t) ≤ ∑ a ∈ s, CoverAlgebra.Pr P (t a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [CoverAlgebra.Pr]
  | @insert a s has ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert has]
    unfold CoverAlgebra.Pr
    have huni : ∑ F ∈ t a ∪ s.biUnion t, P F ≤
        ∑ F ∈ t a, P F + ∑ F ∈ s.biUnion t, P F := by
      rw [← Finset.sum_union_inter]
      have hinter : 0 ≤ ∑ F ∈ t a ∩ s.biUnion t, P F := Finset.sum_nonneg fun F _ => hP F
      linarith
    exact huni.trans (add_le_add le_rfl ih)

/-- **Linear-in-`W` Adaptive Total-Variation Bound:** for any `W`-window causal adaptive
protocol whose conditional joint law `p_cond F (b, o)` matches `q_joint (b, o)` whenever the fault
set `F` avoids the prefix-indexed bad events `BadWin w (branchPrefix b w)` across all windows
`w : Fin W`, the marginalized final output TV distance is bounded by the sum over `w` of the
worst-case prefix bad-event probability — avoiding both `2^W` branch union bounds and conditional
`LS` conditioning. -/
theorem adaptive_tv_le {Loc B O : Type*} {W : ℕ}
    [Fintype Loc] [DecidableEq Loc]
    [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype O] [DecidableEq O]
    (P : Finset Loc → ℝ) (hPlaw : CoverAlgebra.IsLaw P)
    (p_cond : Finset Loc → (Fin W → B) × O → ℝ)
    (hp_nonneg : ∀ F x, 0 ≤ p_cond F x)
    (hp_sum : ∀ F, ∑ x, p_cond F x = 1)
    (q_joint : (Fin W → B) × O → ℝ)
    (hq_nonneg : ∀ x, 0 ≤ q_joint x)
    (hq_sum : ∑ x, q_joint x = 1)
    (BadWin : (w : Fin W) → (Fin w.val → B) → Finset (Finset Loc))
    (hgood : ∀ (b : Fin W → B) (F : Finset Loc),
      F ∉ Finset.univ.biUnion (fun w : Fin W => BadWin w (branchPrefix b w)) →
      ∀ o : O, p_cond F (b, o) = q_joint (b, o)) :
    let p_joint : (Fin W → B) × O → ℝ := fun x => ∑ F, P F * p_cond F x
    tvDist (fun o => ∑ b, p_joint (b, o)) (fun o => ∑ b, q_joint (b, o)) ≤
      ∑ w : Fin W, Finset.univ.sup' Finset.univ_nonempty (fun h => CoverAlgebra.Pr P (BadWin w h)) := by
  intro p_joint
  have hpj_sum : ∑ x : (Fin W → B) × O, p_joint x = 1 := by
    calc
      ∑ x, ∑ F, P F * p_cond F x
          = ∑ F, ∑ x, P F * p_cond F x := Finset.sum_comm
      _ = ∑ F, P F * ∑ x, p_cond F x := by
          refine Finset.sum_congr rfl fun F _ => by rw [Finset.mul_sum]
      _ = ∑ F, P F := by simp [hp_sum]
      _ = 1 := hPlaw.sum_one
  have hmarg : tvDist (fun o => ∑ b, p_joint (b, o)) (fun o => ∑ b, q_joint (b, o)) ≤
      tvDist p_joint q_joint := tvDist_snd_marginal_le p_joint q_joint
  refine hmarg.trans ?_
  rw [tvDist_eq_sum_pos p_joint q_joint hpj_sum hq_sum, Fintype.sum_prod_type]
  let Bmax : ℝ := ∑ w : Fin W,
    Finset.univ.sup' Finset.univ_nonempty (fun h => CoverAlgebra.Pr P (BadWin w h))
  have hbranch : ∀ b : Fin W → B,
      ∑ o : O, max 0 (q_joint (b, o) - p_joint (b, o)) ≤ Bmax * ∑ o : O, q_joint (b, o) := by
    intro b
    let BadB := Finset.univ.biUnion fun w : Fin W => BadWin w (branchPrefix b w)
    have hterm : ∀ o : O,
        max 0 (q_joint (b, o) - p_joint (b, o)) ≤ CoverAlgebra.Pr P BadB * q_joint (b, o) := by
      intro o
      have hdiff : q_joint (b, o) - p_joint (b, o) =
          ∑ F ∈ BadB, P F * (q_joint (b, o) - p_cond F (b, o)) := by
        have h1 : q_joint (b, o) = ∑ F, P F * q_joint (b, o) := by
          rw [← Finset.sum_mul, hPlaw.sum_one, one_mul]
        conv_lhs => rw [h1]
        dsimp only [p_joint]
        rw [← Finset.sum_sub_distrib]
        have hsub : ∀ F, P F * q_joint (b, o) - P F * p_cond F (b, o) =
            P F * (q_joint (b, o) - p_cond F (b, o)) := fun F => by ring
        rw [Finset.sum_congr rfl fun F _ => hsub F]
        symm
        exact Finset.sum_subset (Finset.subset_univ BadB) fun F _ hFn => by
          rw [hgood b F hFn o, sub_self, mul_zero]
      rw [hdiff]
      refine max_le ?_ ?_
      · refine mul_nonneg ?_ (hq_nonneg (b, o))
        exact Finset.sum_nonneg fun F _ => hPlaw.nonneg F
      · unfold CoverAlgebra.Pr
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun F _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (hPlaw.nonneg F)
        linarith [hp_nonneg F (b, o)]
    have hBadB_le : CoverAlgebra.Pr P BadB ≤ Bmax := by
      calc
        CoverAlgebra.Pr P BadB
            ≤ ∑ w : Fin W, CoverAlgebra.Pr P (BadWin w (branchPrefix b w)) :=
              Pr_biUnion_le P hPlaw.nonneg Finset.univ (fun w => BadWin w (branchPrefix b w))
        _ ≤ Bmax := by
              refine Finset.sum_le_sum fun w _ => ?_
              exact Finset.le_sup' (fun h => CoverAlgebra.Pr P (BadWin w h)) (Finset.mem_univ _)
    calc
      ∑ o : O, max 0 (q_joint (b, o) - p_joint (b, o))
          ≤ ∑ o : O, CoverAlgebra.Pr P BadB * q_joint (b, o) :=
            Finset.sum_le_sum fun o _ => hterm o
      _ = CoverAlgebra.Pr P BadB * ∑ o : O, q_joint (b, o) := by rw [← Finset.mul_sum]
      _ ≤ Bmax * ∑ o : O, q_joint (b, o) := by
            refine mul_le_mul_of_nonneg_right hBadB_le ?_
            exact Finset.sum_nonneg fun o _ => hq_nonneg (b, o)
  calc
    ∑ b : Fin W → B, ∑ o : O, max 0 (q_joint (b, o) - p_joint (b, o))
        ≤ ∑ b : Fin W → B, Bmax * ∑ o : O, q_joint (b, o) :=
          Finset.sum_le_sum fun b _ => hbranch b
    _ = Bmax * ∑ b : Fin W → B, ∑ o : O, q_joint (b, o) := by rw [← Finset.mul_sum]
    _ = Bmax * ∑ x : (Fin W → B) × O, q_joint x := by rw [← Fintype.sum_prod_type]
    _ = Bmax := by rw [hq_sum, mul_one]

/-- Uniform per-window bad-probability corollary of `adaptive_tv_le`. -/
theorem adaptive_tv_le_const {Loc B O : Type*} {W : ℕ}
    [Fintype Loc] [DecidableEq Loc]
    [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype O] [DecidableEq O]
    (P : Finset Loc → ℝ) (hPlaw : CoverAlgebra.IsLaw P)
    (p_cond : Finset Loc → (Fin W → B) × O → ℝ)
    (hp_nonneg : ∀ F x, 0 ≤ p_cond F x)
    (hp_sum : ∀ F, ∑ x, p_cond F x = 1)
    (q_joint : (Fin W → B) × O → ℝ)
    (hq_nonneg : ∀ x, 0 ≤ q_joint x)
    (hq_sum : ∑ x, q_joint x = 1)
    (BadWin : (w : Fin W) → (Fin w.val → B) → Finset (Finset Loc))
    (hgood : ∀ (b : Fin W → B) (F : Finset Loc),
      F ∉ Finset.univ.biUnion (fun w : Fin W => BadWin w (branchPrefix b w)) →
      ∀ o : O, p_cond F (b, o) = q_joint (b, o))
    {ε : ℝ} (hε : ∀ (w : Fin W) (h : Fin w.val → B), CoverAlgebra.Pr P (BadWin w h) ≤ ε) :
    let p_joint : (Fin W → B) × O → ℝ := fun x => ∑ F, P F * p_cond F x
    tvDist (fun o => ∑ b, p_joint (b, o)) (fun o => ∑ b, q_joint (b, o)) ≤ (W : ℝ) * ε := by
  intro p_joint
  refine (adaptive_tv_le P hPlaw p_cond hp_nonneg hp_sum q_joint hq_nonneg hq_sum BadWin hgood).trans ?_
  calc
    ∑ w : Fin W, Finset.univ.sup' Finset.univ_nonempty (fun h => CoverAlgebra.Pr P (BadWin w h))
        ≤ ∑ _w : Fin W, ε :=
          Finset.sum_le_sum fun w _ => Finset.sup'_le Finset.univ_nonempty _ (fun h _ => hε w h)
    _ = (W : ℝ) * ε := by simp

end HR
end FTQC
